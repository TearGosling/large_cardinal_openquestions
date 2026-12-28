#!/usr/bin/env python3
"""Independent verifier for the Lean 4 formalizations in `lean/`.

Checks:
  1. Zero forbidden tokens in all `lean/Definitions/*.lean` and `lean/Solutions/*.lean`
     (ignoring Lean line and block comments).
  2. Exact definitional signature equality (`example : @solution = @<Target> := rfl`)
     between every core `Solutions/Sol_*.lean` and its `Theorems/Thm_*.lean` target.
  3. Kernel `#print axioms solution` and MetaM BFS transitive `sorryAx` audit on all
     20 solution files, confirming every reachable `sorryAx` declaration is strictly
     an already-proved theorem stub in this registry.
  4. Topological acyclicity of the theorem dependency DAG, proving that discharging
     every stub by its verified `Sol_*.lean` leaves zero `sorry`s and only Lean's
     standard axioms `[propext, Classical.choice, Quot.sound]`.
"""

import os
import re
import subprocess
import sys
from pathlib import Path

REPO_ROOT = Path(__file__).resolve().parent.parent
LEAN_DIR = REPO_ROOT / "lean"

# (solution_module, theorem_module_or_None, target_const_or_None)
REGISTRY = [
    # Core Camp 0 - Camp 2 (ZF / ZFC)
    (
        "Solutions.Sol_KunenZF_nontrivial_moves_ordinal_nonempty",
        "Theorems.Thm_KunenZF_nontrivial_moves_ordinal_nonempty",
        "KunenZF.nontrivial_moves_ordinal_nonempty",
    ),
    (
        "Solutions.Sol_KunenZF_gaifman_elem_of_godel_cofinal",
        "Theorems.Thm_KunenZF_gaifman_elem_of_godel_cofinal",
        "KunenZF.gaifman_elem_of_godel_cofinal",
    ),
    (
        "Solutions.Sol_KunenZF_suzuki_no_definable_reinhardt_nonempty",
        "Theorems.Thm_KunenZF_suzuki_no_definable_reinhardt_nonempty",
        "KunenZF.suzuki_no_definable_reinhardt_nonempty",
    ),
    (
        "Solutions.Sol_KunenZF_ulam_stationary_split_succ",
        "Theorems.Thm_KunenZF_ulam_stationary_split_succ",
        "KunenZF.ulam_stationary_split_succ",
    ),
    (
        "Solutions.Sol_LefebvreVariations_kunen_inconsistency_zfc_nonempty",
        "Theorems.Thm_LefebvreVariations_kunen_inconsistency_zfc_nonempty",
        "LefebvreVariations.kunen_inconsistency_zfc_nonempty",
    ),
    # Core Camp 3a - Camp 3e (Pure ZF(j) choiceless structure theory)
    (
        "Solutions.Sol_KunenZF_reinhardt_critical_seq_measurable",
        "Theorems.Thm_KunenZF_reinhardt_critical_seq_measurable",
        "KunenZF.reinhardt_critical_seq_measurable",
    ),
    (
        "Solutions.Sol_KunenZF_reinhardt_no_eventually_dominating_in_range",
        "Theorems.Thm_KunenZF_reinhardt_no_eventually_dominating_in_range",
        "KunenZF.reinhardt_no_eventually_dominating_in_range",
    ),
    (
        "Solutions.Sol_KunenZF_reinhardt_proper_class_regular",
        "Theorems.Thm_KunenZF_reinhardt_proper_class_regular",
        "KunenZF.reinhardt_proper_class_regular",
    ),
    (
        "Solutions.Sol_KunenZF_reinhardt_beta_nu_wellorderable",
        "Theorems.Thm_KunenZF_reinhardt_beta_nu_wellorderable",
        "KunenZF.reinhardt_beta_nu_wellorderable",
    ),
    (
        "Solutions.Sol_KunenZF_reinhardt_no_j_delta_small",
        "Theorems.Thm_KunenZF_reinhardt_no_j_delta_small",
        "KunenZF.reinhardt_no_j_delta_small",
    ),
    (
        "Solutions.Sol_KunenZF_reinhardt_finite_iterates_fix_ordinals",
        "Theorems.Thm_KunenZF_reinhardt_finite_iterates_fix_ordinals",
        "KunenZF.reinhardt_finite_iterates_fix_ordinals",
    ),
    (
        "Solutions.Sol_KunenZF_reinhardt_omega_iterate_structure",
        "Theorems.Thm_KunenZF_reinhardt_omega_iterate_structure",
        "KunenZF.reinhardt_omega_iterate_structure",
    ),
    (
        "Solutions.Sol_KunenZF_reinhardt_wellordered_collection",
        "Theorems.Thm_KunenZF_reinhardt_wellordered_collection",
        "KunenZF.reinhardt_wellordered_collection",
    ),
    (
        "Solutions.Sol_KunenZF_reinhardt_club_filter_complete",
        "Theorems.Thm_KunenZF_reinhardt_club_filter_complete",
        "KunenZF.reinhardt_club_filter_complete",
    ),
    (
        "Solutions.Sol_KunenZF_reinhardt_even_odd_periodicity",
        "Theorems.Thm_KunenZF_reinhardt_even_odd_periodicity",
        "KunenZF.reinhardt_even_odd_periodicity",
    ),
    (
        "Solutions.Sol_KunenZF_reinhardt_no_surjection_seq_even",
        "Theorems.Thm_KunenZF_reinhardt_no_surjection_seq_even",
        "KunenZF.reinhardt_no_surjection_seq_even",
    ),
    # Infinitary combinatorics (ZFC)
    (
        "Solutions.Sol_LefebvreVariations_omega_jonsson_function_exists",
        "Theorems.Thm_LefebvreVariations_omega_jonsson_function_exists",
        "LefebvreVariations.omega_jonsson_function_exists",
    ),
    # Wrapper reductions
    (
        "Solutions.Sol_LefebvreVariations_nontrivial_moves_ordinal_nonempty",
        None,
        None,
    ),
    (
        "Solutions.Sol_LefebvreVariations_suzuki_no_definable_reinhardt_nonempty",
        None,
        None,
    ),
    (
        "Solutions.Sol_LefebvreVariations_omega_jonsson_function_exists_cof_omega",
        None,
        None,
    ),
]

FORBIDDEN_TOKENS = [
    "sorry",
    "admit",
    "axiom",
    "unsafe",
    "partial",
    "implemented_by",
    "extern",
    "maxHeartbeats",
    "native_decide",
]

ALLOWED_AXIOMS = {"propext", "Classical.choice", "Quot.sound", "sorryAx"}


def strip_lean_comments(src: str) -> str:
    """Remove Lean `--` line comments and nested `/- ... -/` block comments."""
    out = []
    i = 0
    n = len(src)
    depth = 0
    in_str = False
    while i < n:
        ch = src[i]
        nxt = src[i + 1] if i + 1 < n else ""
        if depth > 0:
            if ch == "/" and nxt == "-":
                depth += 1
                i += 2
            elif ch == "-" and nxt == "/":
                depth -= 1
                i += 2
            else:
                if ch == "\n":
                    out.append("\n")
                i += 1
        elif in_str:
            out.append(ch)
            if ch == "\\" and i + 1 < n:
                out.append(nxt)
                i += 2
            elif ch == '"':
                in_str = False
                i += 1
            else:
                i += 1
        else:
            if ch == '"':
                in_str = True
                out.append(ch)
                i += 1
            elif ch == "-" and nxt == "-":
                while i < n and src[i] != "\n":
                    i += 1
            elif ch == "/" and nxt == "-":
                depth = 1
                i += 2
            else:
                out.append(ch)
                i += 1
    return "".join(out)


def check_forbidden_tokens() -> list[str]:
    errors = []
    for folder in ("Definitions", "Solutions"):
        for path in sorted((LEAN_DIR / folder).glob("*.lean")):
            cleaned = strip_lean_comments(path.read_text(encoding="utf-8"))
            for tok in FORBIDDEN_TOKENS:
                for lineno, line in enumerate(cleaned.splitlines(), 1):
                    if re.search(rf"\b{re.escape(tok)}\b", line):
                        errors.append(f"{path.relative_to(REPO_ROOT)}:{lineno}: forbidden token `{tok}`")
    return errors


def check_solution_in_lean(sol_mod: str, thm_mod: str | None, target: str | None) -> tuple[list[str], list[str]]:
    imports = ["import Lean"]
    if thm_mod:
        imports.append(f"import {thm_mod}")
    imports.append(f"import {sol_mod}")
    sig_check = f"example : @solution = @{target} := rfl" if target else ""
    code = "\n".join(imports) + f"""

{sig_check}

#print axioms solution

open Lean Meta in
#eval show MetaM Unit from do
  let env ← getEnv
  let mut visited : Std.HashSet Name := {{}}
  let mut queue : Array Name := #[`solution]
  let mut sorryDeps : Array Name := #[]
  let mut i := 0
  while i < queue.size do
    let n := queue[i]!
    i := i + 1
    if visited.contains n then continue
    visited := visited.insert n
    if let some ci := env.find? n then
      let mut used : NameSet := {{}}
      used := ci.type.foldConsts used fun c s => s.insert c
      if let some val := ci.value? (allowOpaque := true) then
        used := val.foldConsts used fun c s => s.insert c
        if val.getUsedConstants.contains `sorryAx then
          sorryDeps := sorryDeps.push n
      for c in used do
        if !visited.contains c then
          queue := queue.push c
  IO.println s!"SORRY_DEPS:{{sorryDeps}}"
"""
    proc = subprocess.run(
        ["lake", "env", "lean", "--stdin"],
        input=code,
        text=True,
        capture_output=True,
        cwd=LEAN_DIR,
        check=False,
    )
    if proc.returncode != 0:
        raise RuntimeError(
            f"Lean verification failed for {sol_mod}:\nSTDOUT:\n{proc.stdout}\nSTDERR:\n{proc.stderr}"
        )
    axioms: list[str] = []
    sorry_deps: list[str] = []
    for line in proc.stdout.splitlines():
        m = re.match(r"'solution' depends on axioms: \[(.*)\]", line.strip())
        if m:
            axioms = [a.strip() for a in m.group(1).split(",") if a.strip()]
        if "does not depend on any axioms" in line:
            axioms = []
        m2 = re.match(r"SORRY_DEPS:#\[(.*)\]", line.strip())
        if m2:
            sorry_deps = [d.strip() for d in m2.group(1).split(",") if d.strip()]
    return axioms, sorry_deps


def check_dag_acyclic(graph: dict[str, list[str]]) -> list[str]:
    state: dict[str, int] = {}
    order: list[str] = []

    def dfs(u: str) -> None:
        state[u] = 1
        for v in graph.get(u, []):
            if state.get(v, 0) == 1:
                raise RuntimeError(f"Cycle detected in theorem dependency graph involving {u} -> {v}")
            if state.get(v, 0) == 0:
                dfs(v)
        state[u] = 2
        order.append(u)

    for node in sorted(graph):
        if state.get(node, 0) == 0:
            dfs(node)
    return order


def main() -> int:
    print("1. Scanning Definitions/ and Solutions/ for forbidden tokens...")
    tok_errors = check_forbidden_tokens()
    if tok_errors:
        for e in tok_errors:
            print("  ERROR:", e)
        return 1
    print("   OK: zero forbidden tokens found.")

    sol_files = sorted(p.stem for p in (LEAN_DIR / "Solutions").glob("*.lean"))
    reg_sols = sorted(s.split(".", 1)[1] for s, _, _ in REGISTRY)
    if sol_files != reg_sols:
        print("  ERROR: Solutions/ directory does not match REGISTRY:")
        print("   In dir only:", set(sol_files) - set(reg_sols))
        print("   In reg only:", set(reg_sols) - set(sol_files))
        return 1

    proved_targets = {t for _, _, t in REGISTRY if t is not None}
    dep_graph: dict[str, list[str]] = {}
    total_lines = 0

    print(f"2. Checking signatures, axioms, and transitive sorryAx deps across {len(REGISTRY)} solutions...")
    for sol_mod, thm_mod, target in REGISTRY:
        sol_path = LEAN_DIR / "Solutions" / f"{sol_mod.split('.', 1)[1]}.lean"
        lines = len(sol_path.read_text(encoding="utf-8").splitlines())
        total_lines += lines
        axioms, sorry_deps = check_solution_in_lean(sol_mod, thm_mod, target)
        bad_axioms = set(axioms) - ALLOWED_AXIOMS
        if bad_axioms:
            print(f"  ERROR: {sol_mod} uses disallowed axioms: {sorted(bad_axioms)}")
            return 1
        unknown_sorry = [d for d in sorry_deps if d not in proved_targets]
        if unknown_sorry:
            print(f"  ERROR: {sol_mod} reaches unproved sorryAx declarations: {unknown_sorry}")
            return 1
        if "sorryAx" in axioms and not sorry_deps:
            print(f"  ERROR: {sol_mod} reports sorryAx but BFS found no sorry dependency!")
            return 1
        node = target if target else sol_mod
        dep_graph[node] = sorry_deps
        sig_tag = "rfl OK" if target else "wrapper"
        dep_str = ", ".join(sorry_deps) if sorry_deps else "none (standalone)"
        print(f"   [PASS] {node} ({lines} lines, {sig_tag}; deps: {dep_str})")

    print("3. Verifying dependency graph is acyclic...")
    topo = check_dag_acyclic(dep_graph)
    print(f"   OK: strict DAG verified ({len(topo)} nodes, {total_lines} total verified solution lines).")
    print("ALL CHECKS PASSED.")
    return 0


if __name__ == "__main__":
    sys.exit(main())
