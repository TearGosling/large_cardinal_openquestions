# Large Cardinal Open Questions

An open Lean 4 research notebook and formalization archive tracking work on open problems at the upper boundary of the large cardinal hierarchy, connected directly to [Prove2Me](https://prove2.me) (account `teargosling`).

The primary long-term target is the Kunen inconsistency in $\mathrm{ZF}$ without Choice: does $\mathrm{ZF}(j)$ refute the existence of a nontrivial elementary embedding $j : V \to V$ (a Reinhardt cardinal)?

## Repository Structure

This repository maintains five living notebook documents alongside a zero-`sorry` Lean 4 mirror of every verified definition and proof:

- [BIBLIOGRAPHY.md](BIBLIOGRAPHY.md): annotated bibliography of primary papers, textbooks, Prove2Me theorems, and notes, detailing what each source establishes and how we use it.
- [DEFINITIONS.md](DEFINITIONS.md): canonical Lean 4 definitions (`setLang`, `ZF`, `ZFC`, `setLangJ`, `ZFj`, `reinhardtTheory`, `IsGodelCofinalEmb`, `KunenZF_stationary`, `KunenZF_critical`, and audited external definitions) with exact Prove2Me IDs and English-to-Lean faithfulness checks.
- [STATE.md](STATE.md): current status across our open problems and a complete registry of every machine-checked Lean 4 theorem (file paths, Prove2Me IDs, accepted submission IDs, axioms, and line counts).
- [METHODS.md](METHODS.md): verified proof architectures from our existing Lean formalizations, together with structured strategies for attacking Kunen's inconsistency in $\mathrm{ZF}$.
- [DEAD_ENDS.md](DEAD_ENDS.md): documented conceptual walls, failed proof attempts, Prove2Me formalization bugs, and Lean/Mathlib engineering pitfalls, with root causes and fixes.
- [lean/](lean/): pinned Lean 4 (`v4.33.1`, Mathlib `0df444a360eaa60ab8c11dca51a86af692955474`) archive of all proved definitions, theorem stubs, and solutions.

## Verification Standards

Every Lean 4 file archived under `lean/Solutions/` obeys four strict rules:

1. **Zero `sorry` and zero warnings** under `lake build` with `autoImplicit = false`.
2. **Standard axioms only:** every theorem depends exclusively on `[propext, Classical.choice, Quot.sound]`.
3. **English-to-Lean alignment:** every formal statement is audited for vacuous satisfaction (such as empty-structure counterexamples), unintended quantifier scope, or broken topological/set-theoretic definitions before investing proof effort.
4. **Live Prove2Me synchronization:** every theorem and definition is verified and submitted on Prove2Me (mission `055dd4d3-430c-4cb5-9f2b-d64b2fde04d2` and related theorems).

## Reproducing the Lean Build

```bash
cd lean
lake build
```

All proofs were verified against `leanprover/lean4:v4.33.1` and Mathlib commit `0df444a360eaa60ab8c11dca51a86af692955474`. Local copies of open-access reference PDFs are archived outside Git (not committed here) and indexed by arXiv ID and DOI in [BIBLIOGRAPHY.md](BIBLIOGRAPHY.md).
