# Large Cardinal Open Questions

[![Software DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.25428410.svg)](https://doi.org/10.5281/zenodo.25428410)
[![Paper DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.25428454.svg)](https://doi.org/10.5281/zenodo.25428454)

An open Lean 4 formalization archive and research notebook focused on choiceless large-cardinal structure theory in pure first-order $\mathrm{ZF}(j)$, connected to [Prove2Me](https://prove2.me) (account `teargosling`).

The long-term motivating question is the Kunen inconsistency in $\mathrm{ZF}$ without Choice, which remains open (since 1971): does pure $\mathrm{ZF}(j)$ refute the existence of a nontrivial elementary embedding $j : V \to V$ (a Reinhardt cardinal)? Rather than assuming Choice, Dependent Choice, or an internal Gödel satisfaction predicate $\mathrm{Sat}(V_\nu, \varphi)$, this library formalizes the major known choiceless structural consequences of a Reinhardt embedding directly inside arbitrary nonempty first-order models `M ⊨ KunenZF.reinhardtTheory` over `Mathlib.ModelTheory.Semantics`, advancing from Base Camp 0 all the way across the $\Sigma_1$-$V_{\lambda+3}$ barrier past Schlutzenberg's $L(V_{\lambda+1})[j]$.

## Verified Formalization Summary

Across `lean/`, this release archives 10 definition modules, 17 core machine-checked theorems, 3 wrapper reductions, and 1 open-goal stub (`KunenZF.kunen_inconsistency_zf_nonempty`), totaling 68,445 lines of verified Lean 4 proofs (`leanprover/lean4:v4.33.1`, Mathlib `0df444a360eaa60ab8c11dca51a86af692955474`, `autoImplicit = false`). Every solution builds with zero `sorry`, zero warnings, exact `rfl` signature equality against its theorem stub, and an acyclic dependency graph discharging cleanly to Lean's standard axioms `[propext, Classical.choice, Quot.sound]`.

| Stage | Theorem | Source Attribution | Setting | Lines |
| :--- | :--- | :--- | :--- | ---: |
| Base Camp 0 | [`KunenZF.nontrivial_moves_ordinal_nonempty`](lean/Solutions/Sol_KunenZF_nontrivial_moves_ordinal_nonempty.lean) | Folklore / Kunen (1971) | Pure `ZF(j)` | 2,142 |
| Camp 1 Engine | [`KunenZF.gaifman_elem_of_godel_cofinal`](lean/Solutions/Sol_KunenZF_gaifman_elem_of_godel_cofinal.lean) | Gaifman (1974) | Pure `ZF(j)` | 3,445 |
| Camp 1 Summit | [`KunenZF.suzuki_no_definable_reinhardt_nonempty`](lean/Solutions/Sol_KunenZF_suzuki_no_definable_reinhardt_nonempty.lean) | Suzuki (1999) | Pure `ZF` | 3,026 |
| Camp 2 Engine | [`KunenZF.ulam_stationary_split_succ`](lean/Solutions/Sol_KunenZF_ulam_stationary_split_succ.lean) | Ulam / Solovay | `ZFC` | 5,708 |
| Camp 2 Summit | [`LefebvreVariations.kunen_inconsistency_zfc_nonempty`](lean/Solutions/Sol_LefebvreVariations_kunen_inconsistency_zfc_nonempty.lean) | Kunen (1971) / Woodin | `ZFC(j)` | 2,300 |
| Combinatorics | [`LefebvreVariations.omega_jonsson_function_exists`](lean/Solutions/Sol_LefebvreVariations_omega_jonsson_function_exists.lean) | Erdős–Hajnal (1966) | `ZFC` | 479 |
| Camp 3a | [`KunenZF.reinhardt_critical_seq_measurable`](lean/Solutions/Sol_KunenZF_reinhardt_critical_seq_measurable.lean) | Kanamori / Goldberg–Schlutzenberg | Pure `ZF(j)` | 2,840 |
| Camp 3b | [`KunenZF.reinhardt_no_eventually_dominating_in_range`](lean/Solutions/Sol_KunenZF_reinhardt_no_eventually_dominating_in_range.lean) | Mohammd (2025, Thm. 2.2) | Pure `ZF(j)` | 3,532 |
| Camp 3c | [`KunenZF.reinhardt_proper_class_regular`](lean/Solutions/Sol_KunenZF_reinhardt_proper_class_regular.lean) | Goldberg (2021a, Thm. 2.20) | Pure `ZF(j)` | 7,210 |
| Camp 3d-1 | [`KunenZF.reinhardt_beta_nu_wellorderable`](lean/Solutions/Sol_KunenZF_reinhardt_beta_nu_wellorderable.lean) | Goldberg (2021b, Lem. 2.1) | Pure `ZF(j)` | 3,847 |
| Camp 3d-2 | [`KunenZF.reinhardt_no_j_delta_small`](lean/Solutions/Sol_KunenZF_reinhardt_no_j_delta_small.lean) | Mohammd (2025, Thm. 3.10) | Pure `ZF(j)` | 1,178 |
| Camp 3d-3a | [`KunenZF.reinhardt_finite_iterates_fix_ordinals`](lean/Solutions/Sol_KunenZF_reinhardt_finite_iterates_fix_ordinals.lean) | Schlutzenberg (2020b, Lem. 1.3) | Pure `ZF(j)` | 2,928 |
| Camp 3d-3b | [`KunenZF.reinhardt_omega_iterate_structure`](lean/Solutions/Sol_KunenZF_reinhardt_omega_iterate_structure.lean) | Schlutzenberg (2020a, Lem. 3.3–3.4, Thm. 3.7, 3.19) | Pure `ZF(j)` | 9,762 |
| Camp 3d-4a | [`KunenZF.reinhardt_wellordered_collection`](lean/Solutions/Sol_KunenZF_reinhardt_wellordered_collection.lean) | Goldberg (2021a, Cor. 2.22, Thm. 2.24) | Pure `ZF(j)` | 4,933 |
| Camp 3d-4b | [`KunenZF.reinhardt_club_filter_complete`](lean/Solutions/Sol_KunenZF_reinhardt_club_filter_complete.lean) | Goldberg (2021a, Thm. 3.3) | Pure `ZF(j)` | 3,661 |
| Camp 3e-1 | [`KunenZF.reinhardt_even_odd_periodicity`](lean/Solutions/Sol_KunenZF_reinhardt_even_odd_periodicity.lean) | Goldberg–Schlutzenberg (2020, Thm. 3.10), Goldberg (2020, Lem. 4.4, Thm. 4.2) | Pure `ZF(j)` | 5,283 |
| Camp 3e-2 | [`KunenZF.reinhardt_no_surjection_seq_even`](lean/Solutions/Sol_KunenZF_reinhardt_no_surjection_seq_even.lean) | Goldberg (2020, Thm. 3.32) | Pure `ZF(j)` | 6,127 |

Three additional short wrapper files under `lean/Solutions/` (44 lines total) reduce Prove2Me variations directly to the core theorems above.

## Repository Structure

- [BIBLIOGRAPHY.md](BIBLIOGRAPHY.md): annotated bibliography of primary papers, textbooks, and notes, indexing each source by arXiv ID or DOI.
- [DEFINITIONS.md](DEFINITIONS.md): canonical Lean 4 definitions across all 10 `lean/Definitions/` modules, plus English-to-Lean faithfulness audits.
- [STATE.md](STATE.md): live status across open targets and full theorem-by-theorem registry.
- [METHODS.md](METHODS.md): verified Lean 4 proof architectures (Sections 1.1–1.16) and audited attack strategies for Kunen's inconsistency in pure `ZF`.
- [DEAD_ENDS.md](DEAD_ENDS.md): documented mathematical barriers, failed routes, formalization bugs (including the `PEmpty` vacuity bug and Baire-space universally Baire counterexample), and Lean engineering lessons.
- [lean/](lean/): standalone Lake project (`lean/lakefile.lean`, `lean/lean-toolchain`, `lean/lake-manifest.json`) containing all `Definitions/`, `Theorems/`, and `Solutions/`.
- [scripts/verify_all.py](scripts/verify_all.py): automated independent verification script checking forbidden tokens, `rfl` signature alignment, `#print axioms`, transitive `sorryAx` reachability, and DAG acyclicity across all 20 solutions.
- [paper/](paper/) and [scripts/build_paper.py](scripts/build_paper.py): Typst source (`paper/paper.typ`), BibTeX bibliography (`paper/refs.bib`), and build script for the companion formalization report.
- [CITATION.cff](CITATION.cff) and [LICENSE](LICENSE): citation metadata and MIT license.

## Reproducing the Build and Verification

Requires [elan](https://github.com/leanprover/elan) and Python 3.10+.

```bash
cd lean
lake exe cache get   # optional: downloads prebuilt Mathlib .olean files
lake build
cd ..
python3 scripts/verify_all.py
```

`lake build` compiles all 10 definition files, all 18 theorem files, and all 20 solution files with `autoImplicit = false`. `scripts/verify_all.py` then independently confirms that:

1. No file in `lean/Definitions/` or `lean/Solutions/` contains `sorry`, `admit`, `axiom`, `unsafe`, `partial`, `implemented_by`, `extern`, `maxHeartbeats`, or `native_decide` outside comments.
2. Every core `Solutions/Sol_*.lean` proves the exact type of its corresponding `Theorems/Thm_*.lean` declaration by `rfl`.
3. Every `sorryAx` declaration reachable from any solution via Lean's `MetaM` environment traversal is strictly one of the already-proved theorem stubs in this repository, and the resulting dependency graph is a strict DAG whose transitive axiom closure is `[propext, Classical.choice, Quot.sound]`.

## Authorship and AI-Agent Disclosure

All mathematical theorems formalized here are known results by their cited authors. The four foundational language and theory modules (`Def_CH_SetTheoryLanguage`, `Def_CH_ZFC`, `Def_KunenZF_language`, `Def_KunenZF_theory`) originated from [Prove2Me](https://prove2.me) and are bundled self-contained inside `lean/Definitions/` alongside the six higher-level definition modules authored for this project so the repository compiles standalone. The Lean 4 formalizations, added definition modules, verification scripts, research notes, and companion report were primarily authored and iterated by AI coding agents working under Tear Gosling's direction, problem selection, review, and supervision. Tear Gosling maintains this repository without claiming manual authorship of the proof scripts. Soundness does not rely on trust in the agents or the maintainer, as every proof is independently verified by the Lean 4 kernel (`scripts/verify_all.py`).

## Citation and Archiving

- Software Archive (`v0.1.0`): [10.5281/zenodo.25428410](https://doi.org/10.5281/zenodo.25428410)
- Companion Formalization Report (all versions): [10.5281/zenodo.25428454](https://doi.org/10.5281/zenodo.25428454) (version `v1`: [10.5281/zenodo.25428455](https://doi.org/10.5281/zenodo.25428455))

See [CITATION.cff](CITATION.cff) for machine-readable citation metadata, or cite directly via BibTeX:

```bibtex
@software{gosling2026largecardinals_code,
  author  = {Gosling, Tear},
  title   = {Large Cardinal Open Questions: Machine-Checked Choiceless Set Theory in Pure ZF(j)},
  version = {0.1.0},
  year    = {2026},
  doi     = {10.5281/zenodo.25428410},
  url     = {https://doi.org/10.5281/zenodo.25428410}
}

@misc{gosling2026largecardinals_paper,
  author       = {Gosling, Tear},
  title        = {Machine-Checked Choiceless Set Theory in Pure ZF(j): Formalizing Reinhardt Structure Theory Across the Sigma\_1-V\_\{lambda+3\} Barrier in Lean 4},
  year         = {2026},
  howpublished = {Zenodo Preprint},
  doi          = {10.5281/zenodo.25428454},
  url          = {https://doi.org/10.5281/zenodo.25428454}
}
```
