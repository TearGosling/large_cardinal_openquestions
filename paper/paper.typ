#set document(
  title: "Machine-Checked Choiceless Set Theory in Pure ZF(j): Formalizing Reinhardt Structure Theory Across the Sigma_1-V_{lambda+3} Barrier in Lean 4",
  author: "Tear Gosling",
)

#set page(
  paper: "us-letter",
  margin: (x: 0.9in, y: 0.85in),
  numbering: "1",
  number-align: center,
  header: context {
    if counter(page).get().first() > 1 [
      #set text(size: 8.5pt, fill: luma(90))
      #grid(
        columns: (1fr, auto),
        align(left)[_Machine-Checked Choiceless Set Theory in Pure $upright(Z F)(j)$_],
        align(right)[Tear Gosling],
      )
      #v(2pt)
      #line(length: 100%, stroke: 0.4pt + luma(180))
    ]
  },
)

#set text(
  font: "New Computer Modern",
  size: 10pt,
  lang: "en",
)

#set par(
  justify: true,
  leading: 0.58em,
  first-line-indent: 1.2em,
  spacing: 0.58em,
)

#set heading(numbering: "1.1")
#show heading.where(level: 1): it => {
  v(0.9em, weak: true)
  block(sticky: true)[
    #set text(size: 11.5pt, weight: "bold")
    #it
  ]
  v(0.4em, weak: true)
}
#show heading.where(level: 2): it => {
  v(0.7em, weak: true)
  block(sticky: true)[
    #set text(size: 10.2pt, weight: "bold")
    #it
  ]
  v(0.25em, weak: true)
}

#show raw.where(block: false): set text(size: 8.8pt)
#show raw.where(block: true): it => block(
  breakable: false,
  fill: luma(247),
  inset: (x: 8pt, y: 6pt),
  radius: 2pt,
  stroke: 0.4pt + luma(215),
  width: 100%,
  text(size: 8.4pt, it),
)

#show table: set text(size: 8.0pt)
#show table: set par(justify: false)
#set table(
  stroke: (_, y) => (
    top: if y == 0 { 0.8pt } else if y == 1 { 0.5pt } else { 0pt },
    bottom: 0.4pt + luma(210),
  ),
  inset: (x: 4.5pt, y: 3.8pt),
)

#let thmbox(kind, label, body) = block(
  breakable: false,
  width: 100%,
  inset: (left: 8pt, right: 4pt, top: 4pt, bottom: 4pt),
  stroke: (left: 1.4pt + luma(110)),
  below: 0.7em,
  above: 0.6em,
)[
  *#kind (#label).* #body
]

#align(center)[
  #text(size: 13.5pt, weight: "bold")[
    Machine-Checked Choiceless Set Theory in Pure $upright(Z F)(j)$:\
    Formalizing Reinhardt Structure Theory Across\
    the $Sigma_1$-$V_(lambda + 3)$ Barrier in Lean 4
  ]

  #v(0.6em)
  #text(size: 11pt)[Tear Gosling]

  #v(0.15em)
  #text(size: 8.8pt, fill: luma(65))[#link("mailto:teargosling@pygmalion.chat")[`teargosling@pygmalion.chat`]]

  #v(0.25em)
  #set par(justify: false, leading: 0.5em)
  #text(size: 8.6pt, fill: luma(75))[
    Artifact release `v0.1.0` · December 19, 2026\
    Software DOI: #link("https://doi.org/10.5281/zenodo.25428410")[`10.5281/zenodo.25428410`] · Paper DOI: #link("https://doi.org/10.5281/zenodo.25428454")[`10.5281/zenodo.25428454`]\
    #link("https://github.com/TearGosling/large_cardinal_openquestions")[`https://github.com/TearGosling/large_cardinal_openquestions`]
  ]
]

#v(0.6em)
#block(
  width: 100%,
  inset: (x: 16pt, y: 8pt),
)[
  #set text(size: 9.2pt)
  #set par(first-line-indent: 0pt)
  *Abstract.* Whether pure Zermelo-Fraenkel set theory expanded with an amenable elementary embedding symbol $j : V -> V$ (`ZF(j)`) refutes the existence of a Reinhardt cardinal remains open. This technical report documents `large_cardinal_openquestions` (`v0.1.0`), a machine-checked Lean 4 formalization library built over `Mathlib.ModelTheory.Semantics` that develops choiceless large-cardinal structure theory directly inside arbitrary nonempty first-order models of `ZF(j)`. Across 48 Lean files (69,948 lines total, including 68,445 lines of verified proofs), the library formalizes 10 semantic definition modules and 17 core theorems spanning classical foundations (critical-point existence, Gaifman's Lemma, Suzuki's non-definability theorem, Ulam's stationary splitting, Kunen's `ZFC` inconsistency, and Erdős-Hajnal $omega$-Jónsson functions) together with modern choiceless Reinhardt theory (the critical sequence and normal measures, Mohammd's non-dominance and $(j, delta)$-smallness theorems, Goldberg's proper class of regular cardinals, well-orderability of $nu$-complete ultrafilter spaces, Wellordered Collection, club-filter completeness, Schlutzenberg's finite iterates and $omega$-th direct-limit collapse $N_omega (beta)$, Goldberg-Schlutzenberg even-odd definability periodicity, and Goldberg's Theorem 3.32 refuting $theta_(epsilon+2)$-sequences of partial surjections from $V_(epsilon+1)$). Every pure `ZF(j)` theorem is proved with zero Axiom of Choice, zero Dependent Choice, zero forcing, zero `HOD`, and zero internal Gödel satisfaction predicate. We detail the first-order formalization architecture, the disjoint variable-band discipline, the satisfaction-free proof patterns, and faithfulness audits catching subtle empty-model and topological flaws in external formalizations. All proofs compile under `leanprover/lean4:v4.33.1` with zero `sorry`, zero warnings, exact `rfl` signature checks, and an acyclic dependency graph discharging exclusively to Lean's standard axioms `[propext, Classical.choice, Quot.sound]`. The Lean 4 formalizations, verification tooling, and prose of this report were primarily authored by AI coding agents under Tear Gosling's direction and supervision, with soundness verified independently by the Lean 4 kernel.
]

#v(0.5em)

= Introduction and Scope

In 1971, Kunen proved that `ZFC` refutes the existence of a nontrivial elementary embedding $j : V -> V$ (a Reinhardt cardinal) @kunen1971. Whether the Axiom of Choice is essential for Kunen's inconsistency remains one of the central open problems in set theory. More precisely, letting $upright(Z F)(j)$ denote first-order `ZF` in the expanded language $\{in, j\}$ with Separation and Collection schemas ranging over all $\{in, j\}$-formulas, together with the schema of elementarity for all pure $\{in\}$-formulas and the axiom asserting $exists x, j(x) != x$, it is unknown whether $upright(Z F)(j)$ is inconsistent @hamkins2012.

Any potential refutation of Reinhardt cardinals in pure `ZF` faces a sharp structural threshold established by Schlutzenberg @schlutzenberg2020c. Assuming `ZF` plus $I_0$ at $lambda$, the inner model $L(V_(lambda+1))[j]$ admits a nontrivial elementary embedding $j : V_(lambda+2) -> V_(lambda+2)$ that extends to a $Sigma_0$-elementary embedding $hat(j) : V_(lambda+3) -> V_(lambda+3)$. Consequently, no argument whose hypotheses already hold in $L(V_(lambda+1))[j]$ can refute a Reinhardt cardinal. Modern choiceless set theory @goldberg2020 @gs2020 @goldberg2021a @goldberg2021b @schlutzenberg2020a @mohammd2025 has focused on mapping the structural consequences of a Reinhardt embedding above $V_(lambda+2)$ and across the $Sigma_1$-$V_(lambda+3)$ barrier.

== Scope, Attribution, and AI-Agent Disclosure

This report and its accompanying Lean 4 archive (`v0.1.0`) do #emph[not] resolve the open Kunen inconsistency problem in pure `ZF`. Every mathematical theorem formalized in the library is a known result from the literature, credited to Kunen, Gaifman, Suzuki, Ulam, Solovay, Woodin, Erdős and Hajnal, Kanamori, Goldberg, Schlutzenberg, and Mohammd. Our contribution is a verified, self-contained formalization infrastructure in Lean 4 built as groundwork for future research on the open problem:

1. A faithful first-order formalization of `ZF`, `ZFC`, `ZF(j)`, and choiceless large-cardinal predicates over Mathlib's `FirstOrder.Language` (`Mathlib.ModelTheory.Semantics`), audited against empty-structure vacuity and definition drift.
2. A satisfaction-free formalization methodology that proves 11 modern choiceless `ZF(j)` theorems (through Goldberg's Theorem 3.32 crossing $Sigma_1$-$V_(lambda+3)$) without constructing an internal Gödel truth predicate $upright(S a t)(V_nu, phi)$ inside the object model $M$.
3. A fully reproducible Lake project (`lean/`) and automated kernel auditor (`scripts/verify_all.py`) verifying 68,445 lines of Lean 4 proofs across 17 core theorems and 3 wrapper reductions with zero `sorry`, zero warnings, and standard Lean axioms only.

#thmbox("Authorship Disclosure", "AI-Agent Development")[
  The Lean 4 proof scripts, definition modules, verification tooling, and prose of this report were primarily written and iterated by AI coding agents working under Tear Gosling's direction, problem selection, review, and supervision. Tear Gosling maintains the repository and archive record and takes responsibility for its curation and publication, without claiming manual authorship of the formal proofs. Correctness rests on the Lean 4 kernel rather than on trust in the agents or the maintainer, as audited independently by `scripts/verify_all.py`.
]

= First-Order Architecture and Faithfulness Audits

All set-theoretic objects live inside an arbitrary Lean type `M : Type u` equipped with a first-order structure for the pure membership language `setLang` or the expanded language `setLangJ` (`Definitions/Def_CH_SetTheoryLanguage.lean`, `Definitions/Def_CH_ZFC.lean`, `Definitions/Def_KunenZF_language.lean`, `Definitions/Def_KunenZF_theory.lean`, ported from Prove2Me and bundled self-contained inside `lean/Definitions/`). Rather than working inside Lean's meta-level `Set` hierarchy, we formalize set theory semantically on first-order models `M ⊨ reinhardtTheory`. Because `M` can be nonstandard (externally ill-founded), every transfinite recursion, rank argument, and Mostowski collapse must be internalized inside `M` using Separation, Collection, and Foundation.

== Theories and the `[Nonempty M]` Guard

In `Def_CH_SetTheoryLanguage.lean`, formulas `SFormula := setLang.BoundedFormula ℕ 0` use natural numbers as named free variables. Universal closure `close φ` binds `Fin (varBound φ + 1)` universally over `φ`. The expanded language `setLangJ` adds a single unary function symbol `JFun.j : JFun 1` together with the language inclusion `incl : setLang →ᴸ setLangJ`. The theory `reinhardtTheory` is defined as the union of:

- `incl.onTheory ZF` (Extensionality, Foundation, Pairing, Union, Power Set, Infinity, and pure `{∈}` Separation and Replacement),
- universal closures of `IsSeparationJ` and `IsCollectionJ` for all `{∈, j}`-formulas (amenability of $j$),
- `ElemSchema`, asserting `incl.onBoundedFormula φ ⇔ (incl.onBoundedFormula φ).subst jTerm` for every pure `{∈}`-formula `φ`, and
- `{closeJ nontrivFormula}`, where `nontrivFormula` is `exJ 0 (∼(j(0) = 0))`.

#thmbox("Audit Remark", "Empty-Structure Vacuity")[
  Because `closeJ nontrivFormula` prefixes #box[`Fin (varBoundJ nontrivFormula + 1)`] `= Fin 1` universal quantifiers around `exJ 0 (j(0) ≠ 0)`, any empty type `M = PEmpty` vacuously satisfies `M ⊨ reinhardtTheory` (every function `Fin 1 → PEmpty` triggers vacuous truth of the universal quantifier). Omitting `[Nonempty M]` makes `¬ (M ⊨ reinhardtTheory)` trivially false via `PEmpty`. Every theorem in our library therefore explicitly carries `[Nonempty M]`, matching the mathematically intended open statement:
  ```lean
  theorem kunen_inconsistency_zf_nonempty {M : Type u}
      [setLangJ.Structure M] [Nonempty M] :
      ¬ (M ⊨ reinhardtTheory)
  ```
]

During pre-formalization audits documented in `DEAD_ENDS.md`, we also identified two other subtle formalization bugs in external problem statements that guided our own definition design:

- *Baire-space universally Baire predicate:* Defining $A subset.eq omega^omega$ to be universally Baire via continuous preimages of compact Hausdorff spaces $f : K -> omega^omega$ fails because $omega^omega$ is nowhere locally compact (every compact subset has empty interior), allowing Bernstein-type counterexamples under `CH` that refute even Woodin's $Omega$-soundness theorem.
- *Unconstrained rank predicate:* Leaving a `rank` relation unconstrained on non-ordinals in an axiomatic universe class admits vacuous witnesses for Berkeley cardinals.

Every definition module we authored (`Def_KunenZF_godel` through `Def_KunenZF_periodicity`) was audited before any proof began. For example, in `Def_KunenZF_periodicity.lean`, we added an explicit single-valuedness clause on the stepping graph `h` inside `IsEvenOrdZ` so stray pairs `(k, a')` cannot satisfy `IsEvenOrdZ` for odd ordinals.

== Semantic Definition Modules

Table 1 summarizes the 10 definition modules in `lean/Definitions/` (989 lines total). All semantic predicates above `Def_KunenZF_theory` are stated directly over `ContinuumHypothesis.setLang.Structure M` (or `setLangJ.Structure M` when referencing `jApp`), requiring zero Choice and zero internal satisfaction.

#figure(
  {
    show raw: set text(size: 7.8pt)
    table(
      columns: (auto, auto, 1fr),
      align: (left, right, left),
      [*Module* (`lean/Definitions/`)], [*Lines*], [*Core Predicates and Purpose*],
      [`Def_CH_SetTheoryLanguage`], [122], [`setLang`, `SFormula`, `all`/`ex`, `close`, reserved bound vars `1000..1021`],
      [`Def_CH_ZFC`], [108], [`ZFAxioms`, `ZF`, `acSentence`, `ZFC`],
      [`Def_KunenZF_language`], [78], [`setLangJ`, `SFormulaJ`, `incl`, `jTerm`, reserved vars `1040..1042`],
      [`Def_KunenZF_theory`], [74], [`ZFj`, `ElemSchema`, `reinhardtTheory`, `zfcReinhardtTheory`, `reinhardtDefinableTheory`],
      [`Def_KunenZF_godel`], [115], [12 Gödel set operations (`IsDblM` through `IsInnerShiftM`) and `IsGodelCofinalEmb`],
      [`Def_KunenZF_stationary`], [129], [`IsOrdZ`, `IsOmegaZ`, `IsFunZ`, `InjectsZ`, `IsCardZ`, `IsHartogsZ`, `HasCfGtZ`, `IsClubZ`, `IsStatZ`, `IsStatPartitionZ`],
      [`Def_KunenZF_critical`], [123], [`IsPowZ`, `IsVSeqZ`, `IsVAtZ`, `IsRegularCardZ`, `IsInaccessibleZ`, `IsNormalMeasureZ`, `IsMeasurableZ`, `jApp`, `IsCritPointJ`, `IsCritSeqJ`],
      [`Def_KunenZF_ultrafilter`], [69], [`IsUltrafilterZ`, `IsCompleteUfZ`, `IsBetaZ`, `IsBetaCompleteZ`, `IsWellOrderableZ`],
      [`Def_KunenZF_iterates`], [94], [`IsLimOrdZ`, `IsGraphFunZ`, `IsMemHomZ`, `IsLiftAppZ`, `IsIterSeqZ`, `IsOmegaIterateZ`, `IsRelHartogsZ`],
      [`Def_KunenZF_periodicity`], [77], [`IsFinOrdZ`, Quine-Rosser `IsQRShiftZ`/`IsQRF0Z`/`IsQRF1Z`/`IsFlatPairZ`, `InFlatSecZ`/`IsFlatSecZ`/`InFlatFamZ`, `IsEvenOrdZ`, `IsPartSurjZ`, `IsThetaZ`],
    )
  },
  caption: [Summary of the 10 Lean 4 definition modules in `lean/Definitions/` (989 lines total).],
)

= Core Formalization Methodology

Building 68,445 lines of first-order set theory inside `Mathlib.ModelTheory.Semantics` without `sorry` or heartbeat overrides required three reusable engineering patterns.

== Disjoint Variable-Band Discipline

Because free and bound variables in `SFormula` and `SFormulaJ` both live in `ℕ`, composing nested formulas risks accidental variable capture during `Formula.relabel` and `BoundedFormula.subst`. We partition `ℕ` into disjoint bands controlled by a single predicate:

```lean
def BandVar (B n : ℕ) : Prop := n < B ∨ 1000 ≤ n
def Band (B : ℕ) (φ : SFormula) : Prop := ∀ v ∈ φ.freeVarFinset, BandVar B v
abbrev SafeJ (φ : SFormulaJ) : Prop := BandJ 500 φ
abbrev StepSafeJ (φ : SFormulaJ) : Prop := BandJ 100 φ
```

User parameters occupy `0..99` (for step formulas passed into recursion wrappers) or `0..499` (for general Separation and Collection calls). Separation and Collection axiom quantifiers occupy `500..503`. Library formulas occupy `1000..1099`, and helper formulas in each proof occupy a strictly monotone bound-variable ladder starting at `2000` (reaching `2232` in Camp 3e-2). Whenever a helper formula `φ` binds variables in `[a, b]`, its realization lemma `r_φ` takes hypotheses `v < 1000 ∨ b + 1 ≤ v` on every free variable index, making nested `simp only` realization proofs mechanical and immune to variable capture.

== Internal Recursion and Collapse Engines in Arbitrary Models

Since `M` may be externally ill-founded, Lean's meta-level recursion cannot build sets inside `M`. Across the library we developed five reusable internal engines:

1. *Cumulative hierarchy `V_α` (`IsVSeqZ`, `IsVAtZ`):* Existence and uniqueness of $s = chevron.l V_gamma bar.v gamma <= alpha chevron.r$ for every ordinal $alpha$ are proved by Foundation on `{β ∈ α + 1 | ¬ ∃ s, IsVSeqZ s β}` using Separation, Power Set, and Union.
2. *Parameterized `ω`-recursion (`omega_recJ`):* Given a `StepSafeJ` functional step formula `stepF` using input slot `23`, output slot `24`, and external parameters in `[30, 100)`, `omega_recJ` constructs the exact graph of the `ω`-sequence starting from `a₀` inside `M` via finite-approximation uniqueness and `ax_graphJ`.
3. *Generic transfinite recursion below a regular cardinal (`transfinite_rec_delta`, `transfinite_rec_on_delta`):* Given any `StepSafeJ` functional step relation mapping $delta -> delta$ below an infinite regular cardinal $delta$, constructs initial segments up to every $theta < delta$ using `HasCfGtZ δ lam` to bound limit unions, then glues them into a full function $x : delta -> delta$.
4. *Prewellorder rank collapse (`pwo_rank_collapse`, `rankFun_uniq`):* Collapses any internal prewellorder $(A, E)$ onto its unique ordinal rank $alpha$ and rank function $r : A -> alpha$ with zero Choice. This engine powers Lindenbaum numbers $Theta(X)$ (`exists_theta`), regular cofinalities (`exists_cf_reg`), Hessenberg-free pair surjections $eta harpoon.rt eta times eta$ (`CanonStep`), and club-step bounding in Camps 3c, 3d-4b, 3e-1, and 3e-2.
5. *General non-transitive Mostowski collapse (`wf_collapse`, `wf_collapse_ext`):* Collapses arbitrary well-founded extensional relations $(Q, E_Q)$ (not necessarily prewellorders) onto a unique transitive set $N$ by collecting initial-closed partial collapses via `ax_collJ` and proving agreement on intersections by $E_Q$-minimality. This drives the construction of the $omega$-th linear iterate $N_omega (beta)$ in Camp 3d-3b.

== Bypassing Internal Satisfaction `Sat(V_ν, φ)`

Many textbook proofs of choiceless Reinhardt results invoke rank Berkeley cardinals, almost extendibility, or elementary substructures $V_alpha prec V_beta$, which naively seem to require formalizing Gödel coding of formulas and an internal satisfaction relation $upright(S a t)(V_nu, phi)$ inside `M`.

A recurring methodological finding of this project is that all 11 pure `ZF(j)` theorems in Camp 3a through Camp 3e can be proved without internal satisfaction. Instead of quantifying over all formulas inside `M`, we identify the exact finite list of first-order properties needed by the proof and package them into a modular pure `{∈}`-formula verified directly on $j harpoon.tr V_nu$ via `ax_elem`:

- In Camp 3c (`reinhardt_proper_class_regular`), `IsGoodEmb h ν ν'` replaces full elementarity $h : V_nu prec V_(nu')$ with four finite clauses (`GoodEmbBasic`, `GoodEmbFilter`, `GoodEmbSeq`, `GoodEmbTheta`).
- In Camp 3d-4a (`reinhardt_wellordered_collection`), `GoodEmbColl` replaces `GoodEmbTheta` with five clauses preserving limit ordinals, $V_alpha$, partial surjections, the family $Lambda$, and its union-closure set $C$, avoiding Goldberg's Footnote 8 completely.
- In Camp 3d-3b (`reinhardt_omega_iterate_structure`), `IsOmegaIterateZ` characterizes $N_omega (beta)$ purely by membership-homomorphism compatibility and transitive collapse, deriving $j$-invariance from uniqueness (`omegaIterate_uniq`) rather than elementarity of direct limits.
- In Camp 3e-2 (`reinhardt_no_surjection_seq_even`), `IsGoodPairZ k ℓ w v v₁ θ F₀` replaces $Sigma_1$-elementarity of $V_(epsilon+3)$ with five explicit pure `{∈}` clauses satisfied by $(j harpoon.tr V_(epsilon+1), j harpoon.tr theta)$ for $j(F_0)$.

= Machine-Checked Theorem Registry and Proof Summaries

Table 2 lists all 17 core machine-checked theorems in `lean/`, together with their primary mathematical attributions, logical settings, direct `sorryAx` stub dependencies (all discharged within the same acyclic DAG), and solution line counts. Three additional thin wrapper files (`Sol_LefebvreVariations_nontrivial_moves_ordinal_nonempty`, `Sol_LefebvreVariations_suzuki_no_definable_reinhardt_nonempty`, `Sol_LefebvreVariations_omega_jonsson_function_exists_cof_omega`, totaling 44 lines) reduce Prove2Me variations directly to the core theorems below.

#figure(
  {
    show raw: set text(size: 5.9pt)
    set text(size: 7.2pt)
    table(
      columns: (auto, 2.22fr, 1.38fr, auto, auto, auto),
      inset: (x: 4pt, y: 3.4pt),
      align: (left, left, left, left, left, right),
      [*Stage*], [*Lean Theorem*], [*Primary Source*], [*Theory*], [*Deps*], [*Lines*],
      [Camp 0], [`KunenZF.nontrivial_moves_ordinal_nonempty`], [Kunen (1971) / folklore], [`ZF(j)`], [none], [2,142],
      [Camp 1a], [`KunenZF.gaifman_elem_of_godel_cofinal`], [Gaifman (1974)], [`ZF(j)`], [none], [3,445],
      [Camp 1b], [`KunenZF.suzuki_no_definable_reinhardt_nonempty`], [Suzuki (1999)], [`ZF`], [0, 1a], [3,026],
      [Camp 2a], [`KunenZF.ulam_stationary_split_succ`], [Ulam / Solovay], [`ZFC`], [none], [5,708],
      [Camp 2b], [`LefebvreVariations.kunen_inconsistency_zfc_nonempty`], [Kunen (1971) / Woodin], [`ZFC(j)`], [0, 2a], [2,300],
      [Comb.], [`LefebvreVariations.omega_jonsson_function_exists`], [Erdős-Hajnal (1966)], [`ZFC`], [none], [479],
      [Camp 3a], [`KunenZF.reinhardt_critical_seq_measurable`], [Kanamori (2009); GS (2024)], [`ZF(j)`], [0], [2,840],
      [Camp 3b], [`KunenZF.reinhardt_no_eventually_dominating_in_range`], [Mohammd (2025, Thm. 2.2)], [`ZF(j)`], [none], [3,532],
      [Camp 3c], [`KunenZF.reinhardt_proper_class_regular`], [Goldberg (2024, Thm. 2.20)], [`ZF(j)`], [3a], [7,210],
      [Camp 3d-1], [`KunenZF.reinhardt_beta_nu_wellorderable`], [Goldberg (2021, Lem. 2.1)], [`ZF(j)`], [3a], [3,847],
      [Camp 3d-2], [`KunenZF.reinhardt_no_j_delta_small`], [Mohammd (2025, Thm. 3.10)], [`ZF(j)`], [3b], [1,178],
      [Camp 3d-3a], [`KunenZF.reinhardt_finite_iterates_fix_ordinals`], [Schlutzenberg (2020, Lem. 1.3)], [`ZF(j)`], [none], [2,928],
      [Camp 3d-3b], [`KunenZF.reinhardt_omega_iterate_structure`], [Schlutzenberg (2022, §3)], [`ZF(j)`], [3a], [9,762],
      [Camp 3d-4a], [`KunenZF.reinhardt_wellordered_collection`], [Goldberg (2024, Cor. 2.22, Thm. 2.24)], [`ZF(j)`], [3a], [4,933],
      [Camp 3d-4b], [`KunenZF.reinhardt_club_filter_complete`], [Goldberg (2024, Thm. 3.3)], [`ZF(j)`], [3a, 3d-4a], [3,661],
      [Camp 3e-1], [`KunenZF.reinhardt_even_odd_periodicity`], [GS (2024, Thm. 3.10); G (2020, §4)], [`ZF(j)`], [3a], [5,283],
      [Camp 3e-2], [`KunenZF.reinhardt_no_surjection_seq_even`], [Goldberg (2020, Thm. 3.32)], [`ZF(j)`], [3a, 3e-1], [6,127],
    )
  },
  caption: [All 17 core verified theorems in `lean/Solutions/` (68,401 core lines + 44 wrapper lines = 68,445 lines). Dependency labels refer to the Stage column of earlier rows.],
)

== Classical Foundations (Base Camp 0, Camp 1, Camp 2, and Erdős-Hajnal)

- *Critical point existence (`nontrivial_moves_ordinal_nonempty`):* Proves in pure `ZF(j)` that no nonempty model satisfies `reinhardtTheory ∪ {closeJ fixesOrdinalsFormula}`. Internal rank induction on `V_α` shows that if $j$ fixes every ordinal, then $j(V_alpha) = V_alpha$ and $j(x) = x$ for every $x$, contradicting nontriviality.
- *Gaifman's Lemma and Suzuki's theorem (`gaifman_elem_of_godel_cofinal`, `suzuki_no_definable_reinhardt_nonempty`):* Formalizes an explicit syntactic inductive type `BForm` for $Delta_0$-formulas, builds finite Gödel truth sets `evalSet` using the 12 Gödel operations, and lifts $Delta_0$-elementarity to full elementarity via alternating Levy classes `Levy n m` @gaifman1974. Suzuki's theorem @suzuki1999 then encodes `IsGodelCofinalEmb` as a single `{∈}`-formula `isGoodEmbF δ`, selects the least ordinal $kappa_0$ moved by any parameter instance of $delta$, and derives a contradiction between $j(kappa_0) = kappa_0$ and $j(kappa_0) > kappa_0$.
- *Ulam stationary splitting, ZFC Kunen, and Erdős-Hajnal (`ulam_stationary_split_succ`, `kunen_inconsistency_zfc_nonempty`, `omega_jonsson_function_exists`):* Inside `M ⊨ ZFC`, proves Mostowski well-order collapse, Hartogs' theorem, Hessenberg's theorem, and Ulam's stationary partition of $upright(C o f)_omega (lambda^+)$ into $kappa$-many disjoint stationary sets @kanamori2009. Woodin's stationary-splitting proof @kanamori2009 then refutes `zfcReinhardtTheory` by intersecting $j(S)(kappa)$ with the club $C = \{beta in lambda^+ bar.v forall alpha in beta, j(alpha) in beta\}$. Separately, we also formalized Erdős-Hajnal's universe-polymorphic $omega$-Jónsson function theorem @erdoshajnal1966 using finite-difference representatives for $aleph_0$ and descending-chain diagonalization modulo `TailEqv` for uncountable cardinals.

== Critical Sequence, Normal Measures, and Dominance (Camps 3a, 3b, 3d-2)

- *Critical sequence and normal measures (`reinhardt_critical_seq_measurable`):* In pure `ZF(j)`, establishes $kappa_0 = upright(c r i t)(j) < j(kappa_0)$, pointwise fixation $j harpoon.tr V_(kappa_0) = upright(i d)$ via Foundation on ranks below $kappa_0$, and a unified elementarity pullback (`crit_bound_fun`) simultaneously proving regularity (`HasCfGtZ κ₀ α`) and choiceless strong inaccessibility (`IsInaccessibleZ κ₀`, matching Kanamori @kanamori2009, Goldberg-Schlutzenberg @gs2020, and Schlutzenberg @schlutzenberg2020a). Constructs the canonical nonprincipal $kappa_0$-complete normal ultrafilter $U = \{X subset.eq kappa_0 bar.v kappa_0 in j(X)\}$, builds the critical sequence $chevron.l kappa_n bar.v n in omega chevron.r$ with $lambda = union.big_n kappa_n$ fixed by $j$, and transports regularity, strong inaccessibility, and measurability along all $kappa_n$.
- *No eventually dominating functions in `ran(j)`:* Formalizes Mohammd's Theorem 2.2 @mohammd2025 (`reinhardt_no_eventually_dominating_in_range`) via five instantiations of `transfinite_rec_delta` / `transfinite_rec_on_delta` below any $j$-fixed regular cardinal $delta > kappa_0$, building normal sequences $x$ and $y = j(x)$, unbounded common fixed points $D = C_x inter C_y inter C_(j harpoon.tr delta)$, and a continuous enumeration $c : (kappa_0 + 1) -> delta$ whose value $gamma = c(kappa_0)$ contradicts $j(gamma) <= g(gamma) = y(gamma + 1) < y(j(gamma)) = j(gamma)$.
- *No $(j, delta)$-small sets (`reinhardt_no_j_delta_small`):* Formalizes Mohammd's Theorem 3.10 @mohammd2025 simultaneously for both $cal(E)_delta$ and $""^delta delta$ without internal satisfaction. Separating pointwise suprema $u_xi = union.big \{y bar.v exists k in X, chevron.l xi, y chevron.r in k\} in delta$, gluing $f : delta -> delta$ via `ax_graphJ`, and pushing `isFunF` and `domBoundF` across `ax_elem` yields $g = j(f)$ dominating $j harpoon.tr delta$ at $k_0 in j(X)$, reducing directly to Camp 3b.

== Regular Cardinals, Ultrafilter Spaces, Wellordered Collection, and Clubs (Camps 3c, 3d-1, 3d-4)

- *Proper class of regular cardinals (`reinhardt_proper_class_regular`):* Formalizes Goldberg's Theorem 2.20 @goldberg2021a in pure `ZF(j)`. Combines our prewellorder collapse engine (`exists_theta`, `theta_limOrd`, `exists_cf_reg`) with a deterministic Hessenberg-free construction (`CanonStep`) producing ordinals $eta$ admitting a partial surjection $eta harpoon.rt eta times eta$ with zero Countable Choice. Proves Goldberg's Lemma 2.4 (`exists_gamma_ext`) directly for the finite predicate `IsGoodEmb` and derives the fine-filter contradiction of Proposition 2.15 and Corollary 2.16 by separating $G : (eta times eta) harpoon.rt mu$ directly from $(eta times eta) times mu$.
- *Well-orderability of $beta_nu (alpha)$ (`reinhardt_beta_nu_wellorderable`):* Formalizes Goldberg's Lemma 2.1 @goldberg2021b via pure-`ZF` Hartogs numbers `exists_hartogs`, principal ultrafilter embeddings $X arrow.r.hook beta(X)$, and pure `{∈}` transfinite recursion `IsDeltaSeqZ`. Using limitness of $kappa_0$ to get $aleph(beta(delta_(kappa_0+1))) < delta_(kappa_0+2) < j(delta_(kappa_0))$ cleanly avoids a minor index slip in the original paper, after which $j(delta_(kappa_0))$-completeness of $j(U)$ forces $beta_(delta_(kappa_0))(delta_(kappa_0+1)) subset.eq upright(r a n)(D)$ for the derived-ultrafilter map $D : j(delta_(kappa_0+1)) -> beta(delta_(kappa_0+1))$.
- *Wellordered Collection Lemma (`reinhardt_wellordered_collection`):* Formalizes Corollary 2.22 and Theorem 2.24 of Goldberg @goldberg2021a. Iterating least $gamma$-extendibility witnesses via `omega_recJ` yields a limit ordinal $eta > kappa$ where every $gamma in eta$ is $gamma$-extendible (`exists_almost_ext`, Corollary 2.5). Using the five-clause predicate `GoodEmbColl` at rank $nu = alpha_0 + 6$, we prove union closure $C in W$ directly on the derived filter $W = \{A subset.eq cal(P)(Lambda) bar.v h[Lambda] in h(A)\}$ by separating $p : V_(h(eta)) harpoon.rt union.big h[Lambda]$ using closure of $V_(h(eta))$ under Kuratowski pairs (`vat_kpair_mem_lim`), eliminating Goldberg's Footnote 8 and internal satisfaction. Transfinite hitting induction produces $sigma$ hitting every $B_alpha$ ($alpha < kappa$) with both a partial surjection $V_eta harpoon.rt sigma$ and a preimage-fiber injection $sigma arrow.r.hook V_(eta+1)$.
- *Club-filter completeness (`reinhardt_club_filter_complete`):* Formalizes Theorem 3.3 of Goldberg @goldberg2021a directly from Camp 3d-4a. Taking $theta_0 = max(Theta(V_eta), omega + 1)$, every $kappa$-indexed family of club-containing sets on an uncountable ordinal $delta$ with $upright(c f)(delta) >= theta_0$ admits a hitting collection $sigma_0$ of clubs with $p : V_eta harpoon.rt sigma_0$. Intersecting $E = inter.big sigma_0$ yields a club, where unboundedness iterates $alpha |-> upright(s u c c)(union.big \{min(C without (alpha + 1)) bar.v C in sigma_0\})$ via parameterized `omega_recJ` and bounds each step below $delta$ by collapsing the next-element set $R(alpha)$ to order type $rho < Theta(V_eta) <= theta_0$.

== Linear Iterates and the $omega$-th Direct Limit $N_omega (beta)$ (Camp 3d-3)

- *Finite iterates fixing all ordinals (`reinhardt_finite_iterates_fix_ordinals`):* Proves unbounded existence of $j$-fixed limit ordinals (`exists_j_fixed_limOrd_above`) and Schlutzenberg's Lemma 1.3 @schlutzenberg2020b: for every $j$-fixed limit ordinal $beta$, the iterate sequence $F = chevron.l f_n : V_beta -> V_beta bar.v n in omega chevron.r$ with $f_0 = j harpoon.tr V_beta$ and $f_(n+1) = f_n^+(f_n) = j(f_n)$ eventually fixes every ordinal $alpha < beta$.
- *Structure of $N_omega (beta)$ (`reinhardt_omega_iterate_structure`):* Formalizes Lemma 3.3 (at $alpha = omega$), Lemma 3.4, Theorem 3.7(4)-(5), and Theorem 3.19(2a)-(2b) of Schlutzenberg @schlutzenberg2020a across 9,762 lines. Well-foundedness of the direct-limit quotient $(Q, E_Q)$ is proved by shift-minimality (`IsLeastIllFndZ`) comparing $F$ against the shifted system $F S(k) = F(k+1)$. Collapsing $(Q, E_Q)$ via `wf_collapse_ext` produces the unique transitive model $(N_omega (beta), I, j_omega)$ satisfying $j(N) = N$, $j(j_omega) = j_omega$, and $j(i_m) = i_(m+1)$. Lifting $K = chevron.l j_n harpoon.tr N bar.v n in omega chevron.r$ proves eventual stabilization, $i_0(kappa_0) = lambda = upright(c r i t)(j_omega)$, relative Hartogs collapse $(lambda^+)^(N_omega) = i_0(aleph(kappa_0)) < lambda^+$ (injecting $mu arrow.r.hook lambda$ via a lexicographic well-order bounded by strong inaccessibility of $kappa_(n+2)$), and the local/global split $i_0 harpoon.tr V_alpha in N_omega$ ($alpha < lambda$) vs. $i_0 harpoon.tr lambda in.not N_omega$ and $j harpoon.tr lambda in.not N_omega$.

== Even-Odd Periodicity and Crossing the $Sigma_1$-$V_(lambda+3)$ Barrier (Camp 3e)

Camp 3e moves directly past Schlutzenberg's $L(V_(lambda+1))[j]$ barrier in two linked theorems:

#thmbox("Theorem 4.1", [Camp 3e-1: #raw("KunenZF.reinhardt_even_odd_periodicity")])[
  Let $M$ be a nonempty model of `reinhardtTheory`, and let $epsilon$ be an infinite even ordinal fixed by $j$, with $v = V_epsilon$ and $v_1 = V_(epsilon+1)$.
  1. (#emph[Goldberg-Schlutzenberg Theorem 3.10 @gs2020, Goldberg Corollaries 3.11-3.12 and Theorem 3.13 @goldberg2020.]) $j harpoon.tr V_epsilon$ is cofinal for Quine-Rosser flat-coded families $(j(a) bar.v j(b))$, and $j harpoon.tr V_(epsilon+1) = (j harpoon.tr V_epsilon)^+$.
  2. (#emph[Goldberg Lemma 4.4 and Theorem 4.2 @goldberg2020.]) Whenever $epsilon > upright(c r i t)(j)$, letting $v_2 = V_(epsilon+2)$, $theta_2 = Theta(v_1)$, and $theta_3 = Theta(v_2)$, for every $delta < theta_3$ and $nu < j(delta)$ there exist $alpha < theta_2$, $beta < j(alpha)$, and $g : alpha -> delta$ with $j(g)(beta) = nu$. Moreover, the set $R$ of regular cardinals in $(theta_2, theta_3)$ injects into an ordinal $tau < upright(c r i t)(j)$.
]

*Formalization highlights for Camp 3e-1.* We first prove `IsFinOrdZ n ↔ MemZ n w`, giving $j(omega) = omega$ and $j(n) = n$ for all $n in omega$ without `isOmegaF`. Implementing the Quine-Rosser shift $s$, disjoint tags $f_0$ and $f_1$, and flat pair $⌈ x, y ⌉ = f_0[x] union f_1[y]$ on bound variables `2150..2181`, we verify exact rank closure $⌈ x, y ⌉ in V_alpha <-> x in V_alpha and y in V_alpha$ for every infinite $alpha >= omega$. In Lemma 3.9 (`cofinal_step2_of_canonExt`), we avoid proving that $f_x^+(y)$ exists as a set for arbitrary $x in B$ by quantifying $exists z, (forall t, t in z <-> upright(I n C a n o n E x t Z)(x, v, y, t)) and z in C$ inside the separation formula for $A in V_(alpha+2)$. For Lemma 4.4, because $j$ acts on all sets in $M$, we push a partial surjection $q : V_(epsilon+2) harpoon.rt delta$ directly across $j$ (bypassing $H_alpha$ and $j^star$ entirely), use cofinality at the even rank $epsilon + 2$ to write $a = (j(A))_x$ with $B subset.eq V_(epsilon+1)$, and collapse $D = \{q((A)_u) bar.v u in B\} subset.eq delta$ below $theta_2$.

#thmbox("Theorem 4.2", [Camp 3e-2: #raw("KunenZF.reinhardt_no_surjection_seq_even")])[
  (#emph[Goldberg Theorem 3.32 @goldberg2020.]) In every nonempty model $M$ of `reinhardtTheory`, for every $j$-fixed even ordinal $epsilon > upright(c r i t)(j)$, with $v_1 = V_(epsilon+1)$ and $theta = Theta(v_1) = theta_(epsilon+2)$, there is no $theta$-indexed sequence $F = chevron.l f_alpha bar.v alpha < theta chevron.r$ of partial surjections $f_alpha : v_1 harpoon.rt alpha$.
]

*Formalization highlights for Camp 3e-2.* Theorem 4.2 fails in $L(V_(lambda+1))[j]$ (where $j : V_(lambda+2) -> V_(lambda+2)$ and #box[$Sigma_0$-$V_(lambda+3)$] hold) and refutes Choice at $V_(epsilon+2)$. Assuming such an $F$ exists, we execute a five-step satisfaction-free, forcing-free, `HOD`-free refutation:

1. *Graph cleaning and regularity of $theta$:* Replace each $f_alpha$ by its exact graph $g_alpha = f_alpha inter (v_1 times alpha)$ so every pair in $g_alpha$ lies in $v_1 times alpha$. Using Quine-Rosser flat pairing on $v_1$, deduce successor closure of $theta$ and $upright(c f)(theta) > gamma$ for every $gamma < theta$ via $⌈ x, u ⌉ |-> g_(h(p(x)))(u)$.
2. *Pure `{∈}` good-pair predicate (`IsGoodPairZ`):* Package five modular pure `{∈}` conditions (`isCanonExtFunF` including $k[v] subset.eq v$, `isFunF`, `isStrictIncF`, `isOmegaContF`, `isFixPtEqF`) on bound variables `2182..2228`. Camp 3e-1, $j(omega) = omega$, and elementarity on cleaned $F_0$ verify that $(j harpoon.tr v_1, j harpoon.tr theta)$ is a good pair for $j(F_0)$.
3. *Flat-restriction rigidity:* Because $k[v] subset.eq v$, the flat restriction $i_k = \{⌈ a, k(a) ⌉ bar.v a in v\}$ lies in $v_1$. If two good pairs for $F_0$ share the same $i_k$, canonical extension equates $k_0 = k_1$ on $v_1$, parameterized `omega_recJ` builds unboundedly many common fixed points below $theta$, and `isFixPtEqF` forces $upright(r a n)(ell_0) = upright(r a n)(ell_1)$.
4. *Choice-free unboundedness of the common range $C(F_0)$:* Separate $C = \{zeta in theta bar.v forall k, ell, upright(I s G o o d P a i r Z)(k, ell, ..., F_0) -> zeta in upright(r a n)(ell)\}$ and $E_1 = \{i_k in v_1 bar.v exists k, ell, ...\}$. Every $i in E_1$ determines a unique $omega$-club $A_i subset.eq theta$ without Choice. For each $gamma < theta$, collapsing $R(gamma) = \{min(A_i without (gamma + 1)) bar.v i in E_1\}$ via `pwo_rank_collapse` yields order type $rho < Theta(v_1) = theta$ (since $E_1 subset.eq v_1$), so regularity of $theta$ bounds $R(gamma)$ and defines a unique least strict upper bound `nextVal(γ) < θ`. Iterating `nextVal` over $omega$ via `omega_recJ` lands in $C$ by $omega$-closure (`goodPair_omega_closed`), proving $C$ is unbounded in $theta$.
5. *Elementarity contradiction:* Collapsing $(C, <=)$ gives a strictly increasing bijection $e : theta -> C$. Pushing $C$ and $e$ across $j$ places $gamma = j(e)(kappa_0)$ inside $j(C) subset.eq j[theta]$ (since $kappa_0 < epsilon subset.eq v_1$ implies $kappa_0 < theta$). Picking $eta in theta$ with $j(eta) = gamma$, elementarity yields $eta in C$, hence $eta = e(alpha)$ for some $alpha < theta$. Then $j(e)(j(alpha)) = j(e)(kappa_0)$, so injectivity of $j(e)$ forces $j(alpha) = kappa_0$, contradicting $kappa_0 = upright(c r i t)(j)$.

= Reproducibility, Automated Audit, and Future Directions

The artifact repository `large_cardinal_openquestions` (`v0.1.0`) is pinned to `leanprover/lean4:v4.33.1` and Mathlib commit `0df444a360eaa60ab8c11dca51a86af692955474` (`lean/lean-toolchain`, `lean/lakefile.lean`, `lean/lake-manifest.json`). Every proof can be rebuilt and audited offline from the release tarball:

```bash
cd lean
lake exe cache get   # optional: fetch prebuilt Mathlib .olean files
lake build
cd ..
python3 scripts/verify_all.py
```

The standalone verification script `scripts/verify_all.py` enforces four machine-checked invariants across all 10 definition files and all 20 solution files:

1. Zero occurrences of `sorry`, `admit`, `axiom`, `unsafe`, `partial`, `implemented_by`, `extern`, `maxHeartbeats`, or `native_decide` outside Lean comments in `lean/Definitions/` and `lean/Solutions/`.
2. Exact definitional signature match (`example : @solution = @<Target> := rfl`) for all 17 core theorem pairs `(Theorems/Thm_*.lean, Solutions/Sol_*.lean)`.
3. Kernel `#print axioms solution` (which also rejects compiler-trust axioms such as `Lean.ofReduceBool` and `Lean.trustCompiler`) and `MetaM` breadth-first traversal (`ci.value? (allowOpaque := true)`) confirming that every reachable `sorryAx` declaration is strictly an already-proved theorem stub in the same registry.
4. Acyclicity of the resulting 20-node theorem dependency graph, guaranteeing that substituting verified proofs for stubs leaves zero `sorry`s and only Lean's standard axioms `[propext, Classical.choice, Quot.sound]`.

== Open Research Directions Beyond `v0.1.0`

With the satisfaction-free Camp 0 through Camp 3e foundation verified, the library is positioned to investigate several open frontiers surrounding Kunen's inconsistency in pure `ZF`:

- *Ketonen-order rigidity and club-filter atoms (Goldberg @goldberg2021a §4):* Extending Wellordered Collection and club-filter completeness to almost-linearity of the Ketonen order below $lambda$, filter-extension properties, and $lambda$-bounded decompositions of thin stationary sets.
- *Global rank-Berkeley periodicity and $Theta$-hierarchy bounds (Goldberg @goldberg2022):* Formalizing strong-limitness of $theta_epsilon$ at rank-reflecting even stages and examining the conjecture $Theta(V_(alpha+1)) = Theta(V_alpha)^+$ for sufficiently large even $alpha$.
- *Shared internal satisfaction layer:* Introducing a lightweight, reusable internal Gödel satisfaction module $upright(S a t)(V_nu, phi)$ to unlock reflection-dependent results (such as Mohammd's root-closure theorems @mohammd2025 §3-4 and Schlutzenberg's inner-model genericity results @schlutzenberg2020a) and test consistency obstructions above $Sigma_1$-$V_(lambda+3)$.

#{
  set text(size: 8.5pt)
  set par(leading: 0.46em, spacing: 0.4em)
  show "V_{\\lambda+2}": $V_(lambda+2)$
  bibliography("refs.bib", style: "ieee", title: "References")
}
