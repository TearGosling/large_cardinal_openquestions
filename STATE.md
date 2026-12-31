# Research State

Living progress report for our open-problem program, plus the complete registry of machine-checked Lean 4 theorems and Prove2Me submissions (`teargosling`, 24/24 first-try verified, `trust: 24`).

Last updated: 2026-12-29.

---

## 1. Open Questions Dashboard

| Target | Mathematical Status | Formalization Status | Current Milestone |
| :--- | :--- | :--- | :--- |
| **Kunen inconsistency in $\mathrm{ZF}$** (`¬ (M ⊨ reinhardtTheory)` for `[Nonempty M]`) | **Open** (since 1971, McCallum 2026 withdrawn) | **Sound** (with `[Nonempty M]`, site original `1deb2a22` hit `PEmpty` bug) | Base Camp 0, Camp 1 (Gaifman + Suzuki), Camp 2 (Ulam + ZFC Kunen), Camp 3a (critical sequence, choiceless strong inaccessibility, and normal measures in pure `ZF(j)`), Camp 3b (Mohammd 2025 Theorem 2.2 in pure `ZF(j)`), Camp 3c (Goldberg 2021 Theorem 2.20: proper class of regular cardinals in pure `ZF(j)`), Camp 3d-1 (Goldberg 2021b Lemma 2.1: well-orderability of $\beta_\nu(\alpha)$ in pure `ZF(j)`), Camp 3d-2 (Mohammd 2025 Theorem 3.10: no $(j, \delta)$-small sets in pure `ZF(j)`), Camp 3d-3a (Schlutzenberg 2020b Lemma 1.3: unbounded $j$-fixed limit ordinals and finite iterates fixing all ordinals in pure `ZF(j)`), Camp 3d-3b (Schlutzenberg 2020a Lemma 3.3 at $\alpha = \omega$, Lemma 3.4, Theorem 3.7(4)--(5), and Theorem 3.19(2a)--(2b): structure of $N_\omega(\beta)$ in pure `ZF(j)`), Camp 3d-4a (Goldberg 2021a Corollary 2.22 and Theorem 2.24: Wellordered Collection Lemma in pure `ZF(j)`), Camp 3d-4b (Goldberg 2021a Theorem 3.3: club-filter completeness in pure `ZF(j)`), Camp 3e-1 (Goldberg-Schlutzenberg 2020 Theorem 3.10 and Goldberg 2020 Corollaries 3.11-3.12, Theorem 3.13, Lemma 4.4, and Theorem 4.2: even-odd periodicity, absence of generators, and fewer than $\operatorname{crit}(j)$ regular cardinals in $(\theta_{\varepsilon+2}, \theta_{\varepsilon+3})$ in pure `ZF(j)`), and Camp 3e-2 (Goldberg 2020 Theorem 3.32: no $\theta_{\varepsilon+2}$-sequence of partial surjections from $V_{\varepsilon+1}$, crossing the $\Sigma_1$-$V_{\lambda+3}$ barrier in pure `ZF(j)`) all Proved and verified on Prove2Me. |
| **Woodin's $\Omega$-conjecture** (`OmegaLogic.omega_conjecture`) | **Open** (completeness open, soundness proved by Woodin) | **Blocked by site bug** (`UniversallyBaire` on $\omega^\omega$ refutes even soundness under CH) | Audited and catalogued in `DEAD_ENDS.md`. Not targeting unpatched site version. |
| **Erdős–Hajnal $\omega$-Jónsson functions** (ZFC combinatorial engine of Kunen 1971) | Proved (1966) | **Complete** | Proved in full generality and `_cof_omega` specialization on Prove2Me. |

---

## 2. Proved Lean 4 Theorem & Definition Registry

All Kunen and $\omega$-Jónsson files below are mirrored under `lean/` in this repository (source workspace: `/hdd/prove2me/prove2me_workspace/`). Every solution compiles with zero `sorry`, zero warnings, and axioms `[propext, Classical.choice, Quot.sound]`.

### A. Core Kunen in ZF/ZFC Ladder (Mission `055dd4d3-430c-4cb5-9f2b-d64b2fde04d2`)

- **`KunenZF.nontrivial_moves_ordinal_nonempty`** (Base Camp 0)
  - **File:** `lean/Solutions/Sol_KunenZF_nontrivial_moves_ordinal_nonempty.lean` (2,142 lines)
  - **Prove2Me:** theorem `b0796785-6c7a-5c44-b667-39058c11cb0f` (`Proved`), accepted submission `02205f8f-1aee-4483-975b-f4e82f8589d6`
  - **Summary:** Proves in $\mathrm{ZF}(j)$ (without Choice) that no nonempty structure models `reinhardtTheory ∪ {closeJ fixesOrdinalsFormula}`. Any nontrivial elementary $j : V \to V$ moves an ordinal, so $\mathrm{crit}(j)$ exists by Foundation. Built via internal von Neumann hierarchy `V_α` and rank induction inside `M`.

- **`KunenZF_godel`** (Camp 1 Definition)
  - **File:** `lean/Definitions/Def_KunenZF_godel.lean` (115 lines)
  - **Prove2Me:** definition `81b88528-726c-56cf-bfc0-7edb85b5624e` (`PUBLISHED`)
  - **Summary:** Semantic definitions of membership, Kuratowski pairs, the 12 Gödel set operations, and `IsGodelCofinalEmb k` on any `setLangJ`-structure `M`.

- **`KunenZF.gaifman_elem_of_godel_cofinal`** (Camp 1 Engine)
  - **File:** `lean/Solutions/Sol_KunenZF_gaifman_elem_of_godel_cofinal.lean` (3,445 lines)
  - **Prove2Me:** theorem `7c366cb1-bbdb-465f-b8dd-7bd5e7657113` (`Proved`), accepted submission `2b1e4a3d-074d-4fd4-a9c7-5231bbd99038`
  - **Summary:** Proves Gaifman's Lemma (1974) in $\mathrm{ZF}(j)$ without Choice: every cofinal map `k : M → M` preserving membership and the 12 Gödel operations is fully elementary for all pure `{∈}`-formulas. Proved via bounded syntax `BForm`, Gödel truth sets `evalSet`, and Levy-hierarchy induction (`Levy n m`).

- **`KunenZF.suzuki_no_definable_reinhardt_nonempty`** (Camp 1 Summit)
  - **File:** `lean/Solutions/Sol_KunenZF_suzuki_no_definable_reinhardt_nonempty.lean` (3,026 lines)
  - **Prove2Me:** theorem `037df04f-d4ee-4c40-8484-dff0349a9832` (`Proved`), accepted submission `2e4cdbba-b00c-4fbf-b388-4eafff4f0472`
  - **Summary:** Proves Suzuki's theorem (1999) in $\mathrm{ZF}$ without Choice: for every pure `{∈}`-formula `δ`, no nonempty structure models `reinhardtDefinableTheory δ`. Expresses `IsGodelCofinalEmb` as a single first-order formula `isGoodEmbF δ`, selects the least ordinal `κ₀` moved by any parameter instance of `δ`, and derives `j(κ₀) = κ₀` vs `j(κ₀) > κ₀` via elementarity.

- **`KunenZF_stationary`** (Camp 2 Definition)
  - **File:** `lean/Definitions/Def_KunenZF_stationary.lean` (129 lines)
  - **Prove2Me:** definition `af5aaad3-6ae2-4083-846e-719668343d0f` (`PUBLISHED`)
  - **Summary:** Semantic predicates on `{∈}`-structures for ordinals, `ω`, functions, injections, cardinals, Hartogs successors `λ⁺`, cofinality bounds `cf(μ) > λ`, clubs, stationary sets, `Cof_ω`, and `κ`-indexed stationary partitions.

- **`KunenZF.ulam_stationary_split_succ`** (Camp 2 Engine)
  - **File:** `lean/Solutions/Sol_KunenZF_ulam_stationary_split_succ.lean` (5,708 lines)
  - **Prove2Me:** theorem `f9d9eb1e-d378-4785-9613-1e3b3514d5f5` (`Proved`), accepted submission `c55c429e-29d1-4709-ad39-9a69378ea4bb`
  - **Summary:** Proves Ulam's stationary splitting theorem inside any nonempty model `M ⊨ ZFC`: for every infinite cardinal `lam` and nonzero ordinal `κ ≤ lam`, the Hartogs successor `μ = lam⁺` satisfies `cf(μ) > lam` and `Cof_ω(μ)` partitions into `κ`-many disjoint stationary subsets of `μ`. Includes full internal proofs of Mostowski well-order collapse, Hartogs' theorem, Hessenberg's theorem, club intersections, and Ulam matrices.

- **`LefebvreVariations.kunen_inconsistency_zfc_nonempty`** (Camp 2 Summit)
  - **File:** `lean/Solutions/Sol_LefebvreVariations_kunen_inconsistency_zfc_nonempty.lean` (2,300 lines)
  - **Prove2Me:** theorem `abdf67f2-a0b0-50a5-9aaf-7f6356562f73` (`Proved`), accepted submission `41dcebde-4041-4937-9128-d8cb49cc2b3d` (linked to Base Camp 0 and Ulam)
  - **Summary:** Proves Kunen's inconsistency theorem (1971) in `ZFC(j)` via Woodin's stationary-splitting proof: from a nonempty model `M ⊨ zfcReinhardtTheory`, constructs `κ = crit(j)` and `λ = sup_n κ_n` (fixed by `j`), applies `ulam_stationary_split_succ` to partition `Cof_ω(λ⁺)` into `κ`-many stationary sets `S`, constructs the club `C = {β ∈ λ⁺ | ∀ α ∈ β, j(α) ∈ β}` where every `β ∈ Cof_ω(λ⁺) ∩ C` is fixed by `j`, picks `β ∈ j(S)(κ) ∩ C`, locates `α < κ` with `β ∈ S(α)`, and derives `β ∈ j(S)(α) ∩ j(S)(κ)` with `α ≠ κ`, contradicting disjointness of `j(S)`.

- **`KunenZF_critical`** (Camp 3a Definition)
  - **File:** `lean/Definitions/Def_KunenZF_critical.lean` (123 lines)
  - **Prove2Me:** definition `b075f362-9098-4f9f-8a36-ebe58aeeaad8` (`PUBLISHED`)
  - **Summary:** Semantic predicates on `{∈}`-structures for `IsPowZ`, von Neumann hierarchy `IsVSeqZ` / `IsVAtZ`, infinite regularity `IsRegularCardZ`, choiceless strong inaccessibility `IsInaccessibleZ` (Goldberg–Schlutzenberg 2020/2024 p. 2, Schlutzenberg 2020 §1.1), and nonprincipal `κ`-complete normal ultrafilters `IsNormalMeasureZ` / `IsMeasurableZ`, plus `jApp`, `IsCritPointJ`, and `IsCritSeqJ` on `{∈, j}`-structures.

- **`KunenZF.reinhardt_critical_seq_measurable`** (Camp 3a Summit)
  - **Files:** `lean/Theorems/Thm_KunenZF_reinhardt_critical_seq_measurable.lean` (31 lines), `lean/Solutions/Sol_KunenZF_reinhardt_critical_seq_measurable.lean` (2,840 lines)
  - **Prove2Me:** theorem `4d62b9a8-b014-5fe3-ae0f-1d06c125e797` (`Proved`), accepted submission `12d1f4aa-5870-457b-b99b-ce8b95555fbf` (linked to Base Camp 0 `KunenZF.nontrivial_moves_ordinal_nonempty`, full transitive axiom closure verified as `[propext, Classical.choice, Quot.sound]`, zero `sorry`, zero warnings)
  - **Summary:** Proves in pure `ZF(j)` (zero Choice, zero DC) that every nonempty model `M ⊨ reinhardtTheory` admits `ω`, `κ₀ = crit(j)`, the strictly increasing critical sequence `seq = ⟨κ_n | n ∈ ω⟩`, and `lam = κ_ω(j) = ⋃_{n ∈ ω} κ_n` such that `κ₀ ∈ j(κ₀)`, `j` fixes every element of `V_{κ₀}`, every `κ_n` is an infinite regular cardinal, strongly inaccessible (`IsInaccessibleZ`), and measurable (`IsMeasurableZ`, witnessed by `U = {X ⊆ κ₀ | κ₀ ∈ j(X)}` and transported by elementarity), while `lam` is a cardinal of countable cofinality, fixed by `j`, and the least ordinal fixed point of `j` strictly above `κ₀`.

- **`KunenZF.reinhardt_no_eventually_dominating_in_range`** (Camp 3b Summit, Mohammd 2025 Theorem 2.2)
  - **Files:** `lean/Theorems/Thm_KunenZF_reinhardt_no_eventually_dominating_in_range.lean` (29 lines), `lean/Solutions/Sol_KunenZF_reinhardt_no_eventually_dominating_in_range.lean` (3,532 lines)
  - **Prove2Me:** `ACCEPTED` first try (private research mission milestone, self-contained, zero `sorry`, zero warnings, axioms `[propext, Classical.choice, Quot.sound]`)
  - **Summary:** Proves Theorem 2.2 of Mohammd (2025, `arXiv:2505.00637`) in pure `ZF(j)` (zero Choice, zero DC): for every nonempty model `M ⊨ reinhardtTheory`, critical point `κ = crit(j)`, infinite regular cardinal `δ > κ` with `j(δ) = δ`, and function `g : δ → δ` in `ran(j)`, there is no `α < δ` such that `j(β) ≤ g(β)` for all `β ∈ [α, δ)`. Built via a reusable generic transfinite recursion engine (`transfinite_rec_delta` / `transfinite_rec_on_delta`) below regular `δ`, normal sequences `x` (for `f` with `j(f) = g`) and `y = j(x)`, unbounded common fixed points `D = C_x ∩ C_y ∩ C_{j ↾ δ}`, and a continuous enumeration `c : (κ + 1) → δ` whose value `γ = c(κ)` satisfies `γ < j(γ) ≤ g(γ) = y(γ + 1) < y(j(γ)) = j(γ)`.

- **`KunenZF.reinhardt_proper_class_regular`** (Camp 3c Summit, Goldberg 2021 Theorem 2.20)
  - **Files:** `lean/Theorems/Thm_KunenZF_reinhardt_proper_class_regular.lean` (20 lines), `lean/Solutions/Sol_KunenZF_reinhardt_proper_class_regular.lean` (7,210 lines)
  - **Prove2Me:** `ACCEPTED` first try (private research mission milestone, linked to Camp 3a `KunenZF.reinhardt_critical_seq_measurable`, zero internal `sorry`, zero warnings, transitive axiom closure `[propext, Classical.choice, Quot.sound]`)
  - **Summary:** Proves Theorem 2.20 of Goldberg (2021, `arXiv:2106.05916`) in pure `ZF(j)` (zero Choice, zero DC): every nonempty model `M ⊨ reinhardtTheory` contains a proper class of infinite regular cardinals (`∀ α, IsOrdZ α → ∃ δ, IsRegularCardZ δ ∧ MemZ α δ`). Built via internal von Neumann ranks (`V_α`), prewellorder rank collapse (`pwo_rank_collapse`, `rankFun_uniq`), choiceless Lindenbaum numbers `θ(X)` and cofinalities (`exists_theta`, `theta_limOrd`, `exists_cf_reg`), a deterministic Hessenberg-free construction of ordinals `η` with `η ⇀ η × η` (`CanonStep`, `exists_ord_with_pair_surj`), a finite pure `{∈}`-embedding predicate `IsGoodEmb` witnessing Goldberg's Lemma 2.4 (`exists_gamma_ext`), and the derived fine-filter contradiction of Proposition 2.15 and Corollary 2.16 (`partSurj_of_sigma_witness`).

- **`KunenZF_ultrafilter`** (Camp 3d-1 Definition)
  - **File:** `lean/Definitions/Def_KunenZF_ultrafilter.lean` (69 lines)
  - **Prove2Me:** `PUBLISHED` (private research mission definition)
  - **Summary:** Semantic predicates on `{∈}`-structures for proper ultrafilters (`IsUltrafilterZ`), `ν`-complete ultrafilters (`IsCompleteUfZ`), ultrafilter spaces `β(X)` (`IsBetaZ`) and `β_ν(X)` (`IsBetaCompleteZ`), and well-orderability (`IsWellOrderableZ`).

- **`KunenZF.reinhardt_beta_nu_wellorderable`** (Camp 3d-1, Goldberg 2021b Lemma 2.1)
  - **Files:** `lean/Theorems/Thm_KunenZF_reinhardt_beta_nu_wellorderable.lean` (27 lines), `lean/Solutions/Sol_KunenZF_reinhardt_beta_nu_wellorderable.lean` (3,847 lines)
  - **Prove2Me:** `ACCEPTED` first try (private research mission milestone, linked to Camp 3a `KunenZF.reinhardt_critical_seq_measurable`, zero internal `sorry`, zero warnings, transitive axiom closure `[propext, Classical.choice, Quot.sound]`)
  - **Summary:** Proves Lemma 2.1 of Goldberg (2021b, `arXiv:2107.13119`) in pure `ZF(j)` (zero Choice, zero DC, zero internal satisfaction): in every nonempty model `M ⊨ reinhardtTheory`, there exists a cardinal `ν₀` such that for every cardinal `ν ≥ ν₀` and every ordinal `α`, the set `β_ν(α)` of `ν`-complete ultrafilters on `α` exists and is well-orderable. Built via pure-`ZF` Hartogs numbers `ℵ(X)` (`exists_hartogs`), monotonicity of `β_ν(α)` in `ν` and `α`, principal ultrafilter injection `X ↪ β(X)` (`principal_injects_beta`), pure-`{∈}` transfinite recursion `IsDeltaSeqZ` giving `ℵ(β(δ_{κ+1})) < δ_{κ+2} < j(δ_κ)`, the derived-ultrafilter map `D : j(δ_{κ+1}) → β(δ_{κ+1})`, Mostowski collapse of `ran(D)` onto an ordinal `θ < j(δ_κ)`, and `j(δ_κ)`-completeness of `j(U)` forcing `β_{δ_κ}(δ_{κ+1}) ⊆ ran(D)`.

- **`KunenZF.reinhardt_no_j_delta_small`** (Camp 3d-2, Mohammd 2025 Theorem 3.10)
  - **Files:** `lean/Theorems/Thm_KunenZF_reinhardt_no_j_delta_small.lean` (32 lines), `lean/Solutions/Sol_KunenZF_reinhardt_no_j_delta_small.lean` (1,178 lines)
  - **Prove2Me:** `SKETCH_ACCEPTED` first try (`Proved` on private research mission milestone, linked to Camp 3b `KunenZF.reinhardt_no_eventually_dominating_in_range`, zero internal `sorry`, zero warnings, transitive axiom closure `[propext, Classical.choice, Quot.sound]`)
  - **Summary:** Proves Theorem 3.10 of Mohammd (2025, `arXiv:2505.00637`) in pure `ZF(j)` (zero Choice, zero DC, zero internal satisfaction): for any critical point `κ = crit(j)`, infinite regular cardinal `δ > κ` fixed by `j`, and set `X` of functions on `δ` such that some `k₀ ∈ j(X)` agrees with `j` on `δ` (covering both `X ⊆ ℰ_δ` with `k₀ = j ↾ V_δ` and `X ⊆ ^δ δ` with `k₀ = j ↾ δ`), `X` cannot be pointwise bounded below `δ`. Built by separating the pointwise supremum `f(ξ) = ⋃ {y | ∃ k ∈ X, ⟨ξ, y⟩ ∈ k} ∈ δ`, gluing `f : δ → δ` via `ax_graphJ`, pushing `isFunF` and `domBoundF` across `ax_elem` to `g = j(f)`, and instantiating at `k₀ ∈ j(X)` to dominate `j ↾ δ` above `κ`, contradicting Camp 3b `reinhardt_no_eventually_dominating_in_range`.

- **`KunenZF_iterates`** (Camp 3d-3 Definition)
  - **File:** `lean/Definitions/Def_KunenZF_iterates.lean` (94 lines)
  - **Prove2Me:** `PUBLISHED` (private research mission definition)
  - **Summary:** Semantic predicates on `{∈}`-structures for limit ordinals (`IsLimOrdZ`), exact function graphs (`IsGraphFunZ`), injective membership embeddings (`IsMemHomZ`), self-application lifting (`IsLiftAppZ`), finite iterate sequences (`IsIterSeqZ`), canonical transitive collapses of the `ω`-th direct limit (`IsOmegaIterateZ`), and relativized Hartogs successors (`IsRelHartogsZ`).

- **`KunenZF.reinhardt_finite_iterates_fix_ordinals`** (Camp 3d-3a, Schlutzenberg 2020b Lemma 1.3)
  - **Files:** `lean/Theorems/Thm_KunenZF_reinhardt_finite_iterates_fix_ordinals.lean` (44 lines), `lean/Solutions/Sol_KunenZF_reinhardt_finite_iterates_fix_ordinals.lean` (2,928 lines)
  - **Prove2Me:** `ACCEPTED` first try (private research mission milestone, self-contained, zero `sorry`, zero warnings, axioms `[propext, Classical.choice, Quot.sound]`)
  - **Summary:** Proves unbounded existence of `j`-fixed limit ordinals (`∀ α, IsOrdZ α → ∃ β s v, IsLimOrdZ β ∧ α ∈ β ∧ j(β) = β ∧ IsVSeqZ s β ∧ PairInZ s β v`) and Schlutzenberg's Lemma 1.3 (`arXiv:2005.11111`) in pure `ZF(j)`: for every `j`-fixed limit ordinal `β`, the finite iterate sequence `F = ⟨f_n : V_β → V_β | n ∈ ω⟩` with `f₀ = j ↾ V_β` and `f_{n+1} = f_n⁺(f_n) = j(f_n)` exists, preserves fixed points monotonically, and eventually fixes every ordinal `α < β`.

- **`KunenZF.reinhardt_omega_iterate_structure`** (Camp 3d-3b, Schlutzenberg 2020a `N_ω(β)` Package)
  - **Files:** `lean/Theorems/Thm_KunenZF_reinhardt_omega_iterate_structure.lean` (67 lines), `lean/Solutions/Sol_KunenZF_reinhardt_omega_iterate_structure.lean` (9,762 lines)
  - **Prove2Me:** `ACCEPTED` first try (private research mission milestone, linked to Camp 3a `KunenZF.reinhardt_critical_seq_measurable`, zero internal `sorry`, zero warnings, transitive axiom closure `[propext, Classical.choice, Quot.sound]`)
  - **Summary:** Formalizes Lemma 3.3 (at `α = ω`), Lemma 3.4, Theorem 3.7(4)--(5), and Theorem 3.19(2a)--(2b) of Schlutzenberg (2020a, `arXiv:2002.01215`) in pure `ZF(j)` with zero Choice and zero internal satisfaction. Constructs the direct-limit quotient `(Q, E_Q)`, proves well-foundedness via shift-minimality (`IsLeastIllFndZ` + `FS`), collapses `(Q, E_Q)` via general non-transitive Mostowski collapse (`wf_collapse_ext`) to the unique `(N_ω(β), I, j_ω)` satisfying `j(N) = N`, `j(j_ω) = j_ω`, and `j(i_m) = i_{m+1}`, builds `K = ⟨j_n ↾ N | n ∈ ω⟩` proving eventual stabilization (`k_n(y) = y` for `y ∈ ran(i_m)`, `m ≤ n`), establishes `i₀(κ₀) = λ = crit(j_ω)` and `(λ⁺)^N = i₀(ℵ(κ₀)) < λ⁺` (injecting `μ ↪ λ` via the lexicographic well-order `A = {⟨n, γ̄⟩ | γ̄ < μ_n}` bounded by `IsInaccessibleZ κ_{n+2}`), and proves `i₀ ↾ V_α ∈ N` for all `α < λ` while `i₀ ↾ λ ∉ N` and `j ↾ λ ∉ N`.

- **`KunenZF.reinhardt_wellordered_collection`** (Camp 3d-4a, Goldberg 2021a Corollary 2.22 & Theorem 2.24)
  - **Files:** `lean/Theorems/Thm_KunenZF_reinhardt_wellordered_collection.lean` (40 lines), `lean/Solutions/Sol_KunenZF_reinhardt_wellordered_collection.lean` (4,933 lines)
  - **Prove2Me:** `ACCEPTED` first try (private research mission milestone, linked to Camp 3a `KunenZF.reinhardt_critical_seq_measurable`, zero internal `sorry`, zero warnings, transitive axiom closure `[propext, Classical.choice, Quot.sound]`)
  - **Summary:** Proves Goldberg's Wellordered Collection Lemma (`arXiv:2106.05916`, Theorem 2.21, Corollary 2.22, and Theorem 2.24) in pure `ZF(j)` with zero Choice, zero DC, and zero internal satisfaction. For every ordinal `κ`, produces a limit ordinal `η > κ`, `v = V_η`, and `u = V_{η+1}` via upward closure of `IsGammaExt γ` (`exists_almost_ext`, Corollary 2.5) such that every `κ`-indexed sequence `S` of nonempty sets has a hitting set `σ` admitting both a partial surjection `p : v ⇀ σ` (`scott*(σ) ≤ η`) and a preimage-fiber injection `σ ↪ u` (`|σ| ≤ |V_{η+1}|`). Built via an extended `GoodEmbColl` clause preserving limit ordinals, `V_α`, partial surjections, `Λ`, and union closure `C`, proving `C ∈ W` directly on the derived filter `W = {A ⊆ 𝒫(Λ) | h[Λ] ∈ h(A)}` using `vat_kpair_mem_lim` without needing `Sat(V_ν, φ)` or Goldberg's Footnote 8.

- **`KunenZF.reinhardt_club_filter_complete`** (Camp 3d-4b, Goldberg 2021a Theorem 3.3)
  - **Files:** `lean/Theorems/Thm_KunenZF_reinhardt_club_filter_complete.lean` (39 lines), `lean/Solutions/Sol_KunenZF_reinhardt_club_filter_complete.lean` (3,661 lines)
  - **Prove2Me:** `ACCEPTED` first try (private research mission milestone, linked to Camp 3a `KunenZF.reinhardt_critical_seq_measurable` and Camp 3d-4a `KunenZF.reinhardt_wellordered_collection`, zero internal `sorry`, zero warnings, transitive axiom closure `[propext, Classical.choice, Quot.sound]`)
  - **Summary:** Proves Goldberg's Club-Filter Completeness Theorem (`arXiv:2106.05916`, Theorem 3.3) in pure `ZF(j)` with zero Choice and zero DC. For every ordinal `κ`, applies Camp 3d-4a to obtain `η > κ` and `v = V_η`, takes `θ₀ = max(θ(v), ω + 1)`, and shows that for every uncountable ordinal `δ` satisfying `HasCfGtZ δ α` for all `α < θ₀` (in particular every regular cardinal `δ ≥ θ₀`), every `κ`-indexed sequence `A` of sets containing clubs in `δ` has a common club subset `E = ⋂ σ₀`. Unboundedness iterates `α ↦ succ(⋃ {min(C \ (α + 1)) | C ∈ σ₀})` over `ω` via parameterized `omega_recJ`, bounding each step below `δ` by collapsing `(R(α), ≤)` to an ordinal `ρ < θ(v) ≤ θ₀` via `pwo_rank_collapse` and `HasCfGtZ δ ρ`.

- **`KunenZF_periodicity`** (Camp 3e Definition)
  - **File:** `lean/Definitions/Def_KunenZF_periodicity.lean` (77 lines)
  - **Prove2Me:** `PUBLISHED`
  - **Summary:** Pure `{∈}` semantic predicates for finite ordinals (`IsFinOrdZ`), Quine-Rosser shift, tags, and flat ordered pairing (`IsQRShiftZ`, `IsQRF0Z`, `IsQRF1Z`, `IsFlatPairZ`), flat sections and coded families (`InFlatSecZ`, `IsFlatSecZ`, `InFlatFamZ`), even ordinals (`IsEvenOrdZ`), partial surjections (`IsPartSurjZ`), and Lindenbaum numbers (`IsThetaZ`).

- **`KunenZF.reinhardt_even_odd_periodicity`** (Camp 3e-1, Goldberg-Schlutzenberg 2020 Theorem 3.10 + Goldberg 2020 Corollaries 3.11-3.12, Theorem 3.13, Lemma 4.4, and Theorem 4.2)
  - **Files:** `lean/Theorems/Thm_KunenZF_reinhardt_even_odd_periodicity.lean` (48 lines), `lean/Solutions/Sol_KunenZF_reinhardt_even_odd_periodicity.lean` (5,283 lines)
  - **Prove2Me:** `ACCEPTED` first try (private research mission milestone, linked to Camp 3a `KunenZF.reinhardt_critical_seq_measurable`, zero internal `sorry`, zero warnings, transitive axiom closure `[propext, Classical.choice, Quot.sound]`)
  - **Summary:** Proves even-odd definability periodicity and regular-cardinal sparsity in pure `ZF(j)` with zero Choice, zero DC, and zero internal satisfaction. Develops Quine-Rosser flat pairing `⌈x, y⌉` preserving `V_α` for every infinite `α ≥ ω`, alternates Lemmas 3.8 and 3.9 from `j`-fixed limits `η ≥ ω` to prove cofinality of `j ↾ V_ε` for flat-coded families `(j(a) | j(b))` and canonical extension `j ↾ V_{ε+1} = (j ↾ V_ε)^+` at every infinite `j`-fixed even ordinal `ε`. For `ε > crit(j)`, proves Lemma 4.4 directly by pushing partial surjections `q : V_{ε+2} ⇀ δ` across `j` and collapsing `{q((A)_u) | u ∈ B}` below `θ_{ε+2}`, and derives Theorem 4.2 showing the set `R` of regular cardinals in `(θ_{ε+2}, θ_{ε+3})` has order type `τ < crit(j)`.

- **`KunenZF.reinhardt_no_surjection_seq_even`** (Camp 3e-2, Goldberg 2020 Theorem 3.32, Crossing the $\Sigma_1$-$V_{\lambda+3}$ Barrier)
  - **Files:** `lean/Theorems/Thm_KunenZF_reinhardt_no_surjection_seq_even.lean` (35 lines), `lean/Solutions/Sol_KunenZF_reinhardt_no_surjection_seq_even.lean` (6,127 lines)
  - **Prove2Me:** `ACCEPTED` first try (private research mission milestone, linked to Camp 3a `KunenZF.reinhardt_critical_seq_measurable` and Camp 3e-1 `KunenZF.reinhardt_even_odd_periodicity`, zero internal `sorry`, zero warnings, transitive axiom closure `[propext, Classical.choice, Quot.sound]`)
  - **Summary:** Proves Goldberg's Theorem 3.32 (`arXiv:2006.01084`) directly in pure `ZF(j)` with zero Choice, zero DC, zero forcing, zero `HOD`, and zero internal satisfaction, crossing the $\Sigma_1$-$V_{\lambda+3}$ barrier past Schlutzenberg's `L(V_{λ+1})[j]`. For every `j`-fixed even ordinal `ε > crit(j)`, with `v₁ = V_{ε+1}` and `θ = Θ(v₁) = θ_{ε+2}`, proves there is no `θ`-indexed sequence `F = ⟨f_α | α < θ⟩` of partial surjections `f_α : v₁ ⇀ α`. Cleans `F` into exact graphs `F₀`, deduces regularity of `θ` from `F₀` and flat pairing on `v₁`, introduces the pure `{∈}` good-pair predicate `IsGoodPairZ` satisfied by `(j ↾ v₁, j ↾ θ)` for `j(F₀)` via Camp 3e-1, shows `ran(ℓ)` is uniquely determined by the flat restriction `i_k ∈ v₁`, proves the common range `C(F₀)` is unbounded in `θ` by `ω`-iteration of `nextVal` bounded via `pwo_rank_collapse` and regularity of `θ`, collapses `(C(F₀), ≤)` to `e : θ ≃ C(F₀)`, and evaluates `j(e)(κ₀) ∈ j(C(F₀)) ⊆ j[θ]` to force `j(α) = κ₀`, contradicting `κ₀ = crit(j)`.

### A2. Open Target Theorem Stubs (Local Formalizations Mirrored in `lean/Theorems/`)

- **`KunenZF.kunen_inconsistency_zf_nonempty`** (Open Goal): `lean/Theorems/Thm_KunenZF_kunen_inconsistency_zf_nonempty.lean` (16 lines, `sorry` stub). Proper `[Nonempty M]` formulation of the open Kunen inconsistency problem in pure `ZF(j)` (`¬ (M ⊨ reinhardtTheory)`).

### B. Linked Wrapper Reductions on Prove2Me

- **`LefebvreVariations.nontrivial_moves_ordinal_nonempty`**
  - **File:** `lean/Solutions/Sol_LefebvreVariations_nontrivial_moves_ordinal_nonempty.lean` (15 lines)
  - **Prove2Me:** theorem `f61b43c5-35a1-4f78-88d4-bae9068fc999` (`Proved`), accepted submission `39149223-29bd-4b66-bb38-2e99b4413b48` (reduces directly to `KunenZF.nontrivial_moves_ordinal_nonempty`).

- **`LefebvreVariations.suzuki_no_definable_reinhardt_nonempty`**
  - **File:** `lean/Solutions/Sol_LefebvreVariations_suzuki_no_definable_reinhardt_nonempty.lean` (16 lines)
  - **Prove2Me:** theorem `347ba379-b5e8-522a-a357-aafbc557180a` (`Proved`), accepted submission `8acfa932-f0e3-4761-9de3-ee0abd3af83a` (reduces directly to `KunenZF.suzuki_no_definable_reinhardt_nonempty`).

### C. Infinitary Combinatorics Supporting Kunen's Original 1971 Proof

- **`LefebvreVariations.omega_jonsson_function_exists`**
  - **File:** `lean/Solutions/Sol_LefebvreVariations_omega_jonsson_function_exists.lean` (479 lines)
  - **Prove2Me:** theorem `a07b557d-9001-536c-a45c-c724c791f426` (`Proved`), accepted submission `43067e3c-9836-4266-95e4-b105bf290a90`
  - **Summary:** Proves Erdős–Hajnal's theorem for every infinite type `κ : Type u`: there exists `f : Set κ → κ` such that every `A ⊆ κ` of size `#κ` contains a countably infinite subset hitting every target `b : κ`. Proved via finite-difference representatives for `#κ = ℵ₀` and descending-chain diagonalization on `ℕ ↪o κ` modulo `TailEqv` for uncountable `κ`.

- **`LefebvreVariations.omega_jonsson_function_exists_cof_omega`**
  - **File:** `lean/Solutions/Sol_LefebvreVariations_omega_jonsson_function_exists_cof_omega.lean` (13 lines)
  - **Prove2Me:** theorem `1f42de18-ee10-5ff8-bdc1-83c0beec9aeb` (`Proved`), accepted submission `c7d0527a-7e74-41ce-819a-01f306d2b551` (decomposition child: `LefebvreVariations.omega_jonsson_function_exists`).

### D. Other Completed Prove2Me Set-Theory Milestones (Outside `lean/` Archive)

Stored in `/hdd/prove2me/prove2me_workspace/Solutions/` (part of the Singular Cardinals Hypothesis mission):
- `SingularCardinals.scott` (`340106ec-1c14-4ad3-937c-2121979e2ee1`, sub `6bb145c5-96bb-4c4b-a908-3e1ef46500e9`, 212 lines): Scott's theorem ($V = L$ refutes measurable cardinals).
- `SingularCardinals.solovay` (`e37da9a8-e919-45d4-8959-8cf68306e30e`, sub `241462ef-7bb5-4aaa-beee-1a7c55a4ee01`, 480 lines): Solovay's theorem (SCH holds above a strongly compact cardinal).
- `SingularCardinals.cf_eq_aleph0_of_least_sch_counterexample` (`793ae607-7e15-4204-815d-ec20e7ad7524`, sub `0d4a6184-d153-41be-96e5-adcd663ce140`, 287 lines): Silver's reduction of the least SCH counterexample to countable cofinality.
- `JechSetTheory.sch_of_sch_cof_aleph0_same_univ` (`e4f1e645-0bce-4771-8fd1-462c2761e923`, sub `73fa9d3e-a30c-4a98-8346-16a447402da0`, 361 lines): Full SCH reduction to countable cofinality.

---

## 3. Immediate Camp 3 Roadmap (Pure `ZF(j)` Choiceless Structure Theory)

Every theorem below holds in pure `ZF(j)` (no Choice, no DC) and builds verified reusable machinery directly toward the open problem:

1. **Camp 3a (Critical sequence & measurability package in `ZF(j)`, Proved on Prove2Me):** Published `KunenZF_critical` (`b075f362-9098-4f9f-8a36-ebe58aeeaad8`) and proved `KunenZF.reinhardt_critical_seq_measurable` (`4d62b9a8-b014-5fe3-ae0f-1d06c125e797`, sub `12d1f4aa-5870-457b-b99b-ce8b95555fbf`). Next optional Camp 3a extension: `∀ α ≥ λ, ∃ k : V_α ≺ V_α` (local restrictions via reflection).
2. **Camp 3b (Mohammd 2025 Theorem 2.2 in `ZF(j)`, Proved and verified on Prove2Me):** Proved `KunenZF.reinhardt_no_eventually_dominating_in_range` in pure `ZF(j)` (`Sol_KunenZF_reinhardt_no_eventually_dominating_in_range.lean`, 3,532 lines, zero `sorry`, zero warnings, `ACCEPTED` first try), establishing reusable generic transfinite recursion below regular cardinals (`transfinite_rec_delta` / `transfinite_rec_on_delta`).
3. **Camp 3c (Goldberg 2021 Proper Class of Regular Cardinals in `ZF(j)`, Proved and verified on Prove2Me):** Proved `KunenZF.reinhardt_proper_class_regular` (`arXiv:2106.05916` Theorem 2.20) in pure `ZF(j)` (`Sol_KunenZF_reinhardt_proper_class_regular.lean`, 7,210 lines, zero internal `sorry`, zero warnings, `ACCEPTED` first try), adding reusable pure-`ZF` machinery for prewellorder rank collapse, `θ(X)`, cofinality regularity, Hessenberg-free `η ⇀ η × η`, and Goldberg's Lemma 2.4 / derived fine filters.
4. **Camp 3d (Tractable satisfaction-free pure-`ZF(j)` targets):**
   - **Camp 3d-1 (Proved and verified on Prove2Me, Goldberg 2021b `arXiv:2107.13119` Lemma 2.1):** Proved `KunenZF.reinhardt_beta_nu_wellorderable` (`Sol_KunenZF_reinhardt_beta_nu_wellorderable.lean`, 3,847 lines, `ACCEPTED` first try), proving in pure `ZF(j)` that `β_ν(α)` is well-orderable for all sufficiently large cardinals `ν` and all ordinals `α`.
   - **Camp 3d-2 (Proved and verified on Prove2Me, Mohammd 2025 `arXiv:2505.00637` Theorem 3.10):** Proved `KunenZF.reinhardt_no_j_delta_small` (`Sol_KunenZF_reinhardt_no_j_delta_small.lean`, 1,178 lines, `SKETCH_ACCEPTED` / `Proved` first try, linked to Camp 3b), simultaneously covering `X ⊆ ℰ_δ` (`k₀ = j ↾ V_δ`) and `X ⊆ ^δ δ` (`k₀ = j ↾ δ`) with zero internal satisfaction `Sat(V_δ, φ)`.
   - **Camp 3d-3a & Camp 3d-3b (Proved and verified on Prove2Me, Schlutzenberg `2005.11111` Lemma 1.3 and `2002.01215` $\omega$-th iterate $N_\omega(\beta)$ package):** Proved `KunenZF.reinhardt_finite_iterates_fix_ordinals` (2,928 lines, `ACCEPTED` first try) and `KunenZF.reinhardt_omega_iterate_structure` (9,762 lines, `ACCEPTED` first try, linked to Camp 3a), delivering unbounded $j$-fixed limit ordinals, finite iterates fixing every ordinal below $\beta$, the satisfaction-free direct limit and transitive collapse $N_\omega(\beta)$ with $j(N_\omega) = N_\omega$ and $j(j_\omega) = j_\omega$, Lemma 3.4 eventual fixation, Theorem 3.7(4)--(5) ($N_\omega$-Berkeleyness and $(\lambda^+)^{N_\omega} < \lambda^+$), and Theorem 3.19(2a)--(2b) ($i_{0\omega} \upharpoonright V_\alpha \in N_\omega$ while $i_{0\omega} \upharpoonright \lambda \notin N_\omega$ and $j \upharpoonright \lambda \notin N_\omega$).
   - **Camp 3d-4a & Camp 3d-4b (Proved and verified on Prove2Me, Goldberg 2021a `arXiv:2106.05916` Wellordered Collection Corollary 2.22 / Theorem 2.24 and Club-Filter Completeness Theorem 3.3):** Proved `KunenZF.reinhardt_wellordered_collection` (4,933 lines, `ACCEPTED` first try, linked to Camp 3a) and `KunenZF.reinhardt_club_filter_complete` (3,661 lines, `ACCEPTED` first try, linked to Camp 3a and Camp 3d-4a), completing all of Camp 3d with zero internal satisfaction and zero Choice.
5. **Camp 3e (Proved and verified on Prove2Me: crossing the $\Sigma_1$-$V_{\lambda+3}$ barrier in `ZF(j)`):** Published `KunenZF_periodicity` and proved both `KunenZF.reinhardt_even_odd_periodicity` (Camp 3e-1, 5,283 lines, Goldberg-Schlutzenberg `arXiv:2006.01103` Theorem 3.10 + Goldberg `arXiv:2006.01084` Corollaries 3.11-3.12, Theorem 3.13, Lemma 4.4, and Theorem 4.2, `ACCEPTED` first try) and `KunenZF.reinhardt_no_surjection_seq_even` (Camp 3e-2, 6,127 lines, Goldberg `arXiv:2006.01084` Theorem 3.32, `ACCEPTED` first try), completing the satisfaction-free formalization groundwork past `L(V_{λ+1})[j]` and opening the direct research phase on the open Kunen-in-ZF question!

---

## 4. Paper-Readiness Tracker (Novel Results Beyond `v0.1.0`)

| Item | Target / Claim | Status | Notes |
| :--- | :--- | :--- | :--- |
| **`v0.1.0` Formalization Report** | Lean 4 Camp 0 through Camp 3e artifact and companion paper | **Published** | Software DOI `10.5281/zenodo.25428410`, Paper Concept DOI `10.5281/zenodo.25428454` (v1 `10.5281/zenodo.25428455`). Post-v1 polish and author email are already on `main` for an optional v2 upload. |
| **Probe A** | $\Sigma_1$-$V_{\lambda+3}$ absorption into Berkeley IMT's $N$ via $\delta$-approximation and Quine–Rosser flat pairing | **Exploratory / Revisitable (Not Paper-Ready Yet)** | Logged in `METHODS.md` (Strategy Family 6) and `DEAD_ENDS.md` (`M10`). The candidate $\mathrm{ZFC}$ axiom survived six refutation audits, yet is neither proved consistent from known large cardinals nor refuted. |
| **Probe B-1** | Goldberg (`2006.01084`) Question 6.4 (`ZF(j) ⊢ Con(ZFC + I_0)`) and sister target `Con(ZFC + I_3)` without `DC` | **Shelved / Prior-Art Alert (Not Paper-Ready)** | Our zero-`DC` `Con(ZFC + I_3)` lifting-and-iteration strategy received a `FIXABLE GAP` referee report from GPT-6.3 Astra (bugs logged in `DEAD_ENDS.md` `P4`, viable repairs in `METHODS.md`). Prior art discovered: E. Glazer / GPT-6.3 Astra released an un-peer-reviewed, unformalized Dec 16, 2026 manuscript (`reinhardt-dc-v1.0.0`) claiming `Con(ZFR) ↔ Con(ZFR + DC)` and `ZFR ⊢ Con(ZFC + I_0)`. |
| **Probe B-2** | Goldberg–Blue (`CoverExact.pdf`) Problem 5.1 (Refute homogeneously Berkeley cardinals in pure `ZF`) | **Active Front-Line Target (Not Paper-Ready Yet)** | Fresh July 2026 open problem, completely untouched in `elliotglazer/astra-6-3-math`. Structure theorems (items 1–15 in `METHODS.md` Strategy Family 5, covering pure-`ZF` $\mu$-Subsequence Collapse, localized $(\omega\text{-HB})$, Critical-Point Density $C_\beta(A) \subseteq C_\beta(B)$, empty landmark zone in $[e_A(0), \lambda)$, critical-point pinning, disjoint-split filter avoidance, canonical $\mathcal{M}_\omega$, chain stabilization, no-cycles, shrinking-board $\delta$-chess game-value dichotomy, spoiler-embedding anti-closure, non-invertibility witness, literal Mitchell order $o^{\mathrm{HOD}}(\delta) \ge \delta$, 3-Block Non-Constructibility, Pre-Reinhardt fiber concentration, No Universal Witness Across Ranks / Supremum Pinning, plus `ZF + DC` Kleinberg ultrapower strict monotonicity $M_{\mu_1} < M_{\mu_2}$ and canonical domination $\sup j[M_\kappa] \le [j \upharpoonright \delta]_{\mathcal{C}_{j(\kappa)}(\delta)} < M_{j(\kappa)}$) and 34 cleared obstructions (including $(\omega\text{-HB})$ in $L(V_{\lambda+1})$, Vopěnka $\mathbb{B}_\delta$/$\mathrm{HOD}$, ultrafilter/monotonicity traps, Probe A crossover, Russell/Cantor/Suzuki/parity paradox checks, sequential two-machine interference, infinite-limit / cardinality-vs.-ordinality checks, infinite/$\delta$-chess open games, spoiler-embedding / partial-inverse checks, Round 7 $\beta$-bridges, Directions 1–3, $\mathrm{HOD}$ stationary splitting, Kleinberg ultrapower domination, higher partition / 2-variable colorings, and ultrafilter-on-$\omega$ / consistency-side checks) are logged in `DEAD_ENDS.md` (`M12`). Would become **Paper-Ready** upon a complete audited refutation, ideally machine-checked in Lean 4. |

Only genuine, fully audited novel proofs or verified new obstructions are promoted to **Paper-Ready**.
