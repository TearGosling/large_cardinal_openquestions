# Proof Methods and Strategies

Record of every verified proof architecture we have executed in Lean 4, followed by candidate strategies for attacking the Kunen inconsistency in $\mathrm{ZF}$. We record proven techniques so we never waste effort rebuilding basic tools, while explicitly tracking new angles so we do not grow stagnant.

---

## Part 1: Verified Lean 4 Engineering Patterns

These patterns have been battle-tested across 21,000+ lines of first-order set-theory proofs in `Mathlib.ModelTheory.Semantics`:

### 1.1 Disjoint Variable-Band Discipline (`SafeVar` / `Safe`)
- **Problem:** In `SFormula` (`setLang.BoundedFormula ℕ 0`), free and bound variables share `ℕ`. Combining formulas from `Def_CH_SetTheoryLanguage` (bound variables `1000..1021`), `Def_KunenZF_language` (`1040..1042`), and custom helper formulas risks accidental variable capture during `relabel` or `subst`.
- **Method:** Partition `ℕ` into non-overlapping bands:
  - `0..499`: user and parameter variables.
  - `1000..1099`: reserved bound variables of imported library definitions.
  - `2000+`: bound variables of helper formulas (`isTransF`, `isOrdF`, `isVSeqF`, `isClubF`, `isStatPartitionF`).
- **Verification:** Define `SafeVar n := n < 500 ∨ 1000 ≤ n` and prove `Safe φ` structurally for every formula builder, plus `realize_congr_freeVar` to swap assignments outside `φ.freeVarFinset`.

### 1.2 Internal Transfinite Recursion inside Arbitrary First-Order Models
- **Problem:** Models `M ⊨ ZF` or `M ⊨ ZFj` can be nonstandard (externally ill-founded), so we cannot recurse on external ordinals of Lean when building objects inside `M`.
- **Method:** Internalize recursion as a pure first-order predicate inside `M`:
  - For the von Neumann hierarchy (`Sol_KunenZF_nontrivial_moves_ordinal_nonempty.lean`): define `IsChain` (finite membership chains), `IsVSeq s α` (partial cumulative hierarchy function on `α + 1`), and `IsVAt v α`, then prove existence and uniqueness for all `Ord α` by internal Foundation on the set of counterexamples `{β ∈ α⁺ | ¬ ∃ s, IsVSeq s β}` separated via Separation!
  - For Mostowski well-order collapse (`Sol_KunenZF_ulam_stationary_split_succ.lean`): define `IsGoodCol f A R` (partial collapsing function on an initial segment) and prove totality by internal minimal-element induction on `(A, R)`.
  - For `ω`-recursion with `j` (`Sol_LefebvreVariations_kunen_inconsistency_zfc_nonempty.lean`): use `IsSeparationJ` and `IsCollectionJ` to construct `⟨κ_n | n ∈ ω⟩` as a set inside `M`!

### 1.3 Choice-Free Gaifman Lemma via Explicit `BForm` and `Levy n m`
- **Problem:** Proving Gaifman's Lemma in `ZF(j)` without Choice requires proving that a cofinal Gödel-preserving map `k : M → M` preserves all $\Delta_0$ formulas, and then lifting to full elementarity by quantifier complexity.
- **Method (`Sol_KunenZF_gaifman_elem_of_godel_cofinal.lean`):**
  1. Prove existence, uniqueness, and `k`-commutation for functional wrappers of all 12 Gödel operations (using `Classical.choose` in Lean's metatheory, with zero Choice assumed inside `M`).
  2. Define an explicit syntactic inductive type `BForm` for bounded (`Δ₀`) formulas and build their finite Gödel truth sets `evalSet` inside `M` using Cartesian powers and adjacent-swap permutations.
  3. Because `k` commutes with the 12 Gödel operations, `k (evalSet ...) = evalSet ...`, yielding $\Delta_0$-elementarity.
  4. Define `Levy n m` (alternating $\Sigma_n / \Pi_n$ formulas), prove simultaneous closure under Boolean connectives, bounded quantifiers, and existential quantification, prove Gaifman's step by induction on `n` using cofinality of `k`, and translate every `setLang.BoundedFormula ℕ l` into `Levy`.

### 1.4 Internalizing Ulam Matrices and Woodin–Kunen in `ZFC(j)`
- **Method (`Sol_KunenZF_ulam_stationary_split_succ.lean` and `Sol_LefebvreVariations_kunen_inconsistency_zfc_nonempty.lean`):**
  1. Inside `M ⊨ ZFC`, prove well-order collapse, Hartogs' theorem (`μ = lam⁺`), Hessenberg's theorem (`κ × κ ≈ κ`), and regularity of `lam⁺` (`HasCfGtZ μ lam`).
  2. Construct the Ulam matrix `⟨A_{ξ, α} | ξ < lam, α < μ⟩` using simultaneous injections `f_β : β ↪ lam` (via Choice inside `M`), intersect with `Cof_ω(μ)`, find a row with `κ`-many stationary cells (split into `ulam_find_unbounded_row` + `ulam_main` to stay well under the 200k heartbeat limit), and turn them into a partition `IsStatPartitionZ S κ μ`.
  3. In `M ⊨ zfcReinhardtTheory`, extract `κ = crit(j)` via Base Camp 0, build `λ = sup_n κ_n` (fixed by `j`), and apply `ulam_stationary_split_succ` to `lam = λ` and `κ = crit(j)` to get `μ = λ⁺` (with `j(μ) = μ`) and a `κ`-indexed stationary partition `S` of `Cof_ω(μ)`.
4. Build the club `C = {β ∈ μ | ∀ α ∈ β, j(α) ∈ β}` in `μ` using `HasCfGtZ μ λ` and `ω`-iteration of `j`. Prove every `β ∈ Cof_ω(μ) ∩ C` is fixed by `j` (because `j` fixes every element of `ω`, transporting a cofinal `f : ω → β` gives `j(β) ⊆ β`).
5. By elementarity, `j(S)` is a `j(κ)`-indexed stationary partition of `Cof_ω(μ)`. Since `κ < j(κ)`, let `Sstar = j(S)(κ)` and pick `β ∈ Sstar ∩ C`. Since `S` partitions `Cof_ω(μ)`, pick `α < κ` with `β ∈ S(α)`. Because `j(α) = α` and `j(β) = β`, elementarity gives `β ∈ j(S(α)) = j(S)(α)`, contradicting disjointness of `j(S)(α)` and `j(S)(κ)` at `β`.

### 1.5 Universe-Polymorphic Erdős–Hajnal $\omega$-Jónsson Proof
- **Method (`Sol_LefebvreVariations_omega_jonsson_function_exists.lean`):**
  1. For `#κ = ℵ₀`, define `natJonsson S := (S \ finRep S).ncard` using representatives of finite symmetric difference equivalence classes, transferred via `κ ≃ ULift.{u} ℕ`.
  2. For uncountable `κ : Type u`, avoid the `Type (u + 1)` bump of `Set.Iio c.ord` by calling `Cardinal.exists_ord_eq κ` and building `linearOrderOfSTO` directly on `κ : Type u`, getting `#(Set.Iio α) < #κ` via `Ordinal.card_typein`.
  3. Define `initPart S := {x ∈ S | {y ∈ S | y < x}.Finite}` (extracting an initial `ω`-sequence from any infinite set), define `TailEqv` on strictly increasing sequences `ℕ ↪o κ`, pack countably many functions `ℕ → (ℕ ↪o κ) → κ` via `packFun`, and prove existence of a single good index `n` by descending-chain diagonalization on `κ`!

### 1.6 Choiceless Critical Sequence, $j \upharpoonright V_{\kappa_0} = \mathrm{id}$, Strong Inaccessibility, and Normal Measures in `ZF(j)`
- **Method (`Sol_KunenZF_reinhardt_critical_seq_measurable.lean`, pure `ZF(j)`, zero Choice):**
  1. **Pointwise fixation of $V_{\kappa_0}$ without needing $V_{\kappa_0}$ to be constructed first:** Prove uniqueness (`vseq_uniq`, `vseq_agree`, `vat_uniq`) and membership (`vat_mem_iff`) of any $V_\alpha$ hypothesis. Separate $B = \{\beta \in \kappa_0 \mid \exists u, x,\ \mathrm{IsVAtZ}\ u\ \beta \land x \in u \land j(x) \ne x\}$ via `ax_sepJ` and apply Foundation: at minimal $\beta$, any $x \in V_\beta$ satisfies $x \subseteq V_\delta$ for some $\delta \in \beta \in \kappa_0$. Then $j(\delta) = \delta$ forces $j(V_\delta) = V_\delta$ via `j_vat` + `vat_uniq`, hence $j(x) \subseteq V_\delta$, and minimality of $\beta$ fixes every element of $V_\delta$, so Extensionality + `j_mem` forces $j(x) = x$. One more step applies the same argument directly to any $x \in V_{\kappa_0}$.
  2. **Unified elementarity pullback (`crit_bound_fun`):** Whenever $j(A) = A$ and $j \upharpoonright A = \mathrm{id}$, every function $f : A \to \kappa_0$ in $M$ is bounded below $\kappa_0$, because $\kappa_0 \in j(\kappa_0)$ bounds $j(f)$ on $j(A) = A$ (since for $x \in A$, $f(x) = y_0 \in \kappa_0$ implies $j(f)(x) = j(f)(j(x)) = j(y_0) = y_0 \in \kappa_0$, and `j_fun` enforces single-valuedness). Pulling back the boundedness formula via `ax_elem` simultaneously yields both regularity (`HasCfGtZ κ₀ α` for $A = \alpha \in \kappa_0$) and choiceless strong inaccessibility (`IsInaccessibleZ κ₀` for $A = V_\alpha$, $\alpha \in \kappa_0$).
  3. **Canonical normal measure $U = \{X \in \mathcal{P}(\kappa_0) \mid \kappa_0 \in j(X)\}$:** Construct $\mathcal{P}(\kappa_0)$ via `ax_pow` and separate $U$ via `ax_sepJ` using `varMemJ 1 0`. Verify complements, $\gamma$-intersections ($\gamma \in \kappa_0$), and diagonal intersections by pushing their pure $\{\in\}$-defining formulas across `ax_elem` and evaluating at $\xi = \kappa_0$, using `j_fun` single-valuedness to identify $j(F)(\alpha) = j(F(\alpha))$.
  4. **Lifting along `seq` without bloat:** Split `isNormalMeasureF` into `nmBaseF`, `nmCompF`, and `nmDiagF` so each realization lemma compiles rapidly. Lift `IsRegularCardZ ∧ IsInaccessibleZ ∧ IsMeasurableZ` in one `omega_indJ` pass using `ax_elem`, prove strict monotonicity `y ∈ j(y)` in a second `omega_indJ` pass, and derive `IsFunZ seq w lam`, `IsCardZ lam`, `IsCofOmegaZ lam`, `j(lam) = lam`, and minimality of `lam` above `κ₀` cleanly.

### 1.7 Generic Transfinite Recursion Below a Regular Cardinal and Mohammd (2025) Theorem 2.2 in `ZF(j)`
- **Method (`Sol_KunenZF_reinhardt_no_eventually_dominating_in_range.lean`, pure `ZF(j)`, zero Choice):**
  1. **Two-tier variable bands (`BandVar B` / `StepSafeJ`):** Generalize `SafeVar` to `BandVar B n := n < B ∨ 1000 ≤ n`. Reserve `0..99` (`StepSafeJ := BandJ 100`) for user-supplied step formulas (`0` = input, `1` = output, `2..99` = parameters) and `100..299` for the recursion wrapper `recF stepF`. When realizing `recF`, require `∀ r, BandVar 100 r → v r = vP r` so agreement covers both `< 100` and `≥ 1000` free-variable bands.
  2. **Unified transfinite recursion engine (`transfinite_rec_delta` and `transfinite_rec_on_delta`):** Given any `StepSafeJ` functional step relation mapping `δ → δ` below an infinite regular cardinal `δ`, prove existence and uniqueness of `IsRecSeq Step a₀ δ θ s` for every `θ < δ` by Foundation on `succ θ`, using `ax_collJ` + `ax_sepJ` + `ax_union` at limit stages and `HasCfGtZ δ lam` to bound the union below some `β < δ`, then separating the exact limit value `ylam ⊆ β` via `ax_sepJ`. Gluing all partial approximations over `θ < δ` yields a full function `x : δ → δ` (`transfinite_rec_on_delta`).
  3. **Five recursions from one engine:** Reuse `transfinite_rec_delta` / `transfinite_rec_on_delta` for (a) `ω`-iteration of `j` to get `j`-fixed ordinals `γ₀ > γ` below `δ`, (b) ordinal addition `IsAddSeq e γ₀ κ δ` pushed across `j` to produce `β = e(κ) < j(β)` above `γ`, (c) normal sequence `IsNormSeq x f α₀ δ` and its image `y = j(x)` (`IsNormSeq y g (j(α₀)) δ`), (d) `ω`-iteration of the 4-way ordinal union `x(a) ∪ y(a) ∪ j(a) ∪ succ(a)` to show `D = C_x ∩ C_y ∩ C_{j ↾ δ}` is unbounded in `δ`, and (e) continuous increasing enumeration `c : (κ + 1) → δ` of `D` up to `κ` (avoiding constructing a full club `C ⊆ δ`).
  4. **Union-image transport (`j_union_img`):** Express `∀ z, z ∈ u ↔ ∃ τ a, τ ∈ η ∧ PairInZ s τ a ∧ z ∈ a` as a pure `{∈}`-formula `unionImgF` and push across `ax_elem`. This single lemma proves `j(γ₀) = γ₀` at `ω`, `j(η) = η` for `D`, and `j(c(ξ)) = c(ξ)` for all limit `ξ < κ`, while `j_contIncSeq` gives `γ = j(c)(κ) < j(c)(j(κ)) = j(γ)`, yielding the contradiction `j(γ) ≤ g(γ) = y(γ + 1) < y(j(γ)) = j(γ)` at `γ = c(κ)`.

---

## Part 2: Candidate Attack Strategies for Kunen in $\mathrm{ZF}$

To avoid spinning on known barriers (see `DEAD_ENDS.md`), every proposed attack on `¬ (M ⊨ reinhardtTheory)` (or on a relative consistency construction) must explicitly specify how it moves past the $V_{\lambda+2}$ barrier (Schlutzenberg `2006.01077`) and how it avoids Choice.

### Strategy Family 1: Choiceless Combinatorics via Wellordered Collection & Ketonen Order (Goldberg `2106.05916`)
- **Idea:** Pure $\mathrm{ZF}(j)$ ALREADY recovers surprising weak Choice principles (Wellordered Collection, Theorem 2.24, a proper class of regular cardinals, Theorem 2.20, and club-filter completeness, Theorem 3.3) AND forces extreme rigidity on ultrafilters (almost-linearity of the Ketonen order up to $\lambda = \kappa_\omega(j)$, Theorem 4.7, the filter-extension property on a club class of cardinals, Theorem 4.14, and decomposition of every thin stationary set into at most $\lambda$ club-filter atoms, Theorem 4.11).
- **Attack surface:** Look for a tension between the global amenability of $j : V \to V$ (which acts on ALL ordinals and ALL $\kappa$-complete ultrafilters simultaneously) and the $\le \lambda$-bounded width of the Ketonen order / club-filter atoms on regular cardinals arbitrarily high above $\lambda$.
- **Why it clears $V_{\lambda+2}$:** Uses unboundedly large regular cardinals $\delta \gg \lambda$ and class-level properties of $j : V \to V$.

### Strategy Family 2: Even/Odd Periodicity and Lindenbaum-Number Constraints at $V_{\lambda+3}$ and Above (Goldberg `2006.01084`, `2201.11557`, Goldberg–Schlutzenberg `2006.01103`)
- **Idea:** Under a Reinhardt cardinal, for all sufficiently large limit $\gamma$ and all $n < \omega$, the cumulative hierarchy alternates with period 2: $j : V_\alpha \to V_\alpha$ is definable iff $\alpha$ is odd, $\theta_{\gamma+2n}$ is a strong limit cardinal, and $\theta_{\gamma+2n+1} \le^* \mathcal{P}(\theta_{\gamma+2n})$. Moreover, $\aleph(V_{\epsilon+2}) = \theta_{\epsilon+2}$ for even $\epsilon$ whenever $V_{\epsilon+3} \to V_{\epsilon+3}$ exists.
- **Attack surface:** Push the coding/undefinability interplay between $H_\alpha$, $j^+$, Vopěnka forcing (`HOD_{Y,x}` over `HOD_Y`), and `θ_α` across multiple consecutive even/odd steps (or globally via $j : V \to V$). Watch closely for where Goldberg's Collection Principle on $V_{\epsilon+1}$ (Theorem 4.12 of `2006.01084`) fails vs holds, and whether global $j : V \to V$ forces enough Collection at some even rank to contradict strong-limitness of $\theta_{\epsilon+2}$.
- **Why it clears $V_{\lambda+2}$:** Explicitly starts at $V_{\lambda+3}$ and higher ranks, where consistency relative to $I_0$ is already broken ($\mathrm{DC} + j : V_{\lambda+3} \to V_{\lambda+3} \implies \mathrm{Con}(\mathrm{ZFC} + I_0)$).

### Strategy Family 3: Linear Iterates $(N_\alpha, j_\alpha)$ and Generic Coding (Schlutzenberg `2002.01215`, `2402.04065`)
- **Idea:** Every set is set-generic over the $\omega$-th iterate $N_\omega$ (via Schindler's forcing), $\mathrm{HOD} \subseteq N_\omega$, $j(N_\omega) = N_\omega$, yet $j \upharpoonright \mathrm{Ord}$ is NEVER amenable to $N_\omega[A]$ for any set $A$, and $M_n^\#(X)$ exists and is iterable for all $n < \omega$ and transitive $X$.
- **Attack surface:** Study higher iterates $(N_\alpha, j_\alpha)$ (including limit stages of uncountable cofinality and class-length iterations), and test whether iterability / comparison of $M_n^\#$ or Schindler-forcing absoluteness can interact with $j \upharpoonright N_\omega$ to yield a contradiction (or reveal a stronger canonical inner model).
- **Why it clears $V_{\lambda+2}$:** Uses full class iterations of $(V, j)$ and global amenability of $j$.

### Strategy Family 4: Eventually Dominating Functions & Root Systems $A(j \upharpoonright V_\delta)$ (Mohammd `2505.00637`)
- **Idea:** Pure $\mathrm{ZF}(j)$ refutes the existence of any $(j, \delta)$-small set for regular $\delta > \lambda$ (Theorem 3.10) and any eventually dominating $g \in \mathrm{ran}(j)$ (Theorem 2.2), while AC constructs a $(j, \eta^+)$-small set for singular almost-supercompact $\eta$ of cofinality $\omega$ (Theorem 5.3).
- **Attack surface:** Analyze the exact use of AC in Mohammd's Theorem 5.3. Can Goldberg's Wellordered Collection Lemma or $\mathrm{DC}$-free canonical constructions build a $(j, \delta)$-small set (or a weakened analogue) for some regular $\delta > \lambda$?
- **Why it clears $V_{\lambda+2}$:** Works at regular cardinals $\delta > \lambda$ and uses global root closures $A(j \upharpoonright V_\delta)$.

### Strategy Family 5: The HOD Conjecture / Cover Exacting Bridge (Woodin, Aguilera–Bagaria–Lücke `2411.11568`, Goldberg–Blue `CoverExact.pdf`)
- **Idea:** By Woodin (Goldberg `CoverExact.pdf`, Theorem 1.3), $\mathrm{ZF} + \text{HOD Conjecture} + \text{proper class of extendibles}$ refutes Reinhardt cardinals, via homogeneous class forcing to a ZFC extension with $j : \mathrm{HOD} \to \mathrm{HOD}$. Meanwhile, Goldberg and Blue proved that cover exacting cardinals (inspired by Berkeley cardinals) are individually consistent relative to $I_2$ yet outright inconsistent above an extendible cardinal!
- **Attack surface:** Investigate whether a choiceless version of the cover-exacting incompatibility with extendible cardinals can be extracted inside `ZF(j)` (since a Reinhardt cardinal implies strong local extendibility properties, Asperó / Mohammd Theorem 3.8).

### Strategy Family 6: Testing the Consistency Side (Inner Models & Symmetric Extensions)
- **Idea:** Always keep both outcomes on the table (proven OR disproven!). Schlutzenberg (`2006.01077`) built $k : V_{\lambda+2} \to V_{\lambda+2}$ inside an inner model of $\mathrm{ZF} + I_{0,\lambda}$, and Goldberg (`2107.13119`) showed that if a proper class of Reinhardt cardinals is consistent, it holds in $N_\nu = L(\mathcal{P}(\beta_\nu(\mathrm{Ord})))$.
- **Attack surface:** Study why Schlutzenberg's construction of $k : V_{\lambda+2} \to V_{\lambda+2}$ stops at $\lambda+2$, and what combinatorial obstruction blocks lifting an $I_0$-like or $N_\nu$-like construction to $V_{\lambda+3} \to V_{\lambda+3}$. Even understanding the exact obstruction to consistency often reveals the hidden contradiction!
