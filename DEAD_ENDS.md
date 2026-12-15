# Dead Ends, Bugs, and Pitfalls

**THE MOST IMPORTANT FILE IN THIS REPOSITORY.** Every failed proof idea, mathematical barrier, Prove2Me formalization bug, and Lean 4 engineering trap is logged here with its exact root cause and fix so we never repeat a mistake across sessions.

---

## 1. Mathematical Dead Ends in Attacking Kunen in $\mathrm{ZF}$

### M1. Attempting to refute $j : V_{\lambda+2} \prec V_{\lambda+2}$ or $\Sigma_0$-elementary $V_{\lambda+3} \to V_{\lambda+3}$ in $\mathrm{ZF}$ or $\mathrm{ZF} + \lambda\text{-DC}$
- **What fails:** Every classical ZFC proof of Kunen's inconsistency proves the local statement "there is no nontrivial elementary $j : V_{\lambda+2} \to V_{\lambda+2}$". Trying to adapt any local $V_{\lambda+2}$ argument, or even any argument using only a $\Sigma_0$-elementary $V_{\lambda+3} \to V_{\lambda+3}$ fixing $V_{\lambda+2}$, to $\mathrm{ZF}$ (or even $\mathrm{ZF} + \lambda\text{-DC}$) is a mathematical dead end.
- **Root cause:** Farmer Schlutzenberg (`arXiv:2006.01077`, published JML 2025, Hausdorff Medal 2026) proved that $\mathrm{ZF} + I_{0,\lambda}$ ($\lambda$ even) produces a proper-class transitive inner model $L[j] = L[j \upharpoonright \Theta] \supseteq V_{\lambda+1}$ satisfying $\mathrm{ZF} + I_{0,\lambda} + \exists k : V_{\lambda+2} \prec V_{\lambda+2}$, preserving $\lambda\text{-DC}$ when $\lambda$ is a limit ordinal (and Goldberg `arXiv:2006.01084` Theorem 6.20 lowers $\lambda\text{-DC}$ to $\mathrm{DC}$ for equiconsistency with $\mathrm{ZFC} + I_0$). Moreover, by Schlutzenberg Theorem 4.4 and Corollary 5.5(2), the internal ultrapower $\hat{j} : L[j] \to L[\tilde{j}] = \mathrm{Ult}_0(L[j], \mu_j)$ restricts to a $\Sigma_0$-elementary $\hat{j} \upharpoonright V_{\lambda+3}^{L[j]} : V_{\lambda+3}^{L[j]} \to V_{\lambda+3}^{L[j]}$ fixing $V_{\lambda+2}$. Thus any refutation of elementary $V_{\lambda+2} \to V_{\lambda+2}$ or $\Sigma_0$-elementary $V_{\lambda+3} \to V_{\lambda+3}$ in $\mathrm{ZF} + \lambda\text{-DC}$ would refute $\mathrm{ZFC} + I_0$.
- **Fix / Rule:** Any genuine attempt to refute Reinhardt cardinals in $\mathrm{ZF}$ MUST cross at least the $\Sigma_1$-elementary $V_{\lambda+3} \to V_{\lambda+3}$ threshold, use higher ranks above $\lambda+3$, or exploit global amenability of $j : V \to V$ across all ordinals.

### M2. Running Kunen's $\omega$-Jónsson function proof without Choice
- **What fails:** Trying to build an Erdős–Hajnal $\omega$-Jónsson function $f : [\lambda]^\omega \to \lambda$ in $\mathrm{ZF}$ (or from $\mathrm{ZF}(j)$) and applying it to $j''\lambda$.
- **Root cause:** Erdős–Hajnal's construction uses Choice essentially (selecting class representatives for finite-difference and tail-equivalence relations on $\lambda$ and well-ordering $\lambda$ / its subsets). In fact, if $j : V \to V$ is elementary with $\lambda = \kappa_\omega(j)$, then NO $\omega$-Jónsson function on $\lambda$ can exist in $V$ (since Kunen's 1971 deduction from an $\omega$-Jónsson function on $\lambda$ to a contradiction uses zero further Choice!).
- **Fix / Rule:** Treat the non-existence of an $\omega$-Jónsson function on $\lambda$ as a *consequence* of `ZF(j) + Reinhardt`, not as a contradiction unless another axiom produces one.

### M3. Running Woodin's Ulam stationary-splitting proof without Choice
- **What fails:** Trying to split $\mathrm{Cof}_\omega(\lambda^+)$ (or $\mathrm{Cof}_\omega(\delta)$ for some regular $\delta > \lambda$) into $\lambda$-many disjoint stationary sets in $\mathrm{ZF}(j)$ and hitting a fixed-point contradiction at $\mathrm{crit}(j)$.
- **Root cause:** Two independent failures without Choice. First, Ulam's matrix splitting needs simultaneous injections $\beta \hookrightarrow \lambda$ for all $\beta < \lambda^+$ and regularity of $\lambda^+$. Second, and far deeper, Gabriel Goldberg (`arXiv:2106.05916`, Theorems 3.13 and 4.11) proved in pure $\mathrm{ZF}(j)$ that for a club class of cardinals $\kappa$, either $\kappa$ or $\kappa^+$ is measurable, and for all sufficiently large regular $\delta$, every thin stationary subset (including $S^\delta_\omega$) is a disjoint union of at most $\kappa_\omega(j)$ atoms of the club filter! You cannot split $S^\delta_\omega$ into $\delta$-many disjoint stationary sets in $\mathrm{ZF}(j)$!
- **Fix / Rule:** Do not attempt Ulam/Solovay stationary-splitting contradictions in pure $\mathrm{ZF}(j)$. Instead, study the *rigidity* of the $\le \kappa_\omega(j)$ club-filter atoms (Goldberg's Ketonen order approach).

### M4. Extending Suzuki's definability diagonalization to an arbitrary class symbol $j$
- **What fails:** Trying to mimic Suzuki (1999) by picking the "least critical point" of all nontrivial elementary embeddings $V \to V$ and contradicting elementarity via $j(\kappa_0)$.
- **Root cause:** In Suzuki's proof, fixing a single pure formula $\delta(x, y, \vec{p})$ lets `V` quantify over all set parameters $\vec{p}$ and use Gaifman's Lemma to express "$\delta(\cdot, \cdot, \vec{p})$ is a nontrivial elementary embedding" as a single pure $\{\in\}$-formula. That allows `j` to be elementary for the formula defining the least critical point $\kappa_0$! In `ZF(j)`, $j$ is an uninterpreted class function symbol, and `ElemSchema` ONLY holds for pure $\{\in\}$-formulas (NOT formulas mentioning $j$). Applying $j$ to a property defined using $j$ is invalid.
- **Fix / Rule:** Whenever writing an argument in `ZF(j)`, check explicitly whether every formula pushed across $j$ is a pure `{∈}`-formula (`incl.onBoundedFormula φ`).

### M5. Omitting $j$-Separation / $j$-Collection (the Wholeness Axiom trap)
- **What fails:** Working in a model of $\mathrm{ZF}$ plus an external elementary $j : V \to V$ without using `IsSeparationJ` or `IsCollectionJ`.
- **Root cause:** Even with full ZFC (and even $V = \mathrm{HOD}$!), Corazza's Wholeness Axiom $\mathrm{ZFC} + \mathrm{WA}$ (which omits Replacement/Collection for $j$) is consistent relative to $I_3$ (Hamkins `arXiv:math/9902079`). Moreover, nonstandard countable models of $\mathrm{ZF}$ admit external elementary self-embeddings.
- **Fix / Rule:** Any genuine proof of Kunen's inconsistency in $\mathrm{ZF}(j)$ (or $\mathrm{ZFC}(j)$) MUST invoke `IsSeparationJ` or `IsCollectionJ` (for example, to form the critical sequence $\langle \kappa_n \mid n \in \omega \rangle$ as a set in $M$).

### M6. Unverified continuity claims for Skolem functions at $V_{\lambda+3}$ (McCallum 2026)
- **What fails:** Claiming a refutation of $\Sigma_1$-elementary $j : V_{\lambda+3} \prec V_{\lambda+3}$ in $\mathrm{ZF}$ by asserting continuity of Skolem functions.
- **Root cause:** Rupert McCallum's January 2026 preprint (`arXiv:2601.10231`) attempted this route and was withdrawn in August 2026 after an error was identified in the continuity claim for Skolem functions in the final section.
- **Fix / Rule:** Never assume Skolem functions exist, are well-defined without Choice, or commute continuously with limit unions or $j$ without a completely formal Lean proof from `ZFj`.

### M7. Attempting to use $V = \mathrm{HOD}(X)$ or set-ground rigidity on iterates $N_\alpha$
- **What fails:** Trying to contradict $j : V \to V$ by reducing $V$ to a set-generic extension of $\mathrm{HOD}$ or of an iterate $N_\omega$.
- **Root cause:** Farmer Schlutzenberg (`arXiv:2002.01215`, Theorems 3.14, 3.19, 3.21, and `arXiv:2402.04065`, Lemmas 2.5–2.6) proved in $\mathrm{ZF}(j)$ that $V \ne \mathrm{HOD}(X)$ for every set $X$, $j \upharpoonright \mathrm{Ord}$ is never amenable to $\mathrm{HOD}(X)$ or $N_\omega[A]$, and although every set is set-generic over $N_\omega$, $N_\omega$ is NEVER a set-ground of $V$. (An $I_0$-level analogue already holds in Schlutzenberg `arXiv:2006.01077` Section 6, where $L_\omega[j_\omega] = \mathrm{HOD}^L_{L_\omega}$ is a Vopěnka set-ground of $L$, yet $L[j]$ is never set-generic over $L_\omega[j_\omega]$.)
- **Fix / Rule:** Do not assume set-genericity of every individual set over $N_\omega$ implies $V$ is a set-generic extension of $N_\omega$.

### M8. Salvaging Mohammd (2025) Theorem 5.3 via Wellordered Collection or ordinal ultrafilters in `ZF(j)`
- **What fails:** Trying to construct a $(j, \eta^+)$-small set for a singular almost supercompact $\eta > \lambda$ of cofinality $\omega$ (Mohammd `arXiv:2505.00637`, Theorem 5.3) in pure $\mathrm{ZF}(j)$ by replacing AC with Goldberg's Wellordered Collection Lemma (`arXiv:2106.05916`, Corollary 2.22 / Theorem 2.24) or Ketonen well-ordering of ultrafilters (`arXiv:2106.05916`, Lemma 3.6).
- **Root cause:** Theorem 5.3 itself uses zero Choice once given a surjection $b : \eta^+ \twoheadrightarrow Y$ onto a set $Y \subseteq \mathcal{E}_\eta$ with $j \upharpoonright V_\eta \in j(Y)$ (yielding the pure-$\mathrm{ZF}(j)$ consequence $\mathcal{E}_\eta \not\le^* \eta^+$). All AC in Mohammd Section 5 sits inside Lemmas 5.1 and 5.2, and both collapse in pure $\mathrm{ZF}(j)$:
  1. **Lemma 5.1 vs. Wellordered Collection:** Lemma 5.1 uses $\eta^+$-AC to pick an $\eta^+$-indexed family of $< \eta'$-sized subsets covering $[\eta^+]^\omega$. Applying Wellordered Collection (Goldberg 2021 Corollary 2.22) at a limit cardinal $\rho > \eta^+$ only returns a covering set $\tau$ with $\operatorname{scott}(\tau) < \rho$, which is strictly weaker than the trivial family $\tau_0 = [\eta^+]^{<\eta'} \subseteq V_{\eta^+ + 1}$ whose Scott rank is already $\le \eta^+ + 2 < \rho$.
  2. **Lemma 5.2 ($|V_{\eta+1}| = \eta^+$) is outright refuted in $\mathrm{ZF}(j)$:** Even a surjection $V_{\eta+1} \le^* \eta^+$ would well-order $\mathcal{P}(\lambda)$ (contradicting Kunen 1971), contradict Goldberg (`arXiv:2006.01084` Theorem 4.19, and `arXiv:2201.11557` Theorem 8.3 where $\theta_{\eta+2}$ is a strong limit cardinal $> \eta^{++}$ whenever $\eta$ sits above a rank-reflecting $\kappa \ge \lambda$), and contradict $\aleph(V_{\eta+1}) = \eta^+$ (Goldberg `arXiv:2106.05916` Theorem 3.13, Lemma 3.5, and fn. 11, and the proof of Lemma 8.1 in `arXiv:2201.11557`, which rules out even an injection $\eta^+ \hookrightarrow V_{\eta+1}$).
  3. **Ultrafilter encoding fails twice:** Although $k \upharpoonright \eta^+$ for $k \in \mathcal{E}_{\eta^+}$ is determined via Gödel pairing by an $\eta$-sequence $\langle D_\alpha(k) \mid \alpha < \eta \rangle \in \beta(\eta)^\eta$ of ordinal ultrafilters on $\eta$, Goldberg's Lemma 3.6 requires a $(0, \infty)$-supercompact cardinal $\rho_0 \le \epsilon$, whereas `ZF(j)` cannot place the definable cardinal $\rho_0$ below $\kappa_0 = \operatorname{crit}(j)$ to well-order $\kappa_0$-complete ultrafilters. Even if $\beta_{\kappa_0}(\eta)$ were well-orderable, the sequence space $\beta_{\kappa_0}(\eta)^\eta$ contains all principal ultrafilters and therefore surjects onto $\mathcal{P}(\eta)$, which is non-well-orderable in $\mathrm{ZF}(j)$.
- **Fix / Rule:** Treat Mohammd Theorem 3.10 and choice-free Theorem 5.3 ($\mathcal{E}_\eta \not\le^* \eta^+$) as positive structural theorems of `ZF(j)`, and do not attempt to build $(j, \eta^+)$-small sets in `ZF(j)` via Wellordered Collection or ordinal-ultrafilter sequences.

### M9. Porting Woodin Theorem 1.3 or Goldberg–Blue (2026) Theorem 3.6 into pure `ZF(j)`
- **What fails:** Trying to extract a pure-$\mathrm{ZF}(j)$ contradiction from Woodin's conditional refutation (`Goldberg_2026_CoverExact_slides.pdf` Theorem 1.3: $\mathrm{ZF} + \text{HOD Conjecture} + \text{proper class of extendibles} \implies \neg \text{Reinhardt}$) or from Blue and Goldberg's ZFC theorem that no cover exacting cardinal exists above an extendible cardinal (Theorem 3.6).
- **Root cause:** Four independent proof-level obstructions block any adaptation to `ZF(j)`:
  1. **Cofinal strongly inaccessibles above $\lambda$:** Woodin's homogeneous class forcing $\mathbb{Q}$ (Aguilera–Bagaria–Lücke `arXiv:2411.11568` Theorem 6.6, Goldberg `arXiv:2006.01084` Theorems 6.14 and 6.18) requires a cofinal sequence of strongly inaccessible cardinals $\kappa_{\beta+1}$. Pure $\mathrm{ZF}(j)$ cannot prove even one strongly inaccessible cardinal $\delta > \lambda$, because Goldberg–Schlutzenberg (`arXiv:2006.01103` Corollary 6.4) showed an inaccessible $\delta > \lambda$ yields $(V_\delta, V_{\delta+1}) \models \mathrm{ZF}_2 + \text{Reinhardt}$, strictly stronger than $\mathrm{ZF}(j)$ (and even a weakly Mahlo above $\lambda$ is open, Goldberg `arXiv:2106.05916` Question 5.2).
  2. **Extendibility vs. almost extendibility:** Preserving an extendible or supercompact $\delta_0$ through $\mathbb{Q}$ requires embeddings $i : V_{\bar{\gamma}+\omega} \to V_{\gamma+\omega}$ with $\operatorname{crit}(i) = \bar{\delta}_0$ (to fix $G \upharpoonright \bar{\delta}_0$ pointwise), and Usuba's Löwenheim–Skolem weakening still forces $\operatorname{crit}(\pi) > \alpha$. Almost extendible cardinals above $\lambda$ from `ZF(j)` have uncontrolled critical points below $\lambda$ and cannot play either role.
  3. **Open HOD Conjecture:** Even with a proper class of extendibles, Woodin Theorem 1.3 assumes the open HOD Conjecture (rank Berkeley alone is not known to refute it without a proper class of supercompacts).
  4. **ZFC set-ground $N = \mathrm{HCD}$ and Skolem clubs:** Goldberg–Blue Theorem 3.6 passes through Theorems 3.7 and 3.8 proving $N = \mathrm{HCD} = \mathrm{HCD}_\kappa$ is a ZFC set-ground of $V$ (which is impossible in `ZF(j)` since $V = N[G]$ would force $V \models \mathrm{ZFC}$) and uses Kueker/Skolem clubs in $P_{\gamma^+}(V_\alpha)$ (Proposition 3.4, Theorem 3.7) plus small-forcing covering (Corollary 3.9). In pure $\mathrm{ZF}$, the choiceless parent notion ($V_\gamma$-coarsely Berkeley, Definition 2.7) is consistent relative to a Berkeley cardinal (Theorem 2.8).
- **Fix / Rule:** Do not attempt to replace extendibles in Woodin Theorem 1.3 or Goldberg–Blue Theorem 3.6 with almost extendibles from `ZF(j)`. If exploring Berkeley-style choiceless variants, track Goldberg–Blue Problem 5.1 (homogeneously Berkeley cardinals in $\mathrm{ZF}$) instead.

---

## 2. Prove2Me Platform Formalization Bugs We Caught

Always audit every target theorem and all of its imported definitions BEFORE investing proof effort!

### F1. Missing `[Nonempty M]` in original `KunenZF` theorems (`PEmpty` vacuous satisfaction)
- **Affected Prove2Me theorems:**
  - `KunenZF.nontrivial_moves_ordinal` (`36b8ebf2-eb1f-4f04-8667-9af15b50b1f8`, Disproved)
  - `KunenZF.suzuki_no_definable_reinhardt` (`7f8c16fc-bf14-440b-9b76-fe80c1beaeac`, Disproved)
  - `KunenZF.kunen_inconsistency_zfc` (`a5398c4b-52b3-4e6c-b06c-06227a565995`, Disproved)
  - `KunenZF.kunen_inconsistency_zf` (`1deb2a22-5489-4f56-ac2d-a981c1ae996f`, Disproved via Erwan Lefebvre's `PEmpty` submission `7e785ccf-171e-4004-9ec6-7bc8369fac9b`)
- **Root cause:** `SFormula.close` and `SFormulaJ.closeJ` wrap every formula in `Formula.iAlls (Fin (varBound φ + 1))`. Because `varBound φ + 1 ≥ 1`, even existential axioms like `closeJ nontrivFormula` and `close infinity` have an outer universal quantifier over `Fin (N + 1) → M`, which holds vacuously when `M = PEmpty`! Thus `PEmpty` models `reinhardtTheory` and `zfcReinhardtTheory`.
- **Fix:** Always require `[Nonempty M]` in every semantic non-existence theorem (this is why all our proved theorems carry `_nonempty`). Note that `KunenZF.kunen_inconsistency_zf` showing `Disproved` on the website is purely a `PEmpty` artifact, while the real open problem requires `[Nonempty M]`.

### F2. `Bagaria.kunen_no_segment_embedding` (`1e0fe656-d6c1-40bb-b8b8-ceb998307ce4`) and `Bagaria.*` suite
- **What went wrong:** `Bagaria.kunen_no_segment_embedding` claims no nontrivial elementary self-embedding of a two-step rank segment $V_{\lambda+2}$, but it is literally false as stated. Moreover, the surrounding `Bagaria` Berkeley-cardinal definitions admit trivial vacuous witnesses.
- **Root cause:** First, `Bagaria.Universe.rank` is only constrained on ordinals and left unconstrained on non-ordinals, permitting a counterexample built on `ZFSet` with pushed ranks and an elementary shift on $(\omega^\omega \cdot \omega + 2, <)$. Second, `SatisfiesZF` omits the Axiom of Choice, so the intended ZFC theorem fails anyway (by Schlutzenberg `2006.01077`). Third, the `Bagaria` definitions allow `berkeley 0` and `clubBerkeley 1` to hold vacuously.
- **Fix:** Audited and skipped. Do not build on `Bagaria.Universe`.

### F3. `OmegaLogic` suite (`Def_OmegaLogic_Provability.UniversallyBaire` + quantifier-scope bugs)
- **Affected Prove2Me theorems:**
  - `OmegaLogic.omega_conjecture` (`23858964-2d3d-43db-8525-f19ffbe7529d`)
  - `OmegaLogic.omega_soundness` (`1c8e0aed-e608-4768-9b13-2b015f3e006f`)
  - `OmegaLogic.soundness_iff_satisfiable_imp_consistent` (`735f1541-5a2e-4229-bd3c-3f70ac20ba62`)
  - `OmegaLogic.completeness_iff_consistent_imp_satisfiable` (`e69fb4f4-d8cf-4fc0-afdb-71be759c96bd`)
- **Root cause 1 (`UniversallyBaire` bug in `cb6b7da1-f7ed-40b9-a91b-b9531275f9b1`):** `UniversallyBaire A` is defined for `A : Set (ℕ → ℕ)` as `∀ (K : Type u) [CompactSpace K] [T2Space K] (f : K → ℕ → ℕ), Continuous f → BaireMeasurableSet (f ⁻¹' A)`. Unlike Cantor space $2^\omega$ or locally compact $\mathbb{R}$, every compact subset $C$ of Baire space $\omega^\omega$ (`ℕ → ℕ`) is nowhere dense (bounded coordinatewise by some $g \in \omega^\omega$). Therefore ANY set $A \subseteq \omega^\omega$ with countable compact intersections satisfies Lean's `UniversallyBaire A` (because $f(K)$ is compact, $A \cap f(K)$ is countable, and $f^{-1}(A) = \bigcup_{y \in A \cap f(K)} f^{-1}(\{y\})$ is a countable union of closed sets, hence Baire-measurable, which we verified directly in Lean).
  - Under $\mathrm{ZFC} + \text{ProperClassWoodin} + \mathrm{CH}$ (consistent relative to $\mathrm{ZFC} + \text{ProperClassWoodin}$ via small $\sigma$-closed collapse $\mathrm{Coll}(\omega_1, 2^{\aleph_0})$), a length-$\omega_1$ transfinite recursion enumerating all CTMs $\langle M_\alpha \mid \alpha < \omega_1 \rangle$ and all bounding functions $\langle g_\alpha \mid \alpha < \omega_1 \rangle$ picks at each stage $\alpha$ an $M_\alpha$-generic $\omega$-sequence of Cohen reals $\vec{c}$ avoiding $\bigcup_{\beta < \alpha} K_{g_\beta}$ and prior points, selects $S_\alpha \subseteq \omega$ outside the countable model $M_\alpha[\vec{c}]$, puts $\{c_n \mid n \in S_\alpha\}$ into $A$, and puts $\{c_n \mid n \notin S_\alpha\}$ into a disjoint set $B$. The resulting set $A$ satisfies `UniversallyBaire A` while NO CTM is `StronglyClosed M A`, making `OmegaProvable ∅ ⊥` vacuously true and `OmegaValid ∅ ⊥` false (`B = ULift Bool`, `α = 0`).
  - **Consequence:** Neither `OmegaLogic.omega_soundness` nor `OmegaLogic.omega_conjecture` can be proved in Lean from the current definitions! (Conversely, turning this into a ZFC-only Lean disproof without CH hits a wall when $\mathfrak{b} > \aleph_1$, since every subset of $\omega^\omega$ with countable compact intersections must then be countable.)
- **Root cause 2 (Quantifier scope in `soundness_iff` / `completeness_iff`):** `(T : Set Sent)` is placed outside the `↔` instead of quantified inside both sides. At `T = ∅`, `OmegaSatisfiable ∅` is trivially true (`B = ULift Bool`, `α = 0`), so `completeness_iff ∅` collapses to asserting unconditional $\Omega$-completeness (`∀ φ, ∅ ⊨_Ω φ → ∅ ⊢_Ω φ`) in ZFC with zero large-cardinal assumptions!
- **Fix:** If we ever formalize $\Omega$-logic soundness, publish a fixed `UniversallyBaire` using Cantor space `ℕ → Bool` (or `ℝ`, or arbitrary topological spaces) and move `∀ T` inside both sides of Facts 3.4 and 3.9.

---

## 3. Our Own Proof-Attempt Mistakes and Fixes

### P1. Naive `max(S)` + strong cardinal induction for Erdős–Hajnal $\omega$-Jónsson functions
- **What went wrong:** First attempted to prove `LefebvreVariations.omega_jonsson_function_exists` by taking $\max(S)$ / $\sup(S)$ and applying strong induction on cardinals.
- **Root cause:** Fails completely at singular limit cardinals such as $\aleph_\omega$ on sparse subsets $A = \bigcup_{n < \omega} [\aleph_{2n+1}, \aleph_{2n+1} + \aleph_{2n})$, where $|A| = \aleph_\omega$ yet $|A \cap \alpha| < |\alpha|$ for every $\alpha \in A$.
- **Fix:** Switched to `initPart` + `TailEqv` equivalence classes on `ℕ ↪o κ` + `packFun` + descending-chain diagonalization (`Sol_LefebvreVariations_omega_jonsson_function_exists.lean`, 479 lines, accepted first try).

### P2. `Set.Iio c.ord` universe-bump (`Type (u + 1)`) trap
- **What went wrong:** Tried to transfer `κ : Type u` to `Set.Iio (Cardinal.mk κ).ord` to get an initial-ordinal well-ordering.
- **Root cause:** `Ordinal.{u}` lives in `Type (u + 1)`, so `Set.Iio c.ord : Type (u + 1)` does not share the universe `u` of `κ : Type u`.
- **Fix:** Use `Cardinal.exists_ord_eq κ` and `linearOrderOfSTO` to equip `κ : Type u` directly with an initial-ordinal well-ordering in the same universe `u`, and use `Ordinal.card_typein` to prove `#(Set.Iio α) < #κ`.

### P3. Countable Choice trap when constructing $\eta \rightharpoonup \eta \times \eta$ without Hessenberg's theorem
- **What went wrong:** In proving Goldberg (2021) Corollary 2.16 without Choice, a naive $\omega$-recursion choosing an arbitrary surjection $g_n : (\beta_{n+1} \setminus \beta_n) \rightharpoonup \beta_n \times \beta_n$ at each step $n \in \omega$ cannot collect $\langle g_n \mid n \in \omega \rangle$ into a single set in pure $\mathrm{ZF}$ without Countable Choice.
- **Root cause:** `ax_collJ` only supplies a superset containing witnesses, and without a canonical functional specification selecting a unique $g_n$ for each $n$, taking $\bigcup_{n \in \omega} g_n$ loses single-valuedness across distinct witnesses for the same $n$.
- **Fix:** Make every step 100% canonical (`CanonStep e0 one β β' g`) by collapsing $A_\beta = (\{0\} \times \beta) \cup (\{1\} \times (\beta \times \beta))$ under explicit lexicographic order via `pwo_rank_collapse` and `rankFun_uniq`. Since $(\beta', g)$ is provably unique (`canonStep_uniq`), `ax_collJ` + `ax_sepJ` + `ax_union` glue the canonical bijections over pairwise disjoint intervals $[\beta_n, \beta_{n+1})$ with zero Choice.

---

## 4. Lean 4 / Mathlib (`0df444a36`) & Workflow Pitfalls

### L1. Heartbeat timeouts (`200000`) in large first-order proofs
- **What went wrong:** `ulam_main` in `Sol_KunenZF_ulam_stationary_split_succ.lean` exceeded Lean's default 200,000 heartbeat limit when combining matrix extraction and row selection in one monolithic proof block.
- **Fix:** Split complex semantic proofs into clean intermediate helper lemmas (`ulam_find_unbounded_row` + `ulam_main`). Never bump `maxHeartbeats` to paper over an unfactored proof unless unavoidable.

### L2. Dependent motive mismatch when rewriting inside `dif_pos`
- **What went wrong:** In `packFun`, rewriting `hinit` before `hchoose` inside `dif_pos hex` caused a dependent motive error on the proof argument `hex`.
- **Fix:** Always rewrite `hchoose` (`Classical.choose_spec`) before rewriting terms that appear in the decidable condition of `dif_pos`.

### L3. Mathlib `0df444a36` deprecations, linters, and `simp only` gotchas
- **Pitfalls hit:**
  - `letI` / `haveI` inside `Prop`-returning lemmas triggers `linter.style.haveILetI` (use `let` / `have`).
  - `Cardinal.ord_eq` is deprecated (use `Cardinal.exists_ord_eq`).
  - `Set.Infinite.diff` and `Set.diff_subset` are deprecated (use `Set.Infinite.sdiff` and `Set.sdiff_subset`).
  - Missing `(2 : ℕ) ≠ 3` inside `simp only` left residual goal branches in `Sol_KunenZF_ulam_stationary_split_succ.lean`.
  - Unused theorem hypotheses (like `hcof` in `_cof_omega`) trigger unused-variable warnings (silence explicitly with `let _ := hcof`).
  - `BaireMeasurableSet` of closed singletons in `K` without a `MeasurableSpace K` instance: use `(isClosed_singleton.preimage hf).isOpen_compl.baireMeasurableSet.of_compl` instead of `.measurableSet.baireMeasurableSet`.
  - Calling `r_isPowerset _ (by omega : (1 : ℕ) ≠ 1007) ⟨by omega, by omega⟩` inside `simp only` leaves implicit variable indices as metavariables so `omega` fails (pass explicit `(p := 1) (x := 0)`).
  - Breaking a multi-argument rewrite call across lines inside `simpa [...]` can trigger a Lean parser error when indentation aligns with or falls left of the lemma name (extract `have h0 := ...` and `rw [...]` cleanly instead).
  - Placing `SafeJ` / `r_*` helper lemmas inside a section with `include hM` silently adds `hM` to their signatures and triggers `linter.unusedSectionVars` (mark them with `omit [setLangJ.Structure M] hM in` or `omit hM in`).
  - When generalizing `SafeVar` to `BandVar B n := n < B ∨ 1000 ≤ n` for a parameterized formula wrapper (`recF stepF`), any assignment-agreement hypothesis passed to `realize_congr_freeVar` must cover `∀ r, BandVar B r → v r = vP r`, not just `r < B`, because embedded library subformulas bind variables `≥ 1000`.
  - Using `rcases ... with h | rfl` or `subst hβeq` when an equality has a fresh variable on the left (`ξ = η` or `β = γ`) replaces the outer variable (`η` or `γ`) instead of the inner one (use `rcases ... with h | heq; rw [heq] at ...` instead).
  - Stacking multiple complex local `let` formula definitions and large `simp [and_assoc]` calls inside a single 1,000+ line lemma causes `whnf` heartbeat timeouts (`200000`). Promote complex helper formulas (`isASpecF`, `isESpecF`, `canonStepF`, `isDxSpecF`, `isWxSpecF`) to top-level `private noncomputable def`s with standalone `BandJ`/`SafeJ` and realization lemmas using explicit `Function.update_of_ne` lists.
  - When pushing a `Function.update`-built assignment `env` across `ax_elem`, `(jApp ∘ env) k` simplifies via `Function.comp_apply` (not `Function.comp`) once outer `Function.update`s are stripped.
  - When filtering a `ax_collJ` superset via `ax_sepJ` using an extra parameter variable (e.g. `250 ↦ w` or `250 ↦ θ`), prove a tight `BandJ B φ` (`B ≤ 250`) rather than only `SafeJ φ` (`BandJ 500`) so `bandJ_not_mem` immediately yields `(250 : ℕ) ∉ φ.freeVarFinset`.

### L4. Disk space, secret hygiene, and Prove2Me verification queue
- **Pitfalls:**
  - Root `/` is ~95% full, so ALL Lean caches, papers, and repos MUST stay under `/hdd/prove2me` (13 TB free). Never touch `/hdd/pvnp`.
  - NEVER commit `credentials.json`, API keys, `p2m-env`, `.lake/`, or copyrighted PDFs into this public Git repository, and never leak private mission IDs, private share links, or anonymous URLs into public notes.
  - Every Prove2Me solution file MUST declare `theorem solution` at top level (never wrapped in `namespace KunenZF`), even when the target theorem lives inside a namespace.
  - Prove2Me's verification queue can take 10–25 minutes in `PENDING` before transitioning to `SKETCH_ACCEPTED` / `ACCEPTED`. Never resubmit a queued `submission_id`, and always poll the existing submission until terminal status.
