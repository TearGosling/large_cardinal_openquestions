# Definitions

Canonical reference for every Lean 4 definition we rely on, its exact file location, its Prove2Me ID, and its English-to-Lean faithfulness audit. Keep this file synchronized whenever any new definition is published so our formal statements never drift silently from the intended mathematics.

Pinned environment across all files:
- **Lean toolchain:** `leanprover/lean4:v4.33.1`
- **Mathlib revision:** `0df444a360eaa60ab8c11dca51a86af692955474`
- **Lean options:** `autoImplicit = false`

---

## 1. Pure Language of Set Theory (`{∈}`) and `ZF` / `ZFC`

- **Files:** `lean/Definitions/Def_CH_SetTheoryLanguage.lean` (122 lines), `lean/Definitions/Def_CH_ZFC.lean` (108 lines)
- **Namespace:** `ContinuumHypothesis`

Key symbols:
- `setLang : FirstOrder.Language.{0, 0}`: no function symbols (`Empty`), one binary relation symbol `SetRel.mem : SetRel 2`.
- `SFormula := setLang.BoundedFormula ℕ 0`: first-order formulas of `{∈}` with free variables named by natural numbers `ℕ`.
- `SFormula.all x φ`, `SFormula.ex x φ`: bind named variable `x` via `Formula.iAlls Unit` / `Formula.iExs Unit`.
- `SFormula.varBound φ := φ.freeVarFinset.sup id`, `SFormula.close φ`: universal closure `∀ x₀ … x_N, φ` over `Fin (varBound φ + 1)`.
- Reserved bound variables in `Def_CH_SetTheoryLanguage`: `1000..1021` (for `subset`, `isEmpty`, `isSucc`, `isInductive`, `isOmega`, `isPowerset`, `isSingleton`, `isDoubleton`, `isPair`, `pairIn`, `isInjection`, `injects`, `isBijection`, `equinum`, `isFiniteSet`).
- `ZF : setLang.Theory := close '' ZFAxioms`: Extensionality, Foundation, Pairing, Union, Power Set, Infinity, Separation schema (with parameters), Replacement schema (with parameters).
- `acSentence : setLang.Sentence := close choice`: every set of nonempty pairwise disjoint sets has a choice set.
- `ZFC : setLang.Theory := ZF ∪ {acSentence}`.

**Faithfulness check:** Standard first-order Zermelo–Fraenkel set theory. Note that `close φ` always prefixes `∀` over `Fin (varBound φ + 1)` (at least 1 universal quantifier, since `varBound φ + 1 ≥ 1`). Consequently, the empty structure `PEmpty` vacuously satisfies `ZF` and `ZFC`. Every semantic theorem must include `[Nonempty M]`.

---

## 2. Expanded Language `{∈, j}` and `ZF(j)` / Reinhardt Theories

- **Files:** `lean/Definitions/Def_KunenZF_language.lean` (78 lines), `lean/Definitions/Def_KunenZF_theory.lean` (74 lines)
- **Prove2Me IDs:**
  - `KunenZF_language`: `b77522fa-6c73-4580-b96e-4ac158e9e19c`
  - `KunenZF_theory`: `129130b5-f5fa-44b8-ac66-50836ece718f`
- **Namespace:** `KunenZF`

Key symbols:
- `setLangJ : FirstOrder.Language.{0, 0}`: one unary function symbol `JFun.j : JFun 1`, same binary relation `ContinuumHypothesis.SetRel.mem`.
- `SFormulaJ := setLangJ.BoundedFormula ℕ 0`: formulas in `{∈, j}` with free variables in `ℕ`.
- `incl : ContinuumHypothesis.setLang →ᴸ setLangJ`: language inclusion embedding pure `{∈}`-formulas into `{∈, j}`.
- `jTerm (v : ℕ) : setLangJ.Term ℕ`: the term `j(v)`.
- Reserved bound variables in `Def_KunenZF_language`: `1040..1042` (`subsetJ`, `isTransitiveJ`, `isOrdinalJ`).
- `IsSeparationJ`, `IsCollectionJ`: Separation and Collection schemas for ALL `{∈, j}`-formulas (with parameters).
- `ZFj : setLangJ.Theory`: `incl.onTheory ZF`, plus universal closures of `IsSeparationJ` and `IsCollectionJ`.
- `ElemSchema : setLangJ.Theory`: universal closures of `incl.onBoundedFormula φ ⇔ (incl.onBoundedFormula φ).subst jTerm` for every pure `{∈}`-formula `φ : ContinuumHypothesis.SFormula`.
- `nontrivFormula : SFormulaJ`: `∃ x₀, j(x₀) ≠ x₀`.
- `fixesOrdinalsFormula : SFormulaJ`: `∀ x₀, isOrdinalJ 0 → j(x₀) = x₀`.
- `defByFormula (δ : ContinuumHypothesis.SFormula)`: sentence asserting `∃ p̄, ∀ x₀ x₁, j(x₀) = x₁ ↔ δ(x₀, x₁, p̄)`.
- `reinhardtTheory := ZFj ∪ ElemSchema ∪ {closeJ nontrivFormula}`: the canonical formalization of `ZF(j) + "j : V → V is nontrivial elementary"`.
- `zfcReinhardtTheory := reinhardtTheory ∪ {incl.onSentence acSentence}`: the ZFC version refuted by Kunen (1971).
- `reinhardtDefinableTheory δ := reinhardtTheory ∪ {defByFormula δ}`: the parameter-definable case refuted by Suzuki (1999).

**Faithfulness check:** Matches the standard metamathematical formulation of Hamkins–Kirmayer–Perlmutter (2012) and Schlutzenberg (2020/2024):
1. Elementarity is restricted to pure `{∈}`-formulas (requiring elementarity for $j$-formulas would trivially refute $j$ by applying it to $j(\kappa) > \kappa$).
2. Separation and Collection range over ALL `{∈, j}`-formulas (amenability of $j$, without which even ZFC admits Wholeness Axiom models).
3. **Critical guard:** `closeJ nontrivFormula` binds `Fin (varBoundJ nontrivFormula + 1) = Fin 1` universally around `exJ 0 (j(0) ≠ 0)`. Over `PEmpty`, a universal quantifier over `Fin 1 → PEmpty` is vacuously true! Therefore, the mathematically intended open question MUST ALWAYS carry `[Nonempty M]`:
   ```lean
   theorem kunen_inconsistency_zf_nonempty {M : Type u} [setLangJ.Structure M] [Nonempty M] :
       ¬ (M ⊨ reinhardtTheory)
   ```

---

## 3. Gödel Operations and Cofinal Gödel-Preserving Embeddings

- **File:** `lean/Definitions/Def_KunenZF_godel.lean` (115 lines)
- **Prove2Me ID:** `KunenZF_godel` (`81b88528-726c-56cf-bfc0-7edb85b5624e`, authored and published by us)
- **Namespace:** `KunenZF`

Key symbols (semantic predicates on any `{M : Type u} [setLangJ.Structure M]`):
- `MemRelM a b`: semantic membership `a ∈_M b`.
- `IsSingM`, `IsDblM`, `IsPairM`: singleton, unordered pair, Kuratowski ordered pair.
- The 12 Gödel set operations:
  1. `IsDblM` (`{a, b}`)
  2. `IsUnionM` (`⋃ x`)
  3. `IsDiffM` (`x \ y`)
  4. `IsProdM` (`x × y`)
  5. `IsDomM` (`dom(x)`)
  6. `IsMemGraphM` (`{⟨a, b⟩ ∈ x × x | a ∈ b}`)
  7. `IsEqGraphM` (`{⟨a, a⟩ | a ∈ x}`)
  8. `IsSwapM` (`{⟨b, a⟩ | ⟨a, b⟩ ∈ x}`)
  9. `IsPullM` (`{⟨⟨a, b⟩, c⟩ | ⟨a, ⟨b, c⟩⟩ ∈ x}`)
  10. `IsPushM` (`{⟨a, ⟨b, c⟩⟩ | ⟨⟨a, b⟩, c⟩ ∈ x}`)
  11. `IsShiftM` (`{⟨b, ⟨a, c⟩⟩ | ⟨a, ⟨b, c⟩⟩ ∈ x}`)
  12. `IsInnerShiftM` (`{⟨d, ⟨b, ⟨a, c⟩⟩⟩ | ⟨d, ⟨a, ⟨b, c⟩⟩⟩ ∈ x}`)
- `IsGodelCofinalEmb (k : M → M)`: structure asserting `pres_mem` (`x ∈ y ↔ k x ∈ k y`), `cofinal` (`∀ y, ∃ x, y ∈ k x`), and preservation of all 12 Gödel operations.

**Faithfulness check:** Strictly faithful to Gaifman (1974) and Jech/Kunin's finite basis for $\Delta_0$-definable sets. All 12 operations are pure first-order predicates over `∈`, allowing elementarity of any definable map `k` to be expressed as a single first-order formula inside `M`.

---

## 4. Ordinals, Hartogs Successors, Clubs, and Stationary Partitions

- **File:** `lean/Definitions/Def_KunenZF_stationary.lean` (129 lines)
- **Prove2Me ID:** `KunenZF_stationary` (`af5aaad3-6ae2-4083-846e-719668343d0f`, authored and published by us)
- **Namespace:** `KunenZF`

Key symbols (semantic predicates on any `{M : Type u} [ContinuumHypothesis.setLang.Structure M]`):
- Basic layer: `MemZ`, `SubZ`, `IsEmpZ`, `IsSuccZ`, `IsIndZ`, `IsOmegaZ`, `IsSingZ`, `IsDblZ`, `IsPairZ`, `PairInZ`, `IsUnionZ`, `IsTransZ`, `IsOrdZ`.
- Functions and cardinality: `IsFunZ`, `IsInjZ`, `InjectsZ`, `IsCardZ` (initial ordinal), `IsHartogsZ μ lam` (`μ = lam⁺`, least ordinal not injecting into `lam`).
- Cofinality and stationary sets:
  - `HasCfGtZ μ lam`: every function `g : lam → μ` in `M` is bounded below `μ` (`cf(μ) > lam`).
  - `IsClubZ E μ`: unbounded in `μ` and closed under nonempty suprema `< μ`.
  - `IsStationaryZ A μ`: `A ⊆ μ` meeting every club `E ⊆ μ` in `M`.
  - `IsCofOmegaZ β`: `β` is nonempty and admits a cofinal map `f : ω → β` in `M`.
  - `IsStatPartitionZ S κ μ`: `S` is a `κ`-indexed family of pairwise disjoint stationary subsets of `μ` partitioning `{β ∈ μ | IsCofOmegaZ β}`.

**Faithfulness check:** Every predicate is expressed directly on an arbitrary first-order `{∈}`-structure `M` without assuming well-foundedness of `M` externally. Reusable for both ZFC proofs (Ulam / Woodin–Kunen) and choiceless `ZF(j)` stationary-set arguments (such as Goldberg's club-filter completeness and Mohammd's eventually dominating functions).

---

## 5. Critical Sequences, Choiceless Strong Inaccessibility, and Normal Measures (`KunenZF_critical`)

- **File:** `lean/Definitions/Def_KunenZF_critical.lean` (123 lines)
- **Prove2Me ID:** `KunenZF_critical` (`b075f362-9098-4f9f-8a36-ebe58aeeaad8`, `PUBLISHED`, authored and published by us)
- **Namespace:** `KunenZF`

Key symbols on any `[ContinuumHypothesis.setLang.Structure M]`:
- Cumulative hierarchy: `IsPowZ p x` ($p = \mathcal{P}(x)$), `IsVSeqZ s α` ($s = \langle V_\gamma \mid \gamma \le \alpha \rangle$), `IsVAtZ v α` ($v = V_\alpha$).
- Regularity: `IsRegularCardZ κ`: `IsCardZ κ`, `∃ w, IsOmegaZ w ∧ SubZ w κ`, and `∀ α, MemZ α κ → HasCfGtZ κ α`.
- Choiceless strong inaccessibility: `IsInaccessibleZ κ`: `IsOrdZ κ`, `∃ w, IsOmegaZ w ∧ MemZ w κ`, and for every `α ∈ κ`, `v = V_α`, and function `f : v → κ`, there exists `γ ∈ κ` bounding `ran(f)`. Matches Goldberg–Schlutzenberg (`arXiv:2006.01103`, p. 2 and footnotes 4–5) and Schlutzenberg (`arXiv:2002.01215`, Section 1.1, p. 3) exactly. Under AC this coincides with standard strong inaccessibility, and in pure `ZF` it is the right strong closure condition without assuming `V_α` is well-orderable.
- Normal measures and measurability: `IsNormalMeasureZ U κ` (nonprincipal `κ`-complete normal ultrafilter on an uncountable ordinal `κ`, with all ten clauses including `κ`-completeness and diagonal-intersection closure stated directly in terms of `IsFunZ` and `PairInZ`) and `IsMeasurableZ κ := ∃ U, IsNormalMeasureZ U κ`.

Key symbols on any `[setLangJ.Structure M]`:
- `jApp (a : M) : M`: semantic application `Structure.funMap JFun.j ![a]`.
- `IsCritPointJ κ`: `IsOrdZ κ ∧ jApp κ ≠ κ ∧ ∀ β, MemZ β κ → jApp β = β`.
- `IsCritSeqJ w seq κ₀ lam`: `IsOmegaZ w`, `IsCritPointJ κ₀`, `IsFunZ seq w lam`, `seq(∅) = κ₀`, `seq(n + 1) = jApp (seq n)`, and `lam = ⋃_{n ∈ ω} seq(n)`.

**Faithfulness check:** Every predicate is first-order expressible over `∈` (for the `LargeCardinalsZF` section) or over `{∈, j}` (for `CriticalSeqJ`), requires zero Choice, and aligns verbatim with the primary choiceless large cardinal literature.

---

## 5b. Ultrafilters, `ν`-Complete Ultrafilter Spaces `β_ν(X)`, and Well-Orderability (`KunenZF_ultrafilter`)

- **File:** `lean/Definitions/Def_KunenZF_ultrafilter.lean` (69 lines)
- **Status:** Compiled locally, published privately on Prove2Me, and mirrored in `lean/Definitions/`
- **Namespace:** `KunenZF`

Key symbols on any `[ContinuumHypothesis.setLang.Structure M]`:
- `IsUltrafilterZ U X`: `U` is a proper ultrafilter on `X` in `M` (`∀ A ∈ U, A ⊆ X`, `∅ ∉ U`, `X ∈ U`, upward closure in `𝒫(X)`, binary intersection closure, and ultraness `A ∈ U ∨ (X \ A) ∈ U`).
- `IsCompleteUfZ U ν X`: `IsOrdZ ν`, `IsUltrafilterZ U X`, and every `γ`-indexed family `F : γ → U` with `γ ∈ ν` has its intersection inside `U`.
- `IsBetaZ B X`: `∀ U, U ∈ B ↔ IsUltrafilterZ U X` (the set `β(X)` of all proper ultrafilters on `X`).
- `IsBetaCompleteZ B ν X`: `IsOrdZ ν ∧ ∀ U, U ∈ B ↔ IsCompleteUfZ U ν X` (the set `β_ν(X)` of all `ν`-complete ultrafilters on `X`).
- `IsWellOrderableZ X`: `∃ α, IsOrdZ α ∧ InjectsZ X α` (equivalent in `ZF` to carrying a well-ordering relation or bijecting with an ordinal).

**Faithfulness check:** Matches Goldberg (`arXiv:2107.13119`, Section 2, and `arXiv:2106.05916`) verbatim. Note that `IsUltrafilterZ U ∅` is false (so `β(∅) = β_ν(∅) = ∅`), and explicit binary-intersection closure ensures `IsCompleteUfZ U ν X` implies `IsUltrafilterZ U X` uniformly for all ordinals `ν`.

---

## 5c. Linear Iterates at Stage `ω` and Relativized Hartogs Numbers (`KunenZF_iterates`)

- **File:** `lean/Definitions/Def_KunenZF_iterates.lean` (94 lines)
- **Status:** Compiled locally, published privately on Prove2Me, and mirrored in `lean/Definitions/`
- **Namespace:** `KunenZF`

Key symbols on any `[ContinuumHypothesis.setLang.Structure M]`:
- `IsLimOrdZ η`: `η` is a nonempty ordinal closed under von Neumann successors.
- `IsGraphFunZ f A B`: `IsFunZ f A B` and every member of `f` is a Kuratowski ordered pair `⟨a, b⟩` with `a ∈ A` and `b ∈ B`.
- `IsMemHomZ h A B`: `IsGraphFunZ h A B` and `h` preserves both membership and equality on `A` (`x ∈ y ↔ h(x) ∈ h(y)` and `x = y ↔ h(x) = h(y)`).
- `IsLiftAppZ f A B s β`: $B = f^+(A) = \bigcup_{\gamma < \beta} f(A \cap V_\gamma)$ relative to the cumulative hierarchy sequence `s` up to `β` (Schlutzenberg `arXiv:2005.11111`, Definition 1.2).
- `IsIterSeqZ w F f₀ v s β`: `F = ⟨f_n | n ∈ w⟩` is the `ω`-sequence of exact graph functions `v → v` on `v = V_β` with `f_0 = f₀` and `f_{n+1} = f_n^+(f_n)` (`IsLiftAppZ fn fn fnext s β`).
- `IsOmegaIterateZ w F v N I jw`: canonical transitive collapse of the `ω`-th direct limit of `⟨v, F⟩` (`IsTransZ N`, direct-limit `∈`-embeddings `I = ⟨i_{m, ω} : v → N | m ∈ w⟩` covering `N`, compatibility `i_{m+1, ω}(f_m(x)) = i_{m, ω}(x)`, and shift embedding `jw : N → N` satisfying `jw(i_{m, ω}(x)) = i_{m, ω}(f_m(x))`, matching Schlutzenberg `arXiv:2002.01215`, Definition 3.2 and Lemma 3.3 at `α = ω`).
- `IsRelHartogsZ μ lam N`: `μ ∈ N` is an ordinal with no injection `μ ↪ lam` inside `N`, while every `γ ∈ μ` injects into `lam` via some `h ∈ N` (`μ = (lam⁺)^N`).

**Faithfulness check:** Purely semantic `{∈}`-predicates requiring zero Choice and zero internal satisfaction. Because `IsOmegaIterateZ` states direct-limit compatibility and shift commutation directly via `IsMemHomZ` and `PairInZ`, the canonical transitive collapse `(N_ω(β), I, j_ω)` is unique by extensionality of transitive collapses (`trans_iso_eq`), which makes `j`-invariance (`j(N) = N`, `j(j_ω) = j_ω`, `j(i_m) = i_{m+1}`) a direct consequence of elementarity.

---

## 5d. Quine-Rosser Flat Pairing, Even Ordinals, and Lindenbaum Numbers (`KunenZF_periodicity`)

- **File:** `lean/Definitions/Def_KunenZF_periodicity.lean` (77 lines)
- **Status:** Compiled locally, published on Prove2Me, and mirrored in `lean/Definitions/`
- **Namespace:** `KunenZF`

Key symbols on any `[ContinuumHypothesis.setLang.Structure M]`:
- `IsFinOrdZ n`: `n` is an ordinal such that every `m ≤ n` is either empty or a successor (provably equivalent in `ZF` to `MemZ n w` for the von Neumann `ω`, yielding `j(ω) = ω` without `isOmegaF`).
- `IsQRShiftZ a b`, `IsQRF0Z x y`, `IsQRF1Z x y`, `IsFlatPairZ p x y`: the Quine-Rosser shift map `s(n) = n + 1` on finite ordinals and `s(a) = a` otherwise, disjoint tags `f₀(x) = s[x]` and `f₁(x) = s[x] ∪ {∅}`, and flat ordered pair `⌈x, y⌉ = f₀[x] ∪ f₁[y]` (Goldberg-Schlutzenberg `arXiv:2006.01103`, Definition 3.4), a parameter-free bijection `V_α × V_α → V_α` for every infinite ordinal `α ≥ ω`.
- `InFlatSecZ a x y`, `IsFlatSecZ a x s`, `InFlatFamZ a b c`: flat sections `(a)_x = {y | ⌈x, y⌉ ∈ a}` and coded families `(a | b) = {(a)_x | x ∈ b}` (Goldberg-Schlutzenberg `arXiv:2006.01103`, Definition 3.5).
- `IsEvenOrdZ ε`: `ε = η + 2n` for a limit or empty ordinal `η` and finite ordinal `n`, witnessed by a single-valued stepping function `h` on `{k | k ≤ n}` with `h(0) = η`, `h(k + 1) = h(k) + 2`, and `h(n) = ε`.
- `IsPartSurjZ q X β` and `IsThetaZ t X`: partial surjections `q : X ⇀ β` and the Lindenbaum number `Θ(X)` (the least ordinal admitting no partial surjection from `X`, writing `θ_{α + 1} = Θ(V_α)` as in Goldberg `arXiv:2006.01084`, Definition 2.9).

**Faithfulness check:** Every predicate is purely semantic over `{∈}` with zero Choice and zero internal satisfaction, and `IsEvenOrdZ` enforces single-valuedness of `h` on `k ≤ n` so no stray graph pairs can pollute even-ordinal induction.

---

## 6. Frozen Mathematical Conventions for Camp 3b+ (`ZF(j)` Choiceless Work)

Before formalizing further Camp 3 definitions, we fix the remaining conventions we will use inside `M ⊨ reinhardtTheory` (`[Nonempty M]`):

- **Even and odd ordinals:** an ordinal $\alpha$ is even if $\alpha = \eta + 2n$ for $\eta = 0$ or $\eta$ a limit ordinal and $n \in \omega$, and odd otherwise (Goldberg–Schlutzenberg `2006.01103`).
- **Lindenbaum number $\theta_\alpha$:** $\sup\{\eta + 1 \mid \exists \gamma < \alpha,\ V_\gamma \twoheadrightarrow \eta\}$ (Goldberg `2201.11557`).
- **Hartogs number $\aleph(X)$:** least ordinal not injecting into $X$ (matches `IsHartogsZ`).
- **Dependent Choice $\lambda\text{-DC}$:** every tree $T \subseteq {}^{<\lambda} X$ of height $\le \lambda$ has a maximal branch (Schlutzenberg `2006.01077` §1.1).

---

## 7. Audited External Prove2Me Definitions (Do Not Adopt Verbatim)

We audited two external Prove2Me definition families and rejected adopting them as written because of documented mathematical bugs (full proofs in `DEAD_ENDS.md`):

- **`OmegaLogic_Provability.UniversallyBaire` (`cb6b7da1-f7ed-40b9-a91b-b9531275f9b1`):** Uses `∀ (K : Type u) [CompactSpace K] [T2Space K] (f : K → ℕ → ℕ), Continuous f → BaireMeasurableSet (f ⁻¹' A)`. Because Baire space $\omega^\omega$ is nowhere compact, every set $A \subseteq \omega^\omega$ with countable compact intersections satisfies this predicate, refuting both `OmegaLogic.omega_soundness` and `OmegaLogic.omega_conjecture` under $\mathrm{ZFC} + \text{ProperClassWoodin} + \mathrm{CH}$. Any future $\Omega$-logic formalization must fix the codomain to Cantor space `ℕ → Bool` (or `ℝ`), or drop `[CompactSpace K] [T2Space K]`.
- **`Bagaria.Universe` (`1e0fe656-d6c1-40bb-b8b8-ceb998307ce4`):** Leaves `rank` unconstrained on non-ordinals, omits Choice from `SatisfiesZF`, and admits trivial vacuous witnesses for `berkeley 0` and `clubBerkeley 1`.

---

## 8. Variable-Band & Anti-Drift Protocol

To prevent subtle variable-capture bugs in `SFormula` / `SFormulaJ` proofs and semantic drift across sessions:
1. Keep user/parameter variable indices in `0..499`, library reserved bound variables in `1000..1099`, and helper formula bound variables in `2000+` (enforced via `SafeVar n := n < 500 ∨ 1000 ≤ n`).
2. Never edit a published Prove2Me definition in place. If a definition needs fixing, create a clearly versioned replacement and document the flaw in `DEAD_ENDS.md`.
3. Every Lean theorem must end with zero `sorry`, zero warnings, and `#print axioms` equal to `[propext, Classical.choice, Quot.sound]`.
