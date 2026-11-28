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

## 5. Frozen Mathematical Conventions for Camp 3+ (`ZF(j)` Choiceless Work)

Before formalizing new Camp 3 definitions, we fix the exact definitions we will use inside `M ⊨ reinhardtTheory` (`[Nonempty M]`):

- **Critical point $\mathrm{crit}(j)$:** the unique ordinal $\kappa \in M$ such that $j(\kappa) \ne \kappa$ and $\forall \beta \in \kappa,\ j(\beta) = \beta$ (existence and uniqueness follow from Base Camp 0 + Foundation).
- **Critical sequence $\langle \kappa_n(j) \mid n \in \omega^M \rangle$:** defined inside `M` via $\omega$-recursion using `ZFj` (`IsCollectionJ`/`IsSeparationJ`) by $\kappa_0 = \mathrm{crit}(j)$ and $\kappa_{n+1} = j(\kappa_n)$.
- **Critical supremum $\lambda = \kappa_\omega(j)$:** $\bigcup_{n \in \omega^M} \kappa_n(j)$, the least fixed point of $j$ strictly above $\mathrm{crit}(j)$.
- **Even and odd ordinals:** an ordinal $\alpha$ is even if $\alpha = \eta + 2n$ for $\eta = 0$ or $\eta$ a limit ordinal and $n \in \omega$, and odd otherwise (Goldberg–Schlutzenberg `2006.01103`).
- **Lindenbaum number $\theta_\alpha$:** $\sup\{\eta + 1 \mid \exists \gamma < \alpha,\ V_\gamma \twoheadrightarrow \eta\}$ (Goldberg `2201.11557`).
- **Hartogs number $\aleph(X)$:** least ordinal not injecting into $X$ (matches `IsHartogsZ`).
- **Dependent Choice $\lambda\text{-DC}$:** every tree $T \subseteq {}^{<\lambda} X$ of height $\le \lambda$ has a maximal branch (Schlutzenberg `2006.01077` §1.1).

---

## 6. Audited External Prove2Me Definitions (Do Not Adopt Verbatim)

We audited two external Prove2Me definition families and rejected adopting them as written because of documented mathematical bugs (full proofs in `DEAD_ENDS.md`):

- **`OmegaLogic_Provability.UniversallyBaire` (`cb6b7da1-f7ed-40b9-a91b-b9531275f9b1`):** Uses `∀ (K : Type u) [CompactSpace K] [T2Space K] (f : K → ℕ → ℕ), Continuous f → BaireMeasurableSet (f ⁻¹' A)`. Because Baire space $\omega^\omega$ is nowhere compact, every set $A \subseteq \omega^\omega$ with countable compact intersections satisfies this predicate, refuting both `OmegaLogic.omega_soundness` and `OmegaLogic.omega_conjecture` under $\mathrm{ZFC} + \text{ProperClassWoodin} + \mathrm{CH}$. Any future $\Omega$-logic formalization must fix the codomain to Cantor space `ℕ → Bool` (or `ℝ`), or drop `[CompactSpace K] [T2Space K]`.
- **`Bagaria.Universe` (`1e0fe656-d6c1-40bb-b8b8-ceb998307ce4`):** Leaves `rank` unconstrained on non-ordinals and omits Choice from `SatisfiesZF`, making `Bagaria.kunen_no_segment_embedding` false as formalized.

---

## 7. Variable-Band & Anti-Drift Protocol

To prevent subtle variable-capture bugs in `SFormula` / `SFormulaJ` proofs and semantic drift across sessions:
1. Keep user/parameter variable indices in `0..499`, library reserved bound variables in `1000..1099`, and helper formula bound variables in `2000+` (enforced via `SafeVar n := n < 500 ∨ 1000 ≤ n`).
2. Never edit a published Prove2Me definition in place. If a definition needs fixing, create a clearly versioned replacement and document the flaw in `DEAD_ENDS.md`.
3. Every Lean theorem must end with zero `sorry`, zero warnings, and `#print axioms` equal to `[propext, Classical.choice, Quot.sound]`.
