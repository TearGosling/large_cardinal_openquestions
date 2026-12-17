import Mathlib.ModelTheory.Semantics
import Definitions.Def_CH_SetTheoryLanguage
import Definitions.Def_KunenZF_language
import Definitions.Def_KunenZF_theory
import Definitions.Def_KunenZF_stationary
import Definitions.Def_KunenZF_critical
import Definitions.Def_KunenZF_periodicity

universe u

open FirstOrder FirstOrder.Language

namespace KunenZF

/-- Goldberg-Schlutzenberg (2020, `arXiv:2006.01103`, Theorem 3.10) and Goldberg (2020,
`arXiv:2006.01084`, Corollaries 3.11-3.12, Theorem 3.13, Lemma 4.4, and Theorem 4.2) in pure
`ZF(j)`: for every infinite `j`-fixed even ordinal `ε`, `j ↾ V_ε` is cofinal for flat-coded
families `(j(a) | j(b))` and `j ↾ V_{ε + 1}` equals the canonical extension `(j ↾ V_ε)^+`.
Moreover, whenever `ε > crit(j)`, there are no generators in `(θ_{ε + 2}, θ_{ε + 3})` (every
ordinal `< j(δ)` for `δ < θ_{ε + 3}` lies in `ran(j(g))` for some `g : α → δ` with `α < θ_{ε + 2}`),
and the interval `(θ_{ε + 2}, θ_{ε + 3})` contains strictly fewer than `crit(j)` regular cardinals. -/
theorem reinhardt_even_odd_periodicity {M : Type u} [setLangJ.Structure M] [Nonempty M]
    (hM : M ⊨ reinhardtTheory) :
    let _ : ContinuumHypothesis.setLang.Structure M := incl.reduct M
    ∀ ε v v₁ : M,
      IsEvenOrdZ ε →
      (∃ w : M, IsOmegaZ w ∧ (MemZ w ε ∨ w = ε)) →
      jApp ε = ε →
      IsVAtZ v ε →
      (∃ s₁ : M, IsSuccZ s₁ ε ∧ IsVAtZ v₁ s₁) →
      (∀ c : M, MemZ c v → ∃ a b : M, MemZ a v ∧ MemZ b v ∧ InFlatFamZ (jApp a) (jApp b) c) ∧
      (∀ X c : M, MemZ X v₁ →
        (MemZ c (jApp X) ↔
          ∃ a b : M, MemZ a v ∧ MemZ b v ∧
            (∀ d : M, InFlatFamZ a b d → MemZ d X) ∧
            InFlatFamZ (jApp a) (jApp b) c)) ∧
      (∀ κ₀ s₁ s₂ v₂ θ₂ θ₃ : M,
        IsCritPointJ κ₀ → MemZ κ₀ ε →
        IsSuccZ s₁ ε → IsSuccZ s₂ s₁ → IsVAtZ v₂ s₂ →
        IsThetaZ θ₂ v₁ → IsThetaZ θ₃ v₂ →
        (∀ δ ν : M, MemZ δ θ₃ → MemZ ν (jApp δ) →
          ∃ α β g : M, MemZ α θ₂ ∧ MemZ β (jApp α) ∧ IsFunZ g α δ ∧ PairInZ (jApp g) β ν) ∧
        (∃ R τ : M,
          (∀ δ : M, MemZ δ R ↔ MemZ θ₂ δ ∧ MemZ δ θ₃ ∧ IsRegularCardZ δ) ∧
          MemZ τ κ₀ ∧ InjectsZ R τ)) := by
  sorry

end KunenZF
