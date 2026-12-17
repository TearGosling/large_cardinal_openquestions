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

/-- Goldberg (2020, `arXiv:2006.01084`, Theorem 3.32) in pure `ZF(j)` crossing the
`Σ₁-V_{λ + 3}` barrier: in every nonempty model `M ⊨ reinhardtTheory`, for every `j`-fixed even
ordinal `ε > crit(j)`, with `v₁ = V_{ε + 1}` and `θ = θ_{ε + 2} = Θ(V_{ε + 1})`, there is no
`θ`-indexed sequence `F = ⟨f_α | α < θ⟩` of partial surjections `f_α : V_{ε + 1} ⇀ α`.
This fails in `L(V_{λ + 1})[j]` (where `j : V_{λ + 2} → V_{λ + 2}` and even `Σ₀-V_{λ + 3}` hold)
and immediately refutes the Axiom of Choice at `V_{ε + 2}`. -/
theorem reinhardt_no_surjection_seq_even {M : Type u} [setLangJ.Structure M] [Nonempty M]
    (hM : M ⊨ reinhardtTheory) :
    let _ : ContinuumHypothesis.setLang.Structure M := incl.reduct M
    ∀ ε v₁ θ : M,
      IsEvenOrdZ ε →
      (∃ κ₀ : M, IsCritPointJ κ₀ ∧ MemZ κ₀ ε) →
      jApp ε = ε →
      (∃ s₁ : M, IsSuccZ s₁ ε ∧ IsVAtZ v₁ s₁) →
      IsThetaZ θ v₁ →
      ¬ ∃ F : M,
        (∀ α : M, MemZ α θ → ∃ f : M, PairInZ F α f ∧ IsPartSurjZ f v₁ α) ∧
        (∀ α f₁ f₂ : M, MemZ α θ → PairInZ F α f₁ → PairInZ F α f₂ → f₁ = f₂) := by
  sorry

end KunenZF
