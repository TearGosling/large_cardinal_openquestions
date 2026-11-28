import Mathlib.ModelTheory.Semantics
import Definitions.Def_CH_SetTheoryLanguage
import Definitions.Def_KunenZF_language
import Definitions.Def_KunenZF_theory
import Definitions.Def_KunenZF_stationary
import Definitions.Def_KunenZF_critical

universe u

open FirstOrder FirstOrder.Language

namespace KunenZF

theorem reinhardt_critical_seq_measurable {M : Type u} [setLangJ.Structure M] [Nonempty M]
    (hM : M ⊨ reinhardtTheory) :
    let _ : ContinuumHypothesis.setLang.Structure M := incl.reduct M
    ∃ w seq κ₀ lam : M,
      IsCritSeqJ w seq κ₀ lam ∧
      MemZ κ₀ (jApp κ₀) ∧
      (∀ v x : M, IsVAtZ v κ₀ → MemZ x v → jApp x = x) ∧
      (∀ n s y₁ y₂ : M, MemZ n w → IsSuccZ s n →
        PairInZ seq n y₁ → PairInZ seq s y₂ → MemZ y₁ y₂) ∧
      (∀ n y : M, MemZ n w → PairInZ seq n y →
        IsRegularCardZ y ∧ IsInaccessibleZ y ∧ IsMeasurableZ y) ∧
      IsCardZ lam ∧
      IsCofOmegaZ lam ∧
      jApp lam = lam ∧
      (∀ α : M, IsOrdZ α → MemZ κ₀ α → jApp α = α → SubZ lam α) := by
  sorry

end KunenZF
