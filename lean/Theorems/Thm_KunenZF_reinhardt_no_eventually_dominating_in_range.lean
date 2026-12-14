import Mathlib.ModelTheory.Semantics
import Definitions.Def_CH_SetTheoryLanguage
import Definitions.Def_KunenZF_language
import Definitions.Def_KunenZF_theory
import Definitions.Def_KunenZF_stationary
import Definitions.Def_KunenZF_critical

universe u

open FirstOrder FirstOrder.Language

namespace KunenZF

theorem reinhardt_no_eventually_dominating_in_range {M : Type u} [setLangJ.Structure M] [Nonempty M]
    (hM : M ⊨ reinhardtTheory) :
    let _ : ContinuumHypothesis.setLang.Structure M := incl.reduct M
    ∀ κ δ g : M,
      IsCritPointJ κ →
      IsRegularCardZ δ →
      MemZ κ δ →
      jApp δ = δ →
      (∃ f : M, jApp f = g) →
      IsFunZ g δ δ →
      ¬ ∃ α : M, MemZ α δ ∧
        ∀ β y : M, MemZ β δ → (MemZ α β ∨ α = β) → PairInZ g β y →
          (MemZ (jApp β) y ∨ jApp β = y) := by
  sorry

end KunenZF
