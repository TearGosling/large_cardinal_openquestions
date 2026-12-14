import Mathlib.ModelTheory.Semantics
import Definitions.Def_CH_SetTheoryLanguage
import Definitions.Def_KunenZF_language
import Definitions.Def_KunenZF_theory
import Definitions.Def_KunenZF_stationary
import Definitions.Def_KunenZF_critical

universe u

open FirstOrder FirstOrder.Language

namespace KunenZF

theorem reinhardt_proper_class_regular {M : Type u} [setLangJ.Structure M] [Nonempty M]
    (hM : M ⊨ reinhardtTheory) :
    let _ : ContinuumHypothesis.setLang.Structure M := incl.reduct M
    ∀ α : M, IsOrdZ α → ∃ δ : M, IsRegularCardZ δ ∧ MemZ α δ := by
  sorry

end KunenZF
