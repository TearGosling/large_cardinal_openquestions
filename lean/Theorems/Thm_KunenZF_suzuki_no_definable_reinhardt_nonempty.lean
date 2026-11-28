import Mathlib.ModelTheory.Semantics
import Definitions.Def_KunenZF_language
import Definitions.Def_KunenZF_theory
import Definitions.Def_CH_SetTheoryLanguage

universe u

open FirstOrder FirstOrder.Language

namespace KunenZF
theorem suzuki_no_definable_reinhardt_nonempty {M : Type u} [setLangJ.Structure M] [Nonempty M]
    (δ : ContinuumHypothesis.SFormula) :
    ¬ (M ⊨ reinhardtDefinableTheory δ) := by sorry
end KunenZF
