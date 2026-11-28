import Mathlib.ModelTheory.Semantics
import Definitions.Def_KunenZF_language
import Definitions.Def_KunenZF_theory
import Definitions.Def_CH_SetTheoryLanguage

universe u

open FirstOrder FirstOrder.Language

namespace KunenZF
theorem nontrivial_moves_ordinal_nonempty {M : Type u} [setLangJ.Structure M] [Nonempty M] :
    ¬ (M ⊨ (reinhardtTheory ∪ {SFormulaJ.closeJ fixesOrdinalsFormula})) := by sorry
end KunenZF
