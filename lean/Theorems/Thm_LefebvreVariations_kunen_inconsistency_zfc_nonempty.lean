import Mathlib
import Definitions.Def_KunenZF_language
import Definitions.Def_KunenZF_theory
import Definitions.Def_CH_SetTheoryLanguage

set_option autoImplicit false

universe u

open FirstOrder FirstOrder.Language

namespace LefebvreVariations
theorem kunen_inconsistency_zfc_nonempty {M : Type u} [KunenZF.setLangJ.Structure M] [Nonempty M] :
    ¬ (M ⊨ KunenZF.zfcReinhardtTheory) := by sorry
end LefebvreVariations
