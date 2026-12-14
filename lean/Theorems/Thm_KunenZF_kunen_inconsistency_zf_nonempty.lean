import Mathlib.ModelTheory.Semantics
import Definitions.Def_KunenZF_language
import Definitions.Def_KunenZF_theory

universe u

open FirstOrder FirstOrder.Language

namespace KunenZF

theorem kunen_inconsistency_zf_nonempty {M : Type u} [setLangJ.Structure M] [Nonempty M] :
    ¬ (M ⊨ reinhardtTheory) := by
  sorry

end KunenZF
