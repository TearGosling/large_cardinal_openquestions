import Mathlib.ModelTheory.Semantics
import Definitions.Def_KunenZF_language
import Definitions.Def_KunenZF_theory
import Definitions.Def_CH_SetTheoryLanguage
import Theorems.Thm_KunenZF_suzuki_no_definable_reinhardt_nonempty

set_option autoImplicit false

universe u

open FirstOrder FirstOrder.Language

theorem solution {M : Type u} [KunenZF.setLangJ.Structure M] [Nonempty M]
    (δ : ContinuumHypothesis.SFormula) :
    ¬ (M ⊨ KunenZF.reinhardtDefinableTheory δ) :=
  KunenZF.suzuki_no_definable_reinhardt_nonempty δ
