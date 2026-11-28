import Mathlib.ModelTheory.Semantics
import Definitions.Def_KunenZF_language
import Definitions.Def_KunenZF_theory
import Definitions.Def_CH_SetTheoryLanguage
import Theorems.Thm_KunenZF_nontrivial_moves_ordinal_nonempty

set_option autoImplicit false

universe u

open FirstOrder FirstOrder.Language

theorem solution {M : Type u} [KunenZF.setLangJ.Structure M] [Nonempty M] :
    ¬ (M ⊨ (KunenZF.reinhardtTheory ∪ {KunenZF.SFormulaJ.closeJ KunenZF.fixesOrdinalsFormula})) :=
  KunenZF.nontrivial_moves_ordinal_nonempty
