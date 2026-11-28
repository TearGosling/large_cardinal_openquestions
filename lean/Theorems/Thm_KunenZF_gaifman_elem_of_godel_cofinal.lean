import Mathlib.ModelTheory.Semantics
import Definitions.Def_KunenZF_language
import Definitions.Def_KunenZF_theory
import Definitions.Def_KunenZF_godel
import Definitions.Def_CH_SetTheoryLanguage

universe u

open FirstOrder FirstOrder.Language

namespace KunenZF
theorem gaifman_elem_of_godel_cofinal {M : Type u} [setLangJ.Structure M] [Nonempty M]
    (hM : M ⊨ ZFj) (k : M → M) (hk : IsGodelCofinalEmb k)
    (φ : ContinuumHypothesis.SFormula) (v : ℕ → M) :
    Formula.Realize (incl.onBoundedFormula φ) v ↔
      Formula.Realize (incl.onBoundedFormula φ) (k ∘ v) := by sorry
end KunenZF
