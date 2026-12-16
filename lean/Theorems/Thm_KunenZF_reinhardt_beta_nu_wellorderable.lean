import Mathlib.ModelTheory.Semantics
import Definitions.Def_CH_SetTheoryLanguage
import Definitions.Def_KunenZF_language
import Definitions.Def_KunenZF_theory
import Definitions.Def_KunenZF_stationary
import Definitions.Def_KunenZF_critical
import Definitions.Def_KunenZF_ultrafilter

universe u

open FirstOrder FirstOrder.Language

namespace KunenZF

/-- Goldberg (2021b, `arXiv:2107.13119`) Lemma 2.1 in pure `ZF(j)`:
in any nonempty model `M ⊨ reinhardtTheory`, for all sufficiently large cardinals `ν`
and every ordinal `α`, the set `β_ν(α)` of `ν`-complete ultrafilters on `α` exists and
is well-orderable. -/
theorem reinhardt_beta_nu_wellorderable {M : Type u} [setLangJ.Structure M] [Nonempty M]
    (hM : M ⊨ reinhardtTheory) :
    let _ : ContinuumHypothesis.setLang.Structure M := incl.reduct M
    ∃ ν₀ : M, IsCardZ ν₀ ∧
      ∀ ν α : M, IsCardZ ν → (MemZ ν₀ ν ∨ ν₀ = ν) → IsOrdZ α →
        ∃ B : M, IsBetaCompleteZ B ν α ∧ IsWellOrderableZ B := by
  sorry

end KunenZF
