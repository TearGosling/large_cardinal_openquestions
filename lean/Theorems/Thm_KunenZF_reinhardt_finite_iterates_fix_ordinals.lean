import Mathlib.ModelTheory.Semantics
import Definitions.Def_CH_SetTheoryLanguage
import Definitions.Def_KunenZF_language
import Definitions.Def_KunenZF_theory
import Definitions.Def_KunenZF_stationary
import Definitions.Def_KunenZF_critical
import Definitions.Def_KunenZF_iterates

universe u

open FirstOrder FirstOrder.Language

namespace KunenZF

/-- Schlutzenberg (2020, `arXiv:2005.11111`) Lemma 1.3 in pure `ZF(j)`:
unboundedly many `j`-fixed limit ordinals `β` (with `V_β`) exist, and for every `j`-fixed
limit ordinal `β`, the `ω`-sequence `F = ⟨f_n | n ∈ ω⟩` of finite iterates starting at
`f₀ = j ↾ V_β` with `f_{n+1} = f_n⁺(f_n)` consists of exact `∈`-embeddings `V_β → V_β`
satisfying `f_{n+1} = j(f_n)`, preserving fixed points (`f_n(x) = x → f_{n+1}(x) = x`),
and eventually fixing every ordinal `α < β`. -/
theorem reinhardt_finite_iterates_fix_ordinals {M : Type u} [setLangJ.Structure M] [Nonempty M]
    (hM : M ⊨ reinhardtTheory) :
    let _ : ContinuumHypothesis.setLang.Structure M := incl.reduct M
    (∀ α : M, IsOrdZ α → ∃ β s v : M,
      MemZ α β ∧ IsLimOrdZ β ∧ jApp β = β ∧ IsVSeqZ s β ∧ PairInZ s β v) ∧
    ∀ w β s v : M,
      IsOmegaZ w →
      IsLimOrdZ β →
      jApp β = β →
      IsVSeqZ s β →
      PairInZ s β v →
      ∃ f₀ F : M,
        IsIterSeqZ w F f₀ v s β ∧
        (∀ x : M, MemZ x v → PairInZ f₀ x (jApp x)) ∧
        (∀ n fn : M, MemZ n w → PairInZ F n fn → IsMemHomZ fn v v) ∧
        (∀ n s_n fn fnext : M, MemZ n w → IsSuccZ s_n n →
          PairInZ F n fn → PairInZ F s_n fnext → fnext = jApp fn) ∧
        (∀ n s_n fn fnext x : M, MemZ n w → IsSuccZ s_n n →
          PairInZ F n fn → PairInZ F s_n fnext → MemZ x v →
          PairInZ fn x x → PairInZ fnext x x) ∧
        (∀ α : M, MemZ α β → ∃ n fn : M, MemZ n w ∧ PairInZ F n fn ∧ PairInZ fn α α) := by
  sorry

end KunenZF
