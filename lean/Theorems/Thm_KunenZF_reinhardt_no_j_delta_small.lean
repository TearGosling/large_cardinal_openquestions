import Mathlib.ModelTheory.Semantics
import Definitions.Def_CH_SetTheoryLanguage
import Definitions.Def_KunenZF_language
import Definitions.Def_KunenZF_theory
import Definitions.Def_KunenZF_stationary
import Definitions.Def_KunenZF_critical

universe u

open FirstOrder FirstOrder.Language

namespace KunenZF

/-- Mohammd (2025, `arXiv:2505.00637`) Theorem 3.10 in pure `ZF(j)` (generalized cleanly
to any set `X` of functions on `δ`, simultaneously covering `X ⊆ ℰ_δ` with `j ↾ V_δ ∈ j(X)`
and `X ⊆ ^δ δ` with `j ↾ δ ∈ j(X)`): for any infinite regular cardinal `δ > crit(j)` fixed
by `j`, there is no `(j, δ)`-small set `X`. -/
theorem reinhardt_no_j_delta_small {M : Type u} [setLangJ.Structure M] [Nonempty M]
    (hM : M ⊨ reinhardtTheory) :
    let _ : ContinuumHypothesis.setLang.Structure M := incl.reduct M
    ∀ κ δ X : M,
      IsCritPointJ κ →
      IsRegularCardZ δ →
      MemZ κ δ →
      jApp δ = δ →
      (∀ k : M, MemZ k X → IsFunZ k δ δ) →
      (∃ k₀ : M, MemZ k₀ (jApp X) ∧ ∀ ξ : M, MemZ ξ δ → PairInZ k₀ ξ (jApp ξ)) →
      ¬ ∀ ξ : M, MemZ ξ δ →
          ∃ γ : M, MemZ γ δ ∧ ∀ k y : M, MemZ k X → PairInZ k ξ y → MemZ y γ := by
  sorry

end KunenZF
