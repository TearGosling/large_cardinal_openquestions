import Mathlib.ModelTheory.Semantics
import Definitions.Def_CH_SetTheoryLanguage
import Definitions.Def_KunenZF_language
import Definitions.Def_KunenZF_theory
import Definitions.Def_KunenZF_stationary
import Definitions.Def_KunenZF_critical

universe u

open FirstOrder FirstOrder.Language

namespace KunenZF

/-- Goldberg (2021, `arXiv:2106.05916`, Theorem 3.3) Club-Filter Completeness in pure `ZF(j)`:
in every nonempty model `M ⊨ reinhardtTheory`, for every ordinal `κ`, there exists an uncountable
ordinal `θ₀ > κ` such that for every uncountable ordinal `δ` with `cf(δ) ≥ θ₀` (in particular,
for every regular cardinal `δ ≥ θ₀`), the closed unbounded filter on `δ` is `κ⁺`-complete
(every `κ`-indexed sequence of sets each containing a club in `δ` has a common club subset `E`). -/
theorem reinhardt_club_filter_complete {M : Type u} [setLangJ.Structure M] [Nonempty M]
    (hM : M ⊨ reinhardtTheory) :
    let _ : ContinuumHypothesis.setLang.Structure M := incl.reduct M
    ∀ κ : M, IsOrdZ κ →
      ∃ θ₀ : M,
        IsOrdZ θ₀ ∧
        MemZ κ θ₀ ∧
        (∃ w : M, IsOmegaZ w ∧ MemZ w θ₀) ∧
        ∀ δ : M,
          IsOrdZ δ →
          (∃ w : M, IsOmegaZ w ∧ MemZ w δ) →
          (∀ α : M, MemZ α θ₀ → HasCfGtZ δ α) →
          ∀ A : M,
            (∀ ξ : M, MemZ ξ κ → ∃ B : M, PairInZ A ξ B ∧ ∃ C : M, IsClubZ C δ ∧ SubZ C B) →
            (∀ ξ B₁ B₂ : M, MemZ ξ κ → PairInZ A ξ B₁ → PairInZ A ξ B₂ → B₁ = B₂) →
            ∃ E : M,
              IsClubZ E δ ∧
              ∀ ξ B : M, MemZ ξ κ → PairInZ A ξ B → SubZ E B := by
  sorry

end KunenZF
