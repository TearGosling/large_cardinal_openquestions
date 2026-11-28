import Mathlib.ModelTheory.Semantics
import Definitions.Def_CH_SetTheoryLanguage
import Definitions.Def_CH_ZFC
import Definitions.Def_KunenZF_stationary

universe u

open FirstOrder FirstOrder.Language

namespace KunenZF
theorem ulam_stationary_split_succ {M : Type u} [ContinuumHypothesis.setLang.Structure M]
    [Nonempty M] (hM : M ⊨ ContinuumHypothesis.ZFC)
    (w lam κ : M) (hw : IsOmegaZ w)
    (hlam : IsCardZ lam) (hinf : SubZ w lam)
    (hκ_ord : IsOrdZ κ) (hκ_ne : ∃ z : M, MemZ z κ) (hκ_le : SubZ κ lam) :
    ∃ μ S : M, IsHartogsZ μ lam ∧ HasCfGtZ μ lam ∧ IsStatPartitionZ S κ μ := by sorry
end KunenZF
