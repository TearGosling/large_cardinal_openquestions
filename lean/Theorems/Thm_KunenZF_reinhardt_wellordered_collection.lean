import Mathlib.ModelTheory.Semantics
import Definitions.Def_CH_SetTheoryLanguage
import Definitions.Def_KunenZF_language
import Definitions.Def_KunenZF_theory
import Definitions.Def_KunenZF_stationary
import Definitions.Def_KunenZF_critical

universe u

open FirstOrder FirstOrder.Language

namespace KunenZF

/-- Goldberg (2021, `arXiv:2106.05916`, Corollary 2.22 and Theorem 2.24) Wellordered Collection
Lemma in pure `ZF(j)`: in every nonempty model `M ⊨ reinhardtTheory`, for every ordinal `κ`,
there exist an ordinal `η > κ`, `v = V_η`, and `u = V_{η + 1}` such that for every `κ`-indexed
sequence `S` of nonempty sets, there exists a set `σ` meeting every `S(α)` (`α ∈ κ`) that
admits both a partial surjection `v ⇀ σ` (`scott*(σ) ≤ η`) and an injection `σ ↪ u`
(`|σ| ≤ |V_{η + 1}|`). -/
theorem reinhardt_wellordered_collection {M : Type u} [setLangJ.Structure M] [Nonempty M]
    (hM : M ⊨ reinhardtTheory) :
    let _ : ContinuumHypothesis.setLang.Structure M := incl.reduct M
    ∀ κ : M, IsOrdZ κ →
      ∃ η v u : M,
        IsOrdZ η ∧
        MemZ κ η ∧
        IsVAtZ v η ∧
        (∃ sη : M, IsSuccZ sη η ∧ IsVAtZ u sη) ∧
        ∀ S : M,
          (∀ α : M, MemZ α κ → ∃ B : M, PairInZ S α B ∧ ∃ x : M, MemZ x B) →
          (∀ α B₁ B₂ : M, MemZ α κ → PairInZ S α B₁ → PairInZ S α B₂ → B₁ = B₂) →
          ∃ σ : M,
            InjectsZ σ u ∧
            (∃ p : M,
              (∀ x y₁ y₂ : M, MemZ x v → PairInZ p x y₁ → PairInZ p x y₂ → y₁ = y₂) ∧
              (∀ y : M, MemZ y σ → ∃ x : M, MemZ x v ∧ PairInZ p x y)) ∧
            ∀ α B : M, MemZ α κ → PairInZ S α B → ∃ x : M, MemZ x σ ∧ MemZ x B := by
  sorry

end KunenZF
