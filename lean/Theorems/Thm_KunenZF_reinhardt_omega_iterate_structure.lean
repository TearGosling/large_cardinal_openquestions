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

/-- Schlutzenberg (2020, `arXiv:2002.01215`) satisfaction-free `ω`-th iterate package in pure
`ZF(j)`: Lemma 3.3 at `α = ω` (well-founded transitive collapse `N_ω(β)` with `j(N_ω(β)) = N_ω(β)`
and `j(j_ω) = j_ω`), Lemma 3.4 (eventual fixation of every element of `N_ω(β)` by `j_n ↾ N_ω(β)`),
Theorem 3.7(4)–(5) (`λ` is `N_ω`-Berkeley and `(λ⁺)^{N_ω} < λ⁺`), and Theorem 3.19(2a)–(2b)
(`i_{0ω} ↾ V_α ∈ N_ω(β)` for every `α < λ`, while `i_{0ω} ↾ λ ∉ N_ω(β)` and `j ↾ λ ∉ N_ω(β)`). -/
theorem reinhardt_omega_iterate_structure {M : Type u} [setLangJ.Structure M] [Nonempty M]
    (hM : M ⊨ reinhardtTheory) :
    let _ : ContinuumHypothesis.setLang.Structure M := incl.reduct M
    ∀ w seq κ₀ lam β s v f₀ F : M,
      IsCritSeqJ w seq κ₀ lam →
      IsLimOrdZ β →
      SubZ lam β →
      jApp β = β →
      IsVSeqZ s β →
      PairInZ s β v →
      IsIterSeqZ w F f₀ v s β →
      (∀ x : M, MemZ x v → PairInZ f₀ x (jApp x)) →
      (∀ n s_n fn fnext : M, MemZ n w → IsSuccZ s_n n →
        PairInZ F n fn → PairInZ F s_n fnext → fnext = jApp fn) →
      ∃ N I jw K μ : M,
        IsOmegaIterateZ w F v N I jw ∧
        jApp N = N ∧
        jApp jw = jw ∧
        (∀ m sm im ism : M, MemZ m w → IsSuccZ sm m →
          PairInZ I m im → PairInZ I sm ism → jApp im = ism) ∧
        (∀ n : M, MemZ n w → ∃ kn : M, PairInZ K n kn ∧ IsMemHomZ kn N N) ∧
        (∀ n k₁ k₂ : M, MemZ n w → PairInZ K n k₁ → PairInZ K n k₂ → k₁ = k₂) ∧
        (∀ e k₀ : M, IsEmpZ e → PairInZ K e k₀ → ∀ y : M, MemZ y N → PairInZ k₀ y (jApp y)) ∧
        (∀ n s_n kn knext : M, MemZ n w → IsSuccZ s_n n →
          PairInZ K n kn → PairInZ K s_n knext → knext = jApp kn) ∧
        (∀ n s_n kn κn κnext : M, MemZ n w → IsSuccZ s_n n →
          PairInZ K n kn → PairInZ seq n κn → PairInZ seq s_n κnext →
          (∀ α : M, MemZ α κn → PairInZ kn α α) ∧ PairInZ kn κn κnext) ∧
        (∀ m im x y n kn : M, MemZ m w → PairInZ I m im → MemZ x v → PairInZ im x y →
          MemZ n w → (MemZ m n ∨ m = n) → PairInZ K n kn → PairInZ kn y y) ∧
        (∀ n κn u in_map x : M, MemZ n w → PairInZ seq n κn → PairInZ s κn u →
          PairInZ I n in_map → MemZ x u → PairInZ in_map x x) ∧
        (∀ e i₀ : M, IsEmpZ e → PairInZ I e i₀ → PairInZ i₀ κ₀ lam) ∧
        (∀ α : M, MemZ α lam → PairInZ jw α α) ∧
        (∃ y : M, PairInZ jw lam y ∧ MemZ lam y) ∧
        IsRelHartogsZ μ lam N ∧
        InjectsZ μ lam ∧
        (∀ e i₀ α u : M, IsEmpZ e → PairInZ I e i₀ → MemZ α lam → PairInZ s α u →
          ∃ g : M, MemZ g N ∧ IsFunZ g u N ∧
            ∀ x y : M, MemZ x u → (PairInZ g x y ↔ PairInZ i₀ x y)) ∧
        (∀ e i₀ : M, IsEmpZ e → PairInZ I e i₀ →
          ¬ ∃ g : M, MemZ g N ∧ IsFunZ g lam N ∧
            ∀ ξ y : M, MemZ ξ lam → PairInZ i₀ ξ y → PairInZ g ξ y) ∧
        (¬ ∃ g : M, MemZ g N ∧ IsFunZ g lam N ∧
          ∀ ξ : M, MemZ ξ lam → PairInZ g ξ (jApp ξ)) := by
  sorry

end KunenZF
