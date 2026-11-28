import Mathlib

set_option autoImplicit false

universe u

namespace LefebvreVariations
theorem omega_jonsson_function_exists (κ : Type u) [Infinite κ] :
    ∃ f : Set κ → κ, ∀ A : Set κ, Cardinal.mk A = Cardinal.mk κ → ∀ b : κ,
      ∃ S : Set κ, S ⊆ A ∧ S.Infinite ∧ S.Countable ∧ f S = b := by sorry
end LefebvreVariations
