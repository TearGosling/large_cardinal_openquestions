import Mathlib
import Theorems.Thm_LefebvreVariations_omega_jonsson_function_exists

set_option autoImplicit false

universe u

theorem solution (κ : Type u) [Infinite κ]
    (hcof : Ordinal.cof (Cardinal.mk κ).ord = Cardinal.aleph0) :
    ∃ f : Set κ → κ, ∀ A : Set κ, Cardinal.mk A = Cardinal.mk κ → ∀ b : κ,
      ∃ S : Set κ, S ⊆ A ∧ S.Infinite ∧ S.Countable ∧ f S = b := by
  let _ := hcof
  exact LefebvreVariations.omega_jonsson_function_exists κ
