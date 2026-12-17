import Mathlib.ModelTheory.Semantics
import Definitions.Def_CH_SetTheoryLanguage
import Definitions.Def_KunenZF_language
import Definitions.Def_KunenZF_theory
import Definitions.Def_KunenZF_stationary
import Definitions.Def_KunenZF_critical

universe u

open FirstOrder FirstOrder.Language

namespace KunenZF

section PeriodicitySemantics

variable {M : Type u} [ContinuumHypothesis.setLang.Structure M]

/-- `n` is a finite ordinal in `M`: an ordinal such that every `m ≤ n` is either empty or a successor. -/
def IsFinOrdZ (n : M) : Prop :=
  IsOrdZ n ∧ ∀ m : M, (MemZ m n ∨ m = n) → IsEmpZ m ∨ ∃ k : M, IsSuccZ m k

/-- Quine-Rosser shift map `s(a) = b`: `s(n) = n + 1` for finite ordinals `n`, and `s(a) = a` otherwise. -/
def IsQRShiftZ (a b : M) : Prop :=
  (IsFinOrdZ a ∧ IsSuccZ b a) ∨ (¬ IsFinOrdZ a ∧ b = a)

/-- First Quine-Rosser tag `f₀(x) = s[x]` (never contains the empty set). -/
def IsQRF0Z (x y : M) : Prop :=
  ∀ u : M, MemZ u y ↔ ∃ z : M, MemZ z x ∧ IsQRShiftZ z u

/-- Second Quine-Rosser tag `f₁(x) = s[x] ∪ {∅}` (always contains the empty set). -/
def IsQRF1Z (x y : M) : Prop :=
  ∀ u : M, MemZ u y ↔ IsEmpZ u ∨ ∃ z : M, MemZ z x ∧ IsQRShiftZ z u

/-- Quine-Rosser flat ordered pair `p = ⌈x, y⌉ = f₀[x] ∪ f₁[y]` (Goldberg-Schlutzenberg 2020,
Definition 3.4), a parameter-free `Σ₀`-definable bijection `V_α × V_α → V_α` for every infinite `α`. -/
def IsFlatPairZ (p x y : M) : Prop :=
  ∀ u : M, MemZ u p ↔ (∃ a : M, MemZ a x ∧ IsQRF0Z a u) ∨ (∃ b : M, MemZ b y ∧ IsQRF1Z b u)

/-- `y` belongs to the flat section `(a)_x = {y | ⌈x, y⌉ ∈ a}`. -/
def InFlatSecZ (a x y : M) : Prop :=
  ∃ p : M, IsFlatPairZ p x y ∧ MemZ p a

/-- `s` is the flat section `(a)_x = {y | ⌈x, y⌉ ∈ a}` (Goldberg-Schlutzenberg 2020, Definition 3.5). -/
def IsFlatSecZ (a x s : M) : Prop :=
  ∀ y : M, MemZ y s ↔ InFlatSecZ a x y

/-- `c` belongs to the coded family `(a | b) = {(a)_x | x ∈ b}` (Goldberg-Schlutzenberg 2020,
Definition 3.5). -/
def InFlatFamZ (a b c : M) : Prop :=
  ∃ x : M, MemZ x b ∧ IsFlatSecZ a x c

/-- `ε` is an even ordinal in `M`: `ε = η + 2n` for a limit or zero ordinal `η` and finite ordinal `n`. -/
def IsEvenOrdZ (ε : M) : Prop :=
  IsOrdZ ε ∧
  ∃ η n h : M,
    IsOrdZ η ∧
    (IsEmpZ η ∨ ∀ τ : M, MemZ τ η → ∃ t : M, IsSuccZ t τ ∧ MemZ t η) ∧
    IsFinOrdZ n ∧
    (∀ k a₁ a₂ : M, (MemZ k n ∨ k = n) → PairInZ h k a₁ → PairInZ h k a₂ → a₁ = a₂) ∧
    (∀ e : M, IsEmpZ e → PairInZ h e η) ∧
    (∀ k sk a b c : M, MemZ k n → IsSuccZ sk k → PairInZ h k a → IsSuccZ b a → IsSuccZ c b →
      PairInZ h sk c) ∧
    PairInZ h n ε

/-- `q` is a partial surjection from `X` onto `β`: single-valued on `X` and surjective onto `β`. -/
def IsPartSurjZ (q X β : M) : Prop :=
  (∀ x y₁ y₂ : M, MemZ x X → PairInZ q x y₁ → PairInZ q x y₂ → y₁ = y₂) ∧
  (∀ ξ : M, MemZ ξ β → ∃ x : M, MemZ x X ∧ PairInZ q x ξ)

/-- `t` is the Lindenbaum number `Θ(X)` in `M`: the least ordinal admitting no partial surjection
from `X`. In Goldberg's notation (`arXiv:2006.01084`, Definition 2.9), `θ_{α + 1} = Θ(V_α)`. -/
def IsThetaZ (t X : M) : Prop :=
  IsOrdZ t ∧ (¬ ∃ q : M, IsPartSurjZ q X t) ∧ ∀ β : M, MemZ β t → ∃ q : M, IsPartSurjZ q X β

end PeriodicitySemantics

end KunenZF
