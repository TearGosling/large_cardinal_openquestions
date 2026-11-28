import Mathlib.ModelTheory.Semantics
import Definitions.Def_CH_SetTheoryLanguage
import Definitions.Def_CH_ZFC

/-!
# Ordinals, Hartogs successors, clubs, and stationary partitions in `{∈}`-structures

Defines standard set-theoretic predicates semantically on any `ContinuumHypothesis.setLang`-structure
`M`: membership, inclusion, ordinals, `ω`, Kuratowski ordered pairs, functions, injections,
cardinals, Hartogs successors `λ⁺`, cofinality bounds `cf(μ) > λ`, closed unbounded (club) sets,
stationary sets, countable cofinality `Cof_ω`, and `κ`-indexed stationary partitions of `Cof_ω(μ)`.
-/

universe u

namespace KunenZF

open FirstOrder FirstOrder.Language

section StationaryZFC

variable {M : Type u} [ContinuumHypothesis.setLang.Structure M]

/-- Membership relation in a `{∈}`-structure `M`. -/
def MemZ (a b : M) : Prop :=
  Structure.RelMap (L := ContinuumHypothesis.setLang) ContinuumHypothesis.SetRel.mem ![a, b]

/-- Inclusion `a ⊆ b` in `M`. -/
def SubZ (a b : M) : Prop :=
  ∀ z : M, MemZ z a → MemZ z b

/-- `e` is the empty set `∅` in `M`. -/
def IsEmpZ (e : M) : Prop :=
  ∀ z : M, ¬ MemZ z e

/-- `s` is the von Neumann successor `a ∪ {a}` in `M`. -/
def IsSuccZ (s a : M) : Prop :=
  ∀ z : M, MemZ z s ↔ MemZ z a ∨ z = a

/-- `w` is an inductive set in `M`. -/
def IsIndZ (w : M) : Prop :=
  (∃ e : M, IsEmpZ e ∧ MemZ e w) ∧ ∀ a : M, MemZ a w → ∃ s : M, IsSuccZ s a ∧ MemZ s w

/-- `w` is `ω`, the least inductive set in `M`. -/
def IsOmegaZ (w : M) : Prop :=
  IsIndZ w ∧ ∀ u : M, IsIndZ u → SubZ w u

/-- `s` is the singleton `{a}` in `M`. -/
def IsSingZ (s a : M) : Prop :=
  ∀ z : M, MemZ z s ↔ z = a

/-- `d` is the unordered pair `{a, b}` in `M`. -/
def IsDblZ (d a b : M) : Prop :=
  ∀ z : M, MemZ z d ↔ z = a ∨ z = b

/-- `p` is the Kuratowski ordered pair `⟨a, b⟩ = {{a}, {a, b}}` in `M`. -/
def IsPairZ (p a b : M) : Prop :=
  ∀ w : M, MemZ w p ↔ IsSingZ w a ∨ IsDblZ w a b

/-- `⟨a, b⟩ ∈ f` in `M`. -/
def PairInZ (f a b : M) : Prop :=
  ∃ p : M, IsPairZ p a b ∧ MemZ p f

/-- `u` is the big union `⋃ x` in `M`. -/
def IsUnionZ (u x : M) : Prop :=
  ∀ z : M, MemZ z u ↔ ∃ y : M, MemZ y x ∧ MemZ z y

/-- `t` is a transitive set in `M`. -/
def IsTransZ (t : M) : Prop :=
  ∀ x : M, MemZ x t → SubZ x t

/-- `α` is a von Neumann ordinal in `M`. -/
def IsOrdZ (α : M) : Prop :=
  IsTransZ α ∧ ∀ β : M, MemZ β α → IsTransZ β

/-- `f` (restricted to `A`) is a function from `A` into `B` in `M`. -/
def IsFunZ (f A B : M) : Prop :=
  (∀ a : M, MemZ a A → ∃ b : M, MemZ b B ∧ PairInZ f a b) ∧
  (∀ a b₁ b₂ : M, MemZ a A → PairInZ f a b₁ → PairInZ f a b₂ → b₁ = b₂)

/-- `f` (restricted to `A`) is an injection from `A` into `B` in `M`. -/
def IsInjZ (f A B : M) : Prop :=
  IsFunZ f A B ∧
  (∀ a₁ a₂ b : M, MemZ a₁ A → MemZ a₂ A → PairInZ f a₁ b → PairInZ f a₂ b → a₁ = a₂)

/-- There exists an injection from `A` into `B` in `M`. -/
def InjectsZ (A B : M) : Prop :=
  ∃ f : M, IsInjZ f A B

/-- `κ` is a cardinal (initial ordinal) in `M`: no smaller ordinal receives an injection from `κ`. -/
def IsCardZ (κ : M) : Prop :=
  IsOrdZ κ ∧ ∀ α : M, MemZ α κ → ¬ InjectsZ κ α

/-- `μ` is the Hartogs successor `λ⁺` of `λ` in `M`: the least ordinal that does not inject into `λ`. -/
def IsHartogsZ (μ lam : M) : Prop :=
  IsOrdZ μ ∧ ¬ InjectsZ μ lam ∧ ∀ β : M, MemZ β μ → InjectsZ β lam

/-- Every function `g : lam → μ` in `M` is bounded below `μ` (`cf(μ) > lam`). -/
def HasCfGtZ (μ lam : M) : Prop :=
  ∀ g : M, IsFunZ g lam μ → ∃ δ : M, MemZ δ μ ∧ ∀ α y : M, MemZ α lam → PairInZ g α y → MemZ y δ

/-- `E` is a closed unbounded (club) subset of `μ` in `M`. -/
def IsClubZ (E μ : M) : Prop :=
  SubZ E μ ∧
  (∀ γ : M, MemZ γ μ → ∃ δ : M, MemZ δ E ∧ MemZ γ δ) ∧
  (∀ x u : M, SubZ x E → (∃ y : M, MemZ y x) → IsUnionZ u x → MemZ u μ → MemZ u E)

/-- `A` is a stationary subset of `μ` in `M`: it meets every club in `μ`. -/
def IsStationaryZ (A μ : M) : Prop :=
  SubZ A μ ∧ ∀ E : M, IsClubZ E μ → ∃ β : M, MemZ β A ∧ MemZ β E

/-- `β` has countable cofinality in `M`: `β` is nonempty and admits a cofinal map `f : ω → β`. -/
def IsCofOmegaZ (β : M) : Prop :=
  (∃ z : M, MemZ z β) ∧
  ∃ w f : M, IsOmegaZ w ∧ IsFunZ f w β ∧
    ∀ ξ : M, MemZ ξ β → ∃ n y : M, MemZ n w ∧ PairInZ f n y ∧ MemZ ξ y

/-- `S` is a `κ`-indexed partition of `Cof_ω(μ)` into pairwise disjoint stationary subsets of `μ`. -/
def IsStatPartitionZ (S κ μ : M) : Prop :=
  (∀ α : M, MemZ α κ → ∃ A : M, PairInZ S α A) ∧
  (∀ α A₁ A₂ : M, MemZ α κ → PairInZ S α A₁ → PairInZ S α A₂ → A₁ = A₂) ∧
  (∀ α A : M, MemZ α κ → PairInZ S α A → IsStationaryZ A μ ∧ ∀ β : M, MemZ β A → IsCofOmegaZ β) ∧
  (∀ α₁ α₂ A₁ A₂ : M, MemZ α₁ κ → MemZ α₂ κ → α₁ ≠ α₂ →
    PairInZ S α₁ A₁ → PairInZ S α₂ A₂ → ∀ β : M, ¬ (MemZ β A₁ ∧ MemZ β A₂)) ∧
  (∀ β : M, MemZ β μ → IsCofOmegaZ β → ∃ α A : M, MemZ α κ ∧ PairInZ S α A ∧ MemZ β A)

end StationaryZFC

end KunenZF
