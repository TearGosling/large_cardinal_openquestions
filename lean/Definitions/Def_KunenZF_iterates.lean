import Mathlib.ModelTheory.Semantics
import Definitions.Def_CH_SetTheoryLanguage
import Definitions.Def_KunenZF_language
import Definitions.Def_KunenZF_theory
import Definitions.Def_KunenZF_stationary
import Definitions.Def_KunenZF_critical

/-!
# Linear iterates of `(V, j)` at stage `ω` in pure `ZF(j)`

Defines limit ordinals `IsLimOrdZ`, exact graph functions `IsGraphFunZ`, injective membership
embeddings `IsMemHomZ`, self-application lifting `IsLiftAppZ` (`f⁺(A) = ⋃_{γ < β} f(A ∩ V_γ)`,
Schlutzenberg `2005.11111` Definition 1.2), finite iterate sequences `IsIterSeqZ`, the canonical
transitive collapse of the `ω`-th linear iterate `IsOmegaIterateZ` (Schlutzenberg `2002.01215`
Definition 3.2 & Lemma 3.3 at `α = ω`), and relativized Hartogs successors `IsRelHartogsZ`
semantically on any `ContinuumHypothesis.setLang`-structure `M`.
-/

universe u

namespace KunenZF

open FirstOrder FirstOrder.Language

section IteratesZF

variable {M : Type u} [ContinuumHypothesis.setLang.Structure M]

/-- `η` is a limit ordinal in `M`: a nonempty ordinal closed under von Neumann successors. -/
def IsLimOrdZ (η : M) : Prop :=
  IsOrdZ η ∧ (∃ z : M, MemZ z η) ∧ ∀ α : M, MemZ α η → ∃ s : M, IsSuccZ s α ∧ MemZ s η

/-- `f` is an exact function graph from `A` into `B` in `M`: `IsFunZ f A B` and every member
of `f` is a Kuratowski ordered pair `⟨a, b⟩` with `a ∈ A` and `b ∈ B`. -/
def IsGraphFunZ (f A B : M) : Prop :=
  IsFunZ f A B ∧ ∀ p : M, MemZ p f → ∃ a b : M, MemZ a A ∧ MemZ b B ∧ IsPairZ p a b

/-- `h` is an exact `∈`-preserving embedding from `A` into `B` in `M`. -/
def IsMemHomZ (h A B : M) : Prop :=
  IsGraphFunZ h A B ∧
  ∀ x y hx hy : M, MemZ x A → MemZ y A → PairInZ h x hx → PairInZ h y hy →
    (MemZ x y ↔ MemZ hx hy) ∧ (x = y ↔ hx = hy)

/-- `B = f⁺(A) = ⋃_{γ < β} f(A ∩ V_γ)` with respect to the cumulative hierarchy sequence `s`
up to the ordinal `β` (Schlutzenberg `2005.11111`, Definition 1.2). -/
def IsLiftAppZ (f A B s β : M) : Prop :=
  ∀ z : M, MemZ z B ↔
    ∃ γ u a b : M, MemZ γ β ∧ PairInZ s γ u ∧
      (∀ t : M, MemZ t a ↔ MemZ t A ∧ MemZ t u) ∧
      PairInZ f a b ∧ MemZ z b

/-- `F = ⟨f_n | n ∈ w⟩` is the `ω`-sequence of finite iterates on `v = V_β` starting at `f₀`
with `f_{n+1} = f_n⁺(f_n)` (Schlutzenberg `2005.11111` Def. 1.2; `2002.01215` Def. 3.2). -/
def IsIterSeqZ (w F f₀ v s β : M) : Prop :=
  IsOmegaZ w ∧
  IsLimOrdZ β ∧
  IsVSeqZ s β ∧
  PairInZ s β v ∧
  (∀ n : M, MemZ n w → ∃ fn : M, PairInZ F n fn ∧ IsGraphFunZ fn v v) ∧
  (∀ n f₁ f₂ : M, MemZ n w → PairInZ F n f₁ → PairInZ F n f₂ → f₁ = f₂) ∧
  (∀ e : M, IsEmpZ e → PairInZ F e f₀) ∧
  (∀ n s_n fn fnext : M, MemZ n w → IsSuccZ s_n n →
    PairInZ F n fn → PairInZ F s_n fnext → IsLiftAppZ fn fn fnext s β)

/-- `(N, I, jw)` is the canonical transitive collapse of the `ω`-th direct limit of `⟨v, F⟩`:
- `N` is transitive,
- `I = ⟨i_{m, ω} : v → N | m ∈ w⟩` is a family of exact `∈`-embeddings covering `N`,
- `i_{m+1, ω}(f_m(x)) = i_{m, ω}(x)` for all `m ∈ w` and `x ∈ v`, and
- `jw : N → N` is the direct-limit embedding satisfying `jw(i_{m, ω}(x)) = i_{m, ω}(f_m(x))`. -/
def IsOmegaIterateZ (w F v N I jw : M) : Prop :=
  IsTransZ N ∧
  (∀ m : M, MemZ m w → ∃ im : M, PairInZ I m im ∧ IsMemHomZ im v N) ∧
  (∀ m i₁ i₂ : M, MemZ m w → PairInZ I m i₁ → PairInZ I m i₂ → i₁ = i₂) ∧
  (∀ y : M, MemZ y N → ∃ m im x : M, MemZ m w ∧ PairInZ I m im ∧ MemZ x v ∧ PairInZ im x y) ∧
  (∀ m sm fm im ism x fx y : M,
    MemZ m w → IsSuccZ sm m → PairInZ F m fm → PairInZ I m im → PairInZ I sm ism →
    MemZ x v → PairInZ fm x fx → PairInZ im x y → PairInZ ism fx y) ∧
  IsMemHomZ jw N N ∧
  (∀ m fm im x fx y z : M,
    MemZ m w → PairInZ F m fm → PairInZ I m im →
    MemZ x v → PairInZ fm x fx → PairInZ im x y → PairInZ im fx z → PairInZ jw y z)

/-- `μ` is the Hartogs successor `(lam⁺)^N` of `lam` relativized to the transitive set `N`:
`μ ∈ N` is an ordinal with no injection `μ ↪ lam` inside `N`, while every `γ ∈ μ` injects
into `lam` via a map inside `N`. -/
def IsRelHartogsZ (μ lam N : M) : Prop :=
  MemZ μ N ∧
  IsOrdZ μ ∧
  (¬ ∃ h : M, MemZ h N ∧ IsInjZ h μ lam) ∧
  (∀ γ : M, MemZ γ μ → ∃ h : M, MemZ h N ∧ IsInjZ h γ lam)

end IteratesZF

end KunenZF
