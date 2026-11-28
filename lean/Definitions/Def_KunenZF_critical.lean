import Mathlib.ModelTheory.Semantics
import Definitions.Def_CH_SetTheoryLanguage
import Definitions.Def_KunenZF_language
import Definitions.Def_KunenZF_theory
import Definitions.Def_KunenZF_stationary

/-!
# Critical points, critical sequences, choiceless inaccessibility, and normal measures in `ZF(j)`

Defines the von Neumann hierarchy predicates `IsPowZ`, `IsVSeqZ`, `IsVAtZ`, choiceless
regularity `IsRegularCardZ`, choiceless strong inaccessibility `IsInaccessibleZ`
(Goldberg–Schlutzenberg 2020, p. 2; Schlutzenberg 2020, §1.1), and nonprincipal
`κ`-complete normal ultrafilters `IsNormalMeasureZ` / `IsMeasurableZ` semantically on any
`ContinuumHypothesis.setLang`-structure `M`.

On any `KunenZF.setLangJ`-structure `M`, defines `jApp`, `IsCritPointJ`, and `IsCritSeqJ`
for the critical point `κ₀ = crit(j)`, the critical sequence `⟨κ_n | n ∈ ω⟩`, and the
critical supremum `λ = κ_ω(j)`.
-/

universe u

namespace KunenZF

open FirstOrder FirstOrder.Language

section LargeCardinalsZF

variable {M : Type u} [ContinuumHypothesis.setLang.Structure M]

/-- `p` is the power set `𝒫(x)` in `M`. -/
def IsPowZ (p x : M) : Prop :=
  ∀ z : M, MemZ z p ↔ SubZ z x

/-- `s` is a cumulative-hierarchy sequence `⟨V_γ | γ ≤ α⟩` on the ordinal `α` in `M`:
for each `γ ∈ α + 1`, `s(γ) = ⋃_{δ ∈ γ} 𝒫(s(δ))`. -/
def IsVSeqZ (s α : M) : Prop :=
  IsOrdZ α ∧
  ∃ a : M, IsSuccZ a α ∧
    (∀ p : M, MemZ p s → ∃ γ : M, MemZ γ a ∧ ∃ v : M, IsPairZ p γ v) ∧
    (∀ γ : M, MemZ γ a → ∃ v : M, PairInZ s γ v) ∧
    (∀ γ v₁ v₂ : M, PairInZ s γ v₁ → PairInZ s γ v₂ → v₁ = v₂) ∧
    (∀ γ v : M, MemZ γ a → PairInZ s γ v →
      ∀ z : M, MemZ z v ↔ ∃ δ : M, MemZ δ γ ∧ ∃ u : M, PairInZ s δ u ∧ SubZ z u)

/-- `v` is the von Neumann rank `V_α` in `M`. -/
def IsVAtZ (v α : M) : Prop :=
  IsOrdZ α ∧ ∃ s : M, IsVSeqZ s α ∧ PairInZ s α v

/-- `κ` is an infinite regular cardinal in `M`: a cardinal with `ω ⊆ κ` such that
every function `g : α → κ` from a smaller ordinal `α ∈ κ` is bounded below `κ`. -/
def IsRegularCardZ (κ : M) : Prop :=
  IsCardZ κ ∧
  (∃ w : M, IsOmegaZ w ∧ SubZ w κ) ∧
  ∀ α : M, MemZ α κ → HasCfGtZ κ α

/-- `κ` is strongly inaccessible in `M` (choiceless `ZF` definition, Goldberg–Schlutzenberg
2020 p. 2, Schlutzenberg 2020 §1.1): `κ` is an uncountable ordinal (`ω ∈ κ`) such that for
every `α ∈ κ`, every `v = V_α`, and every function `f : v → κ`, the range of `f` is bounded
strictly below `κ`. -/
def IsInaccessibleZ (κ : M) : Prop :=
  IsOrdZ κ ∧
  (∃ w : M, IsOmegaZ w ∧ MemZ w κ) ∧
  ∀ α v f : M, MemZ α κ → IsVAtZ v α → IsFunZ f v κ →
    ∃ γ : M, MemZ γ κ ∧ ∀ x y : M, MemZ x v → PairInZ f x y → MemZ y γ

/-- `U` is a nonprincipal `κ`-complete normal ultrafilter on the uncountable ordinal `κ` in `M`:
- every member of `U` is a subset of `κ`,
- `∅ ∉ U`, `κ ∈ U`, and `{α} ∉ U` for every `α ∈ κ`,
- `U` is upward closed in `𝒫(κ)` and contains `X` or `κ \ X` for every `X ⊆ κ`,
- `U` is closed under intersections of length `γ ∈ κ` (`κ`-complete), and
- `U` is closed under diagonal intersections of length `κ` (normal). -/
def IsNormalMeasureZ (U κ : M) : Prop :=
  IsOrdZ κ ∧
  (∃ w : M, IsOmegaZ w ∧ MemZ w κ) ∧
  (∀ X : M, MemZ X U → SubZ X κ) ∧
  (∀ e : M, IsEmpZ e → ¬ MemZ e U) ∧
  MemZ κ U ∧
  (∀ α s : M, MemZ α κ → IsSingZ s α → ¬ MemZ s U) ∧
  (∀ X Y : M, MemZ X U → SubZ X Y → SubZ Y κ → MemZ Y U) ∧
  (∀ X Y : M, SubZ X κ → (∀ z : M, MemZ z Y ↔ MemZ z κ ∧ ¬ MemZ z X) →
    MemZ X U ∨ MemZ Y U) ∧
  (∀ γ F D : M, MemZ γ κ → IsFunZ F γ U →
    (∀ ξ : M, MemZ ξ D ↔ MemZ ξ κ ∧ ∀ α A : M, MemZ α γ → PairInZ F α A → MemZ ξ A) →
    MemZ D U) ∧
  (∀ F D : M, IsFunZ F κ U →
    (∀ ξ : M, MemZ ξ D ↔ MemZ ξ κ ∧ ∀ α A : M, MemZ α ξ → PairInZ F α A → MemZ ξ A) →
    MemZ D U)

/-- `κ` is measurable in `M`: it carries a nonprincipal `κ`-complete normal ultrafilter. -/
def IsMeasurableZ (κ : M) : Prop :=
  ∃ U : M, IsNormalMeasureZ U κ

end LargeCardinalsZF

section CriticalSeqJ

variable {M : Type u} [setLangJ.Structure M]

/-- Application of the class self-embedding symbol `j` in a `setLangJ`-structure `M`. -/
def jApp (a : M) : M :=
  Structure.funMap (L := setLangJ) JFun.j ![a]

local instance : ContinuumHypothesis.setLang.Structure M := incl.reduct M

/-- `κ` is the critical point `crit(j)` of `j` in `M`: the least ordinal moved by `j`. -/
def IsCritPointJ (κ : M) : Prop :=
  IsOrdZ κ ∧ jApp κ ≠ κ ∧ ∀ β : M, MemZ β κ → jApp β = β

/-- `seq` is the critical sequence `⟨κ_n | n ∈ ω⟩` of `j` starting at `κ₀ = crit(j)` with
supremum `lam = κ_ω(j) = ⋃_{n ∈ ω} κ_n`. -/
def IsCritSeqJ (w seq κ₀ lam : M) : Prop :=
  IsOmegaZ w ∧
  IsCritPointJ κ₀ ∧
  IsFunZ seq w lam ∧
  (∀ e : M, IsEmpZ e → PairInZ seq e κ₀) ∧
  (∀ n s y₁ y₂ : M, MemZ n w → IsSuccZ s n →
    PairInZ seq n y₁ → PairInZ seq s y₂ → y₂ = jApp y₁) ∧
  (∀ z : M, MemZ z lam ↔ ∃ n y : M, MemZ n w ∧ PairInZ seq n y ∧ MemZ z y)

end CriticalSeqJ

end KunenZF
