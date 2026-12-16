import Mathlib.ModelTheory.Semantics
import Definitions.Def_CH_SetTheoryLanguage
import Definitions.Def_KunenZF_language
import Definitions.Def_KunenZF_theory
import Definitions.Def_KunenZF_stationary
import Definitions.Def_KunenZF_critical

/-!
# Ultrafilters, `ν`-complete ultrafilter spaces `β_ν(X)`, and well-orderability in `ZF`

Defines proper ultrafilters `IsUltrafilterZ`, `ν`-complete ultrafilters `IsCompleteUfZ`,
the ultrafilter sets `β(X)` (`IsBetaZ`) and `β_ν(X)` (`IsBetaCompleteZ`), and
well-orderability `IsWellOrderableZ` semantically on any `ContinuumHypothesis.setLang`-structure `M`.

Used for Goldberg (2021b, `arXiv:2107.13119`) Lemma 2.1 and downstream choiceless
ultrafilter / Ketonen-order theorems in pure `ZF(j)`.
-/

universe u

namespace KunenZF

open FirstOrder FirstOrder.Language

section UltrafiltersZF

variable {M : Type u} [ContinuumHypothesis.setLang.Structure M]

/-- `U` is a proper ultrafilter on the set `X` in `M`:
- every member of `U` is a subset of `X`,
- `∅ ∉ U` and `X ∈ U`,
- `U` is upward closed in `𝒫(X)`,
- `U` is closed under binary intersections, and
- for every `A ⊆ X`, either `A ∈ U` or `X \ A ∈ U`. -/
def IsUltrafilterZ (U X : M) : Prop :=
  (∀ A : M, MemZ A U → SubZ A X) ∧
  (∀ e : M, IsEmpZ e → ¬ MemZ e U) ∧
  MemZ X U ∧
  (∀ A B : M, MemZ A U → SubZ A B → SubZ B X → MemZ B U) ∧
  (∀ A B C : M, MemZ A U → MemZ B U →
    (∀ z : M, MemZ z C ↔ MemZ z A ∧ MemZ z B) → MemZ C U) ∧
  (∀ A B : M, SubZ A X → (∀ z : M, MemZ z B ↔ MemZ z X ∧ ¬ MemZ z A) →
    MemZ A U ∨ MemZ B U)

/-- `U` is a `ν`-complete ultrafilter on `X` in `M`: `ν` is an ordinal, `U` is a proper
ultrafilter on `X`, and every `γ`-indexed family `F : γ → U` with `γ ∈ ν` has its
intersection inside `U`. -/
def IsCompleteUfZ (U ν X : M) : Prop :=
  IsOrdZ ν ∧
  IsUltrafilterZ U X ∧
  ∀ γ F D : M, MemZ γ ν → IsFunZ F γ U →
    (∀ ξ : M, MemZ ξ D ↔ MemZ ξ X ∧ ∀ i A : M, MemZ i γ → PairInZ F i A → MemZ ξ A) →
    MemZ D U

/-- `B` is the set `β(X)` of all proper ultrafilters on `X` in `M`. -/
def IsBetaZ (B X : M) : Prop :=
  ∀ U : M, MemZ U B ↔ IsUltrafilterZ U X

/-- `B` is the set `β_ν(X)` of all `ν`-complete ultrafilters on `X` in `M`. -/
def IsBetaCompleteZ (B ν X : M) : Prop :=
  IsOrdZ ν ∧ ∀ U : M, MemZ U B ↔ IsCompleteUfZ U ν X

/-- `X` is well-orderable in `M`: there exists an ordinal `α` receiving an injection from `X`. -/
def IsWellOrderableZ (X : M) : Prop :=
  ∃ α : M, IsOrdZ α ∧ InjectsZ X α

end UltrafiltersZF

end KunenZF
