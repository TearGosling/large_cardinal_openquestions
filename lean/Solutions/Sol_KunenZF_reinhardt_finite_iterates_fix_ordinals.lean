import Mathlib.ModelTheory.Semantics
import Definitions.Def_CH_SetTheoryLanguage
import Definitions.Def_CH_ZFC
import Definitions.Def_KunenZF_language
import Definitions.Def_KunenZF_theory
import Definitions.Def_KunenZF_stationary
import Definitions.Def_KunenZF_critical
import Definitions.Def_KunenZF_iterates

set_option autoImplicit false

universe u

open FirstOrder FirstOrder.Language ContinuumHypothesis ContinuumHypothesis.SFormula
open KunenZF KunenZF.SFormulaJ

namespace SchlutzenbergLemma13Proof

/-! ### Part 1: Variable hygiene, pure `{∈}`-formulas, and realization lemmas -/

private lemma realize_congr_freeVar {L : FirstOrder.Language} {M : Type u} [L.Structure M]
    {α : Type*} [DecidableEq α] {φ : L.Formula α} {v₁ v₂ : α → M}
    (h : ∀ a ∈ φ.freeVarFinset, v₁ a = v₂ a) :
    φ.Realize v₁ ↔ φ.Realize v₂ := by
  have h1 := BoundedFormula.realize_restrictFreeVar (φ := φ) (f := id)
    (v := fun a : φ.freeVarFinset => v₁ a.1) (xs := default) v₁ (fun _ => rfl)
  have h2 := BoundedFormula.realize_restrictFreeVar (φ := φ) (f := id)
    (v := fun a : φ.freeVarFinset => v₁ a.1) (xs := default) v₂ (fun a => h a.1 a.2)
  exact h1.symm.trans h2

private lemma varFinsetLeft_relabel_sumMap_id {L : FirstOrder.Language} {α : Type*}
    [DecidableEq α] {m n : ℕ} (f : Fin m → Fin n) (t : L.Term (α ⊕ Fin m)) :
    (t.relabel (Sum.map id f)).varFinsetLeft = t.varFinsetLeft := by
  induction t with
  | var x => cases x <;> simp [Term.relabel, Term.varFinsetLeft]
  | func g ts ih =>
    simp only [Term.relabel, Term.varFinsetLeft]
    exact Finset.biUnion_congr rfl fun i _ => ih i

private lemma freeVarFinset_castLE {L : FirstOrder.Language} {α : Type*} [DecidableEq α]
    {m n : ℕ} (h : m ≤ n) (φ : L.BoundedFormula α m) :
    (φ.castLE h).freeVarFinset = φ.freeVarFinset := by
  induction φ generalizing n with
  | falsum => rfl
  | equal t₁ t₂ =>
    simp [BoundedFormula.castLE, BoundedFormula.freeVarFinset, varFinsetLeft_relabel_sumMap_id]
  | rel R ts =>
    simp only [BoundedFormula.castLE, BoundedFormula.freeVarFinset, Function.comp_apply]
    exact Finset.biUnion_congr rfl fun i _ => varFinsetLeft_relabel_sumMap_id _ (ts i)
  | imp φ₁ φ₂ ih₁ ih₂ =>
    simp [BoundedFormula.castLE, BoundedFormula.freeVarFinset, ih₁ h, ih₂ h]
  | all φ ih =>
    simp [BoundedFormula.castLE, BoundedFormula.freeVarFinset, ih (Nat.succ_le_succ h)]

private lemma mem_varFinsetLeft_relabelAux {L : FirstOrder.Language} {α β : Type*}
    [DecidableEq α] [DecidableEq β] {k l : ℕ} (g : α → β ⊕ Fin k) (t : L.Term (α ⊕ Fin l))
    {v : β} (hv : v ∈ (t.relabel (BoundedFormula.relabelAux g l)).varFinsetLeft) :
    ∃ a ∈ t.varFinsetLeft, g a = Sum.inl v := by
  induction t with
  | var x =>
    cases x with
    | inl a =>
      simp only [Term.relabel, BoundedFormula.relabelAux, Function.comp_apply, Sum.map_inl] at hv
      cases hga : g a with
      | inl b =>
        rw [hga] at hv
        simp only [Equiv.sumAssoc_apply_inl_inl, Sum.map_inl, id_eq, Term.varFinsetLeft,
          Finset.mem_singleton] at hv
        exact ⟨a, by simp [Term.varFinsetLeft], by rw [hga, hv]⟩
      | inr i =>
        rw [hga] at hv
        simp [Term.varFinsetLeft] at hv
    | inr j =>
      simp [Term.relabel, BoundedFormula.relabelAux, Term.varFinsetLeft] at hv
  | func f ts ih =>
    simp only [Term.relabel, Term.varFinsetLeft, Finset.mem_biUnion, Finset.mem_univ,
      true_and] at hv ⊢
    obtain ⟨i, hi⟩ := hv
    obtain ⟨a, ha, hga⟩ := ih i hi
    exact ⟨a, ⟨i, ha⟩, hga⟩

private lemma mem_freeVarFinset_relabel {L : FirstOrder.Language} {α β : Type*}
    [DecidableEq α] [DecidableEq β] {k n : ℕ} (g : α → β ⊕ Fin k) (φ : L.BoundedFormula α n)
    {v : β} (hv : v ∈ (φ.relabel g).freeVarFinset) :
    ∃ a ∈ φ.freeVarFinset, g a = Sum.inl v := by
  induction φ with
  | falsum => simp [BoundedFormula.relabel, BoundedFormula.mapTermRel] at hv
  | equal t₁ t₂ =>
    simp only [BoundedFormula.relabel, BoundedFormula.mapTermRel, BoundedFormula.freeVarFinset,
      Finset.mem_union] at hv ⊢
    rcases hv with h₁ | h₂
    · obtain ⟨a, ha, hga⟩ := mem_varFinsetLeft_relabelAux g t₁ h₁
      exact ⟨a, Or.inl ha, hga⟩
    · obtain ⟨a, ha, hga⟩ := mem_varFinsetLeft_relabelAux g t₂ h₂
      exact ⟨a, Or.inr ha, hga⟩
  | rel R ts =>
    simp only [BoundedFormula.relabel, BoundedFormula.mapTermRel, BoundedFormula.freeVarFinset,
      Finset.mem_biUnion, Finset.mem_univ, true_and] at hv ⊢
    obtain ⟨i, hi⟩ := hv
    obtain ⟨a, ha, hga⟩ := mem_varFinsetLeft_relabelAux g (ts i) hi
    exact ⟨a, ⟨i, ha⟩, hga⟩
  | imp φ₁ φ₂ ih₁ ih₂ =>
    simp only [BoundedFormula.relabel, BoundedFormula.mapTermRel, BoundedFormula.freeVarFinset,
      Finset.mem_union] at hv ⊢
    rcases hv with h₁ | h₂
    · obtain ⟨a, ha, hga⟩ := ih₁ h₁
      exact ⟨a, Or.inl ha, hga⟩
    · obtain ⟨a, ha, hga⟩ := ih₂ h₂
      exact ⟨a, Or.inr ha, hga⟩
  | all φ ih =>
    simp only [BoundedFormula.relabel, BoundedFormula.mapTermRel, BoundedFormula.freeVarFinset,
      freeVarFinset_castLE] at hv ⊢
    exact ih hv

private lemma freeVarFinset_alls {L : FirstOrder.Language} {α : Type*} [DecidableEq α]
    {n : ℕ} (φ : L.BoundedFormula α n) : φ.alls.freeVarFinset = φ.freeVarFinset := by
  induction n with
  | zero => rfl
  | succ n ih => exact ih φ.all

private lemma freeVarFinset_exs {L : FirstOrder.Language} {α : Type*} [DecidableEq α]
    {n : ℕ} (φ : L.BoundedFormula α n) : φ.exs.freeVarFinset = φ.freeVarFinset := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change (BoundedFormula.exs (∼(∀' ∼φ))).freeVarFinset = φ.freeVarFinset
    rw [ih]; simp

private lemma mem_freeVarFinset_iAlls {L : FirstOrder.Language} {α β : Type*}
    [DecidableEq α] [DecidableEq β] [Finite β] (φ : L.Formula (α ⊕ β))
    {v : α} (hv : v ∈ (Formula.iAlls β φ).freeVarFinset) :
    Sum.inl v ∈ φ.freeVarFinset := by
  simp only [Formula.iAlls, freeVarFinset_alls] at hv
  obtain ⟨a, ha, hga⟩ := mem_freeVarFinset_relabel _ φ hv
  cases a with
  | inl x =>
    simp only [Sum.map_inl, id_eq, Sum.inl.injEq] at hga
    rwa [hga] at ha
  | inr y => simp at hga

private lemma mem_freeVarFinset_iExs {L : FirstOrder.Language} {α β : Type*}
    [DecidableEq α] [DecidableEq β] [Finite β] (φ : L.Formula (α ⊕ β))
    {v : α} (hv : v ∈ (Formula.iExs β φ).freeVarFinset) :
    Sum.inl v ∈ φ.freeVarFinset := by
  simp only [Formula.iExs, freeVarFinset_exs] at hv
  obtain ⟨a, ha, hga⟩ := mem_freeVarFinset_relabel _ φ hv
  cases a with
  | inl x =>
    simp only [Sum.map_inl, id_eq, Sum.inl.injEq] at hga
    rwa [hga] at ha
  | inr y => simp at hga

private lemma mem_freeVarFinset_formula_relabel {L : FirstOrder.Language} {α β : Type*}
    [DecidableEq α] [DecidableEq β] (g : α → β) (φ : L.Formula α)
    {v : β} (hv : v ∈ (Formula.relabel g φ).freeVarFinset) :
    ∃ a ∈ φ.freeVarFinset, g a = v := by
  obtain ⟨a, ha, hga⟩ := mem_freeVarFinset_relabel (Sum.inl ∘ g) φ hv
  exact ⟨a, ha, Sum.inl.inj hga⟩

private lemma mem_varFinsetLeft_onTerm {L L' : FirstOrder.Language} (f : L →ᴸ L')
    {α : Type*} [DecidableEq α] {n : ℕ} (t : L.Term (α ⊕ Fin n))
    {v : α} (hv : v ∈ (f.onTerm t).varFinsetLeft) : v ∈ t.varFinsetLeft := by
  induction t with
  | var x =>
    cases x with
    | inl a => simpa [LHom.onTerm, Term.varFinsetLeft] using hv
    | inr i => simp [LHom.onTerm, Term.varFinsetLeft] at hv
  | func g ts ih =>
    simp only [LHom.onTerm, Term.varFinsetLeft, Finset.mem_biUnion, Finset.mem_univ,
      true_and] at hv ⊢
    obtain ⟨i, hi⟩ := hv
    exact ⟨i, ih i hi⟩

private lemma mem_freeVarFinset_onBoundedFormula {L L' : FirstOrder.Language} (f : L →ᴸ L')
    {α : Type*} [DecidableEq α] {n : ℕ} (φ : L.BoundedFormula α n)
    {v : α} (hv : v ∈ (f.onBoundedFormula φ).freeVarFinset) : v ∈ φ.freeVarFinset := by
  induction φ with
  | falsum => simp [LHom.onBoundedFormula] at hv
  | equal t₁ t₂ =>
    simp only [LHom.onBoundedFormula, Term.bdEqual, BoundedFormula.freeVarFinset,
      Finset.mem_union] at hv ⊢
    rcases hv with h₁ | h₂
    · exact Or.inl (mem_varFinsetLeft_onTerm f t₁ h₁)
    · exact Or.inr (mem_varFinsetLeft_onTerm f t₂ h₂)
  | rel R ts =>
    simp only [LHom.onBoundedFormula, Relations.boundedFormula, BoundedFormula.freeVarFinset,
      Finset.mem_biUnion, Finset.mem_univ, true_and, Function.comp_apply] at hv ⊢
    obtain ⟨i, hi⟩ := hv
    exact ⟨i, mem_varFinsetLeft_onTerm f (ts i) hi⟩
  | imp φ₁ φ₂ ih₁ ih₂ =>
    simp only [LHom.onBoundedFormula, BoundedFormula.freeVarFinset, Finset.mem_union] at hv ⊢
    rcases hv with h₁ | h₂
    · exact Or.inl (ih₁ h₁)
    · exact Or.inr (ih₂ h₂)
  | all φ ih =>
    simp only [LHom.onBoundedFormula, BoundedFormula.freeVarFinset] at hv ⊢
    exact ih hv

private lemma mem_freeVarFinset_all {x : ℕ} {φ : SFormula} {v : ℕ}
    (hv : v ∈ (all x φ).freeVarFinset) : v ∈ φ.freeVarFinset ∧ v ≠ x := by
  have h1 := mem_freeVarFinset_iAlls _ hv
  obtain ⟨a, ha, hga⟩ := mem_freeVarFinset_formula_relabel _ φ h1
  by_cases hax : a = x
  · simp [hax] at hga
  · simp only [hax, ↓reduceIte, Sum.inl.injEq] at hga
    subst hga; exact ⟨ha, hax⟩

private lemma mem_freeVarFinset_ex {x : ℕ} {φ : SFormula} {v : ℕ}
    (hv : v ∈ (ex x φ).freeVarFinset) : v ∈ φ.freeVarFinset ∧ v ≠ x := by
  have h1 := mem_freeVarFinset_iExs _ hv
  obtain ⟨a, ha, hga⟩ := mem_freeVarFinset_formula_relabel _ φ h1
  by_cases hax : a = x
  · simp [hax] at hga
  · simp only [hax, ↓reduceIte, Sum.inl.injEq] at hga
    subst hga; exact ⟨ha, hax⟩

private lemma mem_freeVarFinset_allJ {x : ℕ} {φ : SFormulaJ} {v : ℕ}
    (hv : v ∈ (allJ x φ).freeVarFinset) : v ∈ φ.freeVarFinset ∧ v ≠ x := by
  have h1 := mem_freeVarFinset_iAlls _ hv
  obtain ⟨a, ha, hga⟩ := mem_freeVarFinset_formula_relabel _ φ h1
  by_cases hax : a = x
  · simp [hax] at hga
  · simp only [hax, ↓reduceIte, Sum.inl.injEq] at hga
    subst hga; exact ⟨ha, hax⟩

private lemma mem_freeVarFinset_exJ {x : ℕ} {φ : SFormulaJ} {v : ℕ}
    (hv : v ∈ (exJ x φ).freeVarFinset) : v ∈ φ.freeVarFinset ∧ v ≠ x := by
  have h1 := mem_freeVarFinset_iExs _ hv
  obtain ⟨a, ha, hga⟩ := mem_freeVarFinset_formula_relabel _ φ h1
  by_cases hax : a = x
  · simp [hax] at hga
  · simp only [hax, ↓reduceIte, Sum.inl.injEq] at hga
    subst hga; exact ⟨ha, hax⟩

private lemma mem_freeVarFinset_mem {x y v : ℕ} (hv : v ∈ (mem x y).freeVarFinset) :
    v = x ∨ v = y := by
  simp only [mem, Relations.formula₂, Relations.formula, Relations.boundedFormula,
    BoundedFormula.freeVarFinset, Finset.mem_biUnion, Finset.mem_univ, true_and] at hv
  obtain ⟨⟨i, hi⟩, hmem⟩ := hv
  match i with
  | 0 => simp [Term.relabel, Term.varFinsetLeft] at hmem; exact Or.inl hmem
  | 1 => simp [Term.relabel, Term.varFinsetLeft] at hmem; exact Or.inr hmem
  | _ + 2 => omega

private lemma mem_freeVarFinset_eq {x y v : ℕ} (hv : v ∈ (eq x y).freeVarFinset) :
    v = x ∨ v = y := by
  simp only [eq, Term.equal, Term.bdEqual, Term.relabel, BoundedFormula.freeVarFinset,
    Finset.mem_union, Term.varFinsetLeft, Finset.mem_singleton] at hv
  exact hv

private lemma mem_freeVarFinset_memJ {x y v : ℕ} (hv : v ∈ (memJ x y).freeVarFinset) :
    v = x ∨ v = y := by
  simp only [memJ, Relations.formula₂, Relations.formula, Relations.boundedFormula,
    BoundedFormula.freeVarFinset, Finset.mem_biUnion, Finset.mem_univ, true_and] at hv
  obtain ⟨⟨i, hi⟩, hmem⟩ := hv
  match i with
  | 0 => simp [Term.relabel, Term.varFinsetLeft] at hmem; exact Or.inl hmem
  | 1 => simp [Term.relabel, Term.varFinsetLeft] at hmem; exact Or.inr hmem
  | _ + 2 => omega

private lemma mem_freeVarFinset_eqJ {x y v : ℕ} (hv : v ∈ (eqJ x y).freeVarFinset) :
    v = x ∨ v = y := by
  simp only [eqJ, Term.equal, Term.bdEqual, Term.relabel, BoundedFormula.freeVarFinset,
    Finset.mem_union, Term.varFinsetLeft, Finset.mem_singleton] at hv
  exact hv

private lemma mem_freeVarFinset_jEq {x y v : ℕ}
    (hv : v ∈ (Term.equal (jTerm x) (Term.var y)).freeVarFinset) : v = x ∨ v = y := by
  simp only [jTerm, Term.equal, Term.bdEqual, Term.relabel, BoundedFormula.freeVarFinset,
    Finset.mem_union, Term.varFinsetLeft, Finset.mem_biUnion, Finset.mem_univ, true_and,
    Finset.mem_singleton] at hv
  rcases hv with ⟨_, h⟩ | h
  · exact Or.inl h
  · exact Or.inr h

private lemma mem_freeVarFinset_not {L : FirstOrder.Language} {α : Type*} [DecidableEq α]
    {n : ℕ} {φ : L.BoundedFormula α n} {v : α} (hv : v ∈ (∼φ).freeVarFinset) :
    v ∈ φ.freeVarFinset := by
  simpa [BoundedFormula.not] using hv

private lemma mem_freeVarFinset_inf {L : FirstOrder.Language} {α : Type*} [DecidableEq α]
    {n : ℕ} {φ ψ : L.BoundedFormula α n} {v : α} (hv : v ∈ (φ ⊓ ψ).freeVarFinset) :
    v ∈ φ.freeVarFinset ∨ v ∈ ψ.freeVarFinset := by
  change v ∈ (φ.imp ψ.not).not.freeVarFinset at hv
  simpa [BoundedFormula.not] using hv

private lemma mem_freeVarFinset_sup {L : FirstOrder.Language} {α : Type*} [DecidableEq α]
    {n : ℕ} {φ ψ : L.BoundedFormula α n} {v : α} (hv : v ∈ (φ ⊔ ψ).freeVarFinset) :
    v ∈ φ.freeVarFinset ∨ v ∈ ψ.freeVarFinset := by
  change v ∈ (φ.not.imp ψ).freeVarFinset at hv
  simpa [BoundedFormula.not] using hv

private lemma mem_freeVarFinset_imp {L : FirstOrder.Language} {α : Type*} [DecidableEq α]
    {n : ℕ} {φ ψ : L.BoundedFormula α n} {v : α} (hv : v ∈ (φ ⟹ ψ).freeVarFinset) :
    v ∈ φ.freeVarFinset ∨ v ∈ ψ.freeVarFinset := by
  simpa [BoundedFormula.freeVarFinset] using hv

private lemma mem_freeVarFinset_iff {L : FirstOrder.Language} {α : Type*} [DecidableEq α]
    {n : ℕ} {φ ψ : L.BoundedFormula α n} {v : α} (hv : v ∈ (φ ⇔ ψ).freeVarFinset) :
    v ∈ φ.freeVarFinset ∨ v ∈ ψ.freeVarFinset := by
  rcases mem_freeVarFinset_inf hv with h | h
  · exact mem_freeVarFinset_imp h
  · exact (mem_freeVarFinset_imp h).symm

def BandVar (B n : ℕ) : Prop := n < B ∨ 1000 ≤ n
def Band (B : ℕ) (φ : SFormula) : Prop := ∀ v ∈ φ.freeVarFinset, BandVar B v
def BandJ (B : ℕ) (φ : SFormulaJ) : Prop := ∀ v ∈ φ.freeVarFinset, BandVar B v

abbrev SafeJ (φ : SFormulaJ) : Prop := BandJ 500 φ
abbrev StepSafeJ (φ : SFormulaJ) : Prop := BandJ 100 φ

private lemma bandJ_mono {B₁ B₂ : ℕ} (hle : B₁ ≤ B₂) {φ : SFormulaJ} (h : BandJ B₁ φ) : BandJ B₂ φ :=
  fun v hv => (h v hv).elim (fun h1 => Or.inl (lt_of_lt_of_le h1 hle)) Or.inr

private lemma bandJ_not_mem {B : ℕ} {φ : SFormulaJ} (h : BandJ B φ) {k : ℕ}
    (hk1 : B ≤ k) (hk2 : k < 1000) : k ∉ φ.freeVarFinset := fun hmem => by
  rcases h k hmem with h1 | h2 <;> omega

private lemma band_mem {B x y : ℕ} (hx : BandVar B x) (hy : BandVar B y) : Band B (mem x y) :=
  fun _ hv => (mem_freeVarFinset_mem hv).elim (· ▸ hx) (· ▸ hy)

private lemma band_eq {B x y : ℕ} (hx : BandVar B x) (hy : BandVar B y) : Band B (eq x y) :=
  fun _ hv => (mem_freeVarFinset_eq hv).elim (· ▸ hx) (· ▸ hy)

private lemma band_not {B : ℕ} {φ : SFormula} (h : Band B φ) : Band B (∼φ) :=
  fun _ hv => h _ (mem_freeVarFinset_not hv)

private lemma band_inf {B : ℕ} {φ ψ : SFormula} (h1 : Band B φ) (h2 : Band B ψ) : Band B (φ ⊓ ψ) :=
  fun _ hv => (mem_freeVarFinset_inf hv).elim (h1 _) (h2 _)

private lemma band_sup {B : ℕ} {φ ψ : SFormula} (h1 : Band B φ) (h2 : Band B ψ) : Band B (φ ⊔ ψ) :=
  fun _ hv => (mem_freeVarFinset_sup hv).elim (h1 _) (h2 _)

private lemma band_imp {B : ℕ} {φ ψ : SFormula} (h1 : Band B φ) (h2 : Band B ψ) : Band B (φ ⟹ ψ) :=
  fun _ hv => (mem_freeVarFinset_imp hv).elim (h1 _) (h2 _)

private lemma band_iff {B : ℕ} {φ ψ : SFormula} (h1 : Band B φ) (h2 : Band B ψ) : Band B (φ ⇔ ψ) :=
  fun _ hv => (mem_freeVarFinset_iff hv).elim (h1 _) (h2 _)

private lemma band_all {B x : ℕ} {φ : SFormula} (h : Band B φ) : Band B (all x φ) :=
  fun _ hv => h _ (mem_freeVarFinset_all hv).1

private lemma band_ex {B x : ℕ} {φ : SFormula} (h : Band B φ) : Band B (ex x φ) :=
  fun _ hv => h _ (mem_freeVarFinset_ex hv).1

private lemma bandJ_of_band {B : ℕ} {φ : SFormula} (h : Band B φ) :
    BandJ B (incl.onBoundedFormula φ) :=
  fun v hv => h v (mem_freeVarFinset_onBoundedFormula incl φ hv)

private lemma bandJ_memJ {B x y : ℕ} (hx : BandVar B x) (hy : BandVar B y) : BandJ B (memJ x y) :=
  fun _ hv => (mem_freeVarFinset_memJ hv).elim (· ▸ hx) (· ▸ hy)

private lemma bandJ_eqJ {B x y : ℕ} (hx : BandVar B x) (hy : BandVar B y) : BandJ B (eqJ x y) :=
  fun _ hv => (mem_freeVarFinset_eqJ hv).elim (· ▸ hx) (· ▸ hy)

private lemma bandJ_jEq {B x y : ℕ} (hx : BandVar B x) (hy : BandVar B y) :
    BandJ B (Term.equal (jTerm x) (Term.var y)) :=
  fun _ hv => (mem_freeVarFinset_jEq hv).elim (· ▸ hx) (· ▸ hy)

private lemma bandJ_not {B : ℕ} {φ : SFormulaJ} (h : BandJ B φ) : BandJ B (∼φ) :=
  fun _ hv => h _ (mem_freeVarFinset_not hv)

private lemma bandJ_inf {B : ℕ} {φ ψ : SFormulaJ} (h1 : BandJ B φ) (h2 : BandJ B ψ) :
    BandJ B (φ ⊓ ψ) :=
  fun _ hv => (mem_freeVarFinset_inf hv).elim (h1 _) (h2 _)

private lemma bandJ_sup {B : ℕ} {φ ψ : SFormulaJ} (h1 : BandJ B φ) (h2 : BandJ B ψ) :
    BandJ B (φ ⊔ ψ) :=
  fun _ hv => (mem_freeVarFinset_sup hv).elim (h1 _) (h2 _)

private lemma bandJ_imp {B : ℕ} {φ ψ : SFormulaJ} (h1 : BandJ B φ) (h2 : BandJ B ψ) :
    BandJ B (φ ⟹ ψ) :=
  fun _ hv => (mem_freeVarFinset_imp hv).elim (h1 _) (h2 _)

private lemma bandJ_allJ {B x : ℕ} {φ : SFormulaJ} (h : BandJ B φ) : BandJ B (allJ x φ) :=
  fun _ hv => h _ (mem_freeVarFinset_allJ hv).1

private lemma bandJ_exJ {B x : ℕ} {φ : SFormulaJ} (h : BandJ B φ) : BandJ B (exJ x φ) :=
  fun _ hv => h _ (mem_freeVarFinset_exJ hv).1

private lemma band_subset {B x y : ℕ} (hx : BandVar B x) (hy : BandVar B y) :
    Band B (subset x y) :=
  band_all (band_imp (band_mem (Or.inr (by omega)) hx) (band_mem (Or.inr (by omega)) hy))

private lemma band_isEmpty {B x : ℕ} (hx : BandVar B x) : Band B (isEmpty x) :=
  band_all (band_not (band_mem (Or.inr (by omega)) hx))

private lemma band_isSucc {B s z : ℕ} (hs : BandVar B s) (hz : BandVar B z) :
    Band B (isSucc s z) :=
  band_all (band_iff (band_mem (Or.inr (by omega)) hs)
    (band_sup (band_mem (Or.inr (by omega)) hz) (band_eq (Or.inr (by omega)) hz)))

private lemma band_isInductive {B w : ℕ} (hw : BandVar B w) : Band B (isInductive w) :=
  band_inf
    (band_ex (band_inf (band_isEmpty (Or.inr (by omega))) (band_mem (Or.inr (by omega)) hw)))
    (band_all (band_imp (band_mem (Or.inr (by omega)) hw)
      (band_ex (band_inf (band_isSucc (Or.inr (by omega)) (Or.inr (by omega)))
        (band_mem (Or.inr (by omega)) hw)))))

private lemma band_isPowerset {B p x : ℕ} (hp : BandVar B p) (hx : BandVar B x) :
    Band B (isPowerset p x) :=
  band_all (band_iff (band_mem (Or.inr (by omega)) hp) (band_subset (Or.inr (by omega)) hx))

private lemma band_isSingleton {B t a : ℕ} (ht : BandVar B t) (ha : BandVar B a) :
    Band B (isSingleton t a) :=
  band_all (band_iff (band_mem (Or.inr (by omega)) ht) (band_eq (Or.inr (by omega)) ha))

private lemma band_isDoubleton {B t a b : ℕ} (ht : BandVar B t) (ha : BandVar B a)
    (hb : BandVar B b) : Band B (isDoubleton t a b) :=
  band_all (band_iff (band_mem (Or.inr (by omega)) ht)
    (band_sup (band_eq (Or.inr (by omega)) ha) (band_eq (Or.inr (by omega)) hb)))

private lemma band_isPair {B z a b : ℕ} (hz : BandVar B z) (ha : BandVar B a) (hb : BandVar B b) :
    Band B (isPair z a b) :=
  band_all (band_iff (band_mem (Or.inr (by omega)) hz)
    (band_sup (band_isSingleton (Or.inr (by omega)) ha)
      (band_isDoubleton (Or.inr (by omega)) ha hb)))

private lemma band_pairIn {B f a b : ℕ} (hf : BandVar B f) (ha : BandVar B a) (hb : BandVar B b) :
    Band B (pairIn f a b) :=
  band_ex (band_inf (band_isPair (Or.inr (by omega)) ha hb) (band_mem (Or.inr (by omega)) hf))

noncomputable section PureFormulas

def isTransF (t : ℕ) : SFormula :=
  all 2000 (mem 2000 t ⟹ subset 2000 t)

def isOrdF (α : ℕ) : SFormula :=
  isTransF α ⊓ all 2001 (mem 2001 α ⟹ isTransF 2001)

def isFunF (f A B : ℕ) : SFormula :=
  all 2010 (mem 2010 A ⟹ ex 2011 (mem 2011 B ⊓ pairIn f 2010 2011)) ⊓
  all 2010 (all 2011 (all 2012
    ((mem 2010 A ⊓ pairIn f 2010 2011 ⊓ pairIn f 2010 2012) ⟹ eq 2011 2012)))

def isGraphFunF (f A B : ℕ) : SFormula :=
  isFunF f A B ⊓
  all 2013 (mem 2013 f ⟹ ex 2014 (ex 2015 (mem 2014 A ⊓ mem 2015 B ⊓ isPair 2013 2014 2015)))

def isMemHomF (h A B : ℕ) : SFormula :=
  isGraphFunF h A B ⊓
  all 2016 (all 2017 (all 2018 (all 2019
    ((mem 2016 A ⊓ mem 2017 A ⊓ pairIn h 2016 2018 ⊓ pairIn h 2017 2019) ⟹
      ((mem 2016 2017 ⇔ mem 2018 2019) ⊓ (eq 2016 2017 ⇔ eq 2018 2019))))))

def isVSeqF (s α : ℕ) : SFormula :=
  isOrdF α ⊓
  ex 2020 (isSucc 2020 α ⊓
    all 2021 (mem 2021 s ⟹ ex 2022 (mem 2022 2020 ⊓ ex 2023 (isPair 2021 2022 2023))) ⊓
    all 2022 (mem 2022 2020 ⟹ ex 2023 (pairIn s 2022 2023)) ⊓
    all 2022 (all 2023 (all 2024 ((pairIn s 2022 2023 ⊓ pairIn s 2022 2024) ⟹ eq 2023 2024))) ⊓
    all 2022 (all 2023 ((mem 2022 2020 ⊓ pairIn s 2022 2023) ⟹
      all 2025 (mem 2025 2023 ⇔
        ex 2026 (mem 2026 2022 ⊓ ex 2027 (pairIn s 2026 2027 ⊓ subset 2025 2027))))))

def isVAtF (v α : ℕ) : SFormula :=
  isOrdF α ⊓ ex 2028 (isVSeqF 2028 α ⊓ pairIn 2028 α v)

def isLiftAppF (f A B s β : ℕ) : SFormula :=
  all 2030 (mem 2030 B ⇔
    ex 2031 (ex 2032 (ex 2033 (ex 2034
      (mem 2031 β ⊓ pairIn s 2031 2032 ⊓
        all 2035 (mem 2035 2033 ⇔ (mem 2035 A ⊓ mem 2035 2032)) ⊓
        pairIn f 2033 2034 ⊓ mem 2030 2034)))))

def isFixedPresF (f g v : ℕ) : SFormula :=
  all 2036 ((mem 2036 v ⊓ pairIn f 2036 2036) ⟹ pairIn g 2036 2036)

def allFixedBelowF (w F α : ℕ) : SFormula :=
  all 2037 (mem 2037 α ⟹ ex 2038 (ex 2039 (mem 2038 w ⊓ pairIn F 2038 2039 ⊓ pairIn 2039 2037 2037)))

def isUnionImgF (u w seq : ℕ) : SFormula :=
  all 2040 (mem 2040 u ⇔ ex 2041 (ex 2042 (mem 2041 w ⊓ pairIn seq 2041 2042 ⊓ mem 2040 2042)))

def isInterF (c a b : ℕ) : SFormula :=
  all 2043 (mem 2043 c ⇔ (mem 2043 a ⊓ mem 2043 b))

def isOmegaF (w : ℕ) : SFormula :=
  isInductive w ⊓ all 2044 (isInductive 2044 ⟹ subset w 2044)

end PureFormulas

private lemma band_isTransF {B t : ℕ} (ht : BandVar B t) : Band B (isTransF t) :=
  band_all (band_imp (band_mem (Or.inr (by omega)) ht) (band_subset (Or.inr (by omega)) ht))

private lemma band_isOrdF {B α : ℕ} (hα : BandVar B α) : Band B (isOrdF α) :=
  band_inf (band_isTransF hα)
    (band_all (band_imp (band_mem (Or.inr (by omega)) hα) (band_isTransF (Or.inr (by omega)))))

private lemma band_isFunF {B f A b : ℕ} (hf : BandVar B f) (hA : BandVar B A) (hb : BandVar B b) :
    Band B (isFunF f A b) :=
  band_inf
    (band_all (band_imp (band_mem (Or.inr (by omega)) hA)
      (band_ex (band_inf (band_mem (Or.inr (by omega)) hb)
        (band_pairIn hf (Or.inr (by omega)) (Or.inr (by omega)))))))
    (band_all (band_all (band_all (band_imp
      (band_inf (band_inf (band_mem (Or.inr (by omega)) hA)
        (band_pairIn hf (Or.inr (by omega)) (Or.inr (by omega))))
        (band_pairIn hf (Or.inr (by omega)) (Or.inr (by omega))))
      (band_eq (Or.inr (by omega)) (Or.inr (by omega)))))))

private lemma band_isGraphFunF {B f A b : ℕ} (hf : BandVar B f) (hA : BandVar B A) (hb : BandVar B b) :
    Band B (isGraphFunF f A b) :=
  band_inf (band_isFunF hf hA hb)
    (band_all (band_imp (band_mem (Or.inr (by omega)) hf)
      (band_ex (band_ex (band_inf (band_inf (band_mem (Or.inr (by omega)) hA)
        (band_mem (Or.inr (by omega)) hb))
        (band_isPair (Or.inr (by omega)) (Or.inr (by omega)) (Or.inr (by omega))))))))

private lemma band_isMemHomF {B h A b : ℕ} (hh : BandVar B h) (hA : BandVar B A) (hb : BandVar B b) :
    Band B (isMemHomF h A b) :=
  band_inf (band_isGraphFunF hh hA hb)
    (band_all (band_all (band_all (band_all (band_imp
      (band_inf (band_inf (band_inf (band_mem (Or.inr (by omega)) hA)
        (band_mem (Or.inr (by omega)) hA))
        (band_pairIn hh (Or.inr (by omega)) (Or.inr (by omega))))
        (band_pairIn hh (Or.inr (by omega)) (Or.inr (by omega))))
      (band_inf
        (band_iff (band_mem (Or.inr (by omega)) (Or.inr (by omega)))
          (band_mem (Or.inr (by omega)) (Or.inr (by omega))))
        (band_iff (band_eq (Or.inr (by omega)) (Or.inr (by omega)))
          (band_eq (Or.inr (by omega)) (Or.inr (by omega))))))))))

private lemma band_isVSeqF {B s α : ℕ} (hs : BandVar B s) (hα : BandVar B α) : Band B (isVSeqF s α) :=
  band_inf (band_isOrdF hα)
    (band_ex (band_inf (band_inf (band_inf (band_inf
      (band_isSucc (Or.inr (by omega)) hα)
      (band_all (band_imp (band_mem (Or.inr (by omega)) hs)
        (band_ex (band_inf (band_mem (Or.inr (by omega)) (Or.inr (by omega)))
          (band_ex (band_isPair (Or.inr (by omega)) (Or.inr (by omega)) (Or.inr (by omega)))))))))
      (band_all (band_imp (band_mem (Or.inr (by omega)) (Or.inr (by omega)))
        (band_ex (band_pairIn hs (Or.inr (by omega)) (Or.inr (by omega)))))))
      (band_all (band_all (band_all (band_imp
        (band_inf (band_pairIn hs (Or.inr (by omega)) (Or.inr (by omega)))
          (band_pairIn hs (Or.inr (by omega)) (Or.inr (by omega))))
        (band_eq (Or.inr (by omega)) (Or.inr (by omega))))))))
      (band_all (band_all (band_imp
        (band_inf (band_mem (Or.inr (by omega)) (Or.inr (by omega)))
          (band_pairIn hs (Or.inr (by omega)) (Or.inr (by omega))))
        (band_all (band_iff (band_mem (Or.inr (by omega)) (Or.inr (by omega)))
          (band_ex (band_inf (band_mem (Or.inr (by omega)) (Or.inr (by omega)))
            (band_ex (band_inf (band_pairIn hs (Or.inr (by omega)) (Or.inr (by omega)))
              (band_subset (Or.inr (by omega)) (Or.inr (by omega))))))))))))))

private lemma band_isLiftAppF {B f A b s β : ℕ} (hf : BandVar B f) (hA : BandVar B A)
    (hb : BandVar B b) (hs : BandVar B s) (hβ : BandVar B β) : Band B (isLiftAppF f A b s β) :=
  band_all (band_iff (band_mem (Or.inr (by omega)) hb)
    (band_ex (band_ex (band_ex (band_ex
      (band_inf (band_inf (band_inf (band_inf
        (band_mem (Or.inr (by omega)) hβ)
        (band_pairIn hs (Or.inr (by omega)) (Or.inr (by omega))))
        (band_all (band_iff (band_mem (Or.inr (by omega)) (Or.inr (by omega)))
          (band_inf (band_mem (Or.inr (by omega)) hA) (band_mem (Or.inr (by omega)) (Or.inr (by omega)))))))
        (band_pairIn hf (Or.inr (by omega)) (Or.inr (by omega))))
        (band_mem (Or.inr (by omega)) (Or.inr (by omega)))))))))

private lemma band_isFixedPresF {B f g v : ℕ} (hf : BandVar B f) (hg : BandVar B g) (hv : BandVar B v) :
    Band B (isFixedPresF f g v) :=
  band_all (band_imp
    (band_inf (band_mem (Or.inr (by omega)) hv) (band_pairIn hf (Or.inr (by omega)) (Or.inr (by omega))))
    (band_pairIn hg (Or.inr (by omega)) (Or.inr (by omega))))

section Realization

variable {M : Type u} [setLangJ.Structure M]
local instance : ContinuumHypothesis.setLang.Structure M := incl.reduct M

private lemma realize_mem (v : ℕ → M) (x y : ℕ) :
    Formula.Realize (mem x y) v ↔ MemZ (v x) (v y) := by
  rw [mem, Formula.realize_rel₂]; rfl

private lemma realize_eq (v : ℕ → M) (x y : ℕ) :
    Formula.Realize (eq x y) v ↔ v x = v y := by
  rw [eq, Formula.realize_equal]; rfl

private lemma realize_all (v : ℕ → M) (x : ℕ) (φ : SFormula) :
    Formula.Realize (all x φ) v ↔ ∀ a : M, Formula.Realize φ (Function.update v x a) := by
  simp only [all, Formula.realize_iAlls, Formula.realize_relabel]
  constructor
  · intro h a; convert h (fun _ => a) using 2; ext n; by_cases hn : n = x <;> simp [hn, Function.update]
  · intro h i; convert h (i ()) using 2; ext n; by_cases hn : n = x <;> simp [hn, Function.update]

private lemma realize_ex (v : ℕ → M) (x : ℕ) (φ : SFormula) :
    Formula.Realize (ex x φ) v ↔ ∃ a : M, Formula.Realize φ (Function.update v x a) := by
  simp only [ex, Formula.realize_iExs, Formula.realize_relabel]
  constructor
  · rintro ⟨i, h⟩; refine ⟨i (), ?_⟩; convert h using 2; ext n; by_cases hn : n = x <;> simp [hn, Function.update]
  · rintro ⟨a, h⟩; refine ⟨fun _ => a, ?_⟩; convert h using 2; ext n; by_cases hn : n = x <;> simp [hn, Function.update]

private lemma realize_memJ (v : ℕ → M) (x y : ℕ) :
    Formula.Realize (memJ x y) v ↔ MemZ (v x) (v y) := by
  rw [memJ, Formula.realize_rel₂]; rfl

private lemma realize_eqJ (v : ℕ → M) (x y : ℕ) :
    Formula.Realize (eqJ x y) v ↔ v x = v y := by
  rw [eqJ, Formula.realize_equal]; rfl

private lemma realize_jTerm (v : ℕ → M) (x : ℕ) :
    Term.realize v (jTerm x) = jApp (v x) := by
  simp only [jTerm, Term.realize, jApp]
  congr 1; ext i; rw [Fin.eq_zero i]; rfl

private lemma realize_allJ (v : ℕ → M) (x : ℕ) (φ : SFormulaJ) :
    Formula.Realize (allJ x φ) v ↔ ∀ a : M, Formula.Realize φ (Function.update v x a) := by
  simp only [allJ, Formula.realize_iAlls, Formula.realize_relabel]
  constructor
  · intro h a; convert h (fun _ => a) using 2; ext n; by_cases hn : n = x <;> simp [hn, Function.update]
  · intro h i; convert h (i ()) using 2; ext n; by_cases hn : n = x <;> simp [hn, Function.update]

private lemma realize_exJ (v : ℕ → M) (x : ℕ) (φ : SFormulaJ) :
    Formula.Realize (exJ x φ) v ↔ ∃ a : M, Formula.Realize φ (Function.update v x a) := by
  simp only [exJ, Formula.realize_iExs, Formula.realize_relabel]
  constructor
  · rintro ⟨i, h⟩; refine ⟨i (), ?_⟩; convert h using 2; ext n; by_cases hn : n = x <;> simp [hn, Function.update]
  · rintro ⟨a, h⟩; refine ⟨fun _ => a, ?_⟩; convert h using 2; ext n; by_cases hn : n = x <;> simp [hn, Function.update]

private lemma realize_of_close {φ : SFormula} (h : M ⊨ close φ) (v : ℕ → M) :
    Formula.Realize φ v := by
  simp only [Sentence.Realize, close, Formula.realize_iAlls, Formula.realize_relabel] at h
  have h1 := h (fun i => v i.1)
  refine (realize_congr_freeVar ?_).mp h1
  intro a ha
  have hlt : a < varBound φ + 1 := Nat.lt_succ_of_le (Finset.le_sup (f := id) ha)
  simp [Function.comp, Nat.mod_eq_of_lt hlt]

private lemma realize_of_closeJ {φ : SFormulaJ} (h : M ⊨ closeJ φ) (v : ℕ → M) :
    Formula.Realize φ v := by
  simp only [Sentence.Realize, closeJ, Formula.realize_iAlls, Formula.realize_relabel] at h
  have h1 := h (fun i => v i.1)
  refine (realize_congr_freeVar ?_).mp h1
  intro a ha
  have hlt : a < varBoundJ φ + 1 := Nat.lt_succ_of_le (Finset.le_sup (f := id) ha)
  simp [Function.comp, Nat.mod_eq_of_lt hlt]

private lemma realize_onBoundedFormula_formula (φ : SFormula) (v : ℕ → M) :
    Formula.Realize (incl.onBoundedFormula φ) v ↔ Formula.Realize φ v :=
  LHom.realize_onFormula incl φ

private lemma r_subset (v : ℕ → M) {x y : ℕ} (hx : x ≠ 1000) (hy : y ≠ 1000) :
    Formula.Realize (subset x y) v ↔ SubZ (v x) (v y) := by
  simp [subset, SubZ, realize_all, realize_mem, hx, hy]

private lemma r_isEmpty (v : ℕ → M) {x : ℕ} (hx : x ≠ 1001) :
    Formula.Realize (isEmpty x) v ↔ IsEmpZ (v x) := by
  simp [isEmpty, IsEmpZ, realize_all, realize_mem, hx]

private lemma r_isSucc (v : ℕ → M) {s z : ℕ} (hs : s ≠ 1002) (hz : z ≠ 1002) :
    Formula.Realize (isSucc s z) v ↔ IsSuccZ (v s) (v z) := by
  simp [isSucc, IsSuccZ, realize_all, realize_mem, realize_eq, hs, hz]

private lemma r_isInductive (v : ℕ → M) {w : ℕ} (hw : w < 1000 ∨ 1006 ≤ w) :
    Formula.Realize (isInductive w) v ↔ IsIndZ (v w) := by
  simp only [isInductive, IsIndZ, Formula.realize_inf, realize_ex, realize_all, Formula.realize_imp,
    realize_mem, r_isEmpty (x := 1003) _ (by omega), r_isSucc (s := 1005) (z := 1004) _ (by omega) (by omega)]
  simp only [Function.update_self,
    Function.update_of_ne (by omega : (1004 : ℕ) ≠ 1005),
    Function.update_of_ne (by omega : w ≠ 1003),
    Function.update_of_ne (by omega : w ≠ 1004),
    Function.update_of_ne (by omega : w ≠ 1005)]

private lemma r_isPowerset (v : ℕ → M) {p x : ℕ} (hp : p ≠ 1007) (hx : x ≠ 1007 ∧ x ≠ 1000) :
    Formula.Realize (isPowerset p x) v ↔ IsPowZ (v p) (v x) := by
  simp only [isPowerset, IsPowZ, realize_all, Formula.realize_iff, realize_mem,
    r_subset _ (by omega : (1007 : ℕ) ≠ 1000) hx.2]
  simp [hp, hx.1]

private lemma r_isSingleton (v : ℕ → M) {t a : ℕ} (ht : t ≠ 1008) (ha : a ≠ 1008) :
    Formula.Realize (isSingleton t a) v ↔ IsSingZ (v t) (v a) := by
  simp [isSingleton, IsSingZ, realize_all, realize_mem, realize_eq, ht, ha]

private lemma r_isDoubleton (v : ℕ → M) {t a b : ℕ} (ht : t ≠ 1009) (ha : a ≠ 1009) (hb : b ≠ 1009) :
    Formula.Realize (isDoubleton t a b) v ↔ IsDblZ (v t) (v a) (v b) := by
  simp [isDoubleton, IsDblZ, realize_all, realize_mem, realize_eq, ht, ha, hb]

private lemma r_isPair (v : ℕ → M) {z a b : ℕ}
    (hz : z ≠ 1010) (ha : a ≠ 1010 ∧ a ≠ 1008 ∧ a ≠ 1009) (hb : b ≠ 1010 ∧ b ≠ 1009) :
    Formula.Realize (isPair z a b) v ↔ IsPairZ (v z) (v a) (v b) := by
  simp only [isPair, IsPairZ, realize_all, Formula.realize_iff, Formula.realize_sup, realize_mem,
    r_isSingleton _ (by omega : (1010 : ℕ) ≠ 1008) ha.2.1,
    r_isDoubleton _ (by omega : (1010 : ℕ) ≠ 1009) ha.2.2 hb.2]
  simp [hz, ha.1, hb.1]

private lemma r_pairIn (v : ℕ → M) {f a b : ℕ}
    (hf : f ≠ 1011) (ha : a ≠ 1011 ∧ a ≠ 1010 ∧ a ≠ 1008 ∧ a ≠ 1009) (hb : b ≠ 1011 ∧ b ≠ 1010 ∧ b ≠ 1009) :
    Formula.Realize (pairIn f a b) v ↔ PairInZ (v f) (v a) (v b) := by
  simp only [pairIn, PairInZ, realize_ex, Formula.realize_inf, realize_mem,
    r_isPair _ (by omega : (1011 : ℕ) ≠ 1010) ⟨ha.2.1, ha.2.2.1, ha.2.2.2⟩ ⟨hb.2.1, hb.2.2⟩]
  simp [hf, ha.1, hb.1]

private lemma r_isTransF (v : ℕ → M) {t : ℕ} (ht : t < 1000 ∨ 2001 ≤ t) :
    Formula.Realize (isTransF t) v ↔ IsTransZ (v t) := by
  simp only [isTransF, IsTransZ, realize_all, Formula.realize_imp, realize_mem,
    r_subset _ (by omega : (2000 : ℕ) ≠ 1000) (by omega : t ≠ 1000)]
  simp [show t ≠ 2000 by omega]

private lemma r_isOrdF (v : ℕ → M) {α : ℕ} (hα : α < 1000 ∨ 2002 ≤ α) :
    Formula.Realize (isOrdF α) v ↔ IsOrdZ (v α) := by
  simp only [isOrdF, IsOrdZ, Formula.realize_inf, realize_all, Formula.realize_imp, realize_mem,
    r_isTransF (t := α) _ (by omega), r_isTransF (t := 2001) _ (Or.inr (by omega))]
  simp [show α ≠ 2001 by omega]

private lemma r_isFunF (v : ℕ → M) {f A B : ℕ}
    (hf : f < 1000 ∨ 2013 ≤ f) (hA : A < 1000 ∨ 2013 ≤ A) (hB : B < 1000 ∨ 2013 ≤ B) :
    Formula.Realize (isFunF f A B) v ↔ IsFunZ (v f) (v A) (v B) := by
  simp only [isFunF, IsFunZ, Formula.realize_inf, realize_all, realize_ex, Formula.realize_imp,
    realize_mem, realize_eq,
    r_pairIn (f := f) (a := 2010) (b := 2011) _ (by omega)
      ⟨by omega, by omega, by omega, by omega⟩ ⟨by omega, by omega, by omega⟩,
    r_pairIn (f := f) (a := 2010) (b := 2012) _ (by omega)
      ⟨by omega, by omega, by omega, by omega⟩ ⟨by omega, by omega, by omega⟩]
  simp only [Function.update_self,
    Function.update_of_ne (by omega : (2010 : ℕ) ≠ 2011),
    Function.update_of_ne (by omega : (2010 : ℕ) ≠ 2012),
    Function.update_of_ne (by omega : (2011 : ℕ) ≠ 2012),
    Function.update_of_ne (by omega : f ≠ 2010),
    Function.update_of_ne (by omega : f ≠ 2011),
    Function.update_of_ne (by omega : f ≠ 2012),
    Function.update_of_ne (by omega : A ≠ 2010),
    Function.update_of_ne (by omega : A ≠ 2011),
    Function.update_of_ne (by omega : A ≠ 2012),
    Function.update_of_ne (by omega : B ≠ 2010),
    Function.update_of_ne (by omega : B ≠ 2011)]
  simp [and_assoc]

private lemma r_isGraphFunF (v : ℕ → M) {f A B : ℕ}
    (hf : f < 1000 ∨ 2016 ≤ f) (hA : A < 1000 ∨ 2016 ≤ A) (hB : B < 1000 ∨ 2016 ≤ B) :
    Formula.Realize (isGraphFunF f A B) v ↔ IsGraphFunZ (v f) (v A) (v B) := by
  simp only [isGraphFunF, IsGraphFunZ, Formula.realize_inf, realize_all, realize_ex, Formula.realize_imp,
    realize_mem,
    r_isFunF (f := f) (A := A) (B := B) _ (by omega) (by omega) (by omega),
    r_isPair (z := 2013) (a := 2014) (b := 2015) _ (by omega)
      ⟨by omega, by omega, by omega⟩ ⟨by omega, by omega⟩]
  simp only [Function.update_self,
    Function.update_of_ne (by omega : (2013 : ℕ) ≠ 2014),
    Function.update_of_ne (by omega : (2013 : ℕ) ≠ 2015),
    Function.update_of_ne (by omega : (2014 : ℕ) ≠ 2015),
    Function.update_of_ne (by omega : f ≠ 2013),
    Function.update_of_ne (by omega : A ≠ 2013),
    Function.update_of_ne (by omega : A ≠ 2014),
    Function.update_of_ne (by omega : A ≠ 2015),
    Function.update_of_ne (by omega : B ≠ 2013),
    Function.update_of_ne (by omega : B ≠ 2014),
    Function.update_of_ne (by omega : B ≠ 2015)]
  simp [and_assoc]

private lemma r_isMemHomF (v : ℕ → M) {h A B : ℕ}
    (hh : h < 1000 ∨ 2020 ≤ h) (hA : A < 1000 ∨ 2020 ≤ A) (hB : B < 1000 ∨ 2020 ≤ B) :
    Formula.Realize (isMemHomF h A B) v ↔ IsMemHomZ (v h) (v A) (v B) := by
  simp only [isMemHomF, IsMemHomZ, Formula.realize_inf, realize_all, Formula.realize_imp,
    Formula.realize_iff, realize_mem, realize_eq,
    r_isGraphFunF (f := h) (A := A) (B := B) _ (by omega) (by omega) (by omega),
    r_pairIn (f := h) (a := 2016) (b := 2018) _ (by omega)
      ⟨by omega, by omega, by omega, by omega⟩ ⟨by omega, by omega, by omega⟩,
    r_pairIn (f := h) (a := 2017) (b := 2019) _ (by omega)
      ⟨by omega, by omega, by omega, by omega⟩ ⟨by omega, by omega, by omega⟩]
  simp only [Function.update_self,
    Function.update_of_ne (by omega : (2016 : ℕ) ≠ 2017),
    Function.update_of_ne (by omega : (2016 : ℕ) ≠ 2018),
    Function.update_of_ne (by omega : (2016 : ℕ) ≠ 2019),
    Function.update_of_ne (by omega : (2017 : ℕ) ≠ 2018),
    Function.update_of_ne (by omega : (2017 : ℕ) ≠ 2019),
    Function.update_of_ne (by omega : (2018 : ℕ) ≠ 2019),
    Function.update_of_ne (by omega : h ≠ 2016),
    Function.update_of_ne (by omega : h ≠ 2017),
    Function.update_of_ne (by omega : h ≠ 2018),
    Function.update_of_ne (by omega : h ≠ 2019),
    Function.update_of_ne (by omega : A ≠ 2016),
    Function.update_of_ne (by omega : A ≠ 2017),
    Function.update_of_ne (by omega : A ≠ 2018),
    Function.update_of_ne (by omega : A ≠ 2019)]
  simp [and_assoc]

private lemma r_isVSeqF (v : ℕ → M) {s α : ℕ}
    (hs : s < 1000 ∨ 2028 ≤ s) (hα : α < 1000 ∨ 2028 ≤ α) :
    Formula.Realize (isVSeqF s α) v ↔ IsVSeqZ (v s) (v α) := by
  simp only [isVSeqF, IsVSeqZ, Formula.realize_inf, realize_ex, realize_all,
    Formula.realize_imp, Formula.realize_iff, realize_mem, realize_eq,
    r_isOrdF (α := α) _ (by omega),
    r_isSucc (s := 2020) (z := α) _ (by omega) (by omega),
    r_isPair (z := 2021) (a := 2022) (b := 2023) _ (by omega)
      ⟨by omega, by omega, by omega⟩ ⟨by omega, by omega⟩,
    r_pairIn (f := s) (a := 2022) (b := 2023) _ (by omega)
      ⟨by omega, by omega, by omega, by omega⟩ ⟨by omega, by omega, by omega⟩,
    r_pairIn (f := s) (a := 2022) (b := 2024) _ (by omega)
      ⟨by omega, by omega, by omega, by omega⟩ ⟨by omega, by omega, by omega⟩,
    r_pairIn (f := s) (a := 2026) (b := 2027) _ (by omega)
      ⟨by omega, by omega, by omega, by omega⟩ ⟨by omega, by omega, by omega⟩,
    r_subset (x := 2025) (y := 2027) _ (by omega) (by omega)]
  simp only [Function.update_self,
    Function.update_of_ne (by omega : s ≠ 2020),
    Function.update_of_ne (by omega : s ≠ 2021),
    Function.update_of_ne (by omega : s ≠ 2022),
    Function.update_of_ne (by omega : s ≠ 2023),
    Function.update_of_ne (by omega : s ≠ 2024),
    Function.update_of_ne (by omega : s ≠ 2025),
    Function.update_of_ne (by omega : s ≠ 2026),
    Function.update_of_ne (by omega : s ≠ 2027),
    Function.update_of_ne (by omega : α ≠ 2020),
    Function.update_of_ne (by omega : (2020 : ℕ) ≠ 2021),
    Function.update_of_ne (by omega : (2020 : ℕ) ≠ 2022),
    Function.update_of_ne (by omega : (2020 : ℕ) ≠ 2023),
    Function.update_of_ne (by omega : (2021 : ℕ) ≠ 2022),
    Function.update_of_ne (by omega : (2021 : ℕ) ≠ 2023),
    Function.update_of_ne (by omega : (2022 : ℕ) ≠ 2023),
    Function.update_of_ne (by omega : (2022 : ℕ) ≠ 2024),
    Function.update_of_ne (by omega : (2022 : ℕ) ≠ 2025),
    Function.update_of_ne (by omega : (2022 : ℕ) ≠ 2026),
    Function.update_of_ne (by omega : (2023 : ℕ) ≠ 2024),
    Function.update_of_ne (by omega : (2023 : ℕ) ≠ 2025),
    Function.update_of_ne (by omega : (2025 : ℕ) ≠ 2026),
    Function.update_of_ne (by omega : (2025 : ℕ) ≠ 2027),
    Function.update_of_ne (by omega : (2026 : ℕ) ≠ 2027)]
  refine and_congr_right fun _ => exists_congr fun a => ?_
  constructor
  · rintro ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩
    exact ⟨h1, h2, h3, fun g v1 v2 p1 p2 => h4 g v1 v2 ⟨p1, p2⟩,
      fun g u hg hu z => h5 g u ⟨hg, hu⟩ z⟩
  · rintro ⟨h1, h2, h3, h4, h5⟩
    exact ⟨⟨⟨⟨h1, h2⟩, h3⟩, fun g v1 v2 ⟨p1, p2⟩ => h4 g v1 v2 p1 p2⟩,
      fun g u ⟨hg, hu⟩ z => h5 g u hg hu z⟩

private lemma r_isVAtF (v : ℕ → M) {u α : ℕ}
    (hu : u < 1000 ∨ 2029 ≤ u) (hα : α < 1000 ∨ 2029 ≤ α) :
    Formula.Realize (isVAtF u α) v ↔ IsVAtZ (v u) (v α) := by
  simp only [isVAtF, IsVAtZ, Formula.realize_inf, realize_ex,
    r_isOrdF (α := α) _ (by omega),
    r_isVSeqF (s := 2028) (α := α) _ (Or.inr (by omega)) (by omega),
    r_pairIn (f := 2028) (a := α) (b := u) _ (by omega)
      ⟨by omega, by omega, by omega, by omega⟩ ⟨by omega, by omega, by omega⟩]
  simp only [Function.update_self,
    Function.update_of_ne (by omega : u ≠ 2028),
    Function.update_of_ne (by omega : α ≠ 2028)]

private lemma r_isLiftAppF (v : ℕ → M) {f A B s β : ℕ}
    (hf : f < 1000 ∨ 2036 ≤ f) (hA : A < 1000 ∨ 2036 ≤ A) (hB : B < 1000 ∨ 2036 ≤ B)
    (hs : s < 1000 ∨ 2036 ≤ s) (hβ : β < 1000 ∨ 2036 ≤ β) :
    Formula.Realize (isLiftAppF f A B s β) v ↔ IsLiftAppZ (v f) (v A) (v B) (v s) (v β) := by
  simp only [isLiftAppF, IsLiftAppZ, realize_all, realize_ex, Formula.realize_iff, Formula.realize_inf,
    realize_mem,
    r_pairIn (f := s) (a := 2031) (b := 2032) _ (by omega)
      ⟨by omega, by omega, by omega, by omega⟩ ⟨by omega, by omega, by omega⟩,
    r_pairIn (f := f) (a := 2033) (b := 2034) _ (by omega)
      ⟨by omega, by omega, by omega, by omega⟩ ⟨by omega, by omega, by omega⟩]
  simp only [Function.update_self,
    Function.update_of_ne (by omega : (2030 : ℕ) ≠ 2031),
    Function.update_of_ne (by omega : (2030 : ℕ) ≠ 2032),
    Function.update_of_ne (by omega : (2030 : ℕ) ≠ 2033),
    Function.update_of_ne (by omega : (2030 : ℕ) ≠ 2034),
    Function.update_of_ne (by omega : (2031 : ℕ) ≠ 2032),
    Function.update_of_ne (by omega : (2031 : ℕ) ≠ 2033),
    Function.update_of_ne (by omega : (2031 : ℕ) ≠ 2034),
    Function.update_of_ne (by omega : (2032 : ℕ) ≠ 2033),
    Function.update_of_ne (by omega : (2032 : ℕ) ≠ 2034),
    Function.update_of_ne (by omega : (2032 : ℕ) ≠ 2035),
    Function.update_of_ne (by omega : (2033 : ℕ) ≠ 2034),
    Function.update_of_ne (by omega : (2033 : ℕ) ≠ 2035),
    Function.update_of_ne (by omega : f ≠ 2030),
    Function.update_of_ne (by omega : f ≠ 2031),
    Function.update_of_ne (by omega : f ≠ 2032),
    Function.update_of_ne (by omega : f ≠ 2033),
    Function.update_of_ne (by omega : f ≠ 2034),
    Function.update_of_ne (by omega : A ≠ 2030),
    Function.update_of_ne (by omega : A ≠ 2031),
    Function.update_of_ne (by omega : A ≠ 2032),
    Function.update_of_ne (by omega : A ≠ 2033),
    Function.update_of_ne (by omega : A ≠ 2034),
    Function.update_of_ne (by omega : A ≠ 2035),
    Function.update_of_ne (by omega : B ≠ 2030),
    Function.update_of_ne (by omega : s ≠ 2030),
    Function.update_of_ne (by omega : s ≠ 2031),
    Function.update_of_ne (by omega : s ≠ 2032),
    Function.update_of_ne (by omega : s ≠ 2033),
    Function.update_of_ne (by omega : s ≠ 2034),
    Function.update_of_ne (by omega : β ≠ 2030),
    Function.update_of_ne (by omega : β ≠ 2031),
    Function.update_of_ne (by omega : β ≠ 2032),
    Function.update_of_ne (by omega : β ≠ 2033),
    Function.update_of_ne (by omega : β ≠ 2034)]
  simp [and_assoc]

private lemma r_isFixedPresF (v : ℕ → M) {f g u : ℕ}
    (hf : f < 1000 ∨ 2037 ≤ f) (hg : g < 1000 ∨ 2037 ≤ g) (hu : u < 1000 ∨ 2037 ≤ u) :
    Formula.Realize (isFixedPresF f g u) v ↔
      ∀ x : M, MemZ x (v u) → PairInZ (v f) x x → PairInZ (v g) x x := by
  simp only [isFixedPresF, realize_all, Formula.realize_imp, Formula.realize_inf, realize_mem,
    r_pairIn (f := f) (a := 2036) (b := 2036) _ (by omega)
      ⟨by omega, by omega, by omega, by omega⟩ ⟨by omega, by omega, by omega⟩,
    r_pairIn (f := g) (a := 2036) (b := 2036) _ (by omega)
      ⟨by omega, by omega, by omega, by omega⟩ ⟨by omega, by omega, by omega⟩]
  simp only [Function.update_self,
    Function.update_of_ne (by omega : f ≠ 2036),
    Function.update_of_ne (by omega : g ≠ 2036),
    Function.update_of_ne (by omega : u ≠ 2036)]
  simp [and_imp]

private lemma r_allFixedBelowF (v : ℕ → M) {w F α : ℕ}
    (hw : w < 1000 ∨ 2040 ≤ w) (hF : F < 1000 ∨ 2040 ≤ F) (hα : α < 1000 ∨ 2040 ≤ α) :
    Formula.Realize (allFixedBelowF w F α) v ↔
      ∀ γ : M, MemZ γ (v α) → ∃ n fn : M, MemZ n (v w) ∧ PairInZ (v F) n fn ∧ PairInZ fn γ γ := by
  simp only [allFixedBelowF, realize_all, realize_ex, Formula.realize_imp, Formula.realize_inf,
    realize_mem,
    r_pairIn (f := F) (a := 2038) (b := 2039) _ (by omega)
      ⟨by omega, by omega, by omega, by omega⟩ ⟨by omega, by omega, by omega⟩,
    r_pairIn (f := 2039) (a := 2037) (b := 2037) _ (by omega)
      ⟨by omega, by omega, by omega, by omega⟩ ⟨by omega, by omega, by omega⟩]
  simp only [Function.update_self,
    Function.update_of_ne (by omega : (2037 : ℕ) ≠ 2038),
    Function.update_of_ne (by omega : (2037 : ℕ) ≠ 2039),
    Function.update_of_ne (by omega : (2038 : ℕ) ≠ 2039),
    Function.update_of_ne (by omega : w ≠ 2037),
    Function.update_of_ne (by omega : w ≠ 2038),
    Function.update_of_ne (by omega : w ≠ 2039),
    Function.update_of_ne (by omega : F ≠ 2037),
    Function.update_of_ne (by omega : F ≠ 2038),
    Function.update_of_ne (by omega : F ≠ 2039),
    Function.update_of_ne (by omega : α ≠ 2037)]
  simp [and_assoc]

private lemma r_isUnionImgF (v : ℕ → M) {u w seq : ℕ}
    (hu : u < 1000 ∨ 2043 ≤ u) (hw : w < 1000 ∨ 2043 ≤ w) (hs : seq < 1000 ∨ 2043 ≤ seq) :
    Formula.Realize (isUnionImgF u w seq) v ↔
      ∀ z : M, MemZ z (v u) ↔ ∃ n y : M, MemZ n (v w) ∧ PairInZ (v seq) n y ∧ MemZ z y := by
  simp only [isUnionImgF, realize_all, realize_ex, Formula.realize_iff, Formula.realize_inf,
    realize_mem,
    r_pairIn (f := seq) (a := 2041) (b := 2042) _ (by omega)
      ⟨by omega, by omega, by omega, by omega⟩ ⟨by omega, by omega, by omega⟩]
  simp only [Function.update_self,
    Function.update_of_ne (by omega : (2040 : ℕ) ≠ 2041),
    Function.update_of_ne (by omega : (2040 : ℕ) ≠ 2042),
    Function.update_of_ne (by omega : (2041 : ℕ) ≠ 2042),
    Function.update_of_ne (by omega : u ≠ 2040),
    Function.update_of_ne (by omega : w ≠ 2040),
    Function.update_of_ne (by omega : w ≠ 2041),
    Function.update_of_ne (by omega : w ≠ 2042),
    Function.update_of_ne (by omega : seq ≠ 2040),
    Function.update_of_ne (by omega : seq ≠ 2041),
    Function.update_of_ne (by omega : seq ≠ 2042)]
  simp [and_assoc]

private lemma r_isInterF (v : ℕ → M) {c a b : ℕ}
    (hc : c < 1000 ∨ 2044 ≤ c) (ha : a < 1000 ∨ 2044 ≤ a) (hb : b < 1000 ∨ 2044 ≤ b) :
    Formula.Realize (isInterF c a b) v ↔ ∀ z : M, MemZ z (v c) ↔ MemZ z (v a) ∧ MemZ z (v b) := by
  simp only [isInterF, realize_all, Formula.realize_iff, Formula.realize_inf, realize_mem]
  simp only [Function.update_self,
    Function.update_of_ne (by omega : c ≠ 2043),
    Function.update_of_ne (by omega : a ≠ 2043),
    Function.update_of_ne (by omega : b ≠ 2043)]

private lemma r_isOmegaF (v : ℕ → M) {w : ℕ} (hw : w < 1000 ∨ 2045 ≤ w) :
    Formula.Realize (isOmegaF w) v ↔ IsOmegaZ (v w) := by
  simp only [isOmegaF, IsOmegaZ, Formula.realize_inf, realize_all, Formula.realize_imp,
    r_isInductive (w := w) _ (by omega),
    r_isInductive (w := 2044) _ (Or.inr (by omega)),
    r_subset (x := w) (y := 2044) _ (by omega) (by omega)]
  simp only [Function.update_self, Function.update_of_ne (by omega : w ≠ 2044)]

end Realization

/-! ### Part 2: `ZF(j)` core engine, `ω`-recursion, and `V_α` hierarchy -/

section ZFjEngine

variable {M : Type u} [setLangJ.Structure M]
local instance : ContinuumHypothesis.setLang.Structure M := incl.reduct M
variable (hM : M ⊨ reinhardtTheory)

private lemma ord_emp {e : M} (he : IsEmpZ e) : IsOrdZ e :=
  ⟨fun x hx => absurd hx (he x), fun β hβ => absurd hβ (he β)⟩

private lemma ord_mem {α β : M} (hα : IsOrdZ α) (hβα : MemZ β α) : IsOrdZ β :=
  ⟨hα.2 β hβα, fun γ hγβ => hα.2 γ (hα.1 β hβα γ hγβ)⟩

private lemma ord_succ {α s : M} (hα : IsOrdZ α) (hs : IsSuccZ s α) : IsOrdZ s := by
  refine ⟨fun x hx z hzx => ?_, fun β hβ => ?_⟩
  · rcases (hs x).mp hx with hxα | rfl
    · exact (hs z).mpr (Or.inl (hα.1 x hxα z hzx))
    · exact (hs z).mpr (Or.inl hzx)
  · rcases (hs β).mp hβ with hβα | rfl
    · exact hα.2 β hβα
    · exact hα.1

include hM

private lemma model_zf_axiom {φ : SFormula} (hφ : φ ∈ ZFAxioms) (v : ℕ → M) :
    Formula.Realize φ v := by
  have hmem : incl.onSentence (close φ) ∈ reinhardtTheory :=
    Or.inl (Or.inl (Or.inl (Or.inl ⟨close φ, ⟨φ, hφ, rfl⟩, rfl⟩)))
  have hreal := hM.realize_of_mem _ hmem
  rw [LHom.realize_onSentence] at hreal
  exact realize_of_close hreal v

private lemma ax_ext (x y : M) (h : ∀ z : M, MemZ z x ↔ MemZ z y) : x = y := by
  have h0 := model_zf_axiom (φ := extensionality) hM (Or.inl (Or.inl (by simp))) (fun _ => x)
  simp only [extensionality, realize_all, Formula.realize_imp, Formula.realize_iff,
    realize_mem, realize_eq] at h0
  exact h0 x y (by simpa using h)

private lemma ax_found (x : M) (hne : ∃ y : M, MemZ y x) :
    ∃ y : M, MemZ y x ∧ ∀ z : M, MemZ z y → ¬ MemZ z x := by
  have h0 := model_zf_axiom (φ := foundation) hM (Or.inl (Or.inl (by simp))) (fun _ => x)
  simp only [foundation, realize_all, realize_ex, Formula.realize_imp,
    Formula.realize_inf, Formula.realize_not, realize_mem] at h0
  simpa using h0 x hne

private lemma ax_pair (a b : M) : ∃ p : M, IsDblZ p a b := by
  have h0 := model_zf_axiom (φ := pairing) hM (Or.inl (Or.inl (by simp))) (fun _ => a)
  simp only [pairing, realize_all, realize_ex,
    r_isDoubleton _ (by omega : (2 : ℕ) ≠ 1009) (by omega : (0 : ℕ) ≠ 1009)
      (by omega : (1 : ℕ) ≠ 1009)] at h0
  simpa using h0 a b

private lemma ax_union (x : M) : ∃ u : M, IsUnionZ u x := by
  have h0 := model_zf_axiom (φ := union) hM (Or.inl (Or.inl (by simp))) (fun _ => x)
  simp only [union, realize_all, realize_ex, Formula.realize_iff,
    Formula.realize_inf, realize_mem] at h0
  simpa [IsUnionZ] using h0 x

private lemma ax_pow (x : M) : ∃ p : M, IsPowZ p x := by
  have h0 := model_zf_axiom (φ := powerset) hM (Or.inl (Or.inl (by simp))) (fun _ => x)
  simp only [powerset, realize_all, realize_ex,
    r_isPowerset (p := 1) (x := 0) _ (by omega) ⟨by omega, by omega⟩] at h0
  simpa using h0 x

private lemma ax_infinity [Nonempty M] : ∃ w : M, IsIndZ w := by
  obtain ⟨m₀⟩ := ‹Nonempty M›
  have h0 := model_zf_axiom (φ := infinity) hM (Or.inl (Or.inl (by simp))) (fun _ => m₀)
  simp only [infinity, realize_ex, r_isInductive (w := 0) _ (Or.inl (by omega))] at h0
  simpa using h0

private lemma ax_sepJ (φ : SFormulaJ) (x : ℕ) (hx : x < 500) (hSafe : SafeJ φ)
    (A : M) (v : ℕ → M) :
    ∃ B : M, ∀ z : M, MemZ z B ↔ MemZ z A ∧ Formula.Realize φ (Function.update v x z) := by
  let a : ℕ := 500
  let b : ℕ := 501
  have hb : b ∉ φ.freeVarFinset := bandJ_not_mem hSafe (by omega) (by omega)
  have ha : a ∉ φ.freeVarFinset := bandJ_not_mem hSafe (by omega) (by omega)
  let σ : SFormulaJ := allJ a (exJ b (allJ x (memJ x b ⇔ (memJ x a ⊓ φ))))
  have hσ : IsSeparationJ σ := ⟨φ, x, a, b, by omega, by omega, by omega, hb, rfl⟩
  have hmem : closeJ σ ∈ reinhardtTheory :=
    Or.inl (Or.inl (Or.inl (Or.inr ⟨σ, hσ, rfl⟩)))
  have hreal := realize_of_closeJ (hM.realize_of_mem _ hmem) v
  simp only [σ, realize_allJ, realize_exJ, Formula.realize_iff, Formula.realize_inf,
    realize_memJ] at hreal
  obtain ⟨B, hB⟩ := hreal A
  refine ⟨B, fun z => ?_⟩
  have hz := hB z
  simp only [Function.update_self, Function.update_of_ne (by omega : b ≠ x),
    Function.update_of_ne (by omega : a ≠ x), Function.update_of_ne (by omega : a ≠ b)] at hz
  rw [hz]
  refine and_congr_right fun _ => realize_congr_freeVar fun n hn => ?_
  have hnb : n ≠ b := fun h => hb (h ▸ hn)
  have hna : n ≠ a := fun h => ha (h ▸ hn)
  by_cases hnx : n = x
  · subst hnx; simp
  · simp [hnx, hnb, hna]

private lemma ax_collJ (φ : SFormulaJ) (x y : ℕ) (hxy : x ≠ y) (hx : x < 500) (hy : y < 500)
    (hSafe : SafeJ φ) (A : M) (v : ℕ → M)
    (htot : ∀ u : M, MemZ u A →
      ∃ w : M, Formula.Realize φ (Function.update (Function.update v x u) y w)) :
    ∃ B : M, ∀ u : M, MemZ u A →
      ∃ w : M, MemZ w B ∧ Formula.Realize φ (Function.update (Function.update v x u) y w) := by
  let a : ℕ := 500
  let b : ℕ := 501
  have hnodup : [x, y, a, b].Nodup := by
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, a, b]
    exact ⟨⟨hxy, by omega, by omega⟩, ⟨by omega, by omega⟩, ⟨by omega, ⟨not_false, List.nodup_nil⟩⟩⟩
  have hb : b ∉ φ.freeVarFinset := bandJ_not_mem hSafe (by omega) (by omega)
  have ha : a ∉ φ.freeVarFinset := bandJ_not_mem hSafe (by omega) (by omega)
  let σ : SFormulaJ := allJ a ((allJ x (memJ x a ⟹ exJ y φ)) ⟹
    exJ b (allJ x (memJ x a ⟹ exJ y (memJ y b ⊓ φ))))
  have hσ : IsCollectionJ σ := ⟨φ, x, y, a, b, hnodup, hb, rfl⟩
  have hmem : closeJ σ ∈ reinhardtTheory :=
    Or.inl (Or.inl (Or.inr ⟨σ, hσ, rfl⟩))
  have hreal := realize_of_closeJ (hM.realize_of_mem _ hmem) v
  simp only [σ, realize_allJ, realize_exJ, Formula.realize_imp, Formula.realize_inf,
    realize_memJ] at hreal
  have hpre : ∀ u : M, MemZ (Function.update (Function.update v a A) x u x)
        (Function.update (Function.update v a A) x u a) →
      ∃ w : M, Formula.Realize φ (Function.update (Function.update (Function.update v a A) x u) y w) := by
    intro u hu
    have huA : MemZ u A := by
      simpa [Function.update_self, Function.update_of_ne (by omega : a ≠ x)] using hu
    obtain ⟨w, hw⟩ := htot u huA
    refine ⟨w, (realize_congr_freeVar ?_).mp hw⟩
    intro n hn
    have hna : n ≠ a := fun h => ha (h ▸ hn)
    by_cases hny : n = y
    · subst hny; simp
    · by_cases hnx : n = x
      · subst hnx; simp [hxy]
      · simp [hnx, hny, hna]
  obtain ⟨B, hB⟩ := hreal A hpre
  refine ⟨B, fun u hu => ?_⟩
  have hu' : MemZ (Function.update (Function.update (Function.update v a A) b B) x u x)
      (Function.update (Function.update (Function.update v a A) b B) x u a) := by
    simpa [Function.update_self, Function.update_of_ne (by omega : a ≠ x),
      Function.update_of_ne (by omega : a ≠ b)] using hu
  obtain ⟨w, hwB, hwφ⟩ := hB u hu'
  refine ⟨w, ?_, ?_⟩
  · simpa [Function.update_of_ne (by omega : b ≠ y), Function.update_of_ne (by omega : b ≠ x),
      Function.update_self] using hwB
  · refine (realize_congr_freeVar ?_).mp hwφ
    intro n hn
    have hna : n ≠ a := fun h => ha (h ▸ hn)
    have hnb : n ≠ b := fun h => hb (h ▸ hn)
    by_cases hny : n = y
    · subst hny; simp
    · by_cases hnx : n = x
      · subst hnx; simp [hxy]
      · simp [hnx, hny, hna, hnb]

private lemma ax_elem (φ : SFormula) (v : ℕ → M) :
    Formula.Realize φ v ↔ Formula.Realize φ (jApp ∘ v) := by
  have hmem : closeJ (elemFormula φ) ∈ reinhardtTheory :=
    Or.inl (Or.inr ⟨elemFormula φ, ⟨φ, rfl⟩, rfl⟩)
  have hreal := realize_of_closeJ (hM.realize_of_mem _ hmem) v
  simp only [elemFormula, Formula.realize_iff, realize_onBoundedFormula_formula] at hreal
  rw [hreal]
  have hsub : Formula.Realize ((incl.onBoundedFormula φ).subst (fun n => jTerm n)) v ↔
      Formula.Realize (incl.onBoundedFormula φ) (fun n => (jTerm n).realize v) :=
    BoundedFormula.realize_subst
  rw [hsub, realize_onBoundedFormula_formula]
  exact realize_congr_freeVar fun n _ => realize_jTerm v n

private lemma ax_repl_exactJ (φ : SFormulaJ) (hStep : StepSafeJ φ) (A : M) (v : ℕ → M)
    (hfun : ∀ a : M, MemZ a A →
      ∃ b : M, Formula.Realize φ (Function.update (Function.update v 0 a) 1 b) ∧
        ∀ b' : M, Formula.Realize φ (Function.update (Function.update v 0 a) 1 b') → b' = b) :
    ∃ R : M, ∀ b : M, MemZ b R ↔
      ∃ a : M, MemZ a A ∧ Formula.Realize φ (Function.update (Function.update v 0 a) 1 b) := by
  obtain ⟨B, hB⟩ := ax_collJ hM φ 0 1 (by omega) (by omega) (by omega)
    (bandJ_mono (by omega) hStep) A v (fun a ha => let ⟨b, hb, _⟩ := hfun a ha; ⟨b, hb⟩)
  let inImgF : SFormulaJ := exJ 0 (memJ 0 250 ⊓ φ)
  have hSafeImg : SafeJ inImgF :=
    bandJ_exJ (bandJ_inf (bandJ_memJ (Or.inl (by omega)) (Or.inl (by omega)))
      (bandJ_mono (by omega) hStep))
  obtain ⟨R, hR⟩ := ax_sepJ hM inImgF 1 (by omega) hSafeImg B (Function.update v 250 A)
  refine ⟨R, fun b => ?_⟩
  rw [hR b]
  constructor
  · rintro ⟨_, h1⟩
    simp only [inImgF, realize_exJ, Formula.realize_inf, realize_memJ,
      Function.update_self, Function.update_of_ne (by omega : (250 : ℕ) ≠ 0),
      Function.update_of_ne (by omega : (250 : ℕ) ≠ 1)] at h1
    obtain ⟨a, haA, hφ⟩ := h1
    refine ⟨a, haA, (realize_congr_freeVar fun n hn => ?_).mp hφ⟩
    have h250 : n ≠ 250 := fun h => bandJ_not_mem hStep (by omega) (by omega) (h ▸ hn)
    by_cases hn1 : n = 1
    · subst hn1; simp
    · by_cases hn0 : n = 0
      · subst hn0; simp
      · simp [hn1, hn0, h250]
  · rintro ⟨a, haA, hφ⟩
    obtain ⟨b₀, hb₀B, hb₀⟩ := hB a haA
    obtain ⟨b₁, _, huniq⟩ := hfun a haA
    have hbb₀ : b = b₀ := (huniq b hφ).trans (huniq b₀ hb₀).symm
    refine ⟨hbb₀ ▸ hb₀B, ?_⟩
    simp only [inImgF, realize_exJ, Formula.realize_inf, realize_memJ,
      Function.update_self, Function.update_of_ne (by omega : (250 : ℕ) ≠ 0),
      Function.update_of_ne (by omega : (250 : ℕ) ≠ 1)]
    refine ⟨a, haA, (realize_congr_freeVar fun n hn => ?_).mp hφ⟩
    have h250 : n ≠ 250 := fun h => bandJ_not_mem hStep (by omega) (by omega) (h ▸ hn)
    by_cases hn1 : n = 1
    · subst hn1; simp
    · by_cases hn0 : n = 0
      · subst hn0; simp
      · simp [hn1, hn0, h250]

private lemma exists_sing (a : M) : ∃ s : M, IsSingZ s a := by
  obtain ⟨p, hp⟩ := ax_pair hM a a
  exact ⟨p, fun z => by rw [hp z, or_self]⟩

private lemma exists_bunion (a b : M) : ∃ u : M, ∀ z : M, MemZ z u ↔ MemZ z a ∨ MemZ z b := by
  obtain ⟨p, hp⟩ := ax_pair hM a b
  obtain ⟨u, hu⟩ := ax_union hM p
  refine ⟨u, fun z => ?_⟩
  rw [hu z]
  constructor
  · rintro ⟨y, hyp, hzy⟩
    rcases (hp y).mp hyp with rfl | rfl
    · exact Or.inl hzy
    · exact Or.inr hzy
  · rintro (hza | hzb)
    · exact ⟨a, (hp a).mpr (Or.inl rfl), hza⟩
    · exact ⟨b, (hp b).mpr (Or.inr rfl), hzb⟩

private lemma exists_succ (a : M) : ∃ s : M, IsSuccZ s a := by
  obtain ⟨sa, hsa⟩ := exists_sing hM a
  obtain ⟨u, hu⟩ := exists_bunion hM a sa
  exact ⟨u, fun z => by rw [hu z, hsa z]⟩

private lemma succ_uniq {s₁ s₂ a : M} (h1 : IsSuccZ s₁ a) (h2 : IsSuccZ s₂ a) : s₁ = s₂ :=
  ax_ext hM s₁ s₂ fun z => (h1 z).trans (h2 z).symm

private lemma exists_inter (a b : M) : ∃ c : M, ∀ z : M, MemZ z c ↔ MemZ z a ∧ MemZ z b := by
  let inB : SFormulaJ := memJ 0 1
  have hSafe : SafeJ inB := bandJ_memJ (Or.inl (by omega)) (Or.inl (by omega))
  obtain ⟨c, hc⟩ := ax_sepJ hM inB 0 (by omega) hSafe a (Function.update (fun _ => b) 1 b)
  exact ⟨c, fun z => by rw [hc z]; simp [inB, realize_memJ]⟩

private lemma exists_kpair (a b : M) : ∃ p : M, IsPairZ p a b := by
  obtain ⟨s, hs⟩ := exists_sing hM a
  obtain ⟨d, hd⟩ := ax_pair hM a b
  obtain ⟨p, hp⟩ := ax_pair hM s d
  refine ⟨p, fun w => ?_⟩
  rw [hp w]
  constructor
  · rintro (rfl | rfl)
    · exact Or.inl hs
    · exact Or.inr hd
  · rintro (hw | hw)
    · exact Or.inl (ax_ext hM w s fun z => (hw z).trans (hs z).symm)
    · exact Or.inr (ax_ext hM w d fun z => (hw z).trans (hd z).symm)

private lemma kpair_inj {p a₁ b₁ a₂ b₂ : M}
    (h1 : IsPairZ p a₁ b₁) (h2 : IsPairZ p a₂ b₂) : a₁ = a₂ ∧ b₁ = b₂ := by
  obtain ⟨s1, hs1⟩ := exists_sing hM a₁
  obtain ⟨d1, hd1⟩ := ax_pair hM a₁ b₁
  obtain ⟨s2, hs2⟩ := exists_sing hM a₂
  obtain ⟨d2, hd2⟩ := ax_pair hM a₂ b₂
  have hs1p : MemZ s1 p := (h1 s1).mpr (Or.inl hs1)
  have hd1p : MemZ d1 p := (h1 d1).mpr (Or.inr hd1)
  have hs2p : MemZ s2 p := (h2 s2).mpr (Or.inl hs2)
  have hd2p : MemZ d2 p := (h2 d2).mpr (Or.inr hd2)
  have ha : a₁ = a₂ := by
    rcases (h2 s1).mp hs1p with h | h
    · exact (h a₁).mp ((hs1 a₁).mpr rfl)
    · exact ((hs1 a₂).mp ((h a₂).mpr (Or.inl rfl))).symm
  refine ⟨ha, ?_⟩
  subst ha
  by_cases hba : b₁ = a₁
  · subst hba
    rcases (h1 d2).mp hd2p with h | h
    · exact ((h b₂).mp ((hd2 b₂).mpr (Or.inr rfl))).symm
    · rcases (h b₂).mp ((hd2 b₂).mpr (Or.inr rfl)) with h' | h' <;> exact h'.symm
  · rcases (h2 d1).mp hd1p with h | h
    · exact absurd ((h b₁).mp ((hd1 b₁).mpr (Or.inr rfl))) hba
    · rcases (h b₁).mp ((hd1 b₁).mpr (Or.inr rfl)) with h' | h'
      · exact absurd h' hba
      · exact h'

private lemma kpair_uniq {p₁ p₂ a b : M} (h1 : IsPairZ p₁ a b) (h2 : IsPairZ p₂ a b) : p₁ = p₂ :=
  ax_ext hM p₁ p₂ fun w => (h1 w).trans (h2 w).symm

private lemma ax_graphJ (φ : SFormulaJ) (hStep : StepSafeJ φ) (A : M) (v : ℕ → M)
    (hfun : ∀ a : M, MemZ a A →
      ∃ b : M, Formula.Realize φ (Function.update (Function.update v 0 a) 1 b) ∧
        ∀ b' : M, Formula.Realize φ (Function.update (Function.update v 0 a) 1 b') → b' = b) :
    ∃ G : M,
      (∀ p : M, MemZ p G ↔ ∃ a b : M, MemZ a A ∧ IsPairZ p a b ∧
        Formula.Realize φ (Function.update (Function.update v 0 a) 1 b)) ∧
      (∀ a b : M, PairInZ G a b ↔
        MemZ a A ∧ Formula.Realize φ (Function.update (Function.update v 0 a) 1 b)) := by
  let pairStepF : SFormulaJ := exJ 1 (φ ⊓ incl.onBoundedFormula (isPair 250 0 1))
  have hSafePair : SafeJ pairStepF :=
    bandJ_exJ (bandJ_inf (bandJ_mono (by omega) hStep)
      (bandJ_of_band (band_isPair (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega)))))
  have hPairTot : ∀ a : M, MemZ a A →
      ∃ p : M, Formula.Realize pairStepF (Function.update (Function.update v 0 a) 250 p) := by
    intro a ha
    obtain ⟨b, hb, _⟩ := hfun a ha
    obtain ⟨p, hp⟩ := exists_kpair hM a b
    refine ⟨p, ?_⟩
    simp only [pairStepF, realize_exJ, Formula.realize_inf, realize_onBoundedFormula_formula,
      r_isPair (z := 250) (a := 0) (b := 1) _ (by omega)
        ⟨by omega, by omega, by omega⟩ ⟨by omega, by omega⟩]
    refine ⟨b, ?_, ?_⟩
    · refine (realize_congr_freeVar fun n hn => ?_).mp hb
      have h250 : n ≠ 250 := fun h => bandJ_not_mem hStep (by omega) (by omega) (h ▸ hn)
      by_cases hn1 : n = 1
      · subst hn1; simp
      · by_cases hn0 : n = 0
        · subst hn0; simp
        · simp [hn1, hn0, h250]
    · simpa [Function.update_self, Function.update_of_ne (by omega : (250 : ℕ) ≠ 1),
        Function.update_of_ne (by omega : (0 : ℕ) ≠ 1)] using hp
  obtain ⟨B, hB⟩ := ax_collJ hM pairStepF 0 250 (by omega) (by omega) (by omega) hSafePair A v hPairTot
  let inGraphF : SFormulaJ := exJ 0 (memJ 0 251 ⊓ pairStepF)
  have hSafeGraph : SafeJ inGraphF :=
    bandJ_exJ (bandJ_inf (bandJ_memJ (Or.inl (by omega)) (Or.inl (by omega))) hSafePair)
  obtain ⟨G, hG⟩ := ax_sepJ hM inGraphF 250 (by omega) hSafeGraph B (Function.update v 251 A)
  have hG_mem : ∀ p : M, MemZ p G ↔ ∃ a b : M, MemZ a A ∧ IsPairZ p a b ∧
      Formula.Realize φ (Function.update (Function.update v 0 a) 1 b) := by
    intro p
    rw [hG p]
    constructor
    · rintro ⟨_, h1⟩
      simp only [inGraphF, pairStepF, realize_exJ, Formula.realize_inf, realize_memJ,
        realize_onBoundedFormula_formula,
        r_isPair (z := 250) (a := 0) (b := 1) _ (by omega)
          ⟨by omega, by omega, by omega⟩ ⟨by omega, by omega⟩,
        Function.update_self,
        Function.update_of_ne (by omega : (251 : ℕ) ≠ 0),
        Function.update_of_ne (by omega : (251 : ℕ) ≠ 250),
        Function.update_of_ne (by omega : (250 : ℕ) ≠ 0),
        Function.update_of_ne (by omega : (250 : ℕ) ≠ 1),
        Function.update_of_ne (by omega : (0 : ℕ) ≠ 1)] at h1
      obtain ⟨a, haA, b, hφ, hp⟩ := h1
      refine ⟨a, b, haA, hp, (realize_congr_freeVar fun n hn => ?_).mp hφ⟩
      have h250 : n ≠ 250 := fun h => bandJ_not_mem hStep (by omega) (by omega) (h ▸ hn)
      have h251 : n ≠ 251 := fun h => bandJ_not_mem hStep (by omega) (by omega) (h ▸ hn)
      by_cases hn1 : n = 1
      · subst hn1; simp
      · by_cases hn0 : n = 0
        · subst hn0; simp
        · simp [hn1, hn0, h250, h251]
    · rintro ⟨a, b, haA, hp, hφ⟩
      obtain ⟨p₀, hp₀B, hp₀⟩ := hB a haA
      simp only [pairStepF, realize_exJ, Formula.realize_inf, realize_onBoundedFormula_formula,
        r_isPair (z := 250) (a := 0) (b := 1) _ (by omega)
          ⟨by omega, by omega, by omega⟩ ⟨by omega, by omega⟩,
        Function.update_self, Function.update_of_ne (by omega : (250 : ℕ) ≠ 1),
        Function.update_of_ne (by omega : (0 : ℕ) ≠ 1)] at hp₀
      obtain ⟨b₀, hb₀φ, hp₀pair⟩ := hp₀
      have hb₀φ' : Formula.Realize φ (Function.update (Function.update v 0 a) 1 b₀) := by
        refine (realize_congr_freeVar fun n hn => ?_).mp hb₀φ
        have h250 : n ≠ 250 := fun h => bandJ_not_mem hStep (by omega) (by omega) (h ▸ hn)
        by_cases hn1 : n = 1
        · subst hn1; simp
        · by_cases hn0 : n = 0
          · subst hn0; simp
          · simp [hn1, hn0, h250]
      obtain ⟨b₁, _, huniq⟩ := hfun a haA
      have hbb₀ : b = b₀ := (huniq b hφ).trans (huniq b₀ hb₀φ').symm
      have hpp₀ : p = p₀ := kpair_uniq hM hp (hbb₀ ▸ hp₀pair)
      refine ⟨hpp₀ ▸ hp₀B, ?_⟩
      simp only [inGraphF, pairStepF, realize_exJ, Formula.realize_inf, realize_memJ,
        realize_onBoundedFormula_formula,
        r_isPair (z := 250) (a := 0) (b := 1) _ (by omega)
          ⟨by omega, by omega, by omega⟩ ⟨by omega, by omega⟩,
        Function.update_self,
        Function.update_of_ne (by omega : (251 : ℕ) ≠ 0),
        Function.update_of_ne (by omega : (251 : ℕ) ≠ 250),
        Function.update_of_ne (by omega : (250 : ℕ) ≠ 0),
        Function.update_of_ne (by omega : (250 : ℕ) ≠ 1),
        Function.update_of_ne (by omega : (0 : ℕ) ≠ 1)]
      refine ⟨a, haA, b, (realize_congr_freeVar fun n hn => ?_).mp hφ, hp⟩
      have h250 : n ≠ 250 := fun h => bandJ_not_mem hStep (by omega) (by omega) (h ▸ hn)
      have h251 : n ≠ 251 := fun h => bandJ_not_mem hStep (by omega) (by omega) (h ▸ hn)
      by_cases hn1 : n = 1
      · subst hn1; simp
      · by_cases hn0 : n = 0
        · subst hn0; simp
        · simp [hn1, hn0, h250, h251]
  refine ⟨G, hG_mem, fun a b => ?_⟩
  constructor
  · rintro ⟨p, hp, hpG⟩
    obtain ⟨a', b', ha'A, hp', hφ⟩ := (hG_mem p).mp hpG
    obtain ⟨rfl, rfl⟩ := kpair_inj hM hp hp'
    exact ⟨ha'A, hφ⟩
  · rintro ⟨haA, hφ⟩
    obtain ⟨p, hp⟩ := exists_kpair hM a b
    exact ⟨p, hp, (hG_mem p).mpr ⟨a, b, haA, hp, hφ⟩⟩

private lemma mem_irrefl (x : M) : ¬ MemZ x x := by
  intro hxx
  obtain ⟨s, hs⟩ := exists_sing hM x
  obtain ⟨y, hys, hmin⟩ := ax_found hM s ⟨x, (hs x).mpr rfl⟩
  rw [(hs y).mp hys] at hmin
  exact hmin x hxx ((hs x).mpr rfl)

private lemma mem_asymm {x y : M} (h1 : MemZ x y) (h2 : MemZ y x) : False := by
  obtain ⟨d, hd⟩ := ax_pair hM x y
  obtain ⟨m, hmd, hmin⟩ := ax_found hM d ⟨x, (hd x).mpr (Or.inl rfl)⟩
  rcases (hd m).mp hmd with rfl | rfl
  · exact hmin y h2 ((hd y).mpr (Or.inr rfl))
  · exact hmin x h1 ((hd x).mpr (Or.inl rfl))

private lemma ord_trichotomy {α β : M} (hα : IsOrdZ α) (hβ : IsOrdZ β) :
    MemZ α β ∨ α = β ∨ MemZ β α := by
  have hnot : ∀ x : M, IsOrdZ x → ∀ y : M, IsOrdZ y →
      ¬ (MemZ x y ∨ x = y ∨ MemZ y x) → False := by
    intro x hx y hy hbad
    let badX : SFormulaJ := exJ 20 (incl.onBoundedFormula (isOrdF 20) ⊓
      ∼(memJ 0 20 ⊔ eqJ 0 20 ⊔ memJ 20 0))
    have hSafeX : SafeJ badX :=
      bandJ_exJ (bandJ_inf (bandJ_of_band (band_isOrdF (Or.inl (by omega))))
        (bandJ_not (bandJ_sup (bandJ_sup
          (bandJ_memJ (Or.inl (by omega)) (Or.inl (by omega)))
          (bandJ_eqJ (Or.inl (by omega)) (Or.inl (by omega))))
          (bandJ_memJ (Or.inl (by omega)) (Or.inl (by omega))))))
    obtain ⟨sx, hsx⟩ := exists_succ hM x
    obtain ⟨X, hX⟩ := ax_sepJ hM badX 0 (by omega) hSafeX sx (fun _ => x)
    have hXspec : ∀ a : M, MemZ a X ↔
        MemZ a sx ∧ ∃ b : M, IsOrdZ b ∧ ¬ (MemZ a b ∨ a = b ∨ MemZ b a) := fun a => by
      rw [hX a]; refine and_congr_right fun _ => ?_
      simp only [badX, realize_exJ, Formula.realize_inf, Formula.realize_not, Formula.realize_sup,
        realize_memJ, realize_eqJ, realize_onBoundedFormula_formula,
        r_isOrdF (α := 20) _ (Or.inl (by omega))]
      simp [and_assoc]
    obtain ⟨a, haX, hamin⟩ := ax_found hM X ⟨x, (hXspec x).mpr ⟨(hsx x).mpr (Or.inr rfl), y, hy, hbad⟩⟩
    obtain ⟨hasx, b₀, hb₀, hab₀⟩ := (hXspec a).mp haX
    have haOrd : IsOrdZ a := ord_mem (ord_succ hx hsx) hasx
    let badY : SFormulaJ := ∼(memJ 2 0 ⊔ eqJ 2 0 ⊔ memJ 0 2)
    have hSafeY : SafeJ badY :=
      bandJ_not (bandJ_sup (bandJ_sup
        (bandJ_memJ (Or.inl (by omega)) (Or.inl (by omega)))
        (bandJ_eqJ (Or.inl (by omega)) (Or.inl (by omega))))
        (bandJ_memJ (Or.inl (by omega)) (Or.inl (by omega))))
    obtain ⟨sb, hsb⟩ := exists_succ hM b₀
    obtain ⟨Y, hY⟩ := ax_sepJ hM badY 0 (by omega) hSafeY sb (Function.update (fun _ => a) 2 a)
    have hYspec : ∀ c : M, MemZ c Y ↔
        MemZ c sb ∧ ¬ (MemZ a c ∨ a = c ∨ MemZ c a) := fun c => by
      rw [hY c]; refine and_congr_right fun _ => ?_
      simp [badY, realize_memJ, realize_eqJ, and_assoc]
    obtain ⟨b, hbY, hbmin⟩ := ax_found hM Y ⟨b₀, (hYspec b₀).mpr ⟨(hsb b₀).mpr (Or.inr rfl), hab₀⟩⟩
    obtain ⟨hbsb, hab⟩ := (hYspec b).mp hbY
    have hbOrd : IsOrdZ b := ord_mem (ord_succ hb₀ hsb) hbsb
    refine hab (Or.inr (Or.inl (ax_ext hM a b fun z => ⟨fun hza => ?_, fun hzb => ?_⟩)))
    · have htri : MemZ z b ∨ z = b ∨ MemZ b z := by
        by_contra hno
        exact hamin z hza ((hXspec z).mpr ⟨(ord_succ hx hsx).1 a hasx z hza, b, hbOrd, hno⟩)
      rcases htri with h | rfl | h
      · exact h
      · exact absurd (Or.inr (Or.inr hza)) hab
      · exact absurd (Or.inr (Or.inr (haOrd.1 z hza b h))) hab
    · have htri : MemZ a z ∨ a = z ∨ MemZ z a := by
        by_contra hno
        exact hbmin z hzb ((hYspec z).mpr ⟨(ord_succ hb₀ hsb).1 b hbsb z hzb, hno⟩)
      rcases htri with h | rfl | h
      · exact absurd (Or.inl (hbOrd.1 z hzb a h)) hab
      · exact absurd (Or.inl hzb) hab
      · exact h
  by_contra hno
  exact hnot α hα β hβ hno

/-! #### Elementary transport under `j` -/

private lemma j_mem (x y : M) : MemZ x y ↔ MemZ (jApp x) (jApp y) := by
  have h := ax_elem hM (mem 0 1) (Function.update (fun _ => y) 0 x)
  simpa [realize_mem, Function.comp] using h

private lemma j_inj {x y : M} (h : jApp x = jApp y) : x = y := by
  have h1 := ax_elem hM (eq 0 1) (Function.update (fun _ => y) 0 x)
  simpa [realize_eq, Function.comp] using h1.mpr h

private lemma j_sub (x y : M) : SubZ x y ↔ SubZ (jApp x) (jApp y) := by
  have h := ax_elem hM (subset 0 1) (Function.update (fun _ => y) 0 x)
  simpa [r_subset (x := 0) (y := 1) _ (by omega) (by omega), Function.comp] using h

private lemma j_emp {e : M} (he : IsEmpZ e) : jApp e = e := by
  have h := ax_elem hM (isEmpty 0) (fun _ => e)
  simp only [r_isEmpty (x := 0) _ (by omega), Function.comp] at h
  have hj : IsEmpZ (jApp e) := h.mp he
  exact ax_ext hM (jApp e) e fun z => ⟨fun hz => absurd hz (hj z), fun hz => absurd hz (he z)⟩

private lemma j_succ {s a : M} (hs : IsSuccZ s a) : IsSuccZ (jApp s) (jApp a) := by
  have h := ax_elem hM (isSucc 0 1) (Function.update (fun _ => a) 0 s)
  simp only [r_isSucc (s := 0) (z := 1) _ (by omega) (by omega), Function.comp,
    Function.update_self, Function.update_of_ne (by omega : (1 : ℕ) ≠ 0)] at h
  exact h.mp hs

private lemma j_pairIn (f a b : M) : PairInZ f a b ↔ PairInZ (jApp f) (jApp a) (jApp b) := by
  let v : ℕ → M := Function.update (Function.update (Function.update (fun _ => f) 0 f) 1 a) 2 b
  have h := ax_elem hM (pairIn 0 1 2) v
  simp only [r_pairIn (f := 0) (a := 1) (b := 2) _ (by omega)
    ⟨by omega, by omega, by omega, by omega⟩ ⟨by omega, by omega, by omega⟩, v, Function.comp] at h
  simpa using h

private lemma j_fun {f A B : M} (h : IsFunZ f A B) : IsFunZ (jApp f) (jApp A) (jApp B) := by
  let v : ℕ → M := Function.update (Function.update (Function.update (fun _ => f) 0 f) 1 A) 2 B
  have h1 : Formula.Realize (isFunF 0 1 2) v := by
    rw [r_isFunF v (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega))]
    simpa [v] using h
  have h2 := (ax_elem hM (isFunF 0 1 2) v).mp h1
  rw [r_isFunF (jApp ∘ v) (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega))] at h2
  simpa [v] using h2

private lemma j_memHom {h A B : M} (hh : IsMemHomZ h A B) :
    IsMemHomZ (jApp h) (jApp A) (jApp B) := by
  let v : ℕ → M := Function.update (Function.update (Function.update (fun _ => h) 0 h) 1 A) 2 B
  have h1 : Formula.Realize (isMemHomF 0 1 2) v := by
    rw [r_isMemHomF v (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega))]
    simpa [v] using hh
  have h2 := (ax_elem hM (isMemHomF 0 1 2) v).mp h1
  rw [r_isMemHomF (jApp ∘ v) (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega))] at h2
  simpa [v] using h2

private lemma j_ord (α : M) : IsOrdZ α ↔ IsOrdZ (jApp α) := by
  have h := ax_elem hM (isOrdF 0) (fun _ => α)
  simpa [r_isOrdF (α := 0) _ (Or.inl (by omega)), Function.comp] using h

private lemma j_vseq (s α : M) : IsVSeqZ s α ↔ IsVSeqZ (jApp s) (jApp α) := by
  have h := ax_elem hM (isVSeqF 0 1) (Function.update (fun _ => α) 0 s)
  simpa [r_isVSeqF (s := 0) (α := 1) _ (Or.inl (by omega)) (Or.inl (by omega)), Function.comp] using h

private lemma j_vat (u α : M) : IsVAtZ u α ↔ IsVAtZ (jApp u) (jApp α) := by
  have h := ax_elem hM (isVAtF 0 1) (Function.update (fun _ => α) 0 u)
  simpa [r_isVAtF (u := 0) (α := 1) _ (Or.inl (by omega)) (Or.inl (by omega)), Function.comp] using h

private lemma j_omega {w : M} (hw : IsOmegaZ w) : jApp w = w := by
  have h := ax_elem hM (isOmegaF 0) (fun _ => w)
  simp only [r_isOmegaF (w := 0) _ (Or.inl (by omega)), Function.comp] at h
  have hjw : IsOmegaZ (jApp w) := h.mp hw
  exact ax_ext hM (jApp w) w fun z => ⟨fun hz => hjw.2 w hw.1 z hz, fun hz => hw.2 (jApp w) hjw.1 z hz⟩

private lemma j_inter {c a b : M} (h : ∀ z : M, MemZ z c ↔ MemZ z a ∧ MemZ z b) :
    ∀ z : M, MemZ z (jApp c) ↔ MemZ z (jApp a) ∧ MemZ z (jApp b) := by
  let v : ℕ → M := Function.update (Function.update (Function.update (fun _ => c) 0 c) 1 a) 2 b
  have h1 : Formula.Realize (isInterF 0 1 2) v := by
    rw [r_isInterF v (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega))]
    simpa [v] using h
  have h2 := (ax_elem hM (isInterF 0 1 2) v).mp h1
  rw [r_isInterF (jApp ∘ v) (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega))] at h2
  simpa [v] using h2

private lemma j_unionImg {u w seq : M}
    (h : ∀ z : M, MemZ z u ↔ ∃ n y : M, MemZ n w ∧ PairInZ seq n y ∧ MemZ z y) :
    ∀ z : M, MemZ z (jApp u) ↔ ∃ n y : M, MemZ n (jApp w) ∧ PairInZ (jApp seq) n y ∧ MemZ z y := by
  let v : ℕ → M := Function.update (Function.update (Function.update (fun _ => u) 0 u) 1 w) 2 seq
  have h1 : Formula.Realize (isUnionImgF 0 1 2) v := by
    rw [r_isUnionImgF v (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega))]
    simpa [v] using h
  have h2 := (ax_elem hM (isUnionImgF 0 1 2) v).mp h1
  rw [r_isUnionImgF (jApp ∘ v) (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega))] at h2
  simpa [v] using h2

private lemma j_liftApp {f A B s β : M} (h : IsLiftAppZ f A B s β) :
    IsLiftAppZ (jApp f) (jApp A) (jApp B) (jApp s) (jApp β) := by
  let v : ℕ → M := Function.update (Function.update (Function.update (Function.update
    (Function.update (fun _ => f) 0 f) 1 A) 2 B) 3 s) 4 β
  have h1 : Formula.Realize (isLiftAppF 0 1 2 3 4) v := by
    rw [r_isLiftAppF v (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega))
      (Or.inl (by omega)) (Or.inl (by omega))]
    simpa [v] using h
  have h2 := (ax_elem hM (isLiftAppF 0 1 2 3 4) v).mp h1
  rw [r_isLiftAppF (jApp ∘ v) (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega))
    (Or.inl (by omega)) (Or.inl (by omega))] at h2
  simpa [v] using h2

private lemma j_fixedPres {f g u : M}
    (h : ∀ x : M, MemZ x u → PairInZ f x x → PairInZ g x x) :
    ∀ x : M, MemZ x (jApp u) → PairInZ (jApp f) x x → PairInZ (jApp g) x x := by
  let v : ℕ → M := Function.update (Function.update (Function.update (fun _ => f) 0 f) 1 g) 2 u
  have h1 : Formula.Realize (isFixedPresF 0 1 2) v := by
    rw [r_isFixedPresF v (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega))]
    simpa [v] using h
  have h2 := (ax_elem hM (isFixedPresF 0 1 2) v).mp h1
  rw [r_isFixedPresF (jApp ∘ v) (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega))] at h2
  simpa [v] using h2

private lemma j_allFixedBelow {w F α : M}
    (h : ∀ γ : M, MemZ γ α → ∃ n fn : M, MemZ n w ∧ PairInZ F n fn ∧ PairInZ fn γ γ) :
    ∀ γ : M, MemZ γ (jApp α) → ∃ n fn : M, MemZ n (jApp w) ∧ PairInZ (jApp F) n fn ∧ PairInZ fn γ γ := by
  let v : ℕ → M := Function.update (Function.update (Function.update (fun _ => w) 0 w) 1 F) 2 α
  have h1 : Formula.Realize (allFixedBelowF 0 1 2) v := by
    rw [r_allFixedBelowF v (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega))]
    simpa [v] using h
  have h2 := (ax_elem hM (allFixedBelowF 0 1 2) v).mp h1
  rw [r_allFixedBelowF (jApp ∘ v) (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega))] at h2
  simpa [v] using h2

private lemma j_ord_le {α : M} (hα : IsOrdZ α) : MemZ α (jApp α) ∨ α = jApp α := by
  by_contra hno
  have hlt : MemZ (jApp α) α := by
    rcases ord_trichotomy hM hα ((j_ord hM α).mp hα) with h | h | h
    · exact absurd (Or.inl h) hno
    · exact absurd (Or.inr h) hno
    · exact h
  let ltF : SFormulaJ := exJ 20 (Term.equal (jTerm 0) (Term.var 20) ⊓ memJ 20 0)
  have hSafe : SafeJ ltF :=
    bandJ_exJ (bandJ_inf (bandJ_jEq (Or.inl (by omega)) (Or.inl (by omega)))
      (bandJ_memJ (Or.inl (by omega)) (Or.inl (by omega))))
  obtain ⟨sα, hsα⟩ := exists_succ hM α
  obtain ⟨B, hB⟩ := ax_sepJ hM ltF 0 (by omega) hSafe sα (fun _ => α)
  have hBspec : ∀ γ : M, MemZ γ B ↔ MemZ γ sα ∧ MemZ (jApp γ) γ := fun γ => by
    rw [hB γ]; refine and_congr_right fun _ => ?_
    simp [ltF, realize_exJ, Formula.realize_inf, Formula.realize_equal, realize_jTerm,
      Term.realize_var, realize_memJ]
  obtain ⟨γ, hγB, hmin⟩ := ax_found hM B ⟨α, (hBspec α).mpr ⟨(hsα α).mpr (Or.inr rfl), hlt⟩⟩
  obtain ⟨hγsα, hjγ⟩ := (hBspec γ).mp hγB
  exact hmin (jApp γ) hjγ ((hBspec (jApp γ)).mpr
    ⟨(ord_succ hα hsα).1 γ hγsα (jApp γ) hjγ, (j_mem hM (jApp γ) γ).mp hjγ⟩)

/-! #### `ω`, induction, and generic `ω`-recursion -/

private lemma exists_omega [Nonempty M] : ∃ w : M, IsOmegaZ w := by
  obtain ⟨w₀, hw₀⟩ := ax_infinity hM
  let inAllIndF : SFormulaJ := allJ 20 (incl.onBoundedFormula (isInductive 20) ⟹ memJ 0 20)
  have hSafe : SafeJ inAllIndF :=
    bandJ_allJ (bandJ_imp (bandJ_of_band (band_isInductive (Or.inl (by omega))))
      (bandJ_memJ (Or.inl (by omega)) (Or.inl (by omega))))
  obtain ⟨w, hw⟩ := ax_sepJ hM inAllIndF 0 (by omega) hSafe w₀ (fun _ => w₀)
  have hwspec : ∀ z : M, MemZ z w ↔ MemZ z w₀ ∧ ∀ u : M, IsIndZ u → MemZ z u := fun z => by
    rw [hw z]
    simp only [inAllIndF, realize_allJ, Formula.realize_imp, realize_onBoundedFormula_formula,
      r_isInductive (w := 20) _ (Or.inl (by omega)), realize_memJ]
    simp
  refine ⟨w, ⟨?_, ?_⟩, fun u hu z hzw => ((hwspec z).mp hzw).2 u hu⟩
  · obtain ⟨e, he, hew₀⟩ := hw₀.1
    refine ⟨e, he, (hwspec e).mpr ⟨hew₀, fun u hu => ?_⟩⟩
    obtain ⟨e', he', he'u⟩ := hu.1
    rw [ax_ext hM e e' (fun z => ⟨fun h => absurd h (he z), fun h => absurd h (he' z)⟩)]
    exact he'u
  · intro a haw
    obtain ⟨haw₀, haall⟩ := (hwspec a).mp haw
    obtain ⟨s, hs, hsw₀⟩ := hw₀.2 a haw₀
    refine ⟨s, hs, (hwspec s).mpr ⟨hsw₀, fun u hu => ?_⟩⟩
    obtain ⟨s', hs', hs'u⟩ := hu.2 a (haall u hu)
    rw [succ_uniq hM hs hs']
    exact hs'u

private lemma omega_indJ {w : M} (hw : IsOmegaZ w) (φ : SFormulaJ) (hSafe : SafeJ φ) (v : ℕ → M)
    (h0 : ∀ e : M, IsEmpZ e → Formula.Realize φ (Function.update v 0 e))
    (hstep : ∀ n s : M, MemZ n w → IsSuccZ s n →
      Formula.Realize φ (Function.update v 0 n) → Formula.Realize φ (Function.update v 0 s)) :
    ∀ n : M, MemZ n w → Formula.Realize φ (Function.update v 0 n) := by
  obtain ⟨B, hB⟩ := ax_sepJ hM φ 0 (by omega) hSafe w v
  have hBind : IsIndZ B := by
    refine ⟨?_, ?_⟩
    · obtain ⟨e, he, hew⟩ := hw.1.1
      exact ⟨e, he, (hB e).mpr ⟨hew, h0 e he⟩⟩
    · intro a haB
      obtain ⟨haw, hφa⟩ := (hB a).mp haB
      obtain ⟨s, hs, hsw⟩ := hw.1.2 a haw
      exact ⟨s, hs, (hB s).mpr ⟨hsw, hstep a s haw hs hφa⟩⟩
  intro n hnw
  exact ((hB n).mp (hw.2 B hBind n hnw)).2

private lemma omega_ord {w : M} (hw : IsOmegaZ w) : IsOrdZ w := by
  have hmem_ord : ∀ n : M, MemZ n w → IsOrdZ n := by
    have hSafe : SafeJ (incl.onBoundedFormula (isOrdF 0)) :=
      bandJ_of_band (band_isOrdF (Or.inl (by omega)))
    have h := omega_indJ hM hw (incl.onBoundedFormula (isOrdF 0)) hSafe (fun _ => w)
      (fun e he => by simpa [realize_onBoundedFormula_formula, r_isOrdF (α := 0) _ (Or.inl (by omega))] using ord_emp he)
      (fun n s _ hs ih => by
        have ihn : IsOrdZ n := by simpa [realize_onBoundedFormula_formula, r_isOrdF (α := 0) _ (Or.inl (by omega))] using ih
        simpa [realize_onBoundedFormula_formula, r_isOrdF (α := 0) _ (Or.inl (by omega))] using ord_succ ihn hs)
    intro n hnw
    simpa [realize_onBoundedFormula_formula, r_isOrdF (α := 0) _ (Or.inl (by omega))] using h n hnw
  have hsub : ∀ n : M, MemZ n w → SubZ n w := by
    have hSafe : SafeJ (incl.onBoundedFormula (subset 0 1)) :=
      bandJ_of_band (band_subset (Or.inl (by omega)) (Or.inl (by omega)))
    let vw : ℕ → M := Function.update (fun _ => w) 1 w
    have h := omega_indJ hM hw (incl.onBoundedFormula (subset 0 1)) hSafe vw
      (fun e he => by
        simp only [realize_onBoundedFormula_formula, r_subset (x := 0) (y := 1) _ (by omega) (by omega), vw,
          Function.update_self, Function.update_of_ne (by omega : (1 : ℕ) ≠ 0)]
        exact fun z hz => absurd hz (he z))
      (fun n s hnw hs ih => by
        simp only [realize_onBoundedFormula_formula, r_subset (x := 0) (y := 1) _ (by omega) (by omega), vw,
          Function.update_self, Function.update_of_ne (by omega : (1 : ℕ) ≠ 0)] at ih ⊢
        intro z hzs
        rcases (hs z).mp hzs with hzn | rfl
        · exact ih z hzn
        · exact hnw)
    intro n hnw
    simpa [realize_onBoundedFormula_formula, r_subset (x := 0) (y := 1) _ (by omega) (by omega), vw] using h n hnw
  exact ⟨hsub, fun n hnw => (hmem_ord n hnw).1⟩

private lemma j_fixes_omega {w : M} (hw : IsOmegaZ w) : ∀ n : M, MemZ n w → jApp n = n := by
  let fixF : SFormulaJ := Term.equal (jTerm 0) (Term.var 0)
  have hSafe : SafeJ fixF := bandJ_jEq (Or.inl (by omega)) (Or.inl (by omega))
  have h := omega_indJ hM hw fixF hSafe (fun _ => w)
    (fun e he => by simpa [fixF, Formula.realize_equal, realize_jTerm, Term.realize_var] using j_emp hM he)
    (fun n s _ hs ih => by
      have ihn : jApp n = n := by simpa [fixF, Formula.realize_equal, realize_jTerm, Term.realize_var] using ih
      have hjs : IsSuccZ (jApp s) n := ihn ▸ j_succ hM hs
      simpa [fixF, Formula.realize_equal, realize_jTerm, Term.realize_var] using succ_uniq hM hjs hs)
  intro n hnw
  simpa [fixF, Formula.realize_equal, realize_jTerm, Term.realize_var] using h n hnw

/-- Generic `ω`-recursion for any `StepSafeJ` functional step relation `step : M → M`
represented on variables `23` (input) and `24` (output), with parameters outside `{0, 1, 2, 20..26}`. -/
private lemma omega_recJ {w : M} (hw : IsOmegaZ w) (stepF : SFormulaJ) (hStepSafe : StepSafeJ stepF)
    (hStepFv : ∀ k : ℕ, k ∈ stepF.freeVarFinset → k = 23 ∨ k = 24)
    (step : M → M)
    (hstep_r : ∀ (v : ℕ → M) (y₁ y₂ : M),
      Formula.Realize stepF (Function.update (Function.update v 23 y₁) 24 y₂) ↔ y₂ = step y₁)
    (a₀ : M) :
    ∃ f : M,
      (∀ n : M, MemZ n w → ∃ y : M, PairInZ f n y) ∧
      (∀ n y₁ y₂ : M, MemZ n w → PairInZ f n y₁ → PairInZ f n y₂ → y₁ = y₂) ∧
      (∀ e : M, IsEmpZ e → PairInZ f e a₀) ∧
      (∀ n s y₁ y₂ : M, MemZ n w → IsSuccZ s n → PairInZ f n y₁ → PairInZ f s y₂ → y₂ = step y₁) := by
  let approxF : SFormulaJ :=
    exJ 20 (incl.onBoundedFormula (isSucc 20 0) ⊓
      allJ 21 (memJ 21 1 ⟹ exJ 22 (memJ 22 20 ⊓ exJ 23 (incl.onBoundedFormula (isPair 21 22 23)))) ⊓
      allJ 22 (memJ 22 20 ⟹ exJ 23 (incl.onBoundedFormula (pairIn 1 22 23))) ⊓
      allJ 22 (allJ 23 (allJ 24 ((incl.onBoundedFormula (pairIn 1 22 23) ⊓
        incl.onBoundedFormula (pairIn 1 22 24)) ⟹ eqJ 23 24))) ⊓
      allJ 25 (incl.onBoundedFormula (isEmpty 25) ⟹ incl.onBoundedFormula (pairIn 1 25 2)) ⊓
      allJ 22 (allJ 26 (allJ 23 (allJ 24
        ((memJ 22 0 ⊓ incl.onBoundedFormula (isSucc 26 22) ⊓
          incl.onBoundedFormula (pairIn 1 22 23) ⊓ incl.onBoundedFormula (pairIn 1 26 24)) ⟹
          stepF)))))
  have hStepApprox : StepSafeJ approxF :=
    bandJ_exJ (bandJ_inf (bandJ_inf (bandJ_inf (bandJ_inf (bandJ_inf
      (bandJ_of_band (band_isSucc (Or.inl (by omega)) (Or.inl (by omega))))
      (bandJ_allJ (bandJ_imp (bandJ_memJ (Or.inl (by omega)) (Or.inl (by omega)))
        (bandJ_exJ (bandJ_inf (bandJ_memJ (Or.inl (by omega)) (Or.inl (by omega)))
          (bandJ_exJ (bandJ_of_band (band_isPair (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega))))))))))
      (bandJ_allJ (bandJ_imp (bandJ_memJ (Or.inl (by omega)) (Or.inl (by omega)))
        (bandJ_exJ (bandJ_of_band (band_pairIn (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega))))))))
      (bandJ_allJ (bandJ_allJ (bandJ_allJ (bandJ_imp
        (bandJ_inf (bandJ_of_band (band_pairIn (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega))))
          (bandJ_of_band (band_pairIn (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega)))))
        (bandJ_eqJ (Or.inl (by omega)) (Or.inl (by omega))))))))
      (bandJ_allJ (bandJ_imp (bandJ_of_band (band_isEmpty (Or.inl (by omega))))
        (bandJ_of_band (band_pairIn (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega)))))))
      (bandJ_allJ (bandJ_allJ (bandJ_allJ (bandJ_allJ (bandJ_imp
        (bandJ_inf (bandJ_inf (bandJ_inf (bandJ_memJ (Or.inl (by omega)) (Or.inl (by omega)))
          (bandJ_of_band (band_isSucc (Or.inl (by omega)) (Or.inl (by omega)))))
          (bandJ_of_band (band_pairIn (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega)))))
          (bandJ_of_band (band_pairIn (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega)))))
        hStepSafe))))))
  let va : ℕ → M := Function.update (fun _ => a₀) 2 a₀
  let IsApprox (n g : M) : Prop :=
    ∃ s : M, IsSuccZ s n ∧
      (∀ p : M, MemZ p g → ∃ i : M, MemZ i s ∧ ∃ y : M, IsPairZ p i y) ∧
      (∀ i : M, MemZ i s → ∃ y : M, PairInZ g i y) ∧
      (∀ i y₁ y₂ : M, PairInZ g i y₁ → PairInZ g i y₂ → y₁ = y₂) ∧
      (∀ e : M, IsEmpZ e → PairInZ g e a₀) ∧
      (∀ i i' y₁ y₂ : M, MemZ i n → IsSuccZ i' i → PairInZ g i y₁ → PairInZ g i' y₂ → y₂ = step y₁)
  have happrox : ∀ n g : M, Formula.Realize approxF (Function.update (Function.update va 0 n) 1 g) ↔
      IsApprox n g := by
    intro n g
    simp only [approxF, IsApprox, realize_exJ, realize_allJ, Formula.realize_inf, Formula.realize_imp,
      realize_memJ, realize_eqJ, realize_onBoundedFormula_formula,
      r_isSucc (s := 20) (z := 0) _ (by omega) (by omega),
      r_isPair (z := 21) (a := 22) (b := 23) _ (by omega)
        ⟨by omega, by omega, by omega⟩ ⟨by omega, by omega⟩,
      r_pairIn (f := 1) (a := 22) (b := 23) _ (by omega)
        ⟨by omega, by omega, by omega, by omega⟩ ⟨by omega, by omega, by omega⟩,
      r_pairIn (f := 1) (a := 22) (b := 24) _ (by omega)
        ⟨by omega, by omega, by omega, by omega⟩ ⟨by omega, by omega, by omega⟩,
      r_isEmpty (x := 25) _ (by omega),
      r_pairIn (f := 1) (a := 25) (b := 2) _ (by omega)
        ⟨by omega, by omega, by omega, by omega⟩ ⟨by omega, by omega, by omega⟩,
      r_isSucc (s := 26) (z := 22) _ (by omega) (by omega),
      r_pairIn (f := 1) (a := 26) (b := 24) _ (by omega)
        ⟨by omega, by omega, by omega, by omega⟩ ⟨by omega, by omega, by omega⟩]
    refine exists_congr fun s => ?_
    have hstep_eq : ∀ i i' y₁ y₂ : M,
        Formula.Realize stepF
          (Function.update (Function.update (Function.update (Function.update
            (Function.update (Function.update (Function.update va 0 n) 1 g) 20 s) 22 i) 26 i') 23 y₁) 24 y₂) ↔
        y₂ = step y₁ := fun i i' y₁ y₂ => by
      have hcongr := realize_congr_freeVar (φ := stepF)
        (v₁ := Function.update (Function.update (Function.update (Function.update
            (Function.update (Function.update (Function.update va 0 n) 1 g) 20 s) 22 i) 26 i') 23 y₁) 24 y₂)
        (v₂ := Function.update (Function.update va 23 y₁) 24 y₂) fun k hk => by
          rcases hStepFv k hk with rfl | rfl <;> simp
      exact hcongr.trans (hstep_r va y₁ y₂)
    simp only [hstep_eq, va, Function.update_self,
      Function.update_of_ne (by omega : (0 : ℕ) ≠ 1),
      Function.update_of_ne (by omega : (0 : ℕ) ≠ 20),
      Function.update_of_ne (by omega : (0 : ℕ) ≠ 22),
      Function.update_of_ne (by omega : (0 : ℕ) ≠ 23),
      Function.update_of_ne (by omega : (0 : ℕ) ≠ 24),
      Function.update_of_ne (by omega : (0 : ℕ) ≠ 26),
      Function.update_of_ne (by omega : (1 : ℕ) ≠ 20),
      Function.update_of_ne (by omega : (1 : ℕ) ≠ 21),
      Function.update_of_ne (by omega : (1 : ℕ) ≠ 22),
      Function.update_of_ne (by omega : (1 : ℕ) ≠ 23),
      Function.update_of_ne (by omega : (1 : ℕ) ≠ 24),
      Function.update_of_ne (by omega : (1 : ℕ) ≠ 25),
      Function.update_of_ne (by omega : (1 : ℕ) ≠ 26),
      Function.update_of_ne (by omega : (2 : ℕ) ≠ 0),
      Function.update_of_ne (by omega : (2 : ℕ) ≠ 1),
      Function.update_of_ne (by omega : (2 : ℕ) ≠ 20),
      Function.update_of_ne (by omega : (2 : ℕ) ≠ 25),
      Function.update_of_ne (by omega : (20 : ℕ) ≠ 21),
      Function.update_of_ne (by omega : (20 : ℕ) ≠ 22),
      Function.update_of_ne (by omega : (21 : ℕ) ≠ 22),
      Function.update_of_ne (by omega : (21 : ℕ) ≠ 23),
      Function.update_of_ne (by omega : (22 : ℕ) ≠ 23),
      Function.update_of_ne (by omega : (22 : ℕ) ≠ 24),
      Function.update_of_ne (by omega : (22 : ℕ) ≠ 26),
      Function.update_of_ne (by omega : (23 : ℕ) ≠ 24),
      Function.update_of_ne (by omega : (26 : ℕ) ≠ 23),
      Function.update_of_ne (by omega : (26 : ℕ) ≠ 24)]
    constructor
    · rintro ⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩
      exact ⟨h1, h2, h3, fun i y₁ y₂ p1 p2 => h4 i y₁ y₂ ⟨p1, p2⟩, h5,
        fun i i' y₁ y₂ a b c d => h6 i i' y₁ y₂ ⟨⟨⟨a, b⟩, c⟩, d⟩⟩
    · rintro ⟨h1, h2, h3, h4, h5, h6⟩
      exact ⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, fun i y₁ y₂ ⟨p1, p2⟩ => h4 i y₁ y₂ p1 p2⟩, h5⟩,
        fun i i' y₁ y₂ ⟨⟨⟨a, b⟩, c⟩, d⟩ => h6 i i' y₁ y₂ a b c d⟩
  have hagree : ∀ n m g₁ g₂ : M, MemZ n w → MemZ m w → IsApprox n g₁ → IsApprox m g₂ →
      ∀ i y₁ y₂ : M, MemZ i w → PairInZ g₁ i y₁ → PairInZ g₂ i y₂ → y₁ = y₂ := by
    intro n m g₁ g₂ hnw hmw hg₁ hg₂
    let agF : SFormulaJ := allJ 20 (allJ 21
      ((incl.onBoundedFormula (pairIn 2 0 20) ⊓ incl.onBoundedFormula (pairIn 3 0 21)) ⟹ eqJ 20 21))
    have hSafeAg : SafeJ agF :=
      bandJ_allJ (bandJ_allJ (bandJ_imp
        (bandJ_inf (bandJ_of_band (band_pairIn (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega))))
          (bandJ_of_band (band_pairIn (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega)))))
        (bandJ_eqJ (Or.inl (by omega)) (Or.inl (by omega)))))
    let vag : ℕ → M := Function.update (Function.update (fun _ => w) 2 g₁) 3 g₂
    have hag : ∀ i : M, Formula.Realize agF (Function.update vag 0 i) ↔
        ∀ y₁ y₂ : M, PairInZ g₁ i y₁ → PairInZ g₂ i y₂ → y₁ = y₂ := fun i => by
      simp only [agF, realize_allJ, Formula.realize_imp, Formula.realize_inf, realize_eqJ,
        realize_onBoundedFormula_formula,
        r_pairIn (f := 2) (a := 0) (b := 20) _ (by omega)
          ⟨by omega, by omega, by omega, by omega⟩ ⟨by omega, by omega, by omega⟩,
        r_pairIn (f := 3) (a := 0) (b := 21) _ (by omega)
          ⟨by omega, by omega, by omega, by omega⟩ ⟨by omega, by omega, by omega⟩]
      simp [vag]
    intro i y₁ y₂ hiw p1 p2
    refine (hag i).mp (omega_indJ hM hw agF hSafeAg vag ?_ ?_ i hiw) y₁ y₂ p1 p2
    · intro e he
      refine (hag e).mpr fun y₁ y₂ p1' p2' => ?_
      exact (hg₁.choose_spec.2.2.2.1 e y₁ a₀ p1' (hg₁.choose_spec.2.2.2.2.1 e he)).trans
        (hg₂.choose_spec.2.2.2.1 e y₂ a₀ p2' (hg₂.choose_spec.2.2.2.2.1 e he)).symm
    · intro k s hkw hs ih
      have ih' := (hag k).mp ih
      refine (hag s).mpr fun y₁ y₂ ⟨p1', hp1', h1⟩ ⟨p2', hp2', h2⟩ => ?_
      rcases hg₁ with ⟨sn, hsn, hdom1, htot1, _, _, hst1⟩
      rcases hg₂ with ⟨sm, hsm, hdom2, htot2, _, _, hst2⟩
      obtain ⟨i1, hi1, _, hq1⟩ := hdom1 p1' h1
      obtain ⟨rfl, _⟩ := kpair_inj hM hp1' hq1
      obtain ⟨i2, hi2, _, hq2⟩ := hdom2 p2' h2
      obtain ⟨rfl, _⟩ := kpair_inj hM hp2' hq2
      have hkn : MemZ k n := by
        rcases (hsn s).mp hi1 with h | rfl
        · exact (ord_mem (omega_ord hM hw) hnw).1 s h k ((hs k).mpr (Or.inr rfl))
        · exact (hs k).mpr (Or.inr rfl)
      have hkm : MemZ k m := by
        rcases (hsm s).mp hi2 with h | rfl
        · exact (ord_mem (omega_ord hM hw) hmw).1 s h k ((hs k).mpr (Or.inr rfl))
        · exact (hs k).mpr (Or.inr rfl)
      obtain ⟨z₁, hz₁⟩ := htot1 k ((hsn k).mpr (Or.inl hkn))
      obtain ⟨z₂, hz₂⟩ := htot2 k ((hsm k).mpr (Or.inl hkm))
      have hz : z₁ = z₂ := ih' z₁ z₂ hz₁ hz₂
      rw [hst1 k s z₁ y₁ hkn hs hz₁ ⟨p1', hp1', h1⟩, hst2 k s z₂ y₂ hkm hs hz₂ ⟨p2', hp2', h2⟩, hz]
  have huniq : ∀ n g₁ g₂ : M, MemZ n w → IsApprox n g₁ → IsApprox n g₂ → g₁ = g₂ := by
    intro n g₁ g₂ hnw hg₁ hg₂
    have ⟨s₁, hs₁, hdom1, htot1, _, _, _⟩ := hg₁
    have ⟨s₂, hs₂, hdom2, htot2, _, _, _⟩ := hg₂
    have hsEq : s₁ = s₂ := succ_uniq hM hs₁ hs₂
    subst hsEq
    have hsw : SubZ s₁ w := fun i hi => by
      rcases (hs₁ i).mp hi with h | rfl
      · exact (omega_ord hM hw).1 n hnw i h
      · exact hnw
    apply ax_ext hM g₁ g₂
    intro p
    constructor
    · intro hp1
      obtain ⟨i, his, y₁, hp⟩ := hdom1 p hp1
      obtain ⟨y₂, p₂, hp₂, hp₂g2⟩ := htot2 i his
      have hy : y₁ = y₂ := hagree n n g₁ g₂ hnw hnw hg₁ hg₂ i y₁ y₂ (hsw i his) ⟨p, hp, hp1⟩ ⟨p₂, hp₂, hp₂g2⟩
      subst hy
      exact kpair_uniq hM hp hp₂ ▸ hp₂g2
    · intro hp2
      obtain ⟨i, his, y₂, hp⟩ := hdom2 p hp2
      obtain ⟨y₁, p₁, hp₁, hp₁g1⟩ := htot1 i his
      have hy : y₁ = y₂ := hagree n n g₁ g₂ hnw hnw hg₁ hg₂ i y₁ y₂ (hsw i his) ⟨p₁, hp₁, hp₁g1⟩ ⟨p, hp, hp2⟩
      subst hy
      exact kpair_uniq hM hp hp₁ ▸ hp₁g1
  have hex : ∀ n : M, MemZ n w → ∃ g : M, IsApprox n g := by
    let exF : SFormulaJ := exJ 1 approxF
    have hSafeEx : SafeJ exF := bandJ_exJ (bandJ_mono (by omega) hStepApprox)
    have hexF : ∀ n : M, Formula.Realize exF (Function.update va 0 n) ↔ ∃ g : M, IsApprox n g := fun n => by
      simp only [exF, realize_exJ]; exact exists_congr fun g => happrox n g
    intro n hnw
    refine (hexF n).mp (omega_indJ hM hw exF hSafeEx va ?_ ?_ n hnw)
    · intro e he
      refine (hexF e).mpr ?_
      obtain ⟨se, hse⟩ := exists_succ hM e
      obtain ⟨p0, hp0⟩ := exists_kpair hM e a₀
      obtain ⟨g, hg⟩ := exists_sing hM p0
      refine ⟨g, se, hse, ?_, ?_, ?_, ?_, ?_⟩
      · intro p hpg; rw [(hg p).mp hpg]; exact ⟨e, (hse e).mpr (Or.inr rfl), a₀, hp0⟩
      · intro i hi
        rcases (hse i).mp hi with hie | rfl
        · exact absurd hie (he i)
        · exact ⟨a₀, p0, hp0, (hg p0).mpr rfl⟩
      · intro i y₁ y₂ ⟨p1, hp1, h1⟩ ⟨p2, hp2, h2⟩
        rw [(hg p1).mp h1] at hp1; rw [(hg p2).mp h2] at hp2
        exact (kpair_inj hM hp1 hp2).2
      · intro e' he'
        rw [ax_ext hM e' e fun z => ⟨fun h => absurd h (he' z), fun h => absurd h (he z)⟩]
        exact ⟨p0, hp0, (hg p0).mpr rfl⟩
      · intro i _ _ _ hie; exact absurd hie (he i)
    · intro n s hnw hs ih
      obtain ⟨g, sn, hsn, hdom, htot, huniqG, hemp, hst⟩ := (hexF n).mp ih
      have hss_eq : s = sn := succ_uniq hM hs hsn
      subst hss_eq
      obtain ⟨yn, hyn⟩ := htot n ((hsn n).mpr (Or.inr rfl))
      obtain ⟨p_new, hp_new⟩ := exists_kpair hM s (step yn)
      obtain ⟨sp, hsp⟩ := exists_sing hM p_new
      obtain ⟨g', hg'⟩ := exists_bunion hM g sp
      obtain ⟨ss, hss⟩ := exists_succ hM s
      have hne_s : ∀ i : M, MemZ i s → i ≠ s := fun i his h => mem_irrefl hM s (h ▸ his)
      refine (hexF s).mpr ⟨g', ss, hss, ?_, ?_, ?_, ?_, ?_⟩
      · intro p hpg'
        rcases (hg' p).mp hpg' with hpg | hpsp
        · obtain ⟨i, his, y, hp⟩ := hdom p hpg
          exact ⟨i, (hss i).mpr (Or.inl his), y, hp⟩
        · rw [(hsp p).mp hpsp]; exact ⟨s, (hss s).mpr (Or.inr rfl), step yn, hp_new⟩
      · intro i hiss
        rcases (hss i).mp hiss with his | rfl
        · obtain ⟨y, p, hp, hpg⟩ := htot i his
          exact ⟨y, p, hp, (hg' p).mpr (Or.inl hpg)⟩
        · exact ⟨step yn, p_new, hp_new, (hg' p_new).mpr (Or.inr ((hsp p_new).mpr rfl))⟩
      · intro i y₁ y₂ ⟨p1, hp1, h1⟩ ⟨p2, hp2, h2⟩
        rcases (hg' p1).mp h1 with h1g | h1s <;> rcases (hg' p2).mp h2 with h2g | h2s
        · exact huniqG i y₁ y₂ ⟨p1, hp1, h1g⟩ ⟨p2, hp2, h2g⟩
        · obtain ⟨i1, hi1s, _, hp1'⟩ := hdom p1 h1g
          have hi1 : i = i1 := (kpair_inj hM hp1 hp1').1
          rw [(hsp p2).mp h2s] at hp2
          exact absurd (hi1.symm.trans (kpair_inj hM hp2 hp_new).1) (hne_s i1 hi1s)
        · obtain ⟨i2, hi2s, _, hp2'⟩ := hdom p2 h2g
          have hi2 : i = i2 := (kpair_inj hM hp2 hp2').1
          rw [(hsp p1).mp h1s] at hp1
          exact absurd (hi2.symm.trans (kpair_inj hM hp1 hp_new).1) (hne_s i2 hi2s)
        · rw [(hsp p1).mp h1s] at hp1; rw [(hsp p2).mp h2s] at hp2
          exact (kpair_inj hM hp1 hp2).2
      · intro e he
        obtain ⟨p, hp, hpg⟩ := hemp e he
        exact ⟨p, hp, (hg' p).mpr (Or.inl hpg)⟩
      · intro i i' y₁ y₂ his hii' ⟨p1, hp1, h1⟩ ⟨p2, hp2, h2⟩
        have h1g : MemZ p1 g := ((hg' p1).mp h1).resolve_right fun h1s => by
          rw [(hsp p1).mp h1s] at hp1
          exact hne_s i his (kpair_inj hM hp1 hp_new).1
        rcases (hsn i).mp his with hin | hi_eq
        · have hi'_ne_s : i' ≠ s := by
            intro heq; rw [heq] at hii'
            rcases (hii' n).mp ((hsn n).mpr (Or.inr rfl)) with hni | hni_eq
            · exact mem_asymm hM hin hni
            · rw [hni_eq] at hin; exact mem_irrefl hM i hin
          have h2g : MemZ p2 g := ((hg' p2).mp h2).resolve_right fun h2s => by
            rw [(hsp p2).mp h2s] at hp2
            exact hi'_ne_s (kpair_inj hM hp2 hp_new).1
          exact hst i i' y₁ y₂ hin hii' ⟨p1, hp1, h1g⟩ ⟨p2, hp2, h2g⟩
        · rw [hi_eq] at hii' hp1
          have hi'_eq_s : i' = s := succ_uniq hM hii' hsn
          rw [hi'_eq_s] at hp2
          have hy1 : y₁ = yn := huniqG n y₁ yn ⟨p1, hp1, h1g⟩ hyn
          have hy2 : y₂ = step yn := by
            rcases (hg' p2).mp h2 with h2g | h2s
            · obtain ⟨i2, hi2s, _, hp2'⟩ := hdom p2 h2g
              exact absurd (kpair_inj hM hp2 hp2').1.symm (hne_s i2 hi2s)
            · rw [(hsp p2).mp h2s] at hp2
              exact (kpair_inj hM hp2 hp_new).2
          rw [hy1, hy2]
  obtain ⟨C, hC⟩ := ax_repl_exactJ hM approxF hStepApprox w va (fun n hnw => by
    obtain ⟨g, hg⟩ := hex n hnw
    exact ⟨g, (happrox n g).mpr hg, fun g' hg' => huniq n g' g hnw ((happrox n g').mp hg') hg⟩)
  obtain ⟨f, hf⟩ := ax_union hM C
  have hf_pair : ∀ n y : M, PairInZ f n y ↔ ∃ m g : M, MemZ m w ∧ IsApprox m g ∧ PairInZ g n y := by
    intro n y
    constructor
    · rintro ⟨p, hp, hpf⟩
      obtain ⟨g, hgC, hpg⟩ := (hf p).mp hpf
      obtain ⟨m, hmw, hmg⟩ := (hC g).mp hgC
      exact ⟨m, g, hmw, (happrox m g).mp hmg, p, hp, hpg⟩
    · rintro ⟨m, g, hmw, hmg, p, hp, hpg⟩
      exact ⟨p, hp, (hf p).mpr ⟨g, (hC g).mpr ⟨m, hmw, (happrox m g).mpr hmg⟩, hpg⟩⟩
  refine ⟨f, ?_, ?_, ?_, ?_⟩
  · intro n hnw
    obtain ⟨g, hg⟩ := hex n hnw
    obtain ⟨y, hy⟩ := hg.choose_spec.2.2.1 n (hg.choose_spec.1 n |>.mpr (Or.inr rfl))
    exact ⟨y, (hf_pair n y).mpr ⟨n, g, hnw, hg, hy⟩⟩
  · intro n y₁ y₂ hnw h1 h2
    obtain ⟨m₁, g₁, hm₁, hg₁, hp₁⟩ := (hf_pair n y₁).mp h1
    obtain ⟨m₂, g₂, hm₂, hg₂, hp₂⟩ := (hf_pair n y₂).mp h2
    exact hagree m₁ m₂ g₁ g₂ hm₁ hm₂ hg₁ hg₂ n y₁ y₂ hnw hp₁ hp₂
  · intro e he
    obtain ⟨e₀, he₀, he₀w⟩ := hw.1.1
    have hee₀ : e = e₀ := ax_ext hM e e₀ fun z => ⟨fun h => absurd h (he z), fun h => absurd h (he₀ z)⟩
    subst hee₀
    obtain ⟨g, hg⟩ := hex e he₀w
    exact (hf_pair e a₀).mpr ⟨e, g, he₀w, hg, hg.choose_spec.2.2.2.2.1 e he⟩
  · intro n s y₁ y₂ hnw hs h1 h2
    obtain ⟨s', hs', hs'w⟩ := hw.1.2 n hnw
    have hss' : s = s' := succ_uniq hM hs hs'
    subst hss'
    obtain ⟨g, hg⟩ := hex s hs'w
    have ⟨ss, hss, _, htot, _, _, hst⟩ := hg
    have hns : MemZ n s := (hs n).mpr (Or.inr rfl)
    obtain ⟨z₁, hz₁⟩ := htot n ((hss n).mpr (Or.inl hns))
    obtain ⟨z₂, hz₂⟩ := htot s ((hss s).mpr (Or.inr rfl))
    obtain ⟨m₁, g₁, hm₁, hg₁, hp₁⟩ := (hf_pair n y₁).mp h1
    obtain ⟨m₂, g₂, hm₂, hg₂, hp₂⟩ := (hf_pair s y₂).mp h2
    have hy1 : y₁ = z₁ := hagree m₁ s g₁ g hm₁ hs'w hg₁ hg n y₁ z₁ hnw hp₁ hz₁
    have hy2 : y₂ = z₂ := hagree m₂ s g₂ g hm₂ hs'w hg₂ hg s y₂ z₂ hs'w hp₂ hz₂
    rw [hy1, hy2]
    exact hst n s z₁ z₂ hns hs hz₁ hz₂

/-! #### Von Neumann hierarchy `V_α` -/

private lemma vseq_restrict {s α β a : M} (hs : IsVSeqZ s α) (ha : IsSuccZ a α) (hβa : MemZ β a) :
    ∃ r : M, IsVSeqZ r β ∧ ∀ γ v : M, PairInZ r γ v ↔ ∃ b : M, IsSuccZ b β ∧ MemZ γ b ∧ PairInZ s γ v := by
  obtain ⟨hαOrd, a', ha', hs_p, hs_d, hs_f, hs_r⟩ := hs
  rw [succ_uniq hM ha' ha] at hs_p hs_d hs_r
  have haOrd : IsOrdZ a := ord_succ hαOrd ha
  have hβOrd : IsOrdZ β := ord_mem haOrd hβa
  obtain ⟨b, hb⟩ := exists_succ hM β
  have hbOrd : IsOrdZ b := ord_succ hβOrd hb
  have hb_sub_a : SubZ b a := fun γ hγb => by
    rcases (hb γ).mp hγb with hγβ | rfl
    · exact haOrd.1 β hβa γ hγβ
    · exact hβa
  let φ : SFormulaJ := exJ 20 (memJ 20 1 ⊓ exJ 21 (incl.onBoundedFormula (isPair 0 20 21)))
  have hSafe : SafeJ φ :=
    bandJ_exJ (bandJ_inf (bandJ_memJ (Or.inl (by omega)) (Or.inl (by omega)))
      (bandJ_exJ (bandJ_of_band (band_isPair (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega))))))
  obtain ⟨r, hr⟩ := ax_sepJ hM φ 0 (by omega) hSafe s (Function.update (fun _ => s) 1 b)
  have hr_mem : ∀ p : M, MemZ p r ↔ MemZ p s ∧ ∃ γ : M, MemZ γ b ∧ ∃ v : M, IsPairZ p γ v := fun p => by
    rw [hr p]
    refine and_congr_right fun _ => ?_
    simp [φ, realize_exJ, Formula.realize_inf, realize_memJ, realize_onBoundedFormula_formula,
      r_isPair (z := 0) (a := 20) (b := 21) _ (by omega) ⟨by omega, by omega, by omega⟩ ⟨by omega, by omega⟩]
  have hr_pair : ∀ γ v : M, PairInZ r γ v ↔ MemZ γ b ∧ PairInZ s γ v := fun γ v => by
    constructor
    · rintro ⟨p, hp, hpr⟩
      obtain ⟨hps, γ', hγ'b, _, hp'⟩ := (hr_mem p).mp hpr
      have hγeq : γ = γ' := (kpair_inj hM hp hp').1
      exact ⟨hγeq ▸ hγ'b, p, hp, hps⟩
    · rintro ⟨hγb, p, hp, hps⟩
      exact ⟨p, hp, (hr_mem p).mpr ⟨hps, γ, hγb, v, hp⟩⟩
  refine ⟨r, ⟨hβOrd, b, hb, ?_, ?_, ?_, ?_⟩, fun γ v => ?_⟩
  · intro p hpr; exact ((hr_mem p).mp hpr).2
  · intro γ hγb
    obtain ⟨v, hv⟩ := hs_d γ (hb_sub_a γ hγb)
    exact ⟨v, (hr_pair γ v).mpr ⟨hγb, hv⟩⟩
  · intro γ v₁ v₂ h1 h2
    exact hs_f γ v₁ v₂ ((hr_pair γ v₁).mp h1).2 ((hr_pair γ v₂).mp h2).2
  · intro γ v hγb hv z
    rw [hs_r γ v (hb_sub_a γ hγb) ((hr_pair γ v).mp hv).2 z]
    constructor
    · rintro ⟨δ, hδγ, u, hδu, hzu⟩
      exact ⟨δ, hδγ, u, (hr_pair δ u).mpr ⟨hbOrd.1 γ hγb δ hδγ, hδu⟩, hzu⟩
    · rintro ⟨δ, hδγ, u, hδu, hzu⟩
      exact ⟨δ, hδγ, u, ((hr_pair δ u).mp hδu).2, hzu⟩
  · rw [hr_pair]
    exact ⟨fun ⟨h1, h2⟩ => ⟨b, hb, h1, h2⟩, fun ⟨b', hb', h1, h2⟩ => ⟨succ_uniq hM hb' hb ▸ h1, h2⟩⟩

private lemma vseq_uniq {s₁ s₂ α : M} (h1 : IsVSeqZ s₁ α) (h2 : IsVSeqZ s₂ α) : s₁ = s₂ := by
  obtain ⟨hαOrd, a, ha, h1_p, h1_d, h1_f, h1_r⟩ := h1
  obtain ⟨_, a₂, ha₂, h2_p, h2_d, h2_f, h2_r⟩ := h2
  rw [succ_uniq hM ha₂ ha] at h2_p h2_d h2_r
  have haOrd : IsOrdZ a := ord_succ hαOrd ha
  let φ : SFormulaJ := exJ 20 (exJ 21
    (incl.onBoundedFormula (pairIn 1 0 20) ⊓ incl.onBoundedFormula (pairIn 2 0 21) ⊓ ∼(eqJ 20 21)))
  have hSafe : SafeJ φ :=
    bandJ_exJ (bandJ_exJ (bandJ_inf (bandJ_inf
      (bandJ_of_band (band_pairIn (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega))))
      (bandJ_of_band (band_pairIn (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega)))))
      (bandJ_not (bandJ_eqJ (Or.inl (by omega)) (Or.inl (by omega))))))
  let env : ℕ → M := Function.update (Function.update (fun _ => a) 1 s₁) 2 s₂
  obtain ⟨D, hD⟩ := ax_sepJ hM φ 0 (by omega) hSafe a env
  have hD_mem : ∀ γ : M, MemZ γ D ↔
      MemZ γ a ∧ ∃ v₁ v₂ : M, PairInZ s₁ γ v₁ ∧ PairInZ s₂ γ v₂ ∧ v₁ ≠ v₂ := fun γ => by
    rw [hD γ]
    refine and_congr_right fun _ => ?_
    simp only [φ, realize_exJ, Formula.realize_inf, Formula.realize_not, realize_eqJ,
      realize_onBoundedFormula_formula,
      r_pairIn (f := 1) (a := 0) (b := 20) _ (by omega)
        ⟨by omega, by omega, by omega, by omega⟩ ⟨by omega, by omega, by omega⟩,
      r_pairIn (f := 2) (a := 0) (b := 21) _ (by omega)
        ⟨by omega, by omega, by omega, by omega⟩ ⟨by omega, by omega, by omega⟩, env]
    simp [and_assoc]
  have hD_emp : ∀ γ : M, ¬ MemZ γ D := by
    intro γ₀ hγ₀
    obtain ⟨γ, hγD, hmin⟩ := ax_found hM D ⟨γ₀, hγ₀⟩
    obtain ⟨hγa, v₁, v₂, hv₁, hv₂, hne⟩ := (hD_mem γ).mp hγD
    refine hne (ax_ext hM v₁ v₂ fun z => ?_)
    rw [h1_r γ v₁ hγa hv₁ z, h2_r γ v₂ hγa hv₂ z]
    constructor
    · rintro ⟨δ, hδγ, u₁, hu₁, hzu⟩
      obtain ⟨u₂, hu₂⟩ := h2_d δ (haOrd.1 γ hγa δ hδγ)
      have hueq : u₁ = u₂ := by
        by_contra hune
        exact hmin δ hδγ ((hD_mem δ).mpr ⟨haOrd.1 γ hγa δ hδγ, u₁, u₂, hu₁, hu₂, hune⟩)
      exact ⟨δ, hδγ, u₂, hu₂, hueq ▸ hzu⟩
    · rintro ⟨δ, hδγ, u₂, hu₂, hzu⟩
      obtain ⟨u₁, hu₁⟩ := h1_d δ (haOrd.1 γ hγa δ hδγ)
      have hueq : u₁ = u₂ := by
        by_contra hune
        exact hmin δ hδγ ((hD_mem δ).mpr ⟨haOrd.1 γ hγa δ hδγ, u₁, u₂, hu₁, hu₂, hune⟩)
      exact ⟨δ, hδγ, u₁, hu₁, hueq.symm ▸ hzu⟩
  apply ax_ext hM s₁ s₂
  intro p
  constructor
  · intro hp1
    obtain ⟨γ, hγa, v₁, hpv₁⟩ := h1_p p hp1
    obtain ⟨v₂, p₂, hp₂, hp₂s2⟩ := h2_d γ hγa
    have hvEq : v₁ = v₂ := by
      by_contra hne
      exact hD_emp γ ((hD_mem γ).mpr ⟨hγa, v₁, v₂, ⟨p, hpv₁, hp1⟩, ⟨p₂, hp₂, hp₂s2⟩, hne⟩)
    subst hvEq
    exact kpair_uniq hM hpv₁ hp₂ ▸ hp₂s2
  · intro hp2
    obtain ⟨γ, hγa, v₂, hpv₂⟩ := h2_p p hp2
    obtain ⟨v₁, p₁, hp₁, hp₁s1⟩ := h1_d γ hγa
    have hvEq : v₁ = v₂ := by
      by_contra hne
      exact hD_emp γ ((hD_mem γ).mpr ⟨hγa, v₁, v₂, ⟨p₁, hp₁, hp₁s1⟩, ⟨p, hpv₂, hp2⟩, hne⟩)
    subst hvEq
    exact kpair_uniq hM hpv₂ hp₁ ▸ hp₁s1

private lemma vseq_agree {s₁ s₂ α₁ α₂ γ v₁ v₂ : M}
    (h1 : IsVSeqZ s₁ α₁) (h2 : IsVSeqZ s₂ α₂) (hp1 : PairInZ s₁ γ v₁) (hp2 : PairInZ s₂ γ v₂) :
    v₁ = v₂ := by
  have ⟨_, a₁, ha₁, h1_p, _, _, _⟩ := h1
  have ⟨_, a₂, ha₂, h2_p, _, _, _⟩ := h2
  have hγa1 : MemZ γ a₁ := by
    obtain ⟨p, hp, hps⟩ := hp1
    obtain ⟨γ', hγ', _, hp'⟩ := h1_p p hps
    rwa [(kpair_inj hM hp hp').1]
  have hγa2 : MemZ γ a₂ := by
    obtain ⟨p, hp, hps⟩ := hp2
    obtain ⟨γ', hγ', _, hp'⟩ := h2_p p hps
    rwa [(kpair_inj hM hp hp').1]
  obtain ⟨r₁, hr₁, hr₁_p⟩ := vseq_restrict hM h1 ha₁ hγa1
  obtain ⟨r₂, hr₂, hr₂_p⟩ := vseq_restrict hM h2 ha₂ hγa2
  have hrEq : r₁ = r₂ := vseq_uniq hM hr₁ hr₂
  subst hrEq
  obtain ⟨b, hb⟩ := exists_succ hM γ
  have hp1' : PairInZ r₁ γ v₁ := (hr₁_p γ v₁).mpr ⟨b, hb, (hb γ).mpr (Or.inr rfl), hp1⟩
  have hp2' : PairInZ r₁ γ v₂ := (hr₂_p γ v₂).mpr ⟨b, hb, (hb γ).mpr (Or.inr rfl), hp2⟩
  exact hr₁.2.choose_spec.2.2.2.1 γ v₁ v₂ hp1' hp2'

private lemma vseq_ex {α : M} (hα : IsOrdZ α) : ∃ s : M, IsVSeqZ s α := by
  by_contra hno
  obtain ⟨a, ha⟩ := exists_succ hM α
  have haOrd : IsOrdZ a := ord_succ hα ha
  let badF : SFormulaJ := ∼(exJ 1 (incl.onBoundedFormula (isVSeqF 1 0)))
  have hSafeBad : SafeJ badF :=
    bandJ_not (bandJ_exJ (bandJ_of_band (band_isVSeqF (Or.inl (by omega)) (Or.inl (by omega)))))
  obtain ⟨B, hB⟩ := ax_sepJ hM badF 0 (by omega) hSafeBad a (fun _ => a)
  have hB_mem : ∀ γ : M, MemZ γ B ↔ MemZ γ a ∧ ¬ ∃ s : M, IsVSeqZ s γ := fun γ => by
    rw [hB γ]
    refine and_congr_right fun _ => ?_
    simp [badF, realize_exJ, realize_onBoundedFormula_formula,
      r_isVSeqF (s := 1) (α := 0) _ (Or.inl (by omega)) (Or.inl (by omega))]
  obtain ⟨γ₀, hγ₀B, hmin⟩ := ax_found hM B ⟨α, (hB_mem α).mpr ⟨(ha α).mpr (Or.inr rfl), hno⟩⟩
  obtain ⟨hγ₀a, hγ₀no⟩ := (hB_mem γ₀).mp hγ₀B
  have hγ₀Ord : IsOrdZ γ₀ := ord_mem haOrd hγ₀a
  have hprev_ex : ∀ δ : M, MemZ δ γ₀ → ∃ s : M, IsVSeqZ s δ := by
    intro δ hδγ₀
    by_contra hδno
    exact hmin δ hδγ₀ ((hB_mem δ).mpr ⟨haOrd.1 γ₀ hγ₀a δ hδγ₀, hδno⟩)
  let vsF : SFormulaJ := incl.onBoundedFormula (isVSeqF 1 0)
  have hStepVs : StepSafeJ vsF := bandJ_of_band (band_isVSeqF (Or.inl (by omega)) (Or.inl (by omega)))
  obtain ⟨C, hC⟩ := ax_repl_exactJ hM vsF hStepVs γ₀ (fun _ => γ₀) (fun δ hδ => by
    obtain ⟨s, hs⟩ := hprev_ex δ hδ
    refine ⟨s, ?_, fun s' hs' => ?_⟩
    · simpa [vsF, realize_onBoundedFormula_formula,
        r_isVSeqF (s := 1) (α := 0) _ (Or.inl (by omega)) (Or.inl (by omega))] using hs
    · have hs'' : IsVSeqZ s' δ := by
        simpa [vsF, realize_onBoundedFormula_formula,
          r_isVSeqF (s := 1) (α := 0) _ (Or.inl (by omega)) (Or.inl (by omega))] using hs'
      exact vseq_uniq hM hs'' hs)
  have hC_mem : ∀ s : M, MemZ s C ↔ ∃ δ : M, MemZ δ γ₀ ∧ IsVSeqZ s δ := fun s => by
    rw [hC s]
    refine exists_congr fun δ => and_congr_right fun _ => ?_
    simp [vsF, realize_onBoundedFormula_formula,
      r_isVSeqF (s := 1) (α := 0) _ (Or.inl (by omega)) (Or.inl (by omega))]
  obtain ⟨s_prev, hs_prev⟩ := ax_union hM C
  have hs_prev_pair : ∀ δ u : M, PairInZ s_prev δ u →
      ∃ η s : M, MemZ η γ₀ ∧ IsVSeqZ s η ∧ PairInZ s δ u := by
    rintro δ u ⟨p, hp, hpsp⟩
    obtain ⟨s, hsC, hps⟩ := (hs_prev p).mp hpsp
    obtain ⟨η, hηγ₀, hsη⟩ := (hC_mem s).mp hsC
    exact ⟨η, s, hηγ₀, hsη, p, hp, hps⟩
  have hs_prev_dom : ∀ δ : M, MemZ δ γ₀ → ∃ u : M, PairInZ s_prev δ u := by
    intro δ hδγ₀
    obtain ⟨s, hs⟩ := hprev_ex δ hδγ₀
    have hsC : MemZ s C := (hC_mem s).mpr ⟨δ, hδγ₀, hs⟩
    obtain ⟨_, d, hd, _, hs_d, _, _⟩ := hs
    obtain ⟨u, p, hp, hps⟩ := hs_d δ ((hd δ).mpr (Or.inr rfl))
    exact ⟨u, p, hp, (hs_prev p).mpr ⟨s, hsC, hps⟩⟩
  have hs_prev_fun : ∀ δ u₁ u₂ : M, PairInZ s_prev δ u₁ → PairInZ s_prev δ u₂ → u₁ = u₂ := by
    intro δ u₁ u₂ h1 h2
    obtain ⟨_, s₁, _, hs₁, hp₁⟩ := hs_prev_pair δ u₁ h1
    obtain ⟨_, s₂, _, hs₂, hp₂⟩ := hs_prev_pair δ u₂ h2
    exact vseq_agree hM hs₁ hs₂ hp₁ hp₂
  have hs_prev_mem : ∀ p : M, MemZ p s_prev → ∃ δ : M, MemZ δ γ₀ ∧ ∃ u : M, IsPairZ p δ u := by
    intro p hpsp
    obtain ⟨s, hsC, hps⟩ := (hs_prev p).mp hpsp
    obtain ⟨η, hηγ₀, _, d, hd, hs_p, _, _, _⟩ := (hC_mem s).mp hsC
    obtain ⟨δ, hδd, u, hp⟩ := hs_p p hps
    have hδγ₀ : MemZ δ γ₀ := by
      rcases (hd δ).mp hδd with hδη | rfl
      · exact hγ₀Ord.1 η hηγ₀ δ hδη
      · exact hηγ₀
    exact ⟨δ, hδγ₀, u, hp⟩
  let powF : SFormulaJ := exJ 20 (incl.onBoundedFormula (pairIn 2 0 20) ⊓ incl.onBoundedFormula (isPowerset 1 20))
  have hStepPow : StepSafeJ powF :=
    bandJ_exJ (bandJ_inf
      (bandJ_of_band (band_pairIn (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega))))
      (bandJ_of_band (band_isPowerset (Or.inl (by omega)) (Or.inl (by omega)))))
  let vPow : ℕ → M := Function.update (fun _ => s_prev) 2 s_prev
  have hpow_r : ∀ δ p : M, Formula.Realize powF (Function.update (Function.update vPow 0 δ) 1 p) ↔
      ∃ u : M, PairInZ s_prev δ u ∧ IsPowZ p u := fun δ p => by
    simp only [powF, realize_exJ, Formula.realize_inf, realize_onBoundedFormula_formula,
      r_pairIn (f := 2) (a := 0) (b := 20) _ (by omega)
        ⟨by omega, by omega, by omega, by omega⟩ ⟨by omega, by omega, by omega⟩,
      r_isPowerset (p := 1) (x := 20) _ (by omega) ⟨by omega, by omega⟩, vPow]
    simp
  obtain ⟨P, hP⟩ := ax_repl_exactJ hM powF hStepPow γ₀ vPow (fun δ hδ => by
    obtain ⟨u, hu⟩ := hs_prev_dom δ hδ
    obtain ⟨p, hp⟩ := ax_pow hM u
    refine ⟨p, (hpow_r δ p).mpr ⟨u, hu, hp⟩, fun p' hp' => ?_⟩
    obtain ⟨u', hu', hp'u⟩ := (hpow_r δ p').mp hp'
    rw [hs_prev_fun δ u' u hu' hu] at hp'u
    exact ax_ext hM p' p fun z => (hp'u z).trans (hp z).symm)
  obtain ⟨V0, hV0⟩ := ax_union hM P
  have hV0_mem : ∀ z : M, MemZ z V0 ↔ ∃ δ : M, MemZ δ γ₀ ∧ ∃ u : M, PairInZ s_prev δ u ∧ SubZ z u := fun z => by
    rw [hV0 z]
    constructor
    · rintro ⟨p, hpP, hzp⟩
      obtain ⟨δ, hδγ₀, hpr⟩ := (hP p).mp hpP
      obtain ⟨u, hδu, hpu⟩ := (hpow_r δ p).mp hpr
      exact ⟨δ, hδγ₀, u, hδu, (hpu z).mp hzp⟩
    · rintro ⟨δ, hδγ₀, u, hδu, hzu⟩
      obtain ⟨p, hp⟩ := ax_pow hM u
      exact ⟨p, (hP p).mpr ⟨δ, hδγ₀, (hpow_r δ p).mpr ⟨u, hδu, hp⟩⟩, (hp z).mpr hzu⟩
  obtain ⟨a₀, ha₀⟩ := exists_succ hM γ₀
  obtain ⟨q0, hq0⟩ := exists_kpair hM γ₀ V0
  obtain ⟨sq0, hsq0⟩ := exists_sing hM q0
  obtain ⟨s_new, hs_new⟩ := exists_bunion hM s_prev sq0
  have hs_new_pair : ∀ γ v : M, PairInZ s_new γ v ↔ PairInZ s_prev γ v ∨ (γ = γ₀ ∧ v = V0) := fun γ v => by
    constructor
    · rintro ⟨q, hq, hqs⟩
      rcases (hs_new q).mp hqs with hqp | hqs0
      · exact Or.inl ⟨q, hq, hqp⟩
      · rw [(hsq0 q).mp hqs0] at hq; exact Or.inr (kpair_inj hM hq hq0)
    · rintro (⟨q, hq, hqp⟩ | ⟨rfl, rfl⟩)
      · exact ⟨q, hq, (hs_new q).mpr (Or.inl hqp)⟩
      · exact ⟨q0, hq0, (hs_new q0).mpr (Or.inr ((hsq0 q0).mpr rfl))⟩
  have hγ₀_not_prev : ∀ v : M, ¬ PairInZ s_prev γ₀ v := by
    rintro v ⟨q, hq, hqp⟩
    obtain ⟨δ, hδγ₀, _, hqu⟩ := hs_prev_mem q hqp
    exact mem_irrefl hM γ₀ ((kpair_inj hM hq hqu).1 ▸ hδγ₀)
  apply hγ₀no
  refine ⟨s_new, hγ₀Ord, a₀, ha₀, ?_, ?_, ?_, ?_⟩
  · intro q hqs
    rcases (hs_new q).mp hqs with hqp | hqs0
    · obtain ⟨δ, hδγ₀, u, hqu⟩ := hs_prev_mem q hqp
      exact ⟨δ, (ha₀ δ).mpr (Or.inl hδγ₀), u, hqu⟩
    · rw [(hsq0 q).mp hqs0]
      exact ⟨γ₀, (ha₀ γ₀).mpr (Or.inr rfl), V0, hq0⟩
  · intro γ hγa₀
    rcases (ha₀ γ).mp hγa₀ with hγγ₀ | hγeq
    · obtain ⟨u, hu⟩ := hs_prev_dom γ hγγ₀
      exact ⟨u, (hs_new_pair γ u).mpr (Or.inl hu)⟩
    · exact ⟨V0, (hs_new_pair γ V0).mpr (Or.inr ⟨hγeq, rfl⟩)⟩
  · intro γ v₁ v₂ h1 h2
    rcases (hs_new_pair γ v₁).mp h1 with h1p | ⟨hγeq, hv1⟩
    · rcases (hs_new_pair γ v₂).mp h2 with h2p | ⟨hγeq2, _⟩
      · exact hs_prev_fun γ v₁ v₂ h1p h2p
      · rw [hγeq2] at h1p; exact absurd h1p (hγ₀_not_prev v₁)
    · rw [hγeq] at h2
      rcases (hs_new_pair γ₀ v₂).mp h2 with h2p | ⟨_, hv2⟩
      · exact absurd h2p (hγ₀_not_prev v₂)
      · exact hv1.trans hv2.symm
  · intro γ v hγa₀ hγv z
    rcases (ha₀ γ).mp hγa₀ with hγγ₀ | hγeq
    · have hγne : γ ≠ γ₀ := fun h => mem_irrefl hM γ₀ (h ▸ hγγ₀)
      have hγvp : PairInZ s_prev γ v := by
        rcases (hs_new_pair γ v).mp hγv with h | ⟨h, _⟩
        · exact h
        · exact absurd h hγne
      obtain ⟨η, sη, hηγ₀, hsη, hγvs⟩ := hs_prev_pair γ v hγvp
      have ⟨_, dη, hdη, hsη_p, hsη_d, _, hsη_r⟩ := hsη
      have hγdη : MemZ γ dη := by
        obtain ⟨q, hq, hqs⟩ := hγvs
        obtain ⟨γ', hγ', _, hq'⟩ := hsη_p q hqs
        rwa [(kpair_inj hM hq hq').1]
      rw [hsη_r γ v hγdη hγvs z]
      constructor
      · rintro ⟨δ, hδγ, u, hδu, hzu⟩
        have hδγ₀ : MemZ δ γ₀ := hγ₀Ord.1 γ hγγ₀ δ hδγ
        obtain ⟨u', hδu'⟩ := hs_prev_dom δ hδγ₀
        obtain ⟨_, sη', _, hsη', hδu's⟩ := hs_prev_pair δ u' hδu'
        have huEq : u' = u := vseq_agree hM hsη' hsη hδu's hδu
        exact ⟨δ, hδγ, u', (hs_new_pair δ u').mpr (Or.inl hδu'), huEq ▸ hzu⟩
      · rintro ⟨δ, hδγ, u, hδu, hzu⟩
        have hδγ₀ : MemZ δ γ₀ := hγ₀Ord.1 γ hγγ₀ δ hδγ
        have hδne : δ ≠ γ₀ := fun h => mem_irrefl hM γ₀ (h ▸ hδγ₀)
        have hδup : PairInZ s_prev δ u := by
          rcases (hs_new_pair δ u).mp hδu with h | ⟨h, _⟩
          · exact h
          · exact absurd h hδne
        obtain ⟨_, sη', _, hsη', hδus'⟩ := hs_prev_pair δ u hδup
        have hdηOrd : IsOrdZ dη := ord_succ (ord_mem hγ₀Ord hηγ₀) hdη
        obtain ⟨u', hδu'⟩ := hsη_d δ (hdηOrd.1 γ hγdη δ hδγ)
        have huEq : u' = u := vseq_agree hM hsη hsη' hδu' hδus'
        exact ⟨δ, hδγ, u', hδu', huEq ▸ hzu⟩
    · rw [hγeq] at hγv
      have hvEq : v = V0 := by
        rcases (hs_new_pair γ₀ v).mp hγv with h | ⟨_, rfl⟩
        · exact absurd h (hγ₀_not_prev v)
        · rfl
      subst hvEq
      rw [hγeq, hV0_mem z]
      constructor
      · rintro ⟨δ, hδγ₀, u, hδu, hzu⟩
        exact ⟨δ, hδγ₀, u, (hs_new_pair δ u).mpr (Or.inl hδu), hzu⟩
      · rintro ⟨δ, hδγ₀, u, hδu, hzu⟩
        have hδne : δ ≠ γ₀ := fun h => mem_irrefl hM γ₀ (h ▸ hδγ₀)
        rcases (hs_new_pair δ u).mp hδu with h | ⟨h, _⟩
        · exact ⟨δ, hδγ₀, u, h, hzu⟩
        · exact absurd h hδne

private lemma vat_uniq {v₁ v₂ α : M} (h1 : IsVAtZ v₁ α) (h2 : IsVAtZ v₂ α) : v₁ = v₂ := by
  obtain ⟨_, s₁, hs₁, hp₁⟩ := h1
  obtain ⟨_, s₂, hs₂, hp₂⟩ := h2
  exact vseq_agree hM hs₁ hs₂ hp₁ hp₂

private lemma vat_of_vseq {s α γ u : M} (hs : IsVSeqZ s α) (hγα : MemZ γ α ∨ γ = α)
    (hγu : PairInZ s γ u) : IsVAtZ u γ := by
  have ⟨hαOrd, a, ha, _, _, _, _⟩ := hs
  have hγa : MemZ γ a := (ha γ).mpr hγα
  obtain ⟨r, hr, hr_p⟩ := vseq_restrict hM hs ha hγa
  obtain ⟨b, hb⟩ := exists_succ hM γ
  have hγOrd : IsOrdZ γ := ord_mem (ord_succ hαOrd ha) hγa
  exact ⟨hγOrd, r, hr, (hr_p γ u).mpr ⟨b, hb, (hb γ).mpr (Or.inr rfl), hγu⟩⟩

private lemma vat_mem_iff {v α z : M} (hv : IsVAtZ v α) :
    MemZ z v ↔ ∃ δ : M, MemZ δ α ∧ ∃ u : M, IsVAtZ u δ ∧ SubZ z u := by
  obtain ⟨hαOrd, s, hs, hps⟩ := hv
  have ⟨_, a, ha, _, hs_d, _, hs_r⟩ := hs
  rw [hs_r α v ((ha α).mpr (Or.inr rfl)) hps z]
  constructor
  · rintro ⟨δ, hδα, u, hδu, hzu⟩
    exact ⟨δ, hδα, u, vat_of_vseq hM hs (Or.inl hδα) hδu, hzu⟩
  · rintro ⟨δ, hδα, u, ⟨_, r, hr, hru⟩, hzu⟩
    obtain ⟨u', hδu'⟩ := hs_d δ ((ha δ).mpr (Or.inl hδα))
    exact ⟨δ, hδα, u', hδu', vseq_agree hM hs hr hδu' hru ▸ hzu⟩

private lemma vat_mono {α β u v : M} (_hα : IsOrdZ α) (hβ : IsOrdZ β)
    (hle : MemZ α β ∨ α = β) (hu : IsVAtZ u α) (hv : IsVAtZ v β) : SubZ u v := by
  rcases hle with hlt | rfl
  · intro z hzu
    obtain ⟨δ, hδα, w, hw, hzw⟩ := (vat_mem_iff hM hu).mp hzu
    exact (vat_mem_iff hM hv).mpr ⟨δ, hβ.1 α hlt δ hδα, w, hw, hzw⟩
  · rw [vat_uniq hM hu hv]; exact fun _ h => h

private lemma vat_step {α s u v : M} (hα : IsOrdZ α) (hs : IsSuccZ s α)
    (hu : IsVAtZ u α) (hv : IsVAtZ v s) : ∀ z : M, MemZ z v ↔ SubZ z u := by
  intro z
  rw [vat_mem_iff hM hv]
  constructor
  · rintro ⟨δ, hδs, w, hw, hzw⟩
    have hle : MemZ δ α ∨ δ = α := (hs δ).mp hδs
    exact fun x hxz => vat_mono hM (ord_mem (ord_succ hα hs) hδs) hα hle hw hu x (hzw x hxz)
  · intro hzu
    exact ⟨α, (hs α).mpr (Or.inr rfl), u, hu, hzu⟩

private lemma vat_kpair_mem_lim {β s v x y p : M} (hβ : IsLimOrdZ β) (hs : IsVSeqZ s β)
    (hv : PairInZ s β v) (hx : MemZ x v) (hy : MemZ y v) (hp : IsPairZ p x y) : MemZ p v := by
  have hvAt : IsVAtZ v β := ⟨hβ.1, s, hs, hv⟩
  obtain ⟨δ₁, hδ₁β, u₁, hu₁, hxu₁⟩ := (vat_mem_iff hM hvAt).mp hx
  obtain ⟨δ₂, hδ₂β, u₂, hu₂, hyu₂⟩ := (vat_mem_iff hM hvAt).mp hy
  have hδ₁Ord : IsOrdZ δ₁ := ord_mem hβ.1 hδ₁β
  have hδ₂Ord : IsOrdZ δ₂ := ord_mem hβ.1 hδ₂β
  obtain ⟨γ, hγβ, hγOrd, hδ₁le, hδ₂le⟩ :
      ∃ γ : M, MemZ γ β ∧ IsOrdZ γ ∧ (MemZ δ₁ γ ∨ δ₁ = γ) ∧ (MemZ δ₂ γ ∨ δ₂ = γ) := by
    rcases ord_trichotomy hM hδ₁Ord hδ₂Ord with h | rfl | h
    · exact ⟨δ₂, hδ₂β, hδ₂Ord, Or.inl h, Or.inr rfl⟩
    · exact ⟨δ₁, hδ₁β, hδ₁Ord, Or.inr rfl, Or.inr rfl⟩
    · exact ⟨δ₁, hδ₁β, hδ₁Ord, Or.inr rfl, Or.inl h⟩
  obtain ⟨γ1, hγ1, hγ1β⟩ := hβ.2.2 γ hγβ
  obtain ⟨γ2, hγ2, hγ2β⟩ := hβ.2.2 γ1 hγ1β
  obtain ⟨γ3, hγ3, hγ3β⟩ := hβ.2.2 γ2 hγ2β
  have ⟨_, a, ha, _, hs_d, _, _⟩ := hs
  obtain ⟨uγ, huγ⟩ := hs_d γ ((ha γ).mpr (Or.inl hγβ))
  obtain ⟨u1, hu1⟩ := hs_d γ1 ((ha γ1).mpr (Or.inl hγ1β))
  obtain ⟨u2, hu2'⟩ := hs_d γ2 ((ha γ2).mpr (Or.inl hγ2β))
  obtain ⟨u3, hu3⟩ := hs_d γ3 ((ha γ3).mpr (Or.inl hγ3β))
  have hVγ : IsVAtZ uγ γ := vat_of_vseq hM hs (Or.inl hγβ) huγ
  have hV1 : IsVAtZ u1 γ1 := vat_of_vseq hM hs (Or.inl hγ1β) hu1
  have hV2 : IsVAtZ u2 γ2 := vat_of_vseq hM hs (Or.inl hγ2β) hu2'
  have hV3 : IsVAtZ u3 γ3 := vat_of_vseq hM hs (Or.inl hγ3β) hu3
  have hx1 : MemZ x u1 :=
    (vat_step hM hγOrd hγ1 hVγ hV1 x).mpr fun z hzx => vat_mono hM hδ₁Ord hγOrd hδ₁le hu₁ hVγ z (hxu₁ z hzx)
  have hy1 : MemZ y u1 :=
    (vat_step hM hγOrd hγ1 hVγ hV1 y).mpr fun z hzy => vat_mono hM hδ₂Ord hγOrd hδ₂le hu₂ hVγ z (hyu₂ z hzy)
  have hp3 : MemZ p u3 := by
    refine (vat_step hM (ord_succ (ord_succ hγOrd hγ1) hγ2) hγ3 hV2 hV3 p).mpr fun w hwp => ?_
    rcases (hp w).mp hwp with hsg | hdbl
    · exact (vat_step hM (ord_succ hγOrd hγ1) hγ2 hV1 hV2 w).mpr fun z hzw => (hsg z).mp hzw ▸ hx1
    · exact (vat_step hM (ord_succ hγOrd hγ1) hγ2 hV1 hV2 w).mpr fun z hzw => by
        rcases (hdbl z).mp hzw with rfl | rfl <;> assumption
  exact vat_mono hM (ord_succ (ord_succ (ord_succ hγOrd hγ1) hγ2) hγ3) hβ.1 (Or.inl hγ3β) hV3 hvAt p hp3

/-! ### Part 3: Unbounded `j`-fixed limit ordinals and Schlutzenberg (`2005.11111`) Lemma 1.3 -/

/-- Part A: Above every ordinal `α`, there is a `j`-fixed limit ordinal `β > α` with `V_β`. -/
theorem exists_j_fixed_limOrd_above [Nonempty M] (α : M) (hα : IsOrdZ α) :
    ∃ β s v : M, MemZ α β ∧ IsLimOrdZ β ∧ jApp β = β ∧ IsVSeqZ s β ∧ PairInZ s β v := by
  obtain ⟨w, hw⟩ := exists_omega hM
  obtain ⟨α₀, hα₀⟩ := exists_succ hM α
  let stepF : SFormulaJ := exJ 27 (Term.equal (jTerm 23) (Term.var 27) ⊓ incl.onBoundedFormula (isSucc 24 27))
  have hStepSafe : StepSafeJ stepF :=
    bandJ_exJ (bandJ_inf (bandJ_jEq (Or.inl (by omega)) (Or.inl (by omega)))
      (bandJ_of_band (band_isSucc (Or.inl (by omega)) (Or.inl (by omega)))))
  have hStepFv : ∀ k : ℕ, k ∈ stepF.freeVarFinset → k = 23 ∨ k = 24 := by
    intro k hk
    obtain ⟨h1, hne27⟩ := mem_freeVarFinset_exJ hk
    rcases mem_freeVarFinset_inf h1 with h2 | h3
    · rcases mem_freeVarFinset_jEq h2 with rfl | rfl
      · exact Or.inl rfl
      · exact absurd rfl hne27
    · have h3' := mem_freeVarFinset_onBoundedFormula incl _ h3
      obtain ⟨h4, hne1002⟩ := mem_freeVarFinset_all h3'
      rcases mem_freeVarFinset_iff h4 with h5 | h6
      · rcases mem_freeVarFinset_mem h5 with rfl | rfl
        · exact absurd rfl hne1002
        · exact Or.inr rfl
      · rcases mem_freeVarFinset_sup h6 with h7 | h8
        · rcases mem_freeVarFinset_mem h7 with rfl | rfl
          · exact absurd rfl hne1002
          · exact absurd rfl hne27
        · rcases mem_freeVarFinset_eq h8 with rfl | rfl
          · exact absurd rfl hne1002
          · exact absurd rfl hne27
  let step : M → M := fun x => Classical.choose (exists_succ hM (jApp x))
  have hstep_succ : ∀ x : M, IsSuccZ (step x) (jApp x) := fun x =>
    Classical.choose_spec (exists_succ hM (jApp x))
  have hstep_r : ∀ (v : ℕ → M) (y₁ y₂ : M),
      Formula.Realize stepF (Function.update (Function.update v 23 y₁) 24 y₂) ↔ y₂ = step y₁ := by
    intro v y₁ y₂
    simp only [stepF, realize_exJ, Formula.realize_inf, Formula.realize_equal, realize_jTerm,
      Term.realize_var, realize_onBoundedFormula_formula,
      r_isSucc (s := 24) (z := 27) _ (by omega) (by omega),
      Function.update_self, Function.update_of_ne (by omega : (24 : ℕ) ≠ 27),
      Function.update_of_ne (by omega : (23 : ℕ) ≠ 27),
      Function.update_of_ne (by omega : (23 : ℕ) ≠ 24)]
    constructor
    · rintro ⟨t, ht, hst⟩; rw [← ht] at hst; exact succ_uniq hM hst (hstep_succ y₁)
    · rintro rfl; exact ⟨jApp y₁, rfl, hstep_succ y₁⟩
  obtain ⟨seq, hseq_tot, hseq_fun, hseq_zero, hseq_step⟩ :=
    omega_recJ hM hw stepF hStepSafe hStepFv step hstep_r α₀
  have hseq_ord : ∀ n y : M, MemZ n w → PairInZ seq n y → IsOrdZ y := by
    let ordAtF : SFormulaJ := allJ 20 (incl.onBoundedFormula (pairIn 1 0 20) ⟹ incl.onBoundedFormula (isOrdF 20))
    have hSafe : SafeJ ordAtF :=
      bandJ_allJ (bandJ_imp (bandJ_of_band (band_pairIn (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega))))
        (bandJ_of_band (band_isOrdF (Or.inl (by omega)))))
    let vs : ℕ → M := Function.update (fun _ => seq) 1 seq
    have hr : ∀ n : M, Formula.Realize ordAtF (Function.update vs 0 n) ↔
        ∀ y : M, PairInZ seq n y → IsOrdZ y := fun n => by
      simp only [ordAtF, realize_allJ, Formula.realize_imp, realize_onBoundedFormula_formula,
        r_pairIn (f := 1) (a := 0) (b := 20) _ (by omega)
          ⟨by omega, by omega, by omega, by omega⟩ ⟨by omega, by omega, by omega⟩,
        r_isOrdF (α := 20) _ (Or.inl (by omega)), vs]
      simp
    intro n y hnw hny
    refine (hr n).mp (omega_indJ hM hw ordAtF hSafe vs ?_ ?_ n hnw) y hny
    · intro e he
      refine (hr e).mpr fun y hye => ?_
      obtain ⟨e₀, he₀, he₀w⟩ := hw.1.1
      have hee₀ : e = e₀ := ax_ext hM e e₀ fun z => ⟨fun h => absurd h (he z), fun h => absurd h (he₀ z)⟩
      rw [hseq_fun e y α₀ (hee₀ ▸ he₀w) hye (hseq_zero e he)]
      exact ord_succ hα hα₀
    · intro m sm hmw hsm ih
      have ih' := (hr m).mp ih
      refine (hr sm).mpr fun y hys => ?_
      obtain ⟨ym, hym⟩ := hseq_tot m hmw
      rw [hseq_step m sm ym y hmw hsm hym hys]
      exact ord_succ ((j_ord hM ym).mp (ih' ym hym)) (hstep_succ ym)
  let valF : SFormulaJ := incl.onBoundedFormula (pairIn 2 0 1)
  have hStepVal : StepSafeJ valF :=
    bandJ_of_band (band_pairIn (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega)))
  let vS : ℕ → M := Function.update (fun _ => seq) 2 seq
  obtain ⟨R, hR⟩ := ax_repl_exactJ hM valF hStepVal w vS (fun n hnw => by
    obtain ⟨y, hy⟩ := hseq_tot n hnw
    refine ⟨y, ?_, fun y' hy' => ?_⟩
    · simpa [valF, realize_onBoundedFormula_formula,
        r_pairIn (f := 2) (a := 0) (b := 1) _ (by omega)
          ⟨by omega, by omega, by omega, by omega⟩ ⟨by omega, by omega, by omega⟩, vS] using hy
    · have hy'' : PairInZ seq n y' := by
        simpa [valF, realize_onBoundedFormula_formula,
          r_pairIn (f := 2) (a := 0) (b := 1) _ (by omega)
            ⟨by omega, by omega, by omega, by omega⟩ ⟨by omega, by omega, by omega⟩, vS] using hy'
      exact hseq_fun n y' y hnw hy'' hy)
  obtain ⟨β, hβu⟩ := ax_union hM R
  have hβ_mem : ∀ z : M, MemZ z β ↔ ∃ n y : M, MemZ n w ∧ PairInZ seq n y ∧ MemZ z y := fun z => by
    rw [hβu z]
    constructor
    · rintro ⟨y, hyR, hzy⟩
      obtain ⟨n, hnw, hny⟩ := (hR y).mp hyR
      have hny' : PairInZ seq n y := by
        simpa [valF, realize_onBoundedFormula_formula,
          r_pairIn (f := 2) (a := 0) (b := 1) _ (by omega)
            ⟨by omega, by omega, by omega, by omega⟩ ⟨by omega, by omega, by omega⟩, vS] using hny
      exact ⟨n, y, hnw, hny', hzy⟩
    · rintro ⟨n, y, hnw, hny, hzy⟩
      refine ⟨y, (hR y).mpr ⟨n, hnw, ?_⟩, hzy⟩
      simpa [valF, realize_onBoundedFormula_formula,
        r_pairIn (f := 2) (a := 0) (b := 1) _ (by omega)
          ⟨by omega, by omega, by omega, by omega⟩ ⟨by omega, by omega, by omega⟩, vS] using hny
  have hβOrd : IsOrdZ β := by
    refine ⟨fun x hx z hzx => ?_, fun x hx => ?_⟩
    · obtain ⟨n, y, hnw, hny, hxy⟩ := (hβ_mem x).mp hx
      exact (hβ_mem z).mpr ⟨n, y, hnw, hny, (hseq_ord n y hnw hny).1 x hxy z hzx⟩
    · obtain ⟨n, y, hnw, hny, hxy⟩ := (hβ_mem x).mp hx
      exact (hseq_ord n y hnw hny).2 x hxy
  have hαβ : MemZ α β := by
    obtain ⟨e, he, hew⟩ := hw.1.1
    exact (hβ_mem α).mpr ⟨e, α₀, hew, hseq_zero e he, (hα₀ α).mpr (Or.inr rfl)⟩
  have hβLim : IsLimOrdZ β := by
    refine ⟨hβOrd, ⟨α, hαβ⟩, fun γ hγβ => ?_⟩
    obtain ⟨n, y, hnw, hny, hγy⟩ := (hβ_mem γ).mp hγβ
    obtain ⟨sn, hsn, hsnw⟩ := hw.1.2 n hnw
    obtain ⟨y', hy'⟩ := hseq_tot sn hsnw
    have hy'eq : y' = step y := hseq_step n sn y y' hnw hsn hny hy'
    obtain ⟨sγ, hsγ⟩ := exists_succ hM γ
    refine ⟨sγ, hsγ, (hβ_mem sγ).mpr ⟨sn, y', hsnw, hy', ?_⟩⟩
    have hyOrd : IsOrdZ y := hseq_ord n y hnw hny
    have hjyOrd : IsOrdZ (jApp y) := (j_ord hM y).mp hyOrd
    have hγjy : MemZ γ (jApp y) := by
      rcases j_ord_le hM hyOrd with hlt | heq
      · exact hjyOrd.1 y hlt γ hγy
      · exact heq ▸ hγy
    have hsγ_le_jy : MemZ sγ (jApp y) ∨ sγ = jApp y := by
      rcases ord_trichotomy hM (ord_succ (ord_mem hyOrd hγy) hsγ) hjyOrd with h | h | h
      · exact Or.inl h
      · exact Or.inr h
      · rcases (hsγ (jApp y)).mp h with hlt | heq
        · exact absurd hlt (fun h' => mem_asymm hM h' hγjy)
        · rw [heq] at hγjy; exact absurd hγjy (mem_irrefl hM γ)
    rw [hy'eq]
    exact (hstep_succ y sγ).mpr hsγ_le_jy
  have hjβ : jApp β = β := by
    have hj_mem := j_unionImg hM hβ_mem
    rw [j_omega hM hw] at hj_mem
    apply ax_ext hM (jApp β) β
    intro z
    rw [hj_mem z]
    constructor
    · rintro ⟨n, y', hnw, hny', hzy'⟩
      obtain ⟨y, hny⟩ := hseq_tot n hnw
      have hny_j : PairInZ (jApp seq) n (jApp y) :=
        j_fixes_omega hM hw n hnw ▸ (j_pairIn hM seq n y).mp hny
      have hseq_fun_j : IsFunZ (jApp seq) w (jApp R) := by
        have hfunS : IsFunZ seq w R :=
          ⟨fun m hmw => let ⟨ym, hym⟩ := hseq_tot m hmw
            ⟨ym, (hR ym).mpr ⟨m, hmw, by
              simpa [valF, realize_onBoundedFormula_formula,
                r_pairIn (f := 2) (a := 0) (b := 1) _ (by omega)
                  ⟨by omega, by omega, by omega, by omega⟩ ⟨by omega, by omega, by omega⟩, vS] using hym⟩, hym⟩,
           hseq_fun⟩
        simpa [j_omega hM hw] using j_fun hM hfunS
      have hy'eq : y' = jApp y := hseq_fun_j.2 n y' (jApp y) hnw hny' hny_j
      rw [hy'eq] at hzy'
      obtain ⟨sn, hsn, hsnw⟩ := hw.1.2 n hnw
      obtain ⟨y_next, hynext⟩ := hseq_tot sn hsnw
      have hynext_eq : y_next = step y := hseq_step n sn y y_next hnw hsn hny hynext
      exact (hβ_mem z).mpr ⟨sn, y_next, hsnw, hynext,
        hynext_eq ▸ (hstep_succ y z).mpr (Or.inl hzy')⟩
    · intro hzβ
      obtain ⟨n, y, hnw, hny, hzy⟩ := (hβ_mem z).mp hzβ
      have hyOrd : IsOrdZ y := hseq_ord n y hnw hny
      have hzjy : MemZ z (jApp y) := by
        rcases j_ord_le hM hyOrd with hlt | heq
        · exact ((j_ord hM y).mp hyOrd).1 y hlt z hzy
        · exact heq ▸ hzy
      have hny_j : PairInZ (jApp seq) n (jApp y) :=
        j_fixes_omega hM hw n hnw ▸ (j_pairIn hM seq n y).mp hny
      exact ⟨n, jApp y, hnw, hny_j, hzjy⟩
  obtain ⟨s, hs⟩ := vseq_ex hM hβOrd
  obtain ⟨v, hv⟩ := hs.2.choose_spec.2.2.1 β ((hs.2.choose_spec.1 β).mpr (Or.inr rfl))
  exact ⟨β, s, v, hαβ, hβLim, hjβ, hs, hv⟩

/-- Part B: Schlutzenberg (`2005.11111`) Lemma 1.3 for any `j`-fixed limit ordinal `β`. -/
theorem main_finite_iterates_fix_ordinals (w β s v : M)
    (hw : IsOmegaZ w) (hβ : IsLimOrdZ β) (hjβ : jApp β = β)
    (hs : IsVSeqZ s β) (hv : PairInZ s β v) :
    ∃ f₀ F : M,
      IsIterSeqZ w F f₀ v s β ∧
      (∀ x : M, MemZ x v → PairInZ f₀ x (jApp x)) ∧
      (∀ n fn : M, MemZ n w → PairInZ F n fn → IsMemHomZ fn v v) ∧
      (∀ n s_n fn fnext : M, MemZ n w → IsSuccZ s_n n →
        PairInZ F n fn → PairInZ F s_n fnext → fnext = jApp fn) ∧
      (∀ n s_n fn fnext x : M, MemZ n w → IsSuccZ s_n n →
        PairInZ F n fn → PairInZ F s_n fnext → MemZ x v →
        PairInZ fn x x → PairInZ fnext x x) ∧
      (∀ α : M, MemZ α β → ∃ n fn : M, MemZ n w ∧ PairInZ F n fn ∧ PairInZ fn α α) := by
  have hvAt : IsVAtZ v β := ⟨hβ.1, s, hs, hv⟩
  have hjs : jApp s = s := vseq_uniq hM (hjβ ▸ (j_vseq hM s β).mp hs) hs
  have hjv : jApp v = v := vat_uniq hM (hjβ ▸ (j_vat hM v β).mp hvAt) hvAt
  -- Step 1: Construct `f₀ = j ↾ v` as an exact graph function on `v`.
  let jGraphF : SFormulaJ := Term.equal (jTerm 0) (Term.var 1)
  have hStepJGraph : StepSafeJ jGraphF := bandJ_jEq (Or.inl (by omega)) (Or.inl (by omega))
  obtain ⟨f₀, hf₀_mem, hf₀_pair⟩ := ax_graphJ hM jGraphF hStepJGraph v (fun _ => v) (fun x _ => by
    refine ⟨jApp x, ?_, fun y hy => ?_⟩
    · simp [jGraphF, Formula.realize_equal, realize_jTerm, Term.realize_var]
    · simp only [jGraphF, Formula.realize_equal, realize_jTerm, Term.realize_var,
        Function.update_self, Function.update_of_ne (by omega : (0 : ℕ) ≠ 1)] at hy
      exact hy.symm)
  have hf₀_val : ∀ x y : M, PairInZ f₀ x y ↔ MemZ x v ∧ y = jApp x := fun x y => by
    rw [hf₀_pair x y]
    simp only [jGraphF, Formula.realize_equal, realize_jTerm, Term.realize_var,
      Function.update_self, Function.update_of_ne (by omega : (0 : ℕ) ≠ 1)]
    exact and_congr_right fun _ => eq_comm
  have hf₀_hom : IsMemHomZ f₀ v v := by
    refine ⟨⟨⟨fun x hx => ⟨jApp x, hjv ▸ (j_mem hM x v).mp hx, (hf₀_val x (jApp x)).mpr ⟨hx, rfl⟩⟩,
      fun x y₁ y₂ _ h1 h2 => ((hf₀_val x y₁).mp h1).2.trans ((hf₀_val x y₂).mp h2).2.symm⟩,
      fun p hp => ?_⟩, fun x y hx hy hxv hyv h1 h2 => ?_⟩
    · obtain ⟨x, y, hxv, hpxy, hφ⟩ := (hf₀_mem p).mp hp
      have hy : y = jApp x := by
        simp only [jGraphF, Formula.realize_equal, realize_jTerm, Term.realize_var,
          Function.update_self, Function.update_of_ne (by omega : (0 : ℕ) ≠ 1)] at hφ
        exact hφ.symm
      exact ⟨x, y, hxv, hy ▸ hjv ▸ (j_mem hM x v).mp hxv, hpxy⟩
    · rw [((hf₀_val x hx).mp h1).2, ((hf₀_val y hy).mp h2).2]
      exact ⟨j_mem hM x y, ⟨fun h => h ▸ rfl, fun h => j_inj hM h⟩⟩
  -- Step 2: Verify `IsLiftAppZ f₀ f₀ (jApp f₀) s β`.
  have hf₀_sub_v : SubZ f₀ v := fun p hp => by
    obtain ⟨x, y, hxv, hyv, hpxy⟩ := hf₀_hom.1.2 p hp
    exact vat_kpair_mem_lim hM hβ hs hv hxv hyv hpxy
  have hf₀_lift : IsLiftAppZ f₀ f₀ (jApp f₀) s β := by
    intro z
    constructor
    · intro hz
      have hzv : MemZ z v := (j_sub hM f₀ v).mp hf₀_sub_v z hz |> (hjv ▸ ·)
      obtain ⟨γ, hγβ, u, huAt, hzu⟩ := (vat_mem_iff hM hvAt).mp hzv
      have hγOrd : IsOrdZ γ := ord_mem hβ.1 hγβ
      obtain ⟨sγ, hsγ, hsγβ⟩ := hβ.2.2 γ hγβ
      obtain ⟨ssγ, hssγ, hssγβ⟩ := hβ.2.2 sγ hsγβ
      have ⟨_, a_s, ha_s, _, hs_d, _, _⟩ := hs
      obtain ⟨us1, hus1⟩ := hs_d sγ ((ha_s sγ).mpr (Or.inl hsγβ))
      obtain ⟨us2, hus2⟩ := hs_d ssγ ((ha_s ssγ).mpr (Or.inl hssγβ))
      have hVs1 : IsVAtZ us1 sγ := vat_of_vseq hM hs (Or.inl hsγβ) hus1
      have hVs2 : IsVAtZ us2 ssγ := vat_of_vseq hM hs (Or.inl hssγβ) hus2
      have hzs1 : MemZ z us1 := (vat_step hM hγOrd hsγ huAt hVs1 z).mpr hzu
      obtain ⟨a, ha⟩ := exists_inter hM f₀ us1
      have hsγOrd : IsOrdZ sγ := ord_succ hγOrd hsγ
      have hav : MemZ a v := by
        have has2 : MemZ a us2 := (vat_step hM hsγOrd hssγ hVs1 hVs2 a).mpr fun t ht => ((ha t).mp ht).2
        exact vat_mono hM (ord_succ hsγOrd hssγ) hβ.1 (Or.inl hssγβ) hVs2 hvAt a has2
      have hja_inter := j_inter hM ha
      have hjs1At : IsVAtZ (jApp us1) (jApp sγ) := (j_vat hM us1 sγ).mp hVs1
      have hz_jus1 : MemZ z (jApp us1) :=
        vat_mono hM hsγOrd ((j_ord hM sγ).mp hsγOrd) (j_ord_le hM hsγOrd) hVs1 hjs1At z hzs1
      exact ⟨sγ, us1, a, jApp a, hsγβ, hus1, ha, (hf₀_val a (jApp a)).mpr ⟨hav, rfl⟩,
        (hja_inter z).mpr ⟨hz, hz_jus1⟩⟩
    · rintro ⟨γ, u, a, b, hγβ, hγu, ha, hfab, hzb⟩
      have hb : b = jApp a := ((hf₀_val a b).mp hfab).2
      rw [hb] at hzb
      exact ((j_inter hM ha z).mp hzb).1
  -- Step 3: Build `F = ⟨f_n | n ∈ w⟩` with `f_0` and `f_{n+1} = jApp f_n`.
  let jStepF : SFormulaJ := Term.equal (jTerm 23) (Term.var 24)
  have hStepJ : StepSafeJ jStepF := bandJ_jEq (Or.inl (by omega)) (Or.inl (by omega))
  have hStepFv : ∀ k : ℕ, k ∈ jStepF.freeVarFinset → k = 23 ∨ k = 24 := fun k hk =>
    mem_freeVarFinset_jEq hk
  have hstep_r : ∀ (env : ℕ → M) (y₁ y₂ : M),
      Formula.Realize jStepF (Function.update (Function.update env 23 y₁) 24 y₂) ↔ y₂ = jApp y₁ := by
    intro env y₁ y₂
    simp [jStepF, Formula.realize_equal, realize_jTerm, Term.realize_var, eq_comm]
  obtain ⟨F, hF_tot, hF_fun, hF_zero, hF_step⟩ :=
    omega_recJ hM hw jStepF hStepJ hStepFv jApp hstep_r f₀
  -- Step 4: Lift `IsMemHomZ fn v v`, `IsLiftAppZ fn fn fnext s β`, and fixed-point preservation along `F`.
  have hF_hom : ∀ n fn : M, MemZ n w → PairInZ F n fn → IsMemHomZ fn v v := by
    let homF : SFormulaJ := allJ 20 (incl.onBoundedFormula (pairIn 1 0 20) ⟹ incl.onBoundedFormula (isMemHomF 20 2 2))
    have hSafe : SafeJ homF :=
      bandJ_allJ (bandJ_imp (bandJ_of_band (band_pairIn (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega))))
        (bandJ_of_band (band_isMemHomF (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega)))))
    let env : ℕ → M := Function.update (Function.update (fun _ => F) 1 F) 2 v
    have hr : ∀ n : M, Formula.Realize homF (Function.update env 0 n) ↔
        ∀ fn : M, PairInZ F n fn → IsMemHomZ fn v v := fun n => by
      simp only [homF, realize_allJ, Formula.realize_imp, realize_onBoundedFormula_formula,
        r_pairIn (f := 1) (a := 0) (b := 20) _ (by omega)
          ⟨by omega, by omega, by omega, by omega⟩ ⟨by omega, by omega, by omega⟩,
        r_isMemHomF (h := 20) (A := 2) (B := 2) _ (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega)), env]
      simp
    intro n fn hnw hfn
    refine (hr n).mp (omega_indJ hM hw homF hSafe env ?_ ?_ n hnw) fn hfn
    · intro e he
      refine (hr e).mpr fun fn hfn => ?_
      obtain ⟨e₀, he₀, he₀w⟩ := hw.1.1
      have hee₀ : e = e₀ := ax_ext hM e e₀ fun z => ⟨fun h => absurd h (he z), fun h => absurd h (he₀ z)⟩
      rw [hF_fun e fn f₀ (hee₀ ▸ he₀w) hfn (hF_zero e he)]
      exact hf₀_hom
    · intro m sm hmw hsm ih
      have ih' := (hr m).mp ih
      refine (hr sm).mpr fun fnext hfnext => ?_
      obtain ⟨fm, hfm⟩ := hF_tot m hmw
      rw [hF_step m sm fm fnext hmw hsm hfm hfnext]
      simpa [hjv] using j_memHom hM (ih' fm hfm)
  have hF_lift : ∀ n s_n fn fnext : M, MemZ n w → IsSuccZ s_n n →
      PairInZ F n fn → PairInZ F s_n fnext → IsLiftAppZ fn fn fnext s β := by
    let liftAtF : SFormulaJ := allJ 20 (allJ 21 (allJ 22
      ((incl.onBoundedFormula (isSucc 20 0) ⊓ incl.onBoundedFormula (pairIn 1 0 21) ⊓
        incl.onBoundedFormula (pairIn 1 20 22)) ⟹
        incl.onBoundedFormula (isLiftAppF 21 21 22 2 3))))
    have hSafe : SafeJ liftAtF :=
      bandJ_allJ (bandJ_allJ (bandJ_allJ (bandJ_imp
        (bandJ_inf (bandJ_inf
          (bandJ_of_band (band_isSucc (Or.inl (by omega)) (Or.inl (by omega))))
          (bandJ_of_band (band_pairIn (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega)))))
          (bandJ_of_band (band_pairIn (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega)))))
        (bandJ_of_band (band_isLiftAppF (Or.inl (by omega)) (Or.inl (by omega))
          (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega)))))))
    let env : ℕ → M := Function.update (Function.update (Function.update (fun _ => F) 1 F) 2 s) 3 β
    have hr : ∀ n : M, Formula.Realize liftAtF (Function.update env 0 n) ↔
        ∀ s_n fn fnext : M, IsSuccZ s_n n → PairInZ F n fn → PairInZ F s_n fnext →
          IsLiftAppZ fn fn fnext s β := fun n => by
      simp only [liftAtF, realize_allJ, Formula.realize_imp, Formula.realize_inf,
        realize_onBoundedFormula_formula,
        r_isSucc (s := 20) (z := 0) _ (by omega) (by omega),
        r_pairIn (f := 1) (a := 0) (b := 21) _ (by omega)
          ⟨by omega, by omega, by omega, by omega⟩ ⟨by omega, by omega, by omega⟩,
        r_pairIn (f := 1) (a := 20) (b := 22) _ (by omega)
          ⟨by omega, by omega, by omega, by omega⟩ ⟨by omega, by omega, by omega⟩,
        r_isLiftAppF (f := 21) (A := 21) (B := 22) (s := 2) (β := 3) _
          (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega)),
        env]
      simp [and_imp]
    intro n s_n fn fnext hnw hsn hfn hfnext
    refine (hr n).mp (omega_indJ hM hw liftAtF hSafe env ?_ ?_ n hnw) s_n fn fnext hsn hfn hfnext
    · intro e he
      refine (hr e).mpr fun se fn fnext hse hfn hfnext => ?_
      obtain ⟨e₀, he₀, he₀w⟩ := hw.1.1
      have hee₀ : e = e₀ := ax_ext hM e e₀ fun z => ⟨fun h => absurd h (he z), fun h => absurd h (he₀ z)⟩
      have hfn_eq : fn = f₀ := hF_fun e fn f₀ (hee₀ ▸ he₀w) hfn (hF_zero e he)
      rw [hF_step e se fn fnext (hee₀ ▸ he₀w) hse hfn hfnext, hfn_eq]
      exact hf₀_lift
    · intro m sm hmw hsm ih
      have ih' := (hr m).mp ih
      refine (hr sm).mpr fun ssm fsm fnext hssm hfsm hfnext => ?_
      obtain ⟨fm, hfm⟩ := hF_tot m hmw
      have hfsm_eq : fsm = jApp fm := hF_step m sm fm fsm hmw hsm hfm hfsm
      have hfnext_eq : fnext = jApp fsm := hF_step sm ssm fsm fnext (hw.1.2 m hmw |>.choose_spec.2 |> fun h =>
        succ_uniq hM hsm (hw.1.2 m hmw |>.choose_spec.1) ▸ h) hssm hfsm hfnext
      rw [hfnext_eq]
      have h := j_liftApp hM (ih' sm fm fsm hsm hfm hfsm)
      rwa [hjs, hjβ, ← hfsm_eq] at h
  have hF_fixPres : ∀ n s_n fn fnext x : M, MemZ n w → IsSuccZ s_n n →
      PairInZ F n fn → PairInZ F s_n fnext → MemZ x v → PairInZ fn x x → PairInZ fnext x x := by
    let fpAtF : SFormulaJ := allJ 20 (allJ 21 (allJ 22
      ((incl.onBoundedFormula (isSucc 20 0) ⊓ incl.onBoundedFormula (pairIn 1 0 21) ⊓
        incl.onBoundedFormula (pairIn 1 20 22)) ⟹
        incl.onBoundedFormula (isFixedPresF 21 22 2))))
    have hSafe : SafeJ fpAtF :=
      bandJ_allJ (bandJ_allJ (bandJ_allJ (bandJ_imp
        (bandJ_inf (bandJ_inf
          (bandJ_of_band (band_isSucc (Or.inl (by omega)) (Or.inl (by omega))))
          (bandJ_of_band (band_pairIn (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega)))))
          (bandJ_of_band (band_pairIn (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega)))))
        (bandJ_of_band (band_isFixedPresF (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega)))))))
    let env : ℕ → M := Function.update (Function.update (fun _ => F) 1 F) 2 v
    have hr : ∀ n : M, Formula.Realize fpAtF (Function.update env 0 n) ↔
        ∀ s_n fn fnext : M, IsSuccZ s_n n → PairInZ F n fn → PairInZ F s_n fnext →
          ∀ x : M, MemZ x v → PairInZ fn x x → PairInZ fnext x x := fun n => by
      simp only [fpAtF, realize_allJ, Formula.realize_imp, Formula.realize_inf,
        realize_onBoundedFormula_formula,
        r_isSucc (s := 20) (z := 0) _ (by omega) (by omega),
        r_pairIn (f := 1) (a := 0) (b := 21) _ (by omega)
          ⟨by omega, by omega, by omega, by omega⟩ ⟨by omega, by omega, by omega⟩,
        r_pairIn (f := 1) (a := 20) (b := 22) _ (by omega)
          ⟨by omega, by omega, by omega, by omega⟩ ⟨by omega, by omega, by omega⟩,
        r_isFixedPresF (f := 21) (g := 22) (u := 2) _
          (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega)), env]
      simp [and_imp]
    intro n s_n fn fnext x hnw hsn hfn hfnext hx hxx
    refine (hr n).mp (omega_indJ hM hw fpAtF hSafe env ?_ ?_ n hnw) s_n fn fnext hsn hfn hfnext x hx hxx
    · intro e he
      refine (hr e).mpr fun se fn fnext hse hfn hfnext x _ hxx => ?_
      obtain ⟨e₀, he₀, he₀w⟩ := hw.1.1
      have hee₀ : e = e₀ := ax_ext hM e e₀ fun z => ⟨fun h => absurd h (he z), fun h => absurd h (he₀ z)⟩
      have hfn_eq : fn = f₀ := hF_fun e fn f₀ (hee₀ ▸ he₀w) hfn (hF_zero e he)
      rw [hF_step e se fn fnext (hee₀ ▸ he₀w) hse hfn hfnext, hfn_eq]
      rw [hfn_eq] at hxx
      have hjx : x = jApp x := ((hf₀_val x x).mp hxx).2
      have := (j_pairIn hM f₀ x x).mp hxx
      rwa [← hjx] at this
    · intro m sm hmw hsm ih
      have ih' := (hr m).mp ih
      refine (hr sm).mpr fun ssm fsm fnext hssm hfsm hfnext => ?_
      obtain ⟨fm, hfm⟩ := hF_tot m hmw
      have hfsm_eq : fsm = jApp fm := hF_step m sm fm fsm hmw hsm hfm hfsm
      have hsmw : MemZ sm w := by
        obtain ⟨sm', hsm', hsm'w⟩ := hw.1.2 m hmw
        exact succ_uniq hM hsm hsm' ▸ hsm'w
      have hfnext_eq : fnext = jApp fsm := hF_step sm ssm fsm fnext hsmw hssm hfsm hfnext
      rw [hfnext_eq]
      have h := j_fixedPres hM (ih' sm fm fsm hsm hfm hfsm)
      rwa [hjv, ← hfsm_eq] at h
  -- Step 5: Every ordinal `α ∈ β` is eventually fixed by some `F(n)` (Schlutzenberg `2005.11111` Lemma 1.3).
  have hF_evFix : ∀ α : M, MemZ α β → ∃ n fn : M, MemZ n w ∧ PairInZ F n fn ∧ PairInZ fn α α := by
    by_contra hno
    push Not at hno
    obtain ⟨α₀, hα₀β, hα₀bad⟩ := hno
    let badOrdF : SFormulaJ := ∼(exJ 20 (exJ 21 (memJ 20 1 ⊓
      incl.onBoundedFormula (pairIn 2 20 21) ⊓ incl.onBoundedFormula (pairIn 21 0 0))))
    have hSafeBad : SafeJ badOrdF :=
      bandJ_not (bandJ_exJ (bandJ_exJ (bandJ_inf (bandJ_inf
        (bandJ_memJ (Or.inl (by omega)) (Or.inl (by omega)))
        (bandJ_of_band (band_pairIn (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega)))))
        (bandJ_of_band (band_pairIn (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega)))))))
    let vB : ℕ → M := Function.update (Function.update (fun _ => w) 1 w) 2 F
    obtain ⟨B, hB⟩ := ax_sepJ hM badOrdF 0 (by omega) hSafeBad β vB
    have hB_mem : ∀ γ : M, MemZ γ B ↔
        MemZ γ β ∧ ∀ n fn : M, MemZ n w → PairInZ F n fn → ¬ PairInZ fn γ γ := fun γ => by
      rw [hB γ]
      refine and_congr_right fun _ => ?_
      simp only [badOrdF, realize_exJ, Formula.realize_not, Formula.realize_inf, realize_memJ,
        realize_onBoundedFormula_formula,
        r_pairIn (f := 2) (a := 20) (b := 21) _ (by omega)
          ⟨by omega, by omega, by omega, by omega⟩ ⟨by omega, by omega, by omega⟩,
        r_pairIn (f := 21) (a := 0) (b := 0) _ (by omega)
          ⟨by omega, by omega, by omega, by omega⟩ ⟨by omega, by omega, by omega⟩, vB]
      simp [and_imp]
    obtain ⟨α, hαB, hmin⟩ := ax_found hM B ⟨α₀, (hB_mem α₀).mpr ⟨hα₀β, hα₀bad⟩⟩
    obtain ⟨hαβ, hαbad⟩ := (hB_mem α).mp hαB
    have hαOrd : IsOrdZ α := ord_mem hβ.1 hαβ
    have hα_in_v : MemZ α v := by
      -- Every ordinal `< β` lies in `V_β` (in fact `α ⊆ V_α`, so `α ∈ V_{succ α} ⊆ V_β`).
      obtain ⟨sα, hsα, hsαβ⟩ := hβ.2.2 α hαβ
      have hα_sub_vα : ∀ γ : M, MemZ γ sα → ∀ u : M, IsVAtZ u γ → SubZ γ u := by
        let badV : SFormulaJ := exJ 20 (incl.onBoundedFormula (isVAtF 20 0) ⊓ ∼(incl.onBoundedFormula (subset 0 20)))
        have hSafeV : SafeJ badV :=
          bandJ_exJ (bandJ_inf (bandJ_of_band (band_inf (band_isOrdF (Or.inl (by omega)))
            (band_ex (band_inf (band_isVSeqF (Or.inr (by omega)) (Or.inl (by omega)))
              (band_pairIn (Or.inr (by omega)) (Or.inl (by omega)) (Or.inl (by omega)))))))
            (bandJ_not (bandJ_of_band (band_subset (Or.inl (by omega)) (Or.inl (by omega))))))
        obtain ⟨BV, hBV⟩ := ax_sepJ hM badV 0 (by omega) hSafeV sα (fun _ => sα)
        have hBV_mem : ∀ γ : M, MemZ γ BV ↔ MemZ γ sα ∧ ∃ u : M, IsVAtZ u γ ∧ ¬ SubZ γ u := fun γ => by
          rw [hBV γ]; refine and_congr_right fun _ => ?_
          simp [badV, realize_exJ, Formula.realize_inf, Formula.realize_not, realize_onBoundedFormula_formula,
            r_isVAtF (u := 20) (α := 0) _ (Or.inl (by omega)) (Or.inl (by omega)),
            r_subset (x := 0) (y := 20) _ (by omega) (by omega)]
        intro γ₀ hγ₀sα u₀ hu₀
        by_contra hnoV
        obtain ⟨γ, hγBV, hminV⟩ := ax_found hM BV ⟨γ₀, (hBV_mem γ₀).mpr ⟨hγ₀sα, u₀, hu₀, hnoV⟩⟩
        obtain ⟨hγsα, u, hu, huno⟩ := (hBV_mem γ).mp hγBV
        apply huno
        intro δ hδγ
        have hδsα : MemZ δ sα := (ord_succ hαOrd hsα).1 γ hγsα δ hδγ
        have hδβ : MemZ δ β := hβ.1.1 sα hsαβ δ hδsα
        have ⟨_, a_s, ha_s, _, hs_d, _, _⟩ := hs
        obtain ⟨uδ, huδ⟩ := hs_d δ ((ha_s δ).mpr (Or.inl hδβ))
        have huδAt : IsVAtZ uδ δ := vat_of_vseq hM hs (Or.inl hδβ) huδ
        have hδ_sub : SubZ δ uδ := by
          by_contra hδno
          exact hminV δ hδγ ((hBV_mem δ).mpr ⟨hδsα, uδ, huδAt, hδno⟩)
        exact (vat_mem_iff hM hu).mpr ⟨δ, hδγ, uδ, huδAt, hδ_sub⟩
      have ⟨_, a_s, ha_s, _, hs_d, _, _⟩ := hs
      obtain ⟨uα, huα⟩ := hs_d α ((ha_s α).mpr (Or.inl hαβ))
      obtain ⟨usα, husα⟩ := hs_d sα ((ha_s sα).mpr (Or.inl hsαβ))
      have huαAt : IsVAtZ uα α := vat_of_vseq hM hs (Or.inl hαβ) huα
      have husαAt : IsVAtZ usα sα := vat_of_vseq hM hs (Or.inl hsαβ) husα
      have hα_in_usα : MemZ α usα :=
        (vat_step hM hαOrd hsα huαAt husαAt α).mpr (hα_sub_vα α ((hsα α).mpr (Or.inr rfl)) uα huαAt)
      exact vat_mono hM (ord_succ hαOrd hsα) hβ.1 (Or.inl hsαβ) husαAt hvAt α hα_in_usα
    have hα_lt_jα : MemZ α (jApp α) := by
      rcases j_ord_le hM hαOrd with hlt | heq
      · exact hlt
      · obtain ⟨e, he, hew⟩ := hw.1.1
        exact absurd ((hf₀_val α α).mpr ⟨hα_in_v, heq⟩) (hαbad e f₀ hew (hF_zero e he))
    have hall_below : ∀ γ : M, MemZ γ α → ∃ n fn : M, MemZ n w ∧ PairInZ F n fn ∧ PairInZ fn γ γ := by
      intro γ hγα
      by_contra hγno
      push Not at hγno
      exact hmin γ hγα ((hB_mem γ).mpr ⟨hβ.1.1 α hαβ γ hγα, hγno⟩)
    have hj_below := j_allFixedBelow hM hall_below
    rw [j_omega hM hw] at hj_below
    obtain ⟨n, g, hnw, hng, hgα⟩ := hj_below α hα_lt_jα
    obtain ⟨fn, hfn⟩ := hF_tot n hnw
    obtain ⟨sn, hsn, hsnw⟩ := hw.1.2 n hnw
    obtain ⟨fnext, hfnext⟩ := hF_tot sn hsnw
    -- Identify `g = jApp fn = fnext` using `j_fun` on `F`.
    let fImgF : SFormulaJ := incl.onBoundedFormula (pairIn 2 0 1)
    have hStepImg : StepSafeJ fImgF :=
      bandJ_of_band (band_pairIn (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega)))
    let vF : ℕ → M := Function.update (fun _ => F) 2 F
    obtain ⟨RF, hRF⟩ := ax_repl_exactJ hM fImgF hStepImg w vF (fun m hmw => by
      obtain ⟨fm, hfm⟩ := hF_tot m hmw
      refine ⟨fm, ?_, fun fm' hfm' => ?_⟩
      · simpa [fImgF, realize_onBoundedFormula_formula,
          r_pairIn (f := 2) (a := 0) (b := 1) _ (by omega)
            ⟨by omega, by omega, by omega, by omega⟩ ⟨by omega, by omega, by omega⟩, vF] using hfm
      · have hfm'' : PairInZ F m fm' := by
          simpa [fImgF, realize_onBoundedFormula_formula,
            r_pairIn (f := 2) (a := 0) (b := 1) _ (by omega)
              ⟨by omega, by omega, by omega, by omega⟩ ⟨by omega, by omega, by omega⟩, vF] using hfm'
        exact hF_fun m fm' fm hmw hfm'' hfm)
    have hF_isFun : IsFunZ F w RF :=
      ⟨fun m hmw => let ⟨fm, hfm⟩ := hF_tot m hmw
        ⟨fm, (hRF fm).mpr ⟨m, hmw, by
          simpa [fImgF, realize_onBoundedFormula_formula,
            r_pairIn (f := 2) (a := 0) (b := 1) _ (by omega)
              ⟨by omega, by omega, by omega, by omega⟩ ⟨by omega, by omega, by omega⟩, vF] using hfm⟩, hfm⟩,
       hF_fun⟩
    have hjF_isFun : IsFunZ (jApp F) w (jApp RF) := by
      simpa [j_omega hM hw] using j_fun hM hF_isFun
    have hn_jfn : PairInZ (jApp F) n (jApp fn) :=
      j_fixes_omega hM hw n hnw ▸ (j_pairIn hM F n fn).mp hfn
    have hg_eq : g = jApp fn := hjF_isFun.2 n g (jApp fn) hnw hng hn_jfn
    have hfnext_eq : fnext = jApp fn := hF_step n sn fn fnext hnw hsn hfn hfnext
    rw [hg_eq, ← hfnext_eq] at hgα
    exact hαbad sn fnext hsnw hfnext hgα
  -- Assemble all conclusions!
  refine ⟨f₀, F, ⟨hw, hβ, hs, hv, ?_, hF_fun, hF_zero, hF_lift⟩,
    fun x hx => (hf₀_val x (jApp x)).mpr ⟨hx, rfl⟩, hF_hom, hF_step, hF_fixPres, hF_evFix⟩
  intro n hnw
  obtain ⟨fn, hfn⟩ := hF_tot n hnw
  exact ⟨fn, hfn, (hF_hom n fn hnw hfn).1⟩

end ZFjEngine

end SchlutzenbergLemma13Proof

theorem solution {M : Type u} [setLangJ.Structure M] [Nonempty M]
    (hM : M ⊨ reinhardtTheory) :
    let _ : ContinuumHypothesis.setLang.Structure M := incl.reduct M
    (∀ α : M, IsOrdZ α → ∃ β s v : M,
      MemZ α β ∧ IsLimOrdZ β ∧ jApp β = β ∧ IsVSeqZ s β ∧ PairInZ s β v) ∧
    ∀ w β s v : M,
      IsOmegaZ w →
      IsLimOrdZ β →
      jApp β = β →
      IsVSeqZ s β →
      PairInZ s β v →
      ∃ f₀ F : M,
        IsIterSeqZ w F f₀ v s β ∧
        (∀ x : M, MemZ x v → PairInZ f₀ x (jApp x)) ∧
        (∀ n fn : M, MemZ n w → PairInZ F n fn → IsMemHomZ fn v v) ∧
        (∀ n s_n fn fnext : M, MemZ n w → IsSuccZ s_n n →
          PairInZ F n fn → PairInZ F s_n fnext → fnext = jApp fn) ∧
        (∀ n s_n fn fnext x : M, MemZ n w → IsSuccZ s_n n →
          PairInZ F n fn → PairInZ F s_n fnext → MemZ x v →
          PairInZ fn x x → PairInZ fnext x x) ∧
        (∀ α : M, MemZ α β → ∃ n fn : M, MemZ n w ∧ PairInZ F n fn ∧ PairInZ fn α α) := by
  intro _
  exact ⟨fun α hα => SchlutzenbergLemma13Proof.exists_j_fixed_limOrd_above hM α hα,
    fun w β s v hw hβ hjβ hs hv =>
      SchlutzenbergLemma13Proof.main_finite_iterates_fix_ordinals hM w β s v hw hβ hjβ hs hv⟩
