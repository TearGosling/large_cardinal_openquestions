import Mathlib.ModelTheory.Semantics
import Definitions.Def_CH_SetTheoryLanguage
import Definitions.Def_CH_ZFC
import Definitions.Def_KunenZF_language
import Definitions.Def_KunenZF_theory
import Definitions.Def_KunenZF_stationary
import Definitions.Def_KunenZF_critical
import Definitions.Def_KunenZF_ultrafilter
import Theorems.Thm_KunenZF_reinhardt_critical_seq_measurable

set_option autoImplicit false

universe u

open FirstOrder FirstOrder.Language ContinuumHypothesis ContinuumHypothesis.SFormula
open KunenZF KunenZF.SFormulaJ

namespace Goldberg2021bLemma21Proof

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
    rw [ih]
    simp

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

private lemma mem_freeVarFinset_varMemJ {x y v : ℕ}
    (hv : v ∈ (Relations.formula₂ (L := setLangJ) (SetRel.mem : setLangJ.Relations 2) (Term.var x) (jTerm y)).freeVarFinset) :
    v = x ∨ v = y := by
  simp only [jTerm, Relations.formula₂, Relations.formula, Relations.boundedFormula,
    BoundedFormula.freeVarFinset, Finset.mem_biUnion, Finset.mem_univ, true_and] at hv
  obtain ⟨⟨i, hi⟩, hmem⟩ := hv
  match i with
  | 0 => simp [Term.relabel, Term.varFinsetLeft] at hmem; exact Or.inl hmem
  | 1 =>
    simp [Term.relabel, Term.varFinsetLeft] at hmem
    exact Or.inr hmem
  | _ + 2 => omega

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

abbrev SafeVar (n : ℕ) : Prop := BandVar 500 n
abbrev Safe (φ : SFormula) : Prop := Band 500 φ
abbrev SafeJ (φ : SFormulaJ) : Prop := BandJ 500 φ
abbrev StepSafeJ (φ : SFormulaJ) : Prop := BandJ 100 φ

private lemma band_mono {B₁ B₂ : ℕ} (hle : B₁ ≤ B₂) {φ : SFormula} (h : Band B₁ φ) : Band B₂ φ :=
  fun v hv => (h v hv).elim (fun h1 => Or.inl (lt_of_lt_of_le h1 hle)) Or.inr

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

private lemma bandJ_varMemJ {B x y : ℕ} (hx : BandVar B x) (hy : BandVar B y) :
    BandJ B (Relations.formula₂ (L := setLangJ) (SetRel.mem : setLangJ.Relations 2) (Term.var x) (jTerm y)) :=
  fun _ hv => (mem_freeVarFinset_varMemJ hv).elim (· ▸ hx) (· ▸ hy)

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

private lemma bandJ_iff {B : ℕ} {φ ψ : SFormulaJ} (h1 : BandJ B φ) (h2 : BandJ B ψ) :
    BandJ B (φ ⇔ ψ) :=
  fun _ hv => (mem_freeVarFinset_iff hv).elim (h1 _) (h2 _)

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

private lemma band_isInjection {B f x y : ℕ} (hf : BandVar B f) (hx : BandVar B x) (hy : BandVar B y) :
    Band B (isInjection f x y) :=
  band_inf
    (band_inf
      (band_all (band_imp (band_mem (Or.inr (by omega)) hx)
        (band_ex (band_inf (band_mem (Or.inr (by omega)) hy)
          (band_pairIn hf (Or.inr (by omega)) (Or.inr (by omega)))))))
      (band_all (band_all (band_all (band_imp
        (band_inf (band_inf (band_mem (Or.inr (by omega)) hx)
          (band_pairIn hf (Or.inr (by omega)) (Or.inr (by omega))))
          (band_pairIn hf (Or.inr (by omega)) (Or.inr (by omega))))
        (band_eq (Or.inr (by omega)) (Or.inr (by omega))))))))
    (band_all (band_all (band_all (band_imp
      (band_inf (band_inf (band_inf (band_mem (Or.inr (by omega)) hx)
        (band_mem (Or.inr (by omega)) hx))
        (band_pairIn hf (Or.inr (by omega)) (Or.inr (by omega))))
        (band_pairIn hf (Or.inr (by omega)) (Or.inr (by omega))))
      (band_eq (Or.inr (by omega)) (Or.inr (by omega)))))))

private lemma band_injects {B x y : ℕ} (hx : BandVar B x) (hy : BandVar B y) :
    Band B (injects x y) :=
  band_ex (band_isInjection (Or.inr (by omega)) hx hy)

section PureFormulas

noncomputable section

def isTransF (t : ℕ) : SFormula :=
  all 2000 (mem 2000 t ⟹ subset 2000 t)

def isOrdF (α : ℕ) : SFormula :=
  isTransF α ⊓ all 2001 (mem 2001 α ⟹ isTransF 2001)

def isLimOrdF (η : ℕ) : SFormula :=
  isOrdF η ⊓ ex 2002 (mem 2002 η) ⊓
  all 2003 (mem 2003 η ⟹ ex 2004 (isSucc 2004 2003 ⊓ mem 2004 η))

def isFunF (f A B : ℕ) : SFormula :=
  all 2010 (mem 2010 A ⟹ ex 2011 (mem 2011 B ⊓ pairIn f 2010 2011)) ⊓
  all 2010 (all 2011 (all 2012
    ((mem 2010 A ⊓ pairIn f 2010 2011 ⊓ pairIn f 2010 2012) ⟹ eq 2011 2012)))

def isHartogsF (μ X : ℕ) : SFormula :=
  isOrdF μ ⊓ ∼(injects μ X) ⊓ all 2018 (mem 2018 μ ⟹ injects 2018 X)

def isWellOrderableF (X : ℕ) : SFormula :=
  ex 2019 (isOrdF 2019 ⊓ injects X 2019)

def isGoodColF (f A R : ℕ) : SFormula :=
  all 2020 (mem 2020 f ⟹ ex 2021 (ex 2022 (mem 2021 A ⊓ isPair 2020 2021 2022))) ⊓
  all 2021 (all 2022 (all 2023 ((pairIn f 2021 2022 ⊓ pairIn f 2021 2023) ⟹ eq 2022 2023))) ⊓
  all 2021 (all 2024 ((mem 2021 A ⊓ mem 2024 A ⊓ pairIn R 2024 2021 ⊓ ex 2022 (pairIn f 2021 2022)) ⟹
    ex 2025 (pairIn f 2024 2025))) ⊓
  all 2021 (all 2022 ((mem 2021 A ⊓ pairIn f 2021 2022) ⟹
    all 2026 (mem 2026 2022 ⇔ ex 2024 (mem 2024 A ⊓ pairIn R 2024 2021 ⊓ pairIn f 2024 2026))))

def isWOF (A R : ℕ) : SFormula :=
  all 2030 (mem 2030 A ⟹ ∼(pairIn R 2030 2030)) ⊓
  all 2030 (all 2031 (all 2032
    ((mem 2030 A ⊓ mem 2031 A ⊓ mem 2032 A ⊓ pairIn R 2030 2031 ⊓ pairIn R 2031 2032) ⟹
      pairIn R 2030 2032))) ⊓
  all 2030 (all 2031 ((mem 2030 A ⊓ mem 2031 A ⊓ ∼(eq 2030 2031)) ⟹
    (pairIn R 2030 2031 ⊔ pairIn R 2031 2030))) ⊓
  all 2033 ((subset 2033 A ⊓ ex 2034 (mem 2034 2033)) ⟹
    ex 2035 (mem 2035 2033 ⊓ all 2036 (mem 2036 2033 ⟹ ∼(pairIn R 2036 2035))))

def isIsoOrdF (θ A R : ℕ) : SFormula :=
  isOrdF θ ⊓
  ex 2040 (isInjection 2040 A θ ⊓
    all 2041 (mem 2041 θ ⟹ ex 2042 (mem 2042 A ⊓ pairIn 2040 2042 2041)) ⊓
    all 2042 (all 2043 (all 2044 (all 2045
      ((mem 2042 A ⊓ mem 2043 A ⊓ pairIn 2040 2042 2044 ⊓ pairIn 2040 2043 2045) ⟹
        (pairIn R 2042 2043 ⇔ mem 2044 2045))))))

def isUfF (u x : ℕ) : SFormula :=
  all 2050 (mem 2050 u ⟹ subset 2050 x) ⊓
  all 2050 (isEmpty 2050 ⟹ ∼(mem 2050 u)) ⊓
  mem x u ⊓
  all 2050 (all 2051 ((mem 2050 u ⊓ subset 2050 2051 ⊓ subset 2051 x) ⟹ mem 2051 u)) ⊓
  all 2050 (all 2051 (all 2052
    ((mem 2050 u ⊓ mem 2051 u ⊓
      all 2053 (mem 2053 2052 ⇔ (mem 2053 2050 ⊓ mem 2053 2051))) ⟹ mem 2052 u))) ⊓
  all 2050 (all 2051
    ((subset 2050 x ⊓ all 2053 (mem 2053 2051 ⇔ (mem 2053 x ⊓ ∼(mem 2053 2050)))) ⟹
      (mem 2050 u ⊔ mem 2051 u)))

def isCompleteUfF (u ν x : ℕ) : SFormula :=
  isOrdF ν ⊓ isUfF u x ⊓
  all 2060 (all 2061 (all 2062
    ((mem 2060 ν ⊓ isFunF 2061 2060 u ⊓
      all 2063 (mem 2063 2062 ⇔
        (mem 2063 x ⊓ all 2064 (all 2065 ((mem 2064 2060 ⊓ pairIn 2061 2064 2065) ⟹ mem 2063 2065))))) ⟹
      mem 2062 u)))

def isBetaF (b x : ℕ) : SFormula :=
  all 2070 (mem 2070 b ⇔ isUfF 2070 x)

def isBetaCompleteF (b ν x : ℕ) : SFormula :=
  isOrdF ν ⊓ all 2071 (mem 2071 b ⇔ isCompleteUfF 2071 ν x)

def isDeltaStepCondF (prev α : ℕ) : SFormula :=
  ex 2080 (ex 2081 (isBetaF 2080 prev ⊓ isHartogsF 2081 2080 ⊓ mem 2081 α)) ⊓
  ex 2082 (isBetaCompleteF 2082 prev α ⊓ ∼(isWellOrderableF 2082))

def isDeltaStepF (prev next : ℕ) : SFormula :=
  isOrdF prev ⊓ isOrdF next ⊓
  isDeltaStepCondF prev next ⊓
  all 2085 (mem 2085 next ⟹ ∼(isDeltaStepCondF prev 2085))

def isDeltaSeqF (s θ : ℕ) : SFormula :=
  isOrdF θ ⊓
  ex 2090 (isSucc 2090 θ ⊓
    all 2091 (mem 2091 s ⟹ ex 2092 (ex 2093 (mem 2092 2090 ⊓ isPair 2091 2092 2093))) ⊓
    all 2092 (mem 2092 2090 ⟹ ex 2093 (pairIn s 2092 2093 ⊓ isOrdF 2093)) ⊓
    all 2092 (all 2093 (all 2094 ((pairIn s 2092 2093 ⊓ pairIn s 2092 2094) ⟹ eq 2093 2094))) ⊓
    all 2092 (all 2093 ((isEmpty 2092 ⊓ pairIn s 2092 2093) ⟹ isEmpty 2093)) ⊓
    all 2092 (all 2093 (all 2094 (all 2095
      ((mem 2093 2090 ⊓ isSucc 2093 2092 ⊓ pairIn s 2092 2094 ⊓ pairIn s 2093 2095) ⟹
        isDeltaStepF 2094 2095)))) ⊓
    all 2092 (all 2093
      ((mem 2092 2090 ⊓ isLimOrdF 2092 ⊓ pairIn s 2092 2093) ⟹
        all 2096 (mem 2096 2093 ⇔ ex 2097 (ex 2098 (mem 2097 2092 ⊓ pairIn s 2097 2098 ⊓ mem 2096 2098))))))

private lemma band_isTransF {B t : ℕ} (ht : BandVar B t) : Band B (isTransF t) :=
  band_all (band_imp (band_mem (Or.inr (by omega)) ht) (band_subset (Or.inr (by omega)) ht))

private lemma band_isOrdF {B α : ℕ} (hα : BandVar B α) : Band B (isOrdF α) :=
  band_inf (band_isTransF hα)
    (band_all (band_imp (band_mem (Or.inr (by omega)) hα) (band_isTransF (Or.inr (by omega)))))

private lemma band_isLimOrdF {B η : ℕ} (hη : BandVar B η) : Band B (isLimOrdF η) :=
  band_inf (band_inf (band_isOrdF hη) (band_ex (band_mem (Or.inr (by omega)) hη)))
    (band_all (band_imp (band_mem (Or.inr (by omega)) hη)
      (band_ex (band_inf (band_isSucc (Or.inr (by omega)) (Or.inr (by omega)))
        (band_mem (Or.inr (by omega)) hη)))))

private lemma band_isFunF {B f A B' : ℕ} (hf : BandVar B f) (hA : BandVar B A) (hB : BandVar B B') :
    Band B (isFunF f A B') :=
  band_inf
    (band_all (band_imp (band_mem (Or.inr (by omega)) hA)
      (band_ex (band_inf (band_mem (Or.inr (by omega)) hB)
        (band_pairIn hf (Or.inr (by omega)) (Or.inr (by omega)))))))
    (band_all (band_all (band_all (band_imp
      (band_inf (band_inf (band_mem (Or.inr (by omega)) hA)
        (band_pairIn hf (Or.inr (by omega)) (Or.inr (by omega))))
        (band_pairIn hf (Or.inr (by omega)) (Or.inr (by omega))))
      (band_eq (Or.inr (by omega)) (Or.inr (by omega)))))))

private lemma band_isHartogsF {B μ X : ℕ} (hμ : BandVar B μ) (hX : BandVar B X) :
    Band B (isHartogsF μ X) :=
  band_inf (band_inf (band_isOrdF hμ) (band_not (band_injects hμ hX)))
    (band_all (band_imp (band_mem (Or.inr (by omega)) hμ) (band_injects (Or.inr (by omega)) hX)))

private lemma band_isWellOrderableF {B X : ℕ} (hX : BandVar B X) : Band B (isWellOrderableF X) :=
  band_ex (band_inf (band_isOrdF (Or.inr (by omega))) (band_injects hX (Or.inr (by omega))))

private lemma band_isGoodColF {B f A R : ℕ} (hf : BandVar B f) (hA : BandVar B A) (hR : BandVar B R) :
    Band B (isGoodColF f A R) :=
  band_inf (band_inf (band_inf
    (band_all (band_imp (band_mem (Or.inr (by omega)) hf)
      (band_ex (band_ex (band_inf (band_mem (Or.inr (by omega)) hA)
        (band_isPair (Or.inr (by omega)) (Or.inr (by omega)) (Or.inr (by omega))))))))
    (band_all (band_all (band_all (band_imp
      (band_inf (band_pairIn hf (Or.inr (by omega)) (Or.inr (by omega)))
        (band_pairIn hf (Or.inr (by omega)) (Or.inr (by omega))))
      (band_eq (Or.inr (by omega)) (Or.inr (by omega))))))))
    (band_all (band_all (band_imp
      (band_inf (band_inf (band_inf (band_mem (Or.inr (by omega)) hA)
        (band_mem (Or.inr (by omega)) hA))
        (band_pairIn hR (Or.inr (by omega)) (Or.inr (by omega))))
        (band_ex (band_pairIn hf (Or.inr (by omega)) (Or.inr (by omega)))))
      (band_ex (band_pairIn hf (Or.inr (by omega)) (Or.inr (by omega))))))))
    (band_all (band_all (band_imp
      (band_inf (band_mem (Or.inr (by omega)) hA)
        (band_pairIn hf (Or.inr (by omega)) (Or.inr (by omega))))
      (band_all (band_iff (band_mem (Or.inr (by omega)) (Or.inr (by omega)))
        (band_ex (band_inf (band_inf (band_mem (Or.inr (by omega)) hA)
          (band_pairIn hR (Or.inr (by omega)) (Or.inr (by omega))))
          (band_pairIn hf (Or.inr (by omega)) (Or.inr (by omega))))))))))

private lemma band_isWOF {B A R : ℕ} (hA : BandVar B A) (hR : BandVar B R) : Band B (isWOF A R) :=
  band_inf (band_inf (band_inf
    (band_all (band_imp (band_mem (Or.inr (by omega)) hA)
      (band_not (band_pairIn hR (Or.inr (by omega)) (Or.inr (by omega))))))
    (band_all (band_all (band_all (band_imp
      (band_inf (band_inf (band_inf (band_inf (band_mem (Or.inr (by omega)) hA)
        (band_mem (Or.inr (by omega)) hA)) (band_mem (Or.inr (by omega)) hA))
        (band_pairIn hR (Or.inr (by omega)) (Or.inr (by omega))))
        (band_pairIn hR (Or.inr (by omega)) (Or.inr (by omega))))
      (band_pairIn hR (Or.inr (by omega)) (Or.inr (by omega))))))))
    (band_all (band_all (band_imp
      (band_inf (band_inf (band_mem (Or.inr (by omega)) hA) (band_mem (Or.inr (by omega)) hA))
        (band_not (band_eq (Or.inr (by omega)) (Or.inr (by omega)))))
      (band_sup (band_pairIn hR (Or.inr (by omega)) (Or.inr (by omega)))
        (band_pairIn hR (Or.inr (by omega)) (Or.inr (by omega))))))))
    (band_all (band_imp
      (band_inf (band_subset (Or.inr (by omega)) hA) (band_ex (band_mem (Or.inr (by omega)) (Or.inr (by omega)))))
      (band_ex (band_inf (band_mem (Or.inr (by omega)) (Or.inr (by omega)))
        (band_all (band_imp (band_mem (Or.inr (by omega)) (Or.inr (by omega)))
          (band_not (band_pairIn hR (Or.inr (by omega)) (Or.inr (by omega))))))))))

private lemma band_isIsoOrdF {B θ A R : ℕ} (hθ : BandVar B θ) (hA : BandVar B A) (hR : BandVar B R) :
    Band B (isIsoOrdF θ A R) :=
  band_inf (band_isOrdF hθ)
    (band_ex (band_inf (band_inf
      (band_isInjection (Or.inr (by omega)) hA hθ)
      (band_all (band_imp (band_mem (Or.inr (by omega)) hθ)
        (band_ex (band_inf (band_mem (Or.inr (by omega)) hA)
          (band_pairIn (Or.inr (by omega)) (Or.inr (by omega)) (Or.inr (by omega))))))))
      (band_all (band_all (band_all (band_all (band_imp
        (band_inf (band_inf (band_inf (band_mem (Or.inr (by omega)) hA)
          (band_mem (Or.inr (by omega)) hA))
          (band_pairIn (Or.inr (by omega)) (Or.inr (by omega)) (Or.inr (by omega))))
          (band_pairIn (Or.inr (by omega)) (Or.inr (by omega)) (Or.inr (by omega))))
        (band_iff (band_pairIn hR (Or.inr (by omega)) (Or.inr (by omega)))
          (band_mem (Or.inr (by omega)) (Or.inr (by omega)))))))))))

private lemma band_isUfF {B u x : ℕ} (hu : BandVar B u) (hx : BandVar B x) : Band B (isUfF u x) :=
  band_inf (band_inf (band_inf (band_inf (band_inf
    (band_all (band_imp (band_mem (Or.inr (by omega)) hu) (band_subset (Or.inr (by omega)) hx)))
    (band_all (band_imp (band_isEmpty (Or.inr (by omega))) (band_not (band_mem (Or.inr (by omega)) hu)))))
    (band_mem hx hu))
    (band_all (band_all (band_imp
      (band_inf (band_inf (band_mem (Or.inr (by omega)) hu)
        (band_subset (Or.inr (by omega)) (Or.inr (by omega))))
        (band_subset (Or.inr (by omega)) hx))
      (band_mem (Or.inr (by omega)) hu)))))
    (band_all (band_all (band_all (band_imp
      (band_inf (band_inf (band_mem (Or.inr (by omega)) hu) (band_mem (Or.inr (by omega)) hu))
        (band_all (band_iff (band_mem (Or.inr (by omega)) (Or.inr (by omega)))
          (band_inf (band_mem (Or.inr (by omega)) (Or.inr (by omega)))
            (band_mem (Or.inr (by omega)) (Or.inr (by omega)))))))
      (band_mem (Or.inr (by omega)) hu))))))
    (band_all (band_all (band_imp
      (band_inf (band_subset (Or.inr (by omega)) hx)
        (band_all (band_iff (band_mem (Or.inr (by omega)) (Or.inr (by omega)))
          (band_inf (band_mem (Or.inr (by omega)) hx)
            (band_not (band_mem (Or.inr (by omega)) (Or.inr (by omega))))))))
      (band_sup (band_mem (Or.inr (by omega)) hu) (band_mem (Or.inr (by omega)) hu)))))

private lemma band_isCompleteUfF {B u ν x : ℕ} (hu : BandVar B u) (hν : BandVar B ν) (hx : BandVar B x) :
    Band B (isCompleteUfF u ν x) :=
  band_inf (band_inf (band_isOrdF hν) (band_isUfF hu hx))
    (band_all (band_all (band_all (band_imp
      (band_inf (band_inf (band_mem (Or.inr (by omega)) hν)
        (band_isFunF (Or.inr (by omega)) (Or.inr (by omega)) hu))
        (band_all (band_iff (band_mem (Or.inr (by omega)) (Or.inr (by omega)))
          (band_inf (band_mem (Or.inr (by omega)) hx)
            (band_all (band_all (band_imp
              (band_inf (band_mem (Or.inr (by omega)) (Or.inr (by omega)))
                (band_pairIn (Or.inr (by omega)) (Or.inr (by omega)) (Or.inr (by omega))))
              (band_mem (Or.inr (by omega)) (Or.inr (by omega))))))))))
      (band_mem (Or.inr (by omega)) hu)))))

private lemma band_isBetaF {B b x : ℕ} (hb : BandVar B b) (hx : BandVar B x) : Band B (isBetaF b x) :=
  band_all (band_iff (band_mem (Or.inr (by omega)) hb) (band_isUfF (Or.inr (by omega)) hx))

private lemma band_isBetaCompleteF {B b ν x : ℕ} (hb : BandVar B b) (hν : BandVar B ν) (hx : BandVar B x) :
    Band B (isBetaCompleteF b ν x) :=
  band_inf (band_isOrdF hν)
    (band_all (band_iff (band_mem (Or.inr (by omega)) hb) (band_isCompleteUfF (Or.inr (by omega)) hν hx)))

private lemma band_isDeltaStepCondF {B prev α : ℕ} (hp : BandVar B prev) (hα : BandVar B α) :
    Band B (isDeltaStepCondF prev α) :=
  band_inf
    (band_ex (band_ex (band_inf (band_inf (band_isBetaF (Or.inr (by omega)) hp)
      (band_isHartogsF (Or.inr (by omega)) (Or.inr (by omega))))
      (band_mem (Or.inr (by omega)) hα))))
    (band_ex (band_inf (band_isBetaCompleteF (Or.inr (by omega)) hp hα)
      (band_not (band_isWellOrderableF (Or.inr (by omega))))))

private lemma band_isDeltaStepF {B prev next : ℕ} (hp : BandVar B prev) (hn : BandVar B next) :
    Band B (isDeltaStepF prev next) :=
  band_inf (band_inf (band_inf (band_isOrdF hp) (band_isOrdF hn)) (band_isDeltaStepCondF hp hn))
    (band_all (band_imp (band_mem (Or.inr (by omega)) hn)
      (band_not (band_isDeltaStepCondF hp (Or.inr (by omega))))))

private lemma band_isDeltaSeqF {B s θ : ℕ} (hs : BandVar B s) (hθ : BandVar B θ) :
    Band B (isDeltaSeqF s θ) :=
  band_inf (band_isOrdF hθ)
    (band_ex (band_inf (band_inf (band_inf (band_inf (band_inf (band_inf
      (band_isSucc (Or.inr (by omega)) hθ)
      (band_all (band_imp (band_mem (Or.inr (by omega)) hs)
        (band_ex (band_ex (band_inf (band_mem (Or.inr (by omega)) (Or.inr (by omega)))
          (band_isPair (Or.inr (by omega)) (Or.inr (by omega)) (Or.inr (by omega)))))))))
      (band_all (band_imp (band_mem (Or.inr (by omega)) (Or.inr (by omega)))
        (band_ex (band_inf (band_pairIn hs (Or.inr (by omega)) (Or.inr (by omega)))
          (band_isOrdF (Or.inr (by omega))))))))
      (band_all (band_all (band_all (band_imp
        (band_inf (band_pairIn hs (Or.inr (by omega)) (Or.inr (by omega)))
          (band_pairIn hs (Or.inr (by omega)) (Or.inr (by omega))))
        (band_eq (Or.inr (by omega)) (Or.inr (by omega))))))))
      (band_all (band_all (band_imp
        (band_inf (band_isEmpty (Or.inr (by omega)))
          (band_pairIn hs (Or.inr (by omega)) (Or.inr (by omega))))
        (band_isEmpty (Or.inr (by omega)))))))
      (band_all (band_all (band_all (band_all (band_imp
        (band_inf (band_inf (band_inf (band_mem (Or.inr (by omega)) (Or.inr (by omega)))
          (band_isSucc (Or.inr (by omega)) (Or.inr (by omega))))
          (band_pairIn hs (Or.inr (by omega)) (Or.inr (by omega))))
          (band_pairIn hs (Or.inr (by omega)) (Or.inr (by omega))))
        (band_isDeltaStepF (Or.inr (by omega)) (Or.inr (by omega)))))))))
      (band_all (band_all (band_imp
        (band_inf (band_inf (band_mem (Or.inr (by omega)) (Or.inr (by omega)))
          (band_isLimOrdF (Or.inr (by omega))))
          (band_pairIn hs (Or.inr (by omega)) (Or.inr (by omega))))
        (band_all (band_iff (band_mem (Or.inr (by omega)) (Or.inr (by omega)))
          (band_ex (band_ex (band_inf (band_inf (band_mem (Or.inr (by omega)) (Or.inr (by omega)))
            (band_pairIn hs (Or.inr (by omega)) (Or.inr (by omega))))
            (band_mem (Or.inr (by omega)) (Or.inr (by omega)))))))))))))

end

end PureFormulas

section Realization

variable {M : Type u} [setLangJ.Structure M]
local instance : ContinuumHypothesis.setLang.Structure M := incl.reduct M

def IsLimOrdZ (η : M) : Prop :=
  IsOrdZ η ∧ (∃ z : M, MemZ z η) ∧ ∀ α : M, MemZ α η → ∃ s : M, IsSuccZ s α ∧ MemZ s η

def IsGoodCol (f A R : M) : Prop :=
  (∀ p : M, MemZ p f → ∃ x v : M, MemZ x A ∧ IsPairZ p x v) ∧
  (∀ x v₁ v₂ : M, PairInZ f x v₁ → PairInZ f x v₂ → v₁ = v₂) ∧
  (∀ x y : M, MemZ x A → MemZ y A → PairInZ R y x → (∃ v : M, PairInZ f x v) → ∃ w : M, PairInZ f y w) ∧
  (∀ x v : M, MemZ x A → PairInZ f x v →
    ∀ z : M, MemZ z v ↔ ∃ y : M, MemZ y A ∧ PairInZ R y x ∧ PairInZ f y z)

def IsWO (A R : M) : Prop :=
  (∀ x : M, MemZ x A → ¬ PairInZ R x x) ∧
  (∀ x y z : M, MemZ x A → MemZ y A → MemZ z A → PairInZ R x y → PairInZ R y z → PairInZ R x z) ∧
  (∀ x y : M, MemZ x A → MemZ y A → x ≠ y → PairInZ R x y ∨ PairInZ R y x) ∧
  (∀ X : M, SubZ X A → (∃ x : M, MemZ x X) → ∃ m : M, MemZ m X ∧ ∀ y : M, MemZ y X → ¬ PairInZ R y m)

def IsIsoOrd (θ A R : M) : Prop :=
  IsOrdZ θ ∧
  ∃ e : M, IsInjZ e A θ ∧
    (∀ α : M, MemZ α θ → ∃ x : M, MemZ x A ∧ PairInZ e x α) ∧
    (∀ x y α β : M, MemZ x A → MemZ y A → PairInZ e x α → PairInZ e y β →
      (PairInZ R x y ↔ MemZ α β))

def IsDeltaStepCondZ (prev α : M) : Prop :=
  (∃ B H : M, IsBetaZ B prev ∧ IsHartogsZ H B ∧ MemZ H α) ∧
  (∃ Bc : M, IsBetaCompleteZ Bc prev α ∧ ¬ IsWellOrderableZ Bc)

def IsDeltaStepZ (prev next : M) : Prop :=
  IsOrdZ prev ∧ IsOrdZ next ∧
  IsDeltaStepCondZ prev next ∧
  ∀ α : M, MemZ α next → ¬ IsDeltaStepCondZ prev α

def IsDeltaSeqZ (s θ : M) : Prop :=
  IsOrdZ θ ∧
  ∃ a : M, IsSuccZ a θ ∧
    (∀ p : M, MemZ p s → ∃ ξ y : M, MemZ ξ a ∧ IsPairZ p ξ y) ∧
    (∀ ξ : M, MemZ ξ a → ∃ y : M, PairInZ s ξ y ∧ IsOrdZ y) ∧
    (∀ ξ y₁ y₂ : M, PairInZ s ξ y₁ → PairInZ s ξ y₂ → y₁ = y₂) ∧
    (∀ e y : M, IsEmpZ e → PairInZ s e y → IsEmpZ y) ∧
    (∀ ξ ξ' y y' : M, MemZ ξ' a → IsSuccZ ξ' ξ → PairInZ s ξ y → PairInZ s ξ' y' →
      IsDeltaStepZ y y') ∧
    (∀ η y : M, MemZ η a → IsLimOrdZ η → PairInZ s η y →
      ∀ z : M, MemZ z y ↔ ∃ ξ v : M, MemZ ξ η ∧ PairInZ s ξ v ∧ MemZ z v)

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

private lemma realize_varMemJ (v : ℕ → M) (x y : ℕ) :
    Formula.Realize (Relations.formula₂ (L := setLangJ) (SetRel.mem : setLangJ.Relations 2) (Term.var x) (jTerm y)) v ↔
      MemZ (v x) (jApp (v y)) := by
  rw [Formula.realize_rel₂]
  simp only [Term.realize_var, realize_jTerm]
  rfl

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

private lemma r_isInjection (v : ℕ → M) {f x y : ℕ}
    (hf : f < 1000 ∨ 1016 ≤ f) (hx : x < 1000 ∨ 1016 ≤ x) (hy : y < 1000 ∨ 1016 ≤ y) :
    Formula.Realize (isInjection f x y) v ↔ IsInjZ (v f) (v x) (v y) := by
  simp only [isInjection, IsInjZ, IsFunZ, realize_all, realize_ex, Formula.realize_inf,
    Formula.realize_imp, realize_mem, realize_eq,
    r_pairIn (f := f) (a := 1012) (b := 1013) _ (by omega) ⟨by omega, by omega, by omega, by omega⟩ ⟨by omega, by omega, by omega⟩,
    r_pairIn (f := f) (a := 1012) (b := 1014) _ (by omega) ⟨by omega, by omega, by omega, by omega⟩ ⟨by omega, by omega, by omega⟩,
    r_pairIn (f := f) (a := 1015) (b := 1013) _ (by omega) ⟨by omega, by omega, by omega, by omega⟩ ⟨by omega, by omega, by omega⟩]
  simp only [Function.update_self,
    Function.update_of_ne (by omega : (1012 : ℕ) ≠ 1013),
    Function.update_of_ne (by omega : (1012 : ℕ) ≠ 1014),
    Function.update_of_ne (by omega : (1012 : ℕ) ≠ 1015),
    Function.update_of_ne (by omega : (1013 : ℕ) ≠ 1014),
    Function.update_of_ne (by omega : (1015 : ℕ) ≠ 1013),
    Function.update_of_ne (by omega : f ≠ 1012),
    Function.update_of_ne (by omega : f ≠ 1013),
    Function.update_of_ne (by omega : f ≠ 1014),
    Function.update_of_ne (by omega : f ≠ 1015),
    Function.update_of_ne (by omega : x ≠ 1012),
    Function.update_of_ne (by omega : x ≠ 1013),
    Function.update_of_ne (by omega : x ≠ 1014),
    Function.update_of_ne (by omega : x ≠ 1015),
    Function.update_of_ne (by omega : y ≠ 1012),
    Function.update_of_ne (by omega : y ≠ 1013)]
  simp [and_assoc]

private lemma r_injects (v : ℕ → M) {x y : ℕ}
    (hx : x < 1000 ∨ 1017 ≤ x) (hy : y < 1000 ∨ 1017 ≤ y) :
    Formula.Realize (injects x y) v ↔ InjectsZ (v x) (v y) := by
  simp only [injects, InjectsZ, realize_ex,
    r_isInjection (f := 1016) (x := x) (y := y) _ (Or.inr (by omega)) (by omega) (by omega)]
  simp only [Function.update_self,
    Function.update_of_ne (by omega : x ≠ 1016),
    Function.update_of_ne (by omega : y ≠ 1016)]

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

private lemma r_isLimOrdF (v : ℕ → M) {η : ℕ} (hη : η < 1000 ∨ 2005 ≤ η) :
    Formula.Realize (isLimOrdF η) v ↔ IsLimOrdZ (v η) := by
  simp only [isLimOrdF, IsLimOrdZ, Formula.realize_inf, realize_all, realize_ex, Formula.realize_imp,
    realize_mem, r_isOrdF (α := η) _ (by omega),
    r_isSucc (s := 2004) (z := 2003) _ (by omega) (by omega)]
  simp only [Function.update_self,
    Function.update_of_ne (by omega : (2003 : ℕ) ≠ 2004),
    Function.update_of_ne (by omega : η ≠ 2002),
    Function.update_of_ne (by omega : η ≠ 2003),
    Function.update_of_ne (by omega : η ≠ 2004)]
  simp [and_assoc]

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

private lemma r_isHartogsF (v : ℕ → M) {μ X : ℕ}
    (hμ : μ < 1000 ∨ 2019 ≤ μ) (hX : X < 1000 ∨ 2019 ≤ X) :
    Formula.Realize (isHartogsF μ X) v ↔ IsHartogsZ (v μ) (v X) := by
  simp only [isHartogsF, IsHartogsZ, Formula.realize_inf, Formula.realize_not, realize_all,
    Formula.realize_imp, realize_mem,
    r_isOrdF (α := μ) _ (by omega),
    r_injects (x := μ) (y := X) _ (by omega) (by omega),
    r_injects (x := 2018) (y := X) _ (Or.inr (by omega)) (by omega)]
  simp only [Function.update_self,
    Function.update_of_ne (by omega : μ ≠ 2018),
    Function.update_of_ne (by omega : X ≠ 2018)]
  simp [and_assoc]

private lemma r_isWellOrderableF (v : ℕ → M) {X : ℕ} (hX : X < 1000 ∨ 2020 ≤ X) :
    Formula.Realize (isWellOrderableF X) v ↔ IsWellOrderableZ (v X) := by
  simp only [isWellOrderableF, IsWellOrderableZ, realize_ex, Formula.realize_inf,
    r_isOrdF (α := 2019) _ (Or.inr (by omega)),
    r_injects (x := X) (y := 2019) _ (by omega) (Or.inr (by omega))]
  simp only [Function.update_self, Function.update_of_ne (by omega : X ≠ 2019)]

private lemma r_isGoodColF (v : ℕ → M) {f A R : ℕ}
    (hf : f < 1000 ∨ 2027 ≤ f) (hA : A < 1000 ∨ 2027 ≤ A) (hR : R < 1000 ∨ 2027 ≤ R) :
    Formula.Realize (isGoodColF f A R) v ↔ IsGoodCol (v f) (v A) (v R) := by
  simp only [isGoodColF, IsGoodCol, Formula.realize_inf, realize_all, realize_ex,
    Formula.realize_imp, Formula.realize_iff, realize_mem, realize_eq,
    r_isPair (z := 2020) (a := 2021) (b := 2022) _ (by omega) ⟨by omega, by omega, by omega⟩ ⟨by omega, by omega⟩,
    r_pairIn (f := f) (a := 2021) (b := 2022) _ (by omega) ⟨by omega, by omega, by omega, by omega⟩ ⟨by omega, by omega, by omega⟩,
    r_pairIn (f := f) (a := 2021) (b := 2023) _ (by omega) ⟨by omega, by omega, by omega, by omega⟩ ⟨by omega, by omega, by omega⟩,
    r_pairIn (f := R) (a := 2024) (b := 2021) _ (by omega) ⟨by omega, by omega, by omega, by omega⟩ ⟨by omega, by omega, by omega⟩,
    r_pairIn (f := f) (a := 2024) (b := 2025) _ (by omega) ⟨by omega, by omega, by omega, by omega⟩ ⟨by omega, by omega, by omega⟩,
    r_pairIn (f := f) (a := 2024) (b := 2026) _ (by omega) ⟨by omega, by omega, by omega, by omega⟩ ⟨by omega, by omega, by omega⟩]
  simp only [Function.update_self,
    Function.update_of_ne (by omega : (2020 : ℕ) ≠ 2021),
    Function.update_of_ne (by omega : (2020 : ℕ) ≠ 2022),
    Function.update_of_ne (by omega : (2021 : ℕ) ≠ 2022),
    Function.update_of_ne (by omega : (2021 : ℕ) ≠ 2023),
    Function.update_of_ne (by omega : (2021 : ℕ) ≠ 2024),
    Function.update_of_ne (by omega : (2021 : ℕ) ≠ 2026),
    Function.update_of_ne (by omega : (2022 : ℕ) ≠ 2023),
    Function.update_of_ne (by omega : (2022 : ℕ) ≠ 2026),
    Function.update_of_ne (by omega : (2024 : ℕ) ≠ 2025),
    Function.update_of_ne (by omega : f ≠ 2020),
    Function.update_of_ne (by omega : f ≠ 2021),
    Function.update_of_ne (by omega : f ≠ 2022),
    Function.update_of_ne (by omega : f ≠ 2023),
    Function.update_of_ne (by omega : f ≠ 2024),
    Function.update_of_ne (by omega : f ≠ 2025),
    Function.update_of_ne (by omega : f ≠ 2026),
    Function.update_of_ne (by omega : A ≠ 2020),
    Function.update_of_ne (by omega : A ≠ 2021),
    Function.update_of_ne (by omega : A ≠ 2022),
    Function.update_of_ne (by omega : A ≠ 2024),
    Function.update_of_ne (by omega : A ≠ 2026),
    Function.update_of_ne (by omega : R ≠ 2021),
    Function.update_of_ne (by omega : R ≠ 2022),
    Function.update_of_ne (by omega : R ≠ 2024),
    Function.update_of_ne (by omega : R ≠ 2026)]
  simp [and_assoc]

private lemma r_isWOF (v : ℕ → M) {A R : ℕ}
    (hA : A < 1000 ∨ 2037 ≤ A) (hR : R < 1000 ∨ 2037 ≤ R) :
    Formula.Realize (isWOF A R) v ↔ IsWO (v A) (v R) := by
  simp only [isWOF, IsWO, Formula.realize_inf, realize_all, realize_ex, Formula.realize_imp,
    Formula.realize_not, Formula.realize_sup, realize_mem, realize_eq,
    r_subset (x := 2033) (y := A) _ (by omega) (by omega),
    r_pairIn (f := R) (a := 2030) (b := 2030) _ (by omega) ⟨by omega, by omega, by omega, by omega⟩ ⟨by omega, by omega, by omega⟩,
    r_pairIn (f := R) (a := 2030) (b := 2031) _ (by omega) ⟨by omega, by omega, by omega, by omega⟩ ⟨by omega, by omega, by omega⟩,
    r_pairIn (f := R) (a := 2031) (b := 2030) _ (by omega) ⟨by omega, by omega, by omega, by omega⟩ ⟨by omega, by omega, by omega⟩,
    r_pairIn (f := R) (a := 2031) (b := 2032) _ (by omega) ⟨by omega, by omega, by omega, by omega⟩ ⟨by omega, by omega, by omega⟩,
    r_pairIn (f := R) (a := 2030) (b := 2032) _ (by omega) ⟨by omega, by omega, by omega, by omega⟩ ⟨by omega, by omega, by omega⟩,
    r_pairIn (f := R) (a := 2036) (b := 2035) _ (by omega) ⟨by omega, by omega, by omega, by omega⟩ ⟨by omega, by omega, by omega⟩]
  simp only [Function.update_self,
    Function.update_of_ne (by omega : (2030 : ℕ) ≠ 2031),
    Function.update_of_ne (by omega : (2030 : ℕ) ≠ 2032),
    Function.update_of_ne (by omega : (2031 : ℕ) ≠ 2032),
    Function.update_of_ne (by omega : (2033 : ℕ) ≠ 2034),
    Function.update_of_ne (by omega : (2033 : ℕ) ≠ 2035),
    Function.update_of_ne (by omega : (2033 : ℕ) ≠ 2036),
    Function.update_of_ne (by omega : (2035 : ℕ) ≠ 2036),
    Function.update_of_ne (by omega : A ≠ 2030),
    Function.update_of_ne (by omega : A ≠ 2031),
    Function.update_of_ne (by omega : A ≠ 2032),
    Function.update_of_ne (by omega : A ≠ 2033),
    Function.update_of_ne (by omega : R ≠ 2030),
    Function.update_of_ne (by omega : R ≠ 2031),
    Function.update_of_ne (by omega : R ≠ 2032),
    Function.update_of_ne (by omega : R ≠ 2033),
    Function.update_of_ne (by omega : R ≠ 2035),
    Function.update_of_ne (by omega : R ≠ 2036)]
  simp [and_assoc]

private lemma r_isIsoOrdF (v : ℕ → M) {θ A R : ℕ}
    (hθ : θ < 1000 ∨ 2046 ≤ θ) (hA : A < 1000 ∨ 2046 ≤ A) (hR : R < 1000 ∨ 2046 ≤ R) :
    Formula.Realize (isIsoOrdF θ A R) v ↔ IsIsoOrd (v θ) (v A) (v R) := by
  simp only [isIsoOrdF, IsIsoOrd, Formula.realize_inf, realize_all, realize_ex,
    Formula.realize_imp, Formula.realize_iff, realize_mem,
    r_isOrdF (α := θ) _ (by omega),
    r_isInjection (f := 2040) (x := A) (y := θ) _ (Or.inr (by omega)) (by omega) (by omega),
    r_pairIn (f := 2040) (a := 2042) (b := 2041) _ (by omega) ⟨by omega, by omega, by omega, by omega⟩ ⟨by omega, by omega, by omega⟩,
    r_pairIn (f := 2040) (a := 2042) (b := 2044) _ (by omega) ⟨by omega, by omega, by omega, by omega⟩ ⟨by omega, by omega, by omega⟩,
    r_pairIn (f := 2040) (a := 2043) (b := 2045) _ (by omega) ⟨by omega, by omega, by omega, by omega⟩ ⟨by omega, by omega, by omega⟩,
    r_pairIn (f := R) (a := 2042) (b := 2043) _ (by omega) ⟨by omega, by omega, by omega, by omega⟩ ⟨by omega, by omega, by omega⟩]
  simp only [Function.update_self,
    Function.update_of_ne (by omega : (2040 : ℕ) ≠ 2041),
    Function.update_of_ne (by omega : (2040 : ℕ) ≠ 2042),
    Function.update_of_ne (by omega : (2040 : ℕ) ≠ 2043),
    Function.update_of_ne (by omega : (2040 : ℕ) ≠ 2044),
    Function.update_of_ne (by omega : (2040 : ℕ) ≠ 2045),
    Function.update_of_ne (by omega : (2041 : ℕ) ≠ 2042),
    Function.update_of_ne (by omega : (2042 : ℕ) ≠ 2043),
    Function.update_of_ne (by omega : (2042 : ℕ) ≠ 2044),
    Function.update_of_ne (by omega : (2042 : ℕ) ≠ 2045),
    Function.update_of_ne (by omega : (2043 : ℕ) ≠ 2044),
    Function.update_of_ne (by omega : (2043 : ℕ) ≠ 2045),
    Function.update_of_ne (by omega : (2044 : ℕ) ≠ 2045),
    Function.update_of_ne (by omega : θ ≠ 2040),
    Function.update_of_ne (by omega : θ ≠ 2041),
    Function.update_of_ne (by omega : A ≠ 2040),
    Function.update_of_ne (by omega : A ≠ 2041),
    Function.update_of_ne (by omega : A ≠ 2042),
    Function.update_of_ne (by omega : A ≠ 2043),
    Function.update_of_ne (by omega : A ≠ 2044),
    Function.update_of_ne (by omega : A ≠ 2045),
    Function.update_of_ne (by omega : R ≠ 2040),
    Function.update_of_ne (by omega : R ≠ 2042),
    Function.update_of_ne (by omega : R ≠ 2043),
    Function.update_of_ne (by omega : R ≠ 2044),
    Function.update_of_ne (by omega : R ≠ 2045)]
  simp [and_assoc]

private lemma r_isUfF (v : ℕ → M) {u x : ℕ}
    (hu : u < 1000 ∨ 2054 ≤ u) (hx : x < 1000 ∨ 2054 ≤ x) :
    Formula.Realize (isUfF u x) v ↔ IsUltrafilterZ (v u) (v x) := by
  simp only [isUfF, IsUltrafilterZ, Formula.realize_inf, realize_all, Formula.realize_imp,
    Formula.realize_not, Formula.realize_iff, Formula.realize_sup, realize_mem,
    r_subset (x := 2050) (y := x) _ (by omega) (by omega),
    r_subset (x := 2050) (y := 2051) _ (by omega) (by omega),
    r_subset (x := 2051) (y := x) _ (by omega) (by omega),
    r_isEmpty (x := 2050) _ (by omega)]
  simp only [Function.update_self,
    Function.update_of_ne (by omega : (2050 : ℕ) ≠ 2051),
    Function.update_of_ne (by omega : (2050 : ℕ) ≠ 2052),
    Function.update_of_ne (by omega : (2050 : ℕ) ≠ 2053),
    Function.update_of_ne (by omega : (2051 : ℕ) ≠ 2052),
    Function.update_of_ne (by omega : (2051 : ℕ) ≠ 2053),
    Function.update_of_ne (by omega : (2052 : ℕ) ≠ 2053),
    Function.update_of_ne (by omega : u ≠ 2050),
    Function.update_of_ne (by omega : u ≠ 2051),
    Function.update_of_ne (by omega : u ≠ 2052),
    Function.update_of_ne (by omega : x ≠ 2050),
    Function.update_of_ne (by omega : x ≠ 2051),
    Function.update_of_ne (by omega : x ≠ 2053)]
  simp [and_assoc]

private lemma r_isCompleteUfF (v : ℕ → M) {u ν x : ℕ}
    (hu : u < 1000 ∨ 2066 ≤ u) (hν : ν < 1000 ∨ 2066 ≤ ν) (hx : x < 1000 ∨ 2066 ≤ x) :
    Formula.Realize (isCompleteUfF u ν x) v ↔ IsCompleteUfZ (v u) (v ν) (v x) := by
  simp only [isCompleteUfF, IsCompleteUfZ, Formula.realize_inf, realize_all, Formula.realize_imp,
    Formula.realize_iff, realize_mem,
    r_isOrdF (α := ν) _ (by omega),
    r_isUfF (u := u) (x := x) _ (by omega) (by omega),
    r_isFunF (f := 2061) (A := 2060) (B := u) _ (Or.inr (by omega)) (Or.inr (by omega)) (by omega),
    r_pairIn (f := 2061) (a := 2064) (b := 2065) _ (by omega)
      ⟨by omega, by omega, by omega, by omega⟩ ⟨by omega, by omega, by omega⟩]
  simp only [Function.update_self,
    Function.update_of_ne (by omega : (2060 : ℕ) ≠ 2061),
    Function.update_of_ne (by omega : (2060 : ℕ) ≠ 2062),
    Function.update_of_ne (by omega : (2060 : ℕ) ≠ 2063),
    Function.update_of_ne (by omega : (2060 : ℕ) ≠ 2064),
    Function.update_of_ne (by omega : (2060 : ℕ) ≠ 2065),
    Function.update_of_ne (by omega : (2061 : ℕ) ≠ 2062),
    Function.update_of_ne (by omega : (2061 : ℕ) ≠ 2063),
    Function.update_of_ne (by omega : (2061 : ℕ) ≠ 2064),
    Function.update_of_ne (by omega : (2061 : ℕ) ≠ 2065),
    Function.update_of_ne (by omega : (2062 : ℕ) ≠ 2063),
    Function.update_of_ne (by omega : (2063 : ℕ) ≠ 2064),
    Function.update_of_ne (by omega : (2063 : ℕ) ≠ 2065),
    Function.update_of_ne (by omega : (2064 : ℕ) ≠ 2065),
    Function.update_of_ne (by omega : u ≠ 2060),
    Function.update_of_ne (by omega : u ≠ 2061),
    Function.update_of_ne (by omega : u ≠ 2062),
    Function.update_of_ne (by omega : ν ≠ 2060),
    Function.update_of_ne (by omega : ν ≠ 2061),
    Function.update_of_ne (by omega : ν ≠ 2062),
    Function.update_of_ne (by omega : x ≠ 2060),
    Function.update_of_ne (by omega : x ≠ 2061),
    Function.update_of_ne (by omega : x ≠ 2062),
    Function.update_of_ne (by omega : x ≠ 2063)]
  simp [and_assoc]

private lemma r_isBetaF (v : ℕ → M) {b x : ℕ}
    (hb : b < 1000 ∨ 2071 ≤ b) (hx : x < 1000 ∨ 2071 ≤ x) :
    Formula.Realize (isBetaF b x) v ↔ IsBetaZ (v b) (v x) := by
  simp only [isBetaF, IsBetaZ, realize_all, Formula.realize_iff, realize_mem,
    r_isUfF (u := 2070) (x := x) _ (Or.inr (by omega)) (by omega)]
  simp only [Function.update_self,
    Function.update_of_ne (by omega : b ≠ 2070),
    Function.update_of_ne (by omega : x ≠ 2070)]

private lemma r_isBetaCompleteF (v : ℕ → M) {b ν x : ℕ}
    (hb : b < 1000 ∨ 2072 ≤ b) (hν : ν < 1000 ∨ 2072 ≤ ν) (hx : x < 1000 ∨ 2072 ≤ x) :
    Formula.Realize (isBetaCompleteF b ν x) v ↔ IsBetaCompleteZ (v b) (v ν) (v x) := by
  simp only [isBetaCompleteF, IsBetaCompleteZ, Formula.realize_inf, realize_all, Formula.realize_iff,
    realize_mem,
    r_isOrdF (α := ν) _ (by omega),
    r_isCompleteUfF (u := 2071) (ν := ν) (x := x) _ (Or.inr (by omega)) (by omega) (by omega)]
  simp only [Function.update_self,
    Function.update_of_ne (by omega : b ≠ 2071),
    Function.update_of_ne (by omega : ν ≠ 2071),
    Function.update_of_ne (by omega : x ≠ 2071)]

private lemma r_isDeltaStepCondF (v : ℕ → M) {prev α : ℕ}
    (hp : prev < 1000 ∨ 2083 ≤ prev) (hα : α < 1000 ∨ 2083 ≤ α) :
    Formula.Realize (isDeltaStepCondF prev α) v ↔ IsDeltaStepCondZ (v prev) (v α) := by
  simp only [isDeltaStepCondF, IsDeltaStepCondZ, Formula.realize_inf, realize_ex,
    Formula.realize_not, realize_mem,
    r_isBetaF (b := 2080) (x := prev) _ (Or.inr (by omega)) (by omega),
    r_isHartogsF (μ := 2081) (X := 2080) _ (Or.inr (by omega)) (Or.inr (by omega)),
    r_isBetaCompleteF (b := 2082) (ν := prev) (x := α) _ (Or.inr (by omega)) (by omega) (by omega),
    r_isWellOrderableF (X := 2082) _ (Or.inr (by omega))]
  simp only [Function.update_self,
    Function.update_of_ne (by omega : (2080 : ℕ) ≠ 2081),
    Function.update_of_ne (by omega : prev ≠ 2080),
    Function.update_of_ne (by omega : prev ≠ 2081),
    Function.update_of_ne (by omega : prev ≠ 2082),
    Function.update_of_ne (by omega : α ≠ 2080),
    Function.update_of_ne (by omega : α ≠ 2081),
    Function.update_of_ne (by omega : α ≠ 2082)]
  simp [and_assoc]

private lemma r_isDeltaStepF (v : ℕ → M) {prev next : ℕ}
    (hp : prev < 1000 ∨ 2086 ≤ prev) (hn : next < 1000 ∨ 2086 ≤ next) :
    Formula.Realize (isDeltaStepF prev next) v ↔ IsDeltaStepZ (v prev) (v next) := by
  simp only [isDeltaStepF, IsDeltaStepZ, Formula.realize_inf, realize_all, Formula.realize_imp,
    Formula.realize_not, realize_mem,
    r_isOrdF (α := prev) _ (by omega),
    r_isOrdF (α := next) _ (by omega),
    r_isDeltaStepCondF (prev := prev) (α := next) _ (by omega) (by omega),
    r_isDeltaStepCondF (prev := prev) (α := 2085) _ (by omega) (Or.inr (by omega))]
  simp only [Function.update_self,
    Function.update_of_ne (by omega : prev ≠ 2085),
    Function.update_of_ne (by omega : next ≠ 2085)]
  simp [and_assoc]

private lemma r_isDeltaSeqF (v : ℕ → M) {s θ : ℕ}
    (hs : s < 1000 ∨ 2099 ≤ s) (hθ : θ < 1000 ∨ 2099 ≤ θ) :
    Formula.Realize (isDeltaSeqF s θ) v ↔ IsDeltaSeqZ (v s) (v θ) := by
  simp only [isDeltaSeqF, IsDeltaSeqZ, Formula.realize_inf, realize_all, realize_ex,
    Formula.realize_imp, Formula.realize_iff, realize_mem, realize_eq,
    r_isOrdF (α := θ) _ (by omega),
    r_isOrdF (α := 2093) _ (Or.inr (by omega)),
    r_isSucc (s := 2090) (z := θ) _ (by omega) (by omega),
    r_isSucc (s := 2093) (z := 2092) _ (by omega) (by omega),
    r_isPair (z := 2091) (a := 2092) (b := 2093) _ (by omega)
      ⟨by omega, by omega, by omega⟩ ⟨by omega, by omega⟩,
    r_pairIn (f := s) (a := 2092) (b := 2093) _ (by omega)
      ⟨by omega, by omega, by omega, by omega⟩ ⟨by omega, by omega, by omega⟩,
    r_pairIn (f := s) (a := 2092) (b := 2094) _ (by omega)
      ⟨by omega, by omega, by omega, by omega⟩ ⟨by omega, by omega, by omega⟩,
    r_pairIn (f := s) (a := 2093) (b := 2095) _ (by omega)
      ⟨by omega, by omega, by omega, by omega⟩ ⟨by omega, by omega, by omega⟩,
    r_pairIn (f := s) (a := 2097) (b := 2098) _ (by omega)
      ⟨by omega, by omega, by omega, by omega⟩ ⟨by omega, by omega, by omega⟩,
    r_isEmpty (x := 2092) _ (by omega),
    r_isEmpty (x := 2093) _ (by omega),
    r_isDeltaStepF (prev := 2094) (next := 2095) _ (Or.inr (by omega)) (Or.inr (by omega)),
    r_isLimOrdF (η := 2092) _ (Or.inr (by omega))]
  simp only [Function.update_self,
    Function.update_of_ne (by omega : (2090 : ℕ) ≠ 2091),
    Function.update_of_ne (by omega : (2090 : ℕ) ≠ 2092),
    Function.update_of_ne (by omega : (2090 : ℕ) ≠ 2093),
    Function.update_of_ne (by omega : (2090 : ℕ) ≠ 2094),
    Function.update_of_ne (by omega : (2090 : ℕ) ≠ 2095),
    Function.update_of_ne (by omega : (2091 : ℕ) ≠ 2092),
    Function.update_of_ne (by omega : (2091 : ℕ) ≠ 2093),
    Function.update_of_ne (by omega : (2092 : ℕ) ≠ 2093),
    Function.update_of_ne (by omega : (2092 : ℕ) ≠ 2094),
    Function.update_of_ne (by omega : (2092 : ℕ) ≠ 2095),
    Function.update_of_ne (by omega : (2092 : ℕ) ≠ 2096),
    Function.update_of_ne (by omega : (2092 : ℕ) ≠ 2097),
    Function.update_of_ne (by omega : (2092 : ℕ) ≠ 2098),
    Function.update_of_ne (by omega : (2093 : ℕ) ≠ 2094),
    Function.update_of_ne (by omega : (2093 : ℕ) ≠ 2095),
    Function.update_of_ne (by omega : (2093 : ℕ) ≠ 2096),
    Function.update_of_ne (by omega : (2094 : ℕ) ≠ 2095),
    Function.update_of_ne (by omega : (2096 : ℕ) ≠ 2097),
    Function.update_of_ne (by omega : (2096 : ℕ) ≠ 2098),
    Function.update_of_ne (by omega : (2097 : ℕ) ≠ 2098),
    Function.update_of_ne (by omega : s ≠ 2090),
    Function.update_of_ne (by omega : s ≠ 2091),
    Function.update_of_ne (by omega : s ≠ 2092),
    Function.update_of_ne (by omega : s ≠ 2093),
    Function.update_of_ne (by omega : s ≠ 2094),
    Function.update_of_ne (by omega : s ≠ 2095),
    Function.update_of_ne (by omega : s ≠ 2096),
    Function.update_of_ne (by omega : s ≠ 2097),
    Function.update_of_ne (by omega : s ≠ 2098),
    Function.update_of_ne (by omega : θ ≠ 2090)]
  simp [and_assoc]

end Realization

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

private lemma ord_union {A u : M} (hA : ∀ α : M, MemZ α A → IsOrdZ α) (hu : IsUnionZ u A) :
    IsOrdZ u := by
  refine ⟨fun x hx z hzx => ?_, fun β hβ => ?_⟩
  · obtain ⟨α, hαA, hxα⟩ := (hu x).mp hx
    exact (hu z).mpr ⟨α, hαA, (hA α hαA).1 x hxα z hzx⟩
  · obtain ⟨α, hαA, hβα⟩ := (hu β).mp hβ
    exact (hA α hαA).2 β hβα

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

private lemma emp_uniq {e₁ e₂ : M} (h1 : IsEmpZ e₁) (h2 : IsEmpZ e₂) : e₁ = e₂ :=
  ax_ext hM e₁ e₂ fun z => ⟨fun h => absurd h (h1 z), fun h => absurd h (h2 z)⟩

private lemma exists_emp (a : M) : ∃ e : M, IsEmpZ e := by
  let falseF : SFormulaJ := ∼(eqJ 0 0)
  have hSafe : SafeJ falseF := bandJ_not (bandJ_eqJ (Or.inl (by omega)) (Or.inl (by omega)))
  obtain ⟨e, he⟩ := ax_sepJ hM falseF 0 (by omega) hSafe a (fun _ => a)
  exact ⟨e, fun z hz => by have := ((he z).mp hz).2; simp [falseF, realize_eqJ] at this⟩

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
    · have ha1 : a₁ = a₂ ∨ a₁ = b₂ := (h a₁).mp ((hs1 a₁).mpr rfl)
      have ha2 : a₂ = a₁ := (hs1 a₂).mp ((h a₂).mpr (Or.inl rfl))
      exact ha2.symm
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

private lemma exists_cart (A B : M) :
    ∃ P : M, ∀ p : M, MemZ p P ↔ ∃ a b : M, MemZ a A ∧ MemZ b B ∧ IsPairZ p a b := by
  obtain ⟨U, hU⟩ := exists_bunion hM A B
  obtain ⟨PU, hPU⟩ := ax_pow hM U
  obtain ⟨PPU, hPPU⟩ := ax_pow hM PU
  let cartF : SFormulaJ := exJ 20 (exJ 21
    (memJ 20 2 ⊓ memJ 21 3 ⊓ incl.onBoundedFormula (isPair 0 20 21)))
  have hSafe : SafeJ cartF :=
    bandJ_exJ (bandJ_exJ (bandJ_inf (bandJ_inf
      (bandJ_memJ (Or.inl (by omega)) (Or.inl (by omega)))
      (bandJ_memJ (Or.inl (by omega)) (Or.inl (by omega))))
      (bandJ_of_band (band_isPair (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega))))))
  let v : ℕ → M := Function.update (Function.update (fun _ => A) 2 A) 3 B
  obtain ⟨P, hP⟩ := ax_sepJ hM cartF 0 (by omega) hSafe PPU v
  refine ⟨P, fun p => ?_⟩
  rw [hP p]
  have hspec : Formula.Realize cartF (Function.update v 0 p) ↔
      ∃ a b : M, MemZ a A ∧ MemZ b B ∧ IsPairZ p a b := by
    simp only [cartF, realize_exJ, Formula.realize_inf, realize_memJ,
      realize_onBoundedFormula_formula,
      r_isPair (z := 0) (a := 20) (b := 21) _ (by omega)
        ⟨by omega, by omega, by omega⟩ ⟨by omega, by omega⟩, v]
    simp [and_assoc]
  rw [hspec]
  refine ⟨fun h => h.2, fun ⟨a, b, haA, hbB, hp⟩ => ⟨?_, a, b, haA, hbB, hp⟩⟩
  refine (hPPU p).mpr fun w hwp => (hPU w).mpr fun z hzw => ?_
  rcases (hp w).mp hwp with hs | hd
  · rw [(hs z).mp hzw]; exact (hU a).mpr (Or.inl haA)
  · rcases (hd z).mp hzw with hza | hzb
    · rw [hza]; exact (hU a).mpr (Or.inl haA)
    · rw [hzb]; exact (hU b).mpr (Or.inr hbB)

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
    · have hzOrd : IsOrdZ z := ord_mem haOrd hza
      have htri : MemZ z b ∨ z = b ∨ MemZ b z := by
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

private lemma ord_zero_or_succ_or_lim {ξ : M} (hξ : IsOrdZ ξ) :
    IsEmpZ ξ ∨ (∃ α : M, IsOrdZ α ∧ IsSuccZ ξ α) ∨ IsLimOrdZ ξ := by
  by_cases hemp : ∃ z : M, MemZ z ξ
  · by_cases hlim : ∀ α : M, MemZ α ξ → ∃ s : M, IsSuccZ s α ∧ MemZ s ξ
    · exact Or.inr (Or.inr ⟨hξ, hemp, hlim⟩)
    · push Not at hlim
      obtain ⟨α, hαξ, hno⟩ := hlim
      obtain ⟨s, hs⟩ := exists_succ hM α
      have hαOrd : IsOrdZ α := ord_mem hξ hαξ
      have hsOrd : IsOrdZ s := ord_succ hαOrd hs
      refine Or.inr (Or.inl ⟨α, hαOrd, ?_⟩)
      rcases ord_trichotomy hM hsOrd hξ with h1 | rfl | h2
      · exact absurd h1 (hno s hs)
      · exact hs
      · rcases (hs ξ).mp h2 with h | hξα
        · exact absurd h (fun h' => mem_asymm hM h' hαξ)
        · rw [hξα] at hαξ; exact absurd hαξ (mem_irrefl hM α)
  · push Not at hemp; exact Or.inl hemp

private lemma ord_le_of_sub {α β : M} (hα : IsOrdZ α) (hβ : IsOrdZ β) (hsub : SubZ α β) :
    MemZ α β ∨ α = β := by
  rcases ord_trichotomy hM hα hβ with h | rfl | h
  · exact Or.inl h
  · exact Or.inr rfl
  · exact absurd (hsub β h) (mem_irrefl hM β)

private lemma ord_succ_le_of_lt {α β s : M} (hα : IsOrdZ α) (hβ : IsOrdZ β) (hs : IsSuccZ s α)
    (hαβ : MemZ α β) : MemZ s β ∨ s = β :=
  ord_le_of_sub hM (ord_succ hα hs) hβ fun z hz => by
    rcases (hs z).mp hz with h | rfl
    · exact hβ.1 α hαβ z h
    · exact hαβ

private lemma ord_max {α β : M} (hα : IsOrdZ α) (hβ : IsOrdZ β) :
    ∃ γ : M, IsOrdZ γ ∧ SubZ α γ ∧ SubZ β γ := by
  rcases ord_trichotomy hM hα hβ with h | rfl | h
  · exact ⟨β, hβ, hβ.1 α h, fun _ hz => hz⟩
  · exact ⟨α, hα, fun _ hz => hz, fun _ hz => hz⟩
  · exact ⟨α, hα, fun _ hz => hz, hα.1 β h⟩

private lemma j_mem (x y : M) : MemZ x y ↔ MemZ (jApp x) (jApp y) := by
  have h := ax_elem hM (mem 0 1) (Function.update (fun _ => y) 0 x)
  simpa [realize_mem] using h

private lemma j_sub (x y : M) : SubZ x y ↔ SubZ (jApp x) (jApp y) := by
  have h := ax_elem hM (subset 0 1) (Function.update (fun _ => y) 0 x)
  simpa [r_subset _ (by omega : (0 : ℕ) ≠ 1000) (by omega : (1 : ℕ) ≠ 1000)] using h

private lemma j_emp {e : M} (he : IsEmpZ e) : IsEmpZ (jApp e) := by
  have h := ax_elem hM (isEmpty 0) (fun _ => e)
  simp only [r_isEmpty (x := 0) _ (by omega)] at h
  exact h.mp he

private lemma j_succ {s a : M} (hs : IsSuccZ s a) : IsSuccZ (jApp s) (jApp a) := by
  have h := ax_elem hM (isSucc 0 1) (Function.update (fun _ => a) 0 s)
  simp only [r_isSucc (s := 0) (z := 1) _ (by omega) (by omega), Function.comp_apply,
    Function.update_self, Function.update_of_ne (by omega : (1 : ℕ) ≠ 0)] at h
  exact h.mp hs

private lemma j_ord (α : M) : IsOrdZ α ↔ IsOrdZ (jApp α) := by
  have h := ax_elem hM (isOrdF 0) (fun _ => α)
  simpa [r_isOrdF (α := 0) _ (Or.inl (by omega))] using h

private lemma j_limOrd (η : M) : IsLimOrdZ η ↔ IsLimOrdZ (jApp η) := by
  have h := ax_elem hM (isLimOrdF 0) (fun _ => η)
  simpa [r_isLimOrdF (η := 0) _ (Or.inl (by omega))] using h

private lemma j_pairIn (f a b : M) : PairInZ f a b ↔ PairInZ (jApp f) (jApp a) (jApp b) := by
  let v := Function.update (Function.update (fun _ => b) 0 f) 1 a
  have h := ax_elem hM (pairIn 0 1 2) v
  simpa [v, r_pairIn (f := 0) (a := 1) (b := 2) _ (by omega)
    ⟨by omega, by omega, by omega, by omega⟩ ⟨by omega, by omega, by omega⟩] using h

private lemma j_completeUf (U ν X : M) :
    IsCompleteUfZ U ν X ↔ IsCompleteUfZ (jApp U) (jApp ν) (jApp X) := by
  let v := Function.update (Function.update (fun _ => X) 0 U) 1 ν
  have h := ax_elem hM (isCompleteUfF 0 1 2) v
  simpa [v, r_isCompleteUfF (u := 0) (ν := 1) (x := 2) _ (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega))] using h

private lemma j_deltaSeq (s θ : M) :
    IsDeltaSeqZ s θ ↔ IsDeltaSeqZ (jApp s) (jApp θ) := by
  let v := Function.update (fun _ => θ) 0 s
  have h := ax_elem hM (isDeltaSeqF 0 1) v
  simpa [v, r_isDeltaSeqF (s := 0) (θ := 1) _ (Or.inl (by omega)) (Or.inl (by omega))] using h

private lemma j_inj {x y : M} (h : jApp x = jApp y) : x = y := by
  have h1 := (ax_elem hM (eq 0 1) (Function.update (fun _ => y) 0 x)).mpr
  simpa [realize_eq] using h1 h

private lemma crit_limOrd {w κ : M} (_hw : IsOmegaZ w) (hκ : IsCritPointJ κ) : IsLimOrdZ κ := by
  have hκOrd : IsOrdZ κ := hκ.1
  rcases ord_zero_or_succ_or_lim hM hκOrd with hemp | ⟨α, hαOrd, hs⟩ | hlim
  · exact absurd (emp_uniq hM (j_emp hM hemp) hemp) hκ.2.1
  · have hακ : MemZ α κ := (hs α).mpr (Or.inr rfl)
    have hjα : jApp α = α := hκ.2.2 α hακ
    have hjs : IsSuccZ (jApp κ) α := hjα ▸ j_succ hM hs
    exact absurd (succ_uniq hM hjs hs) hκ.2.1
  · exact hlim

omit hM in
private lemma injects_sub_left {A B C : M} (hsub : SubZ A B) (hinj : InjectsZ B C) :
    InjectsZ A C := by
  obtain ⟨f, hf⟩ := hinj
  exact ⟨f, ⟨fun a ha => hf.1.1 a (hsub a ha), fun a b₁ b₂ ha => hf.1.2 a b₁ b₂ (hsub a ha)⟩,
    fun a₁ a₂ b h1 h2 => hf.2 a₁ a₂ b (hsub a₁ h1) (hsub a₂ h2)⟩

omit hM in
private lemma injects_sub_right {A B C : M} (hinj : InjectsZ A B) (hsub : SubZ B C) :
    InjectsZ A C := by
  obtain ⟨f, hf⟩ := hinj
  exact ⟨f, ⟨fun a ha => let ⟨b, hb, hab⟩ := hf.1.1 a ha; ⟨b, hsub b hb, hab⟩, hf.1.2⟩, hf.2⟩

private lemma injects_trans {A B C : M} (h1 : InjectsZ A B) (h2 : InjectsZ B C) :
    InjectsZ A C := by
  obtain ⟨f, hf⟩ := h1
  obtain ⟨g, hg⟩ := h2
  let compF : SFormulaJ := exJ 20 (memJ 20 2 ⊓ incl.onBoundedFormula (pairIn 3 0 20) ⊓
    incl.onBoundedFormula (pairIn 4 20 1))
  have hStep : StepSafeJ compF :=
    bandJ_exJ (bandJ_inf (bandJ_inf (bandJ_memJ (Or.inl (by omega)) (Or.inl (by omega)))
      (bandJ_of_band (band_pairIn (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega)))))
      (bandJ_of_band (band_pairIn (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega)))))
  let v : ℕ → M := Function.update (Function.update (Function.update (fun _ => A) 2 B) 3 f) 4 g
  have hcomp : ∀ a c : M, Formula.Realize compF (Function.update (Function.update v 0 a) 1 c) ↔
      ∃ b : M, MemZ b B ∧ PairInZ f a b ∧ PairInZ g b c := fun a c => by
    simp only [compF, realize_exJ, Formula.realize_inf, realize_memJ,
      realize_onBoundedFormula_formula,
      r_pairIn (f := 3) (a := 0) (b := 20) _ (by omega)
        ⟨by omega, by omega, by omega, by omega⟩ ⟨by omega, by omega, by omega⟩,
      r_pairIn (f := 4) (a := 20) (b := 1) _ (by omega)
        ⟨by omega, by omega, by omega, by omega⟩ ⟨by omega, by omega, by omega⟩, v]
    simp [and_assoc]
  obtain ⟨h, _, hh⟩ := ax_graphJ hM compF hStep A v fun a ha => by
    obtain ⟨b, hbB, hab⟩ := hf.1.1 a ha
    obtain ⟨c, _, hbc⟩ := hg.1.1 b hbB
    refine ⟨c, (hcomp a c).mpr ⟨b, hbB, hab, hbc⟩, fun c' hc' => ?_⟩
    obtain ⟨b', hb'B, hab', hb'c'⟩ := (hcomp a c').mp hc'
    have hbb' : b' = b := hf.1.2 a b' b ha hab' hab
    exact hg.1.2 b c' c hbB (hbb' ▸ hb'c') hbc
  refine ⟨h, ⟨fun a ha => ?_, fun a c₁ c₂ ha p1 p2 => ?_⟩, fun a₁ a₂ c ha1 ha2 p1 p2 => ?_⟩
  · obtain ⟨b, hbB, hab⟩ := hf.1.1 a ha
    obtain ⟨c, hcC, hbc⟩ := hg.1.1 b hbB
    exact ⟨c, hcC, (hh a c).mpr ⟨ha, (hcomp a c).mpr ⟨b, hbB, hab, hbc⟩⟩⟩
  · obtain ⟨b₁, hb₁B, hab₁, hbc₁⟩ := (hcomp a c₁).mp ((hh a c₁).mp p1).2
    obtain ⟨b₂, _, hab₂, hbc₂⟩ := (hcomp a c₂).mp ((hh a c₂).mp p2).2
    have hbe : b₁ = b₂ := hf.1.2 a b₁ b₂ ha hab₁ hab₂
    exact hg.1.2 b₁ c₁ c₂ hb₁B hbc₁ (hbe ▸ hbc₂)
  · obtain ⟨b₁, hb₁B, hab₁, hbc₁⟩ := (hcomp a₁ c).mp ((hh a₁ c).mp p1).2
    obtain ⟨b₂, hb₂B, hab₂, hbc₂⟩ := (hcomp a₂ c).mp ((hh a₂ c).mp p2).2
    have hbe : b₁ = b₂ := hg.2 b₁ b₂ c hb₁B hb₂B hbc₁ hbc₂
    exact hf.2 a₁ a₂ b₁ ha1 ha2 hab₁ (hbe ▸ hab₂)

private lemma wellOrderable_of_injects {A B : M} (hinj : InjectsZ A B) (hB : IsWellOrderableZ B) :
    IsWellOrderableZ A := by
  obtain ⟨α, hα, hBα⟩ := hB
  exact ⟨α, hα, injects_trans hM hinj hBα⟩

/-! ### Part 2: Well-order collapse, Hartogs' theorem, and ultrafilter sets `β(X)`, `β_ν(X)` in pure `ZF` -/

private lemma goodCol_agree {A R f₁ f₂ : M} (hwo : IsWO A R)
    (hf₁ : IsGoodCol f₁ A R) (hf₂ : IsGoodCol f₂ A R) :
    ∀ x v₁ v₂ : M, MemZ x A → PairInZ f₁ x v₁ → PairInZ f₂ x v₂ → v₁ = v₂ := by
  let diffF : SFormulaJ := exJ 20 (exJ 21
    (incl.onBoundedFormula (pairIn 2 0 20) ⊓ incl.onBoundedFormula (pairIn 3 0 21) ⊓ ∼(eqJ 20 21)))
  have hSafe : SafeJ diffF :=
    bandJ_exJ (bandJ_exJ (bandJ_inf (bandJ_inf
      (bandJ_of_band (band_pairIn (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega))))
      (bandJ_of_band (band_pairIn (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega)))))
      (bandJ_not (bandJ_eqJ (Or.inl (by omega)) (Or.inl (by omega))))))
  let v : ℕ → M := Function.update (Function.update (fun _ => A) 2 f₁) 3 f₂
  obtain ⟨X, hX⟩ := ax_sepJ hM diffF 0 (by omega) hSafe A v
  have hXspec : ∀ x : M, MemZ x X ↔
      MemZ x A ∧ ∃ v₁ v₂ : M, PairInZ f₁ x v₁ ∧ PairInZ f₂ x v₂ ∧ v₁ ≠ v₂ := fun x => by
    rw [hX x]
    refine and_congr_right fun _ => ?_
    simp only [diffF, realize_exJ, Formula.realize_inf, Formula.realize_not, realize_eqJ,
      realize_onBoundedFormula_formula,
      r_pairIn (f := 2) (a := 0) (b := 20) _ (by omega)
        ⟨by omega, by omega, by omega, by omega⟩ ⟨by omega, by omega, by omega⟩,
      r_pairIn (f := 3) (a := 0) (b := 21) _ (by omega)
        ⟨by omega, by omega, by omega, by omega⟩ ⟨by omega, by omega, by omega⟩, v]
    simp [and_assoc]
  intro x v₁ v₂ hxA p1 p2
  by_contra hne
  obtain ⟨m, hmX, hmin⟩ := hwo.2.2.2 X (fun z hz => ((hXspec z).mp hz).1)
    ⟨x, (hXspec x).mpr ⟨hxA, v₁, v₂, p1, p2, hne⟩⟩
  obtain ⟨hmA, u₁, u₂, hp1, hp2, hune⟩ := (hXspec m).mp hmX
  refine hune (ax_ext hM u₁ u₂ fun z => ?_)
  rw [hf₁.2.2.2 m u₁ hmA hp1 z, hf₂.2.2.2 m u₂ hmA hp2 z]
  constructor
  · rintro ⟨y, hyA, hrym, hfyz⟩
    obtain ⟨w, hfyw⟩ := hf₂.2.2.1 m y hmA hyA hrym ⟨u₂, hp2⟩
    have hzw : z = w := by
      by_contra hne'
      exact hmin y ((hXspec y).mpr ⟨hyA, z, w, hfyz, hfyw, hne'⟩) hrym
    exact ⟨y, hyA, hrym, hzw ▸ hfyw⟩
  · rintro ⟨y, hyA, hrym, hfyz⟩
    obtain ⟨w, hfyw⟩ := hf₁.2.2.1 m y hmA hyA hrym ⟨u₁, hp1⟩
    have hzw : w = z := by
      by_contra hne'
      exact hmin y ((hXspec y).mpr ⟨hyA, w, z, hfyw, hfyz, hne'⟩) hrym
    exact ⟨y, hyA, hrym, hzw.symm ▸ hfyw⟩

/-- Every well-ordered set `(A, R)` is order-isomorphic to a unique ordinal `θ` in pure `ZF`. -/
private lemma exists_iso_ordinal_of_wellOrder {A R : M} (hwo : IsWO A R) :
    ∃ θ : M, IsIsoOrd θ A R ∧ ∀ θ' : M, IsIsoOrd θ' A R → θ' = θ := by
  let colValF : SFormulaJ :=
    exJ 20 (incl.onBoundedFormula (isGoodColF 20 2 3) ⊓ incl.onBoundedFormula (pairIn 20 0 1))
  have hStepCol : StepSafeJ colValF :=
    bandJ_exJ (bandJ_inf
      (bandJ_of_band (band_isGoodColF (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega))))
      (bandJ_of_band (band_pairIn (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega)))))
  let vAR : ℕ → M := Function.update (Function.update (fun _ => A) 2 A) 3 R
  have hcolVal : ∀ x u : M, Formula.Realize colValF (Function.update (Function.update vAR 0 x) 1 u) ↔
      ∃ f : M, IsGoodCol f A R ∧ PairInZ f x u := fun x u => by
    simp only [colValF, realize_exJ, Formula.realize_inf, realize_onBoundedFormula_formula,
      r_isGoodColF (f := 20) (A := 2) (R := 3) _ (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega)),
      r_pairIn (f := 20) (a := 0) (b := 1) _ (by omega)
        ⟨by omega, by omega, by omega, by omega⟩ ⟨by omega, by omega, by omega⟩, vAR]
    simp
  have htot : ∀ x : M, MemZ x A → ∃ u : M, ∃ f : M, IsGoodCol f A R ∧ PairInZ f x u := by
    let badF : SFormulaJ := ∼(exJ 1 colValF)
    have hSafeBad : SafeJ badF := bandJ_not (bandJ_exJ (bandJ_mono (by omega) hStepCol))
    obtain ⟨X, hX⟩ := ax_sepJ hM badF 0 (by omega) hSafeBad A vAR
    have hXspec : ∀ x : M, MemZ x X ↔ MemZ x A ∧ ¬ ∃ u f : M, IsGoodCol f A R ∧ PairInZ f x u := fun x => by
      rw [hX x]; refine and_congr_right fun _ => ?_
      simp only [badF, Formula.realize_not, realize_exJ]
      exact not_congr (exists_congr fun u => hcolVal x u)
    intro x hxA
    by_contra hno
    obtain ⟨m, hmX, hmin⟩ := hwo.2.2.2 X (fun z hz => ((hXspec z).mp hz).1)
      ⟨x, (hXspec x).mpr ⟨hxA, hno⟩⟩
    obtain ⟨hmA, hmno⟩ := (hXspec m).mp hmX
    let predF : SFormulaJ := incl.onBoundedFormula (pairIn 3 0 4)
    have hSafePred : SafeJ predF :=
      bandJ_of_band (band_pairIn (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega)))
    obtain ⟨Pred, hPred⟩ := ax_sepJ hM predF 0 (by omega) hSafePred A (Function.update vAR 4 m)
    have hPredSpec : ∀ y : M, MemZ y Pred ↔ MemZ y A ∧ PairInZ R y m := fun y => by
      rw [hPred y]
      simp only [predF, realize_onBoundedFormula_formula,
        r_pairIn (f := 3) (a := 0) (b := 4) _ (by omega)
          ⟨by omega, by omega, by omega, by omega⟩ ⟨by omega, by omega, by omega⟩, vAR]
      simp
    have hPredUniq : ∀ y : M, MemZ y Pred →
        ∃ u : M, Formula.Realize colValF (Function.update (Function.update vAR 0 y) 1 u) ∧
          ∀ u' : M, Formula.Realize colValF (Function.update (Function.update vAR 0 y) 1 u') → u' = u := by
      intro y hyP
      obtain ⟨hyA, hrym⟩ := (hPredSpec y).mp hyP
      have hy_has : ∃ u f : M, IsGoodCol f A R ∧ PairInZ f y u := by
        by_contra hyno; exact hmin y ((hXspec y).mpr ⟨hyA, hyno⟩) hrym
      obtain ⟨u, f, hf, hfyu⟩ := hy_has
      refine ⟨u, (hcolVal y u).mpr ⟨f, hf, hfyu⟩, fun u' hu' => ?_⟩
      obtain ⟨f', hf', hf'yu'⟩ := (hcolVal y u').mp hu'
      exact goodCol_agree hM hwo hf' hf y u' u hyA hf'yu' hfyu
    obtain ⟨g, hg_mem, hg_pair⟩ := ax_graphJ hM colValF hStepCol Pred vAR hPredUniq
    obtain ⟨α, hα⟩ := ax_repl_exactJ hM colValF hStepCol Pred vAR hPredUniq
    obtain ⟨pm, hpm⟩ := exists_kpair hM m α
    obtain ⟨spm, hspm⟩ := exists_sing hM pm
    obtain ⟨g', hg'⟩ := exists_bunion hM g spm
    have hg'_pair : ∀ y u : M, PairInZ g' y u ↔ PairInZ g y u ∨ (y = m ∧ u = α) := fun y u => by
      constructor
      · rintro ⟨p, hp, hpg'⟩
        rcases (hg' p).mp hpg' with hpg | hps
        · exact Or.inl ⟨p, hp, hpg⟩
        · rw [(hspm p).mp hps] at hp; exact Or.inr (kpair_inj hM hp hpm)
      · rintro (⟨p, hp, hpg⟩ | ⟨rfl, rfl⟩)
        · exact ⟨p, hp, (hg' p).mpr (Or.inl hpg)⟩
        · exact ⟨pm, hpm, (hg' pm).mpr (Or.inr ((hspm pm).mpr rfl))⟩
    have hm_not_pred : ¬ MemZ m Pred := fun hmP => hwo.1 m hmA ((hPredSpec m).mp hmP).2
    have hgood : IsGoodCol g' A R := by
      refine ⟨?_, ?_, ?_, ?_⟩
      · intro p hpg'
        rcases (hg' p).mp hpg' with hpg | hps
        · obtain ⟨y, u, hyP, hp, _⟩ := (hg_mem p).mp hpg
          exact ⟨y, u, ((hPredSpec y).mp hyP).1, hp⟩
        · rw [(hspm p).mp hps]; exact ⟨m, α, hmA, hpm⟩
      · intro y u₁ u₂ h1 h2
        rcases (hg'_pair y u₁).mp h1 with h1g | ⟨hym, hu1⟩
        · obtain ⟨hyP, h1v⟩ := (hg_pair y u₁).mp h1g
          rcases (hg'_pair y u₂).mp h2 with h2g | ⟨hym2, _⟩
          · obtain ⟨_, h2v⟩ := (hg_pair y u₂).mp h2g
            obtain ⟨_, _, huniq⟩ := hPredUniq y hyP
            exact (huniq u₁ h1v).trans (huniq u₂ h2v).symm
          · exact absurd (hym2 ▸ hyP) hm_not_pred
        · rw [hym] at h2
          rcases (hg'_pair m u₂).mp h2 with h2g | ⟨_, hu2⟩
          · exact absurd ((hg_pair m u₂).mp h2g).1 hm_not_pred
          · exact hu1.trans hu2.symm
      · intro x' y hx'A hyA hryx' ⟨v, hxv⟩
        have hyP : MemZ y Pred := by
          rcases (hg'_pair x' v).mp hxv with hxg | ⟨hx'm, _⟩
          · obtain ⟨hx'P, _⟩ := (hg_pair x' v).mp hxg
            exact (hPredSpec y).mpr ⟨hyA, hwo.2.1 y x' m hyA hx'A hmA hryx' ((hPredSpec x').mp hx'P).2⟩
          · rw [hx'm] at hryx'; exact (hPredSpec y).mpr ⟨hyA, hryx'⟩
        obtain ⟨u, hu, _⟩ := hPredUniq y hyP
        exact ⟨u, (hg'_pair y u).mpr (Or.inl ((hg_pair y u).mpr ⟨hyP, hu⟩))⟩
      · intro x' v hx'A hxv z
        rcases (hg'_pair x' v).mp hxv with hxg | ⟨hx'm, hvα⟩
        · obtain ⟨hx'P, hx'v⟩ := (hg_pair x' v).mp hxg
          obtain ⟨f, hf, hfx'v⟩ := (hcolVal x' v).mp hx'v
          rw [hf.2.2.2 x' v hx'A hfx'v z]
          constructor
          · rintro ⟨y, hyA, hryx', hfyz⟩
            have hyP : MemZ y Pred := (hPredSpec y).mpr
              ⟨hyA, hwo.2.1 y x' m hyA hx'A hmA hryx' ((hPredSpec x').mp hx'P).2⟩
            exact ⟨y, hyA, hryx', (hg'_pair y z).mpr (Or.inl ((hg_pair y z).mpr ⟨hyP, (hcolVal y z).mpr ⟨f, hf, hfyz⟩⟩))⟩
          · rintro ⟨y, hyA, hryx', hgy⟩
            have hyP : MemZ y Pred := (hPredSpec y).mpr
              ⟨hyA, hwo.2.1 y x' m hyA hx'A hmA hryx' ((hPredSpec x').mp hx'P).2⟩
            have hgyg : PairInZ g y z := by
              rcases (hg'_pair y z).mp hgy with h | ⟨hym, _⟩
              · exact h
              · exact absurd (hym ▸ hyP) hm_not_pred
            obtain ⟨_, hyz⟩ := (hg_pair y z).mp hgyg
            obtain ⟨f', hf', hf'yz⟩ := (hcolVal y z).mp hyz
            obtain ⟨u, hfyu⟩ := hf.2.2.1 x' y hx'A hyA hryx' ⟨v, hfx'v⟩
            exact ⟨y, hyA, hryx', goodCol_agree hM hwo hf' hf y z u hyA hf'yz hfyu ▸ hfyu⟩
        · rw [hx'm, hvα, hα z]
          constructor
          · rintro ⟨y, hyP, hyv⟩
            exact ⟨y, ((hPredSpec y).mp hyP).1, ((hPredSpec y).mp hyP).2,
              (hg'_pair y z).mpr (Or.inl ((hg_pair y z).mpr ⟨hyP, hyv⟩))⟩
          · rintro ⟨y, hyA, hrym, hgy⟩
            have hyP : MemZ y Pred := (hPredSpec y).mpr ⟨hyA, hrym⟩
            have hgyg : PairInZ g y z := by
              rcases (hg'_pair y z).mp hgy with h | ⟨hym, _⟩
              · exact h
              · exact absurd (hym ▸ hyP) hm_not_pred
            exact ⟨y, hyP, ((hg_pair y z).mp hgyg).2⟩
    exact hmno ⟨α, g', hgood, (hg'_pair m α).mpr (Or.inr ⟨rfl, rfl⟩)⟩
  have hAUniq : ∀ x : M, MemZ x A →
      ∃ u : M, Formula.Realize colValF (Function.update (Function.update vAR 0 x) 1 u) ∧
        ∀ u' : M, Formula.Realize colValF (Function.update (Function.update vAR 0 x) 1 u') → u' = u := by
    intro x hxA
    obtain ⟨u, f, hf, hfxu⟩ := htot x hxA
    refine ⟨u, (hcolVal x u).mpr ⟨f, hf, hfxu⟩, fun u' hu' => ?_⟩
    obtain ⟨f', hf', hf'xu'⟩ := (hcolVal x u').mp hu'
    exact goodCol_agree hM hwo hf' hf x u' u hxA hf'xu' hfxu
  obtain ⟨e, he_mem, he_pair⟩ := ax_graphJ hM colValF hStepCol A vAR hAUniq
  obtain ⟨θ, hθ⟩ := ax_repl_exactJ hM colValF hStepCol A vAR hAUniq
  have he_good : IsGoodCol e A R := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro p hpe
      obtain ⟨x, u, hxA, hp, _⟩ := (he_mem p).mp hpe
      exact ⟨x, u, hxA, hp⟩
    · intro x u₁ u₂ p1 p2
      obtain ⟨hxA, h1⟩ := (he_pair x u₁).mp p1
      obtain ⟨_, h2⟩ := (he_pair x u₂).mp p2
      obtain ⟨_, _, huniq⟩ := hAUniq x hxA
      exact (huniq u₁ h1).trans (huniq u₂ h2).symm
    · intro _ y _ hyA _ _
      obtain ⟨u, hu, _⟩ := hAUniq y hyA
      exact ⟨u, (he_pair y u).mpr ⟨hyA, hu⟩⟩
    · intro x u hxA hxu z
      obtain ⟨_, hcol⟩ := (he_pair x u).mp hxu
      obtain ⟨f, hf, hfxu⟩ := (hcolVal x u).mp hcol
      rw [hf.2.2.2 x u hxA hfxu z]
      constructor
      · rintro ⟨y, hyA, hryx, hfyz⟩
        exact ⟨y, hyA, hryx, (he_pair y z).mpr ⟨hyA, (hcolVal y z).mpr ⟨f, hf, hfyz⟩⟩⟩
      · rintro ⟨y, hyA, hryx, heyz⟩
        obtain ⟨_, hcoly⟩ := (he_pair y z).mp heyz
        obtain ⟨f', hf', hf'yz⟩ := (hcolVal y z).mp hcoly
        obtain ⟨w, hfyw⟩ := hf.2.2.1 x y hxA hyA hryx ⟨u, hfxu⟩
        rw [goodCol_agree hM hwo hf' hf y z w hyA hf'yz hfyw]
        exact ⟨y, hyA, hryx, hfyw⟩
  have he_ord : ∀ x u : M, MemZ x A → PairInZ e x u → IsOrdZ u := by
    let badOrdF : SFormulaJ := exJ 20 (incl.onBoundedFormula (pairIn 2 0 20) ⊓
      ∼(incl.onBoundedFormula (isOrdF 20)))
    have hSafeBO : SafeJ badOrdF :=
      bandJ_exJ (bandJ_inf
        (bandJ_of_band (band_pairIn (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega))))
        (bandJ_not (bandJ_of_band (band_isOrdF (Or.inl (by omega))))))
    let ve : ℕ → M := Function.update (fun _ => A) 2 e
    obtain ⟨X, hX⟩ := ax_sepJ hM badOrdF 0 (by omega) hSafeBO A ve
    have hXspec : ∀ x : M, MemZ x X ↔ MemZ x A ∧ ∃ u : M, PairInZ e x u ∧ ¬ IsOrdZ u := fun x => by
      rw [hX x]; refine and_congr_right fun _ => ?_
      simp only [badOrdF, realize_exJ, Formula.realize_inf, Formula.realize_not,
        realize_onBoundedFormula_formula,
        r_pairIn (f := 2) (a := 0) (b := 20) _ (by omega)
          ⟨by omega, by omega, by omega, by omega⟩ ⟨by omega, by omega, by omega⟩,
        r_isOrdF (α := 20) _ (Or.inl (by omega)), ve]
      simp
    intro x u hxA hexu
    by_contra hno
    obtain ⟨m, hmX, hmin⟩ := hwo.2.2.2 X (fun z hz => ((hXspec z).mp hz).1)
      ⟨x, (hXspec x).mpr ⟨hxA, u, hexu, hno⟩⟩
    obtain ⟨hmA, um, hem, hno_um⟩ := (hXspec m).mp hmX
    have hsub_ord : ∀ y w : M, MemZ y A → PairInZ R y m → PairInZ e y w → IsOrdZ w := by
      intro y w hyA hrym heyw
      by_contra hnow
      exact hmin y ((hXspec y).mpr ⟨hyA, w, heyw, hnow⟩) hrym
    refine hno_um ⟨?_, ?_⟩
    · intro z hzum t htz
      obtain ⟨y, hyA, hrym, heyz⟩ := (he_good.2.2.2 m um hmA hem z).mp hzum
      obtain ⟨w, hwA, hrwy, hewt⟩ := (he_good.2.2.2 y z hyA heyz t).mp htz
      exact (he_good.2.2.2 m um hmA hem t).mpr
        ⟨w, hwA, hwo.2.1 w y m hwA hyA hmA hrwy hrym, hewt⟩
    · intro z hzum
      obtain ⟨y, hyA, hrym, heyz⟩ := (he_good.2.2.2 m um hmA hem z).mp hzum
      exact (hsub_ord y z hyA hrym heyz).1
  have hθ_ord : IsOrdZ θ := by
    refine ⟨?_, ?_⟩
    · intro α hαθ β hβα
      obtain ⟨x, hxA, hcol⟩ := (hθ α).mp hαθ
      have hexα : PairInZ e x α := (he_pair x α).mpr ⟨hxA, hcol⟩
      obtain ⟨y, hyA, _, heyβ⟩ := (he_good.2.2.2 x α hxA hexα β).mp hβα
      exact (hθ β).mpr ⟨y, hyA, ((he_pair y β).mp heyβ).2⟩
    · intro α hαθ
      obtain ⟨x, hxA, hcol⟩ := (hθ α).mp hαθ
      exact (he_ord x α hxA ((he_pair x α).mpr ⟨hxA, hcol⟩)).1
  have he_pres : ∀ x y α β : M, MemZ x A → MemZ y A → PairInZ e x α → PairInZ e y β →
      (PairInZ R x y ↔ MemZ α β) := by
    intro x y α β hxA hyA hxα hyβ
    constructor
    · intro hrxy
      exact (he_good.2.2.2 y β hyA hyβ α).mpr ⟨x, hxA, hrxy, hxα⟩
    · intro hαβ
      by_cases hxy : x = y
      · rw [hxy] at hxα
        rw [he_good.2.1 y α β hxα hyβ] at hαβ
        exact absurd hαβ (mem_irrefl hM β)
      · rcases hwo.2.2.1 x y hxA hyA hxy with h | hryx
        · exact h
        · have hβα : MemZ β α := (he_good.2.2.2 x α hxA hxα β).mpr ⟨y, hyA, hryx, hyβ⟩
          exact absurd hαβ (fun h => mem_asymm hM h hβα)
  have he_inj : IsInjZ e A θ := by
    refine ⟨⟨fun x hxA => ?_, fun x u₁ u₂ _ => he_good.2.1 x u₁ u₂⟩,
      fun x₁ x₂ u hx1 hx2 p1 p2 => ?_⟩
    · obtain ⟨u, hu, _⟩ := hAUniq x hxA
      exact ⟨u, (hθ u).mpr ⟨x, hxA, hu⟩, (he_pair x u).mpr ⟨hxA, hu⟩⟩
    · by_contra hne
      rcases hwo.2.2.1 x₁ x₂ hx1 hx2 hne with h | h
      · exact mem_irrefl hM u ((he_pres x₁ x₂ u u hx1 hx2 p1 p2).mp h)
      · exact mem_irrefl hM u ((he_pres x₂ x₁ u u hx2 hx1 p2 p1).mp h)
  have hθ_iso : IsIsoOrd θ A R :=
    ⟨hθ_ord, e, he_inj,
      fun α hαθ => by
        obtain ⟨x, hxA, hcol⟩ := (hθ α).mp hαθ
        exact ⟨x, hxA, (he_pair x α).mpr ⟨hxA, hcol⟩⟩,
      he_pres⟩
  refine ⟨θ, hθ_iso, fun θ' ⟨hθ'_ord, e', he'_inj, he'_surj, he'_pres⟩ => ?_⟩
  let resF : SFormulaJ := incl.onBoundedFormula (pairIn 2 0 1)
  have hStepRes : StepSafeJ resF :=
    bandJ_of_band (band_pairIn (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega)))
  let ve' : ℕ → M := Function.update (fun _ => A) 2 e'
  obtain ⟨e'', he''_mem, he''_pair⟩ := ax_graphJ hM resF hStepRes A ve' fun x hxA => by
    obtain ⟨u, _, hxu⟩ := he'_inj.1.1 x hxA
    refine ⟨u, ?_, fun u' hu' => ?_⟩
    · simpa [resF, ve', realize_onBoundedFormula_formula,
        r_pairIn (f := 2) (a := 0) (b := 1) _ (by omega)
          ⟨by omega, by omega, by omega, by omega⟩ ⟨by omega, by omega, by omega⟩] using hxu
    · have hxu' : PairInZ e' x u' := by
        simpa [resF, ve', realize_onBoundedFormula_formula,
          r_pairIn (f := 2) (a := 0) (b := 1) _ (by omega)
            ⟨by omega, by omega, by omega, by omega⟩ ⟨by omega, by omega, by omega⟩] using hu'
      exact he'_inj.1.2 x u' u hxA hxu' hxu
  have he''_iff : ∀ x u : M, PairInZ e'' x u ↔ MemZ x A ∧ PairInZ e' x u := fun x u => by
    rw [he''_pair x u]
    simp only [resF, ve', realize_onBoundedFormula_formula,
      r_pairIn (f := 2) (a := 0) (b := 1) _ (by omega)
        ⟨by omega, by omega, by omega, by omega⟩ ⟨by omega, by omega, by omega⟩,
      Function.update_self, Function.update_of_ne (by omega : (2 : ℕ) ≠ 1),
      Function.update_of_ne (by omega : (2 : ℕ) ≠ 0), Function.update_of_ne (by omega : (0 : ℕ) ≠ 1)]
  have he''_good : IsGoodCol e'' A R := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro p hp
      obtain ⟨x, u, hxA, hpair, _⟩ := (he''_mem p).mp hp
      exact ⟨x, u, hxA, hpair⟩
    · intro x u₁ u₂ p1 p2
      obtain ⟨hxA, h1⟩ := (he''_iff x u₁).mp p1
      obtain ⟨_, h2⟩ := (he''_iff x u₂).mp p2
      exact he'_inj.1.2 x u₁ u₂ hxA h1 h2
    · intro _ y _ hyA _ _
      obtain ⟨u, _, hyu⟩ := he'_inj.1.1 y hyA
      exact ⟨u, (he''_iff y u).mpr ⟨hyA, hyu⟩⟩
    · intro x u hxA hxu z
      obtain ⟨_, hxu'⟩ := (he''_iff x u).mp hxu
      have huθ' : MemZ u θ' := by
        obtain ⟨u₀, hu₀θ', hxu₀⟩ := he'_inj.1.1 x hxA
        rw [he'_inj.1.2 x u u₀ hxA hxu' hxu₀]; exact hu₀θ'
      constructor
      · intro hzu
        have hzθ' : MemZ z θ' := hθ'_ord.1 u huθ' z hzu
        obtain ⟨y, hyA, hyz⟩ := he'_surj z hzθ'
        exact ⟨y, hyA, (he'_pres y x z u hyA hxA hyz hxu').mpr hzu, (he''_iff y z).mpr ⟨hyA, hyz⟩⟩
      · rintro ⟨y, hyA, hryx, hyz⟩
        exact (he'_pres y x z u hyA hxA ((he''_iff y z).mp hyz).2 hxu').mp hryx
  refine ax_ext hM θ' θ fun α => ?_
  constructor
  · intro hαθ'
    obtain ⟨x, hxA, hxα'⟩ := he'_surj α hαθ'
    obtain ⟨β, hβθ, hxβ⟩ := he_inj.1.1 x hxA
    have hαβ := goodCol_agree hM hwo he''_good he_good x α β hxA ((he''_iff x α).mpr ⟨hxA, hxα'⟩) hxβ
    rw [hαβ]; exact hβθ
  · intro hαθ
    obtain ⟨x₀, hx₀A, hcol₀⟩ := (hθ α).mp hαθ
    have hex₀α : PairInZ e x₀ α := (he_pair x₀ α).mpr ⟨hx₀A, hcol₀⟩
    obtain ⟨β, hβθ', hx₀β'⟩ := he'_inj.1.1 x₀ hx₀A
    have hβα := goodCol_agree hM hwo he''_good he_good x₀ β α hx₀A
      ((he''_iff x₀ β).mpr ⟨hx₀A, hx₀β'⟩) hex₀α
    rw [← hβα]; exact hβθ'

/-- Every well-orderable set `A` is in bijection with an ordinal `θ` receiving an order-isomorphic
injection `θ ↪ A` (used for both Hartogs' theorem and collapsing `ran(D)`). -/
private lemma exists_ord_bij_of_inj {A γ f : M} (hγ : IsOrdZ γ) (hf : IsInjZ f A γ) :
    ∃ θ e g : M, IsOrdZ θ ∧ IsInjZ e A θ ∧ IsInjZ g θ A ∧
      (∀ x α : M, MemZ x A → MemZ α θ → (PairInZ e x α ↔ PairInZ g α x)) := by
  obtain ⟨A2, hA2⟩ := exists_cart hM A A
  let relF : SFormulaJ := exJ 20 (exJ 21 (exJ 22 (exJ 23
    (memJ 20 2 ⊓ memJ 21 2 ⊓ incl.onBoundedFormula (pairIn 3 20 22) ⊓
      incl.onBoundedFormula (pairIn 3 21 23) ⊓ memJ 22 23 ⊓
      incl.onBoundedFormula (isPair 0 20 21)))))
  have hSafeRel : SafeJ relF :=
    bandJ_exJ (bandJ_exJ (bandJ_exJ (bandJ_exJ
      (bandJ_inf (bandJ_inf (bandJ_inf (bandJ_inf (bandJ_inf
        (bandJ_memJ (Or.inl (by omega)) (Or.inl (by omega)))
        (bandJ_memJ (Or.inl (by omega)) (Or.inl (by omega))))
        (bandJ_of_band (band_pairIn (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega)))))
        (bandJ_of_band (band_pairIn (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega)))))
        (bandJ_memJ (Or.inl (by omega)) (Or.inl (by omega))))
        (bandJ_of_band (band_isPair (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega))))))))
  let vAf : ℕ → M := Function.update (Function.update (fun _ => A) 2 A) 3 f
  obtain ⟨R, hR⟩ := ax_sepJ hM relF 0 (by omega) hSafeRel A2 vAf
  have hRspec : ∀ x y : M, PairInZ R x y ↔
      MemZ x A ∧ MemZ y A ∧ ∃ α β : M, PairInZ f x α ∧ PairInZ f y β ∧ MemZ α β := fun x y => by
    constructor
    · rintro ⟨p, hp, hpR⟩
      obtain ⟨hpA2, hrel⟩ := (hR p).mp hpR
      obtain ⟨a, b, haA, hbA, hp'⟩ := (hA2 p).mp hpA2
      obtain ⟨rfl, rfl⟩ := kpair_inj hM hp hp'
      simp only [relF, realize_exJ, Formula.realize_inf, realize_memJ,
        realize_onBoundedFormula_formula,
        r_pairIn (f := 3) (a := 20) (b := 22) _ (by omega)
          ⟨by omega, by omega, by omega, by omega⟩ ⟨by omega, by omega, by omega⟩,
        r_pairIn (f := 3) (a := 21) (b := 23) _ (by omega)
          ⟨by omega, by omega, by omega, by omega⟩ ⟨by omega, by omega, by omega⟩,
        r_isPair (z := 0) (a := 20) (b := 21) _ (by omega)
          ⟨by omega, by omega, by omega⟩ ⟨by omega, by omega⟩, vAf] at hrel
      simp only [Function.update_self,
        Function.update_of_ne (by omega : (0 : ℕ) ≠ 20),
        Function.update_of_ne (by omega : (0 : ℕ) ≠ 21),
        Function.update_of_ne (by omega : (0 : ℕ) ≠ 22),
        Function.update_of_ne (by omega : (0 : ℕ) ≠ 23),
        Function.update_of_ne (by omega : (2 : ℕ) ≠ 0),
        Function.update_of_ne (by omega : (2 : ℕ) ≠ 20),
        Function.update_of_ne (by omega : (2 : ℕ) ≠ 21),
        Function.update_of_ne (by omega : (2 : ℕ) ≠ 22),
        Function.update_of_ne (by omega : (2 : ℕ) ≠ 23),
        Function.update_of_ne (by omega : (3 : ℕ) ≠ 0),
        Function.update_of_ne (by omega : (3 : ℕ) ≠ 20),
        Function.update_of_ne (by omega : (3 : ℕ) ≠ 21),
        Function.update_of_ne (by omega : (3 : ℕ) ≠ 22),
        Function.update_of_ne (by omega : (3 : ℕ) ≠ 23),
        Function.update_of_ne (by omega : (20 : ℕ) ≠ 21),
        Function.update_of_ne (by omega : (20 : ℕ) ≠ 22),
        Function.update_of_ne (by omega : (20 : ℕ) ≠ 23),
        Function.update_of_ne (by omega : (21 : ℕ) ≠ 22),
        Function.update_of_ne (by omega : (21 : ℕ) ≠ 23),
        Function.update_of_ne (by omega : (22 : ℕ) ≠ 23)] at hrel
      obtain ⟨x', y', α, β, ⟨⟨⟨⟨⟨_, _⟩, h1⟩, h2⟩, hαβ⟩, hp''⟩⟩ := hrel
      obtain ⟨rfl, rfl⟩ := kpair_inj hM hp hp''
      exact ⟨haA, hbA, α, β, h1, h2, hαβ⟩
    · rintro ⟨hxA, hyA, α, β, h1, h2, hαβ⟩
      obtain ⟨p, hp⟩ := exists_kpair hM x y
      refine ⟨p, hp, (hR p).mpr ⟨(hA2 p).mpr ⟨x, y, hxA, hyA, hp⟩, ?_⟩⟩
      simp only [relF, realize_exJ, Formula.realize_inf, realize_memJ,
        realize_onBoundedFormula_formula,
        r_pairIn (f := 3) (a := 20) (b := 22) _ (by omega)
          ⟨by omega, by omega, by omega, by omega⟩ ⟨by omega, by omega, by omega⟩,
        r_pairIn (f := 3) (a := 21) (b := 23) _ (by omega)
          ⟨by omega, by omega, by omega, by omega⟩ ⟨by omega, by omega, by omega⟩,
        r_isPair (z := 0) (a := 20) (b := 21) _ (by omega)
          ⟨by omega, by omega, by omega⟩ ⟨by omega, by omega⟩, vAf]
      refine ⟨x, y, α, β, ?_⟩
      simp [hxA, hyA, h1, h2, hαβ, hp]
  have hwo : IsWO A R := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro x hxA hrx
      obtain ⟨_, _, α, β, h1, h2, hαβ⟩ := (hRspec x x).mp hrx
      rw [hf.1.2 x α β hxA h1 h2] at hαβ
      exact mem_irrefl hM β hαβ
    · intro x y z hxA hyA hzA hxy hyz
      obtain ⟨_, _, α, β, h1, h2, hαβ⟩ := (hRspec x y).mp hxy
      obtain ⟨_, _, β', δ, h2', h3, hβδ⟩ := (hRspec y z).mp hyz
      have hbb : β = β' := hf.1.2 y β β' hyA h2 h2'
      subst hbb
      obtain ⟨δ₀, hδ₀γ, h3₀⟩ := hf.1.1 z hzA
      have hδe : δ = δ₀ := hf.1.2 z δ δ₀ hzA h3 h3₀
      subst hδe
      exact (hRspec x z).mpr ⟨hxA, hzA, α, δ, h1, h3, (ord_mem hγ hδ₀γ).1 β hβδ α hαβ⟩
    · intro x y hxA hyA hxy
      obtain ⟨α, hαγ, h1⟩ := hf.1.1 x hxA
      obtain ⟨β, hβγ, h2⟩ := hf.1.1 y hyA
      rcases ord_trichotomy hM (ord_mem hγ hαγ) (ord_mem hγ hβγ) with h | rfl | h
      · exact Or.inl ((hRspec x y).mpr ⟨hxA, hyA, α, β, h1, h2, h⟩)
      · exact absurd (hf.2 x y α hxA hyA h1 h2) hxy
      · exact Or.inr ((hRspec y x).mpr ⟨hyA, hxA, β, α, h2, h1, h⟩)
    · intro X hXA ⟨x₀, hx₀X⟩
      let imgXF : SFormulaJ := exJ 20 (memJ 20 2 ⊓ incl.onBoundedFormula (pairIn 3 20 0))
      have hSafeImg : SafeJ imgXF :=
        bandJ_exJ (bandJ_inf (bandJ_memJ (Or.inl (by omega)) (Or.inl (by omega)))
          (bandJ_of_band (band_pairIn (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega)))))
      let vXf : ℕ → M := Function.update (Function.update (fun _ => X) 2 X) 3 f
      obtain ⟨ImgX, hImgX⟩ := ax_sepJ hM imgXF 0 (by omega) hSafeImg γ vXf
      have hImgSpec : ∀ α : M, MemZ α ImgX ↔ MemZ α γ ∧ ∃ x : M, MemZ x X ∧ PairInZ f x α := fun α => by
        rw [hImgX α]; refine and_congr_right fun _ => ?_
        simp only [imgXF, realize_exJ, Formula.realize_inf, realize_memJ,
          realize_onBoundedFormula_formula,
          r_pairIn (f := 3) (a := 20) (b := 0) _ (by omega)
            ⟨by omega, by omega, by omega, by omega⟩ ⟨by omega, by omega, by omega⟩, vXf]
        simp
      obtain ⟨α₀, hα₀γ, hfx₀⟩ := hf.1.1 x₀ (hXA x₀ hx₀X)
      obtain ⟨αm, hαmI, hαmin⟩ := ax_found hM ImgX ⟨α₀, (hImgSpec α₀).mpr ⟨hα₀γ, x₀, hx₀X, hfx₀⟩⟩
      obtain ⟨hαmγ, m, hmX, hfm⟩ := (hImgSpec αm).mp hαmI
      refine ⟨m, hmX, fun y hyX hry => ?_⟩
      obtain ⟨_, _, β, α', hfy, hfm', hβα'⟩ := (hRspec y m).mp hry
      have hae : α' = αm := hf.1.2 m α' αm (hXA m hmX) hfm' hfm
      rw [hae] at hβα'
      have hβγ : MemZ β γ := hγ.1 αm hαmγ β hβα'
      exact hαmin β hβα' ((hImgSpec β).mpr ⟨hβγ, y, hyX, hfy⟩)
  obtain ⟨θ, ⟨hθ_ord, e, he_inj, he_surj, _⟩, _⟩ := exists_iso_ordinal_of_wellOrder hM hwo
  let invF : SFormulaJ := memJ 1 3 ⊓ incl.onBoundedFormula (pairIn 2 1 0)
  have hStepInv : StepSafeJ invF :=
    bandJ_inf (bandJ_memJ (Or.inl (by omega)) (Or.inl (by omega)))
      (bandJ_of_band (band_pairIn (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega))))
  let ve : ℕ → M := Function.update (Function.update (fun _ => A) 2 e) 3 A
  have hinv : ∀ α x : M, Formula.Realize invF (Function.update (Function.update ve 0 α) 1 x) ↔
      MemZ x A ∧ PairInZ e x α := fun α x => by
    simp only [invF, Formula.realize_inf, realize_memJ, realize_onBoundedFormula_formula,
      r_pairIn (f := 2) (a := 1) (b := 0) _ (by omega)
        ⟨by omega, by omega, by omega, by omega⟩ ⟨by omega, by omega, by omega⟩, ve]
    simp
  obtain ⟨g, _, hg⟩ := ax_graphJ hM invF hStepInv θ ve fun α hαθ => by
    obtain ⟨x, hxA, hxα⟩ := he_surj α hαθ
    refine ⟨x, (hinv α x).mpr ⟨hxA, hxα⟩, fun x' hx' => ?_⟩
    obtain ⟨hx'A, hx'α⟩ := (hinv α x').mp hx'
    exact he_inj.2 x' x α hx'A hxA hx'α hxα
  have hg_inj : IsInjZ g θ A := by
    refine ⟨⟨fun α hαθ => ?_, fun α x₁ x₂ _ p1 p2 => ?_⟩, fun α₁ α₂ x _ _ p1 p2 => ?_⟩
    · obtain ⟨x, hxA, hxα⟩ := he_surj α hαθ
      exact ⟨x, hxA, (hg α x).mpr ⟨hαθ, (hinv α x).mpr ⟨hxA, hxα⟩⟩⟩
    · obtain ⟨hx1, h1⟩ := (hinv α x₁).mp ((hg α x₁).mp p1).2
      obtain ⟨hx2, h2⟩ := (hinv α x₂).mp ((hg α x₂).mp p2).2
      exact he_inj.2 x₁ x₂ α hx1 hx2 h1 h2
    · obtain ⟨hx, h1⟩ := (hinv α₁ x).mp ((hg α₁ x).mp p1).2
      obtain ⟨_, h2⟩ := (hinv α₂ x).mp ((hg α₂ x).mp p2).2
      exact he_inj.1.2 x α₁ α₂ hx h1 h2
  refine ⟨θ, e, g, hθ_ord, he_inj, hg_inj, fun x α hxA hαθ => ?_⟩
  rw [hg α x, hinv α x]
  exact ⟨fun h => ⟨hαθ, hxA, h⟩, fun h => h.2.2⟩

/-- Hartogs' theorem in pure `ZF`: every set `X` has a Hartogs number `μ = ℵ(X)`. -/
private lemma exists_hartogs (X : M) : ∃ μ : M, IsHartogsZ μ X := by
  obtain ⟨L2, hL2⟩ := exists_cart hM X X
  obtain ⟨P1, hP1⟩ := ax_pow hM X
  obtain ⟨P2, hP2⟩ := ax_pow hM L2
  obtain ⟨W, hW⟩ := exists_cart hM P1 P2
  let woSetF : SFormulaJ := exJ 20 (exJ 21
    (incl.onBoundedFormula (isPair 0 20 21) ⊓ incl.onBoundedFormula (isWOF 20 21)))
  have hSafeWOSet : SafeJ woSetF :=
    bandJ_exJ (bandJ_exJ (bandJ_inf
      (bandJ_of_band (band_isPair (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega))))
      (bandJ_of_band (band_isWOF (Or.inl (by omega)) (Or.inl (by omega))))))
  obtain ⟨WO, hWO⟩ := ax_sepJ hM woSetF 0 (by omega) hSafeWOSet W (fun _ => X)
  have hWOspec : ∀ p : M, MemZ p WO ↔ MemZ p W ∧ ∃ A R : M, IsPairZ p A R ∧ IsWO A R := fun p => by
    rw [hWO p]; refine and_congr_right fun _ => ?_
    simp only [woSetF, realize_exJ, Formula.realize_inf, realize_onBoundedFormula_formula,
      r_isPair (z := 0) (a := 20) (b := 21) _ (by omega)
        ⟨by omega, by omega, by omega⟩ ⟨by omega, by omega⟩,
      r_isWOF (A := 20) (R := 21) _ (Or.inl (by omega)) (Or.inl (by omega))]
    simp
  let colOrdF : SFormulaJ := exJ 20 (exJ 21
    (incl.onBoundedFormula (isPair 0 20 21) ⊓ incl.onBoundedFormula (isIsoOrdF 1 20 21)))
  have hStepColOrd : StepSafeJ colOrdF :=
    bandJ_exJ (bandJ_exJ (bandJ_inf
      (bandJ_of_band (band_isPair (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega))))
      (bandJ_of_band (band_isIsoOrdF (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega))))))
  have hcolOrd : ∀ p θ : M, Formula.Realize colOrdF (Function.update (Function.update (fun _ => X) 0 p) 1 θ) ↔
      ∃ A R : M, IsPairZ p A R ∧ IsIsoOrd θ A R := fun p θ => by
    simp only [colOrdF, realize_exJ, Formula.realize_inf, realize_onBoundedFormula_formula,
      r_isPair (z := 0) (a := 20) (b := 21) _ (by omega)
        ⟨by omega, by omega, by omega⟩ ⟨by omega, by omega⟩,
      r_isIsoOrdF (θ := 1) (A := 20) (R := 21) _ (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega))]
    simp
  have hWOUniq : ∀ p : M, MemZ p WO →
      ∃ θ : M, Formula.Realize colOrdF (Function.update (Function.update (fun _ => X) 0 p) 1 θ) ∧
        ∀ θ' : M, Formula.Realize colOrdF (Function.update (Function.update (fun _ => X) 0 p) 1 θ') → θ' = θ := by
    intro p hpWO
    obtain ⟨_, A, R, hp, hwo⟩ := (hWOspec p).mp hpWO
    obtain ⟨θ, hiso, huniq⟩ := exists_iso_ordinal_of_wellOrder hM hwo
    refine ⟨θ, (hcolOrd p θ).mpr ⟨A, R, hp, hiso⟩, fun θ' hθ' => ?_⟩
    obtain ⟨A', R', hp', hiso'⟩ := (hcolOrd p θ').mp hθ'
    obtain ⟨rfl, rfl⟩ := kpair_inj hM hp' hp
    exact huniq θ' hiso'
  obtain ⟨μ, hμ⟩ := ax_repl_exactJ hM colOrdF hStepColOrd WO (fun _ => X) hWOUniq
  have hμ_char : ∀ β : M, MemZ β μ ↔ IsOrdZ β ∧ InjectsZ β X := by
    intro β
    constructor
    · intro hβμ
      obtain ⟨p, hpWO, hcol⟩ := (hμ β).mp hβμ
      obtain ⟨hpW, _⟩ := (hWOspec p).mp hpWO
      obtain ⟨A, R, hp, hβ_ord, e, he_inj, he_surj, _⟩ := (hcolOrd p β).mp hcol
      obtain ⟨A', R', hA'P1, _, hp'⟩ := (hW p).mp hpW
      obtain ⟨rfl, rfl⟩ := kpair_inj hM hp hp'
      have hAsub : SubZ A X := (hP1 A).mp hA'P1
      let invF : SFormulaJ := memJ 1 3 ⊓ incl.onBoundedFormula (pairIn 2 1 0)
      have hStepInv : StepSafeJ invF :=
        bandJ_inf (bandJ_memJ (Or.inl (by omega)) (Or.inl (by omega)))
          (bandJ_of_band (band_pairIn (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega))))
      let ve : ℕ → M := Function.update (Function.update (fun _ => X) 2 e) 3 A
      have hinv : ∀ α x : M, Formula.Realize invF (Function.update (Function.update ve 0 α) 1 x) ↔
          MemZ x A ∧ PairInZ e x α := fun α x => by
        simp only [invF, Formula.realize_inf, realize_memJ, realize_onBoundedFormula_formula,
          r_pairIn (f := 2) (a := 1) (b := 0) _ (by omega)
            ⟨by omega, by omega, by omega, by omega⟩ ⟨by omega, by omega, by omega⟩, ve]
        simp
      obtain ⟨einv, _, heinv⟩ := ax_graphJ hM invF hStepInv β ve fun α hαβ => by
        obtain ⟨x, hxA, hxα⟩ := he_surj α hαβ
        refine ⟨x, (hinv α x).mpr ⟨hxA, hxα⟩, fun x' hx' => ?_⟩
        obtain ⟨hx'A, hx'α⟩ := (hinv α x').mp hx'
        exact he_inj.2 x' x α hx'A hxA hx'α hxα
      have hβA : InjectsZ β A := by
        refine ⟨einv, ⟨fun α hαβ => ?_, fun α x1 x2 _ p1 p2 => ?_⟩, fun α1 α2 x _ _ p1 p2 => ?_⟩
        · obtain ⟨x, hxA, hxα⟩ := he_surj α hαβ
          exact ⟨x, hxA, (heinv α x).mpr ⟨hαβ, (hinv α x).mpr ⟨hxA, hxα⟩⟩⟩
        · obtain ⟨hx1, h1⟩ := (hinv α x1).mp ((heinv α x1).mp p1).2
          obtain ⟨hx2, h2⟩ := (hinv α x2).mp ((heinv α x2).mp p2).2
          exact he_inj.2 x1 x2 α hx1 hx2 h1 h2
        · obtain ⟨hx, h1⟩ := (hinv α1 x).mp ((heinv α1 x).mp p1).2
          obtain ⟨_, h2⟩ := (hinv α2 x).mp ((heinv α2 x).mp p2).2
          exact he_inj.1.2 x α1 α2 hx h1 h2
      exact ⟨hβ_ord, injects_sub_right hβA hAsub⟩
    · rintro ⟨hβ_ord, f, hf⟩
      let ranF : SFormulaJ := exJ 20 (memJ 20 2 ⊓ incl.onBoundedFormula (pairIn 3 20 0))
      have hSafeRan : SafeJ ranF :=
        bandJ_exJ (bandJ_inf (bandJ_memJ (Or.inl (by omega)) (Or.inl (by omega)))
          (bandJ_of_band (band_pairIn (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega)))))
      let vβf : ℕ → M := Function.update (Function.update (fun _ => X) 2 β) 3 f
      obtain ⟨A, hA⟩ := ax_sepJ hM ranF 0 (by omega) hSafeRan X vβf
      have hAspec : ∀ x : M, MemZ x A ↔ MemZ x X ∧ ∃ α : M, MemZ α β ∧ PairInZ f α x := fun x => by
        rw [hA x]; refine and_congr_right fun _ => ?_
        simp only [ranF, realize_exJ, Formula.realize_inf, realize_memJ,
          realize_onBoundedFormula_formula,
          r_pairIn (f := 3) (a := 20) (b := 0) _ (by omega)
            ⟨by omega, by omega, by omega, by omega⟩ ⟨by omega, by omega, by omega⟩, vβf]
        simp
      let relF : SFormulaJ := exJ 20 (exJ 21 (exJ 22 (exJ 23
        (memJ 20 2 ⊓ memJ 21 2 ⊓ memJ 20 21 ⊓
          incl.onBoundedFormula (pairIn 3 20 22) ⊓
          incl.onBoundedFormula (pairIn 3 21 23) ⊓
          incl.onBoundedFormula (isPair 0 22 23)))))
      have hSafeRel : SafeJ relF :=
        bandJ_exJ (bandJ_exJ (bandJ_exJ (bandJ_exJ
          (bandJ_inf (bandJ_inf (bandJ_inf (bandJ_inf (bandJ_inf
            (bandJ_memJ (Or.inl (by omega)) (Or.inl (by omega)))
            (bandJ_memJ (Or.inl (by omega)) (Or.inl (by omega))))
            (bandJ_memJ (Or.inl (by omega)) (Or.inl (by omega))))
            (bandJ_of_band (band_pairIn (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega)))))
            (bandJ_of_band (band_pairIn (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega)))))
            (bandJ_of_band (band_isPair (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega))))))))
      obtain ⟨R, hR⟩ := ax_sepJ hM relF 0 (by omega) hSafeRel L2 vβf
      have hRspec : ∀ x y : M, PairInZ R x y ↔
          MemZ x X ∧ MemZ y X ∧ ∃ α γ : M, MemZ α β ∧ MemZ γ β ∧ MemZ α γ ∧
            PairInZ f α x ∧ PairInZ f γ y := fun x y => by
        constructor
        · rintro ⟨p, hp, hpR⟩
          obtain ⟨hpL2, hrel⟩ := (hR p).mp hpR
          obtain ⟨a, b, haL, hbL, hp'⟩ := (hL2 p).mp hpL2
          obtain ⟨rfl, rfl⟩ := kpair_inj hM hp hp'
          simp only [relF, realize_exJ, Formula.realize_inf, realize_memJ,
            realize_onBoundedFormula_formula,
            r_pairIn (f := 3) (a := 20) (b := 22) _ (by omega)
              ⟨by omega, by omega, by omega, by omega⟩ ⟨by omega, by omega, by omega⟩,
            r_pairIn (f := 3) (a := 21) (b := 23) _ (by omega)
              ⟨by omega, by omega, by omega, by omega⟩ ⟨by omega, by omega, by omega⟩,
            r_isPair (z := 0) (a := 22) (b := 23) _ (by omega)
              ⟨by omega, by omega, by omega⟩ ⟨by omega, by omega⟩, vβf] at hrel
          simp only [Function.update_self,
            Function.update_of_ne (by omega : (0 : ℕ) ≠ 20),
            Function.update_of_ne (by omega : (0 : ℕ) ≠ 21),
            Function.update_of_ne (by omega : (0 : ℕ) ≠ 22),
            Function.update_of_ne (by omega : (0 : ℕ) ≠ 23),
            Function.update_of_ne (by omega : (2 : ℕ) ≠ 0),
            Function.update_of_ne (by omega : (2 : ℕ) ≠ 20),
            Function.update_of_ne (by omega : (2 : ℕ) ≠ 21),
            Function.update_of_ne (by omega : (2 : ℕ) ≠ 22),
            Function.update_of_ne (by omega : (2 : ℕ) ≠ 23),
            Function.update_of_ne (by omega : (3 : ℕ) ≠ 0),
            Function.update_of_ne (by omega : (3 : ℕ) ≠ 20),
            Function.update_of_ne (by omega : (3 : ℕ) ≠ 21),
            Function.update_of_ne (by omega : (3 : ℕ) ≠ 22),
            Function.update_of_ne (by omega : (3 : ℕ) ≠ 23),
            Function.update_of_ne (by omega : (20 : ℕ) ≠ 21),
            Function.update_of_ne (by omega : (20 : ℕ) ≠ 22),
            Function.update_of_ne (by omega : (20 : ℕ) ≠ 23),
            Function.update_of_ne (by omega : (21 : ℕ) ≠ 22),
            Function.update_of_ne (by omega : (21 : ℕ) ≠ 23),
            Function.update_of_ne (by omega : (22 : ℕ) ≠ 23)] at hrel
          obtain ⟨α, γ, x', y', ⟨⟨⟨⟨⟨hαβ, hγβ⟩, hαγ⟩, h1⟩, h2⟩, hp''⟩⟩ := hrel
          obtain ⟨rfl, rfl⟩ := kpair_inj hM hp hp''
          exact ⟨haL, hbL, α, γ, hαβ, hγβ, hαγ, h1, h2⟩
        · rintro ⟨hxL, hyL, α, γ, hαβ, hγβ, hαγ, h1, h2⟩
          obtain ⟨p, hp⟩ := exists_kpair hM x y
          refine ⟨p, hp, (hR p).mpr ⟨(hL2 p).mpr ⟨x, y, hxL, hyL, hp⟩, ?_⟩⟩
          simp only [relF, realize_exJ, Formula.realize_inf, realize_memJ,
            realize_onBoundedFormula_formula,
            r_pairIn (f := 3) (a := 20) (b := 22) _ (by omega)
              ⟨by omega, by omega, by omega, by omega⟩ ⟨by omega, by omega, by omega⟩,
            r_pairIn (f := 3) (a := 21) (b := 23) _ (by omega)
              ⟨by omega, by omega, by omega, by omega⟩ ⟨by omega, by omega, by omega⟩,
            r_isPair (z := 0) (a := 22) (b := 23) _ (by omega)
              ⟨by omega, by omega, by omega⟩ ⟨by omega, by omega⟩, vβf]
          refine ⟨α, γ, x, y, ?_⟩
          simp [hαβ, hγβ, hαγ, h1, h2, hp]
      have hwoAR : IsWO A R := by
        refine ⟨?_, ?_, ?_, ?_⟩
        · intro x _ hrx
          obtain ⟨_, _, α, γ, hαβ, hγβ, hαγ, h1, h2⟩ := (hRspec x x).mp hrx
          rw [hf.2 α γ x hαβ hγβ h1 h2] at hαγ
          exact mem_irrefl hM γ hαγ
        · intro x y z _ _ _ hxy hyz
          obtain ⟨hxL, _, α, γ, hαβ, hγβ, hαγ, h1, h2⟩ := (hRspec x y).mp hxy
          obtain ⟨_, hzL, γ', δ, hγ'β, hδβ, hγ'δ, h2', h3⟩ := (hRspec y z).mp hyz
          have hgg : γ = γ' := hf.2 γ γ' y hγβ hγ'β h2 h2'
          subst hgg
          exact (hRspec x z).mpr ⟨hxL, hzL, α, δ, hαβ, hδβ, (ord_mem hβ_ord hδβ).1 γ hγ'δ α hαγ, h1, h3⟩
        · intro x y hxA hyA hxy
          obtain ⟨hxL, α, hαβ, h1⟩ := (hAspec x).mp hxA
          obtain ⟨hyL, γ, hγβ, h2⟩ := (hAspec y).mp hyA
          rcases ord_trichotomy hM (ord_mem hβ_ord hαβ) (ord_mem hβ_ord hγβ) with h | rfl | h
          · exact Or.inl ((hRspec x y).mpr ⟨hxL, hyL, α, γ, hαβ, hγβ, h, h1, h2⟩)
          · exact absurd (hf.1.2 α x y hαβ h1 h2) hxy
          · exact Or.inr ((hRspec y x).mpr ⟨hyL, hxL, γ, α, hγβ, hαβ, h, h2, h1⟩)
        · intro Y hYA ⟨y₀, hy₀Y⟩
          let preF : SFormulaJ := exJ 20 (memJ 20 2 ⊓ incl.onBoundedFormula (pairIn 3 0 20))
          have hSafePre : SafeJ preF :=
            bandJ_exJ (bandJ_inf (bandJ_memJ (Or.inl (by omega)) (Or.inl (by omega)))
              (bandJ_of_band (band_pairIn (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega)))))
          let vYf : ℕ → M := Function.update (Function.update (fun _ => Y) 2 Y) 3 f
          obtain ⟨Pre, hPre⟩ := ax_sepJ hM preF 0 (by omega) hSafePre β vYf
          have hPreSpec : ∀ α : M, MemZ α Pre ↔ MemZ α β ∧ ∃ y : M, MemZ y Y ∧ PairInZ f α y := fun α => by
            rw [hPre α]; refine and_congr_right fun _ => ?_
            simp only [preF, realize_exJ, Formula.realize_inf, realize_memJ,
              realize_onBoundedFormula_formula,
              r_pairIn (f := 3) (a := 0) (b := 20) _ (by omega)
                ⟨by omega, by omega, by omega, by omega⟩ ⟨by omega, by omega, by omega⟩, vYf]
            simp
          obtain ⟨_, α₀, hα₀β, hf0⟩ := (hAspec y₀).mp (hYA y₀ hy₀Y)
          obtain ⟨αm, hαmP, hαmin⟩ := ax_found hM Pre ⟨α₀, (hPreSpec α₀).mpr ⟨hα₀β, y₀, hy₀Y, hf0⟩⟩
          obtain ⟨hαmβ, m, hmY, hfm⟩ := (hPreSpec αm).mp hαmP
          refine ⟨m, hmY, fun y hyY hry => ?_⟩
          obtain ⟨_, _, γ, α', hγβ, hα'β, hγα', hfy, hfm'⟩ := (hRspec y m).mp hry
          have hae : α' = αm := hf.2 α' αm m hα'β hαmβ hfm' hfm
          subst hae
          exact hαmin γ hγα' ((hPreSpec γ).mpr ⟨hγβ, y, hyY, hfy⟩)
      -- Invert `f : β ↪ A` to witness `IsIsoOrd β A R`!
      let invfF : SFormulaJ := memJ 1 2 ⊓ incl.onBoundedFormula (pairIn 3 1 0)
      have hStepInvf : StepSafeJ invfF :=
        bandJ_inf (bandJ_memJ (Or.inl (by omega)) (Or.inl (by omega)))
          (bandJ_of_band (band_pairIn (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega))))
      have hinvf : ∀ x α : M, Formula.Realize invfF (Function.update (Function.update vβf 0 x) 1 α) ↔
          MemZ α β ∧ PairInZ f α x := fun x α => by
        simp only [invfF, Formula.realize_inf, realize_memJ, realize_onBoundedFormula_formula,
          r_pairIn (f := 3) (a := 1) (b := 0) _ (by omega)
            ⟨by omega, by omega, by omega, by omega⟩ ⟨by omega, by omega, by omega⟩, vβf]
        simp
      obtain ⟨e, _, he⟩ := ax_graphJ hM invfF hStepInvf A vβf fun x hxA => by
        obtain ⟨_, α, hαβ, hfx⟩ := (hAspec x).mp hxA
        refine ⟨α, (hinvf x α).mpr ⟨hαβ, hfx⟩, fun α' hα' => ?_⟩
        obtain ⟨hα'β, hfx'⟩ := (hinvf x α').mp hα'
        exact hf.2 α' α x hα'β hαβ hfx' hfx
      have hiso : IsIsoOrd β A R := by
        refine ⟨hβ_ord, e, ⟨⟨fun x hxA => ?_, fun x α₁ α₂ _ p1 p2 => ?_⟩, fun x₁ x₂ α _ _ p1 p2 => ?_⟩,
          fun α hαβ => ?_, fun x y α γ hxA hyA hxα hyγ => ?_⟩
        · obtain ⟨_, α, hαβ, hfx⟩ := (hAspec x).mp hxA
          exact ⟨α, hαβ, (he x α).mpr ⟨hxA, (hinvf x α).mpr ⟨hαβ, hfx⟩⟩⟩
        · obtain ⟨h1β, h1⟩ := (hinvf x α₁).mp ((he x α₁).mp p1).2
          obtain ⟨h2β, h2⟩ := (hinvf x α₂).mp ((he x α₂).mp p2).2
          exact hf.2 α₁ α₂ x h1β h2β h1 h2
        · obtain ⟨hαβ, h1⟩ := (hinvf x₁ α).mp ((he x₁ α).mp p1).2
          obtain ⟨_, h2⟩ := (hinvf x₂ α).mp ((he x₂ α).mp p2).2
          exact hf.1.2 α x₁ x₂ hαβ h1 h2
        · obtain ⟨x, hxX, hfx⟩ := hf.1.1 α hαβ
          have hxA : MemZ x A := (hAspec x).mpr ⟨hxX, α, hαβ, hfx⟩
          exact ⟨x, hxA, (he x α).mpr ⟨hxA, (hinvf x α).mpr ⟨hαβ, hfx⟩⟩⟩
        · obtain ⟨hαβ, hfx⟩ := (hinvf x α).mp ((he x α).mp hxα).2
          obtain ⟨hγβ, hfy⟩ := (hinvf y γ).mp ((he y γ).mp hyγ).2
          constructor
          · intro hxy
            obtain ⟨_, _, α', γ', hα'β, hγ'β, hα'γ', h1, h2⟩ := (hRspec x y).mp hxy
            rw [hf.2 α α' x hαβ hα'β hfx h1, hf.2 γ γ' y hγβ hγ'β hfy h2]
            exact hα'γ'
          · intro hαγ
            exact (hRspec x y).mpr ⟨((hAspec x).mp hxA).1, ((hAspec y).mp hyA).1, α, γ, hαβ, hγβ, hαγ, hfx, hfy⟩
      obtain ⟨p, hp⟩ := exists_kpair hM A R
      have hpW : MemZ p W := (hW p).mpr ⟨A, R, (hP1 A).mpr fun z hz => ((hAspec z).mp hz).1,
        (hP2 R).mpr fun q hq => ((hR q).mp hq).1, hp⟩
      exact (hμ β).mpr ⟨p, (hWOspec p).mpr ⟨hpW, A, R, hp, hwoAR⟩, (hcolOrd p β).mpr ⟨A, R, hp, hiso⟩⟩
  have hμ_ord : IsOrdZ μ := by
    refine ⟨fun β hβμ γ hγβ => ?_, fun β hβμ => ((hμ_char β).mp hβμ).1.1⟩
    obtain ⟨hβ_ord, hβX⟩ := (hμ_char β).mp hβμ
    exact (hμ_char γ).mpr ⟨ord_mem hβ_ord hγβ, injects_sub_left (hβ_ord.1 γ hγβ) hβX⟩
  refine ⟨μ, hμ_ord, fun hμX => mem_irrefl hM μ ((hμ_char μ).mpr ⟨hμ_ord, hμX⟩),
    fun β hβμ => ((hμ_char β).mp hβμ).2⟩

private lemma hartogs_isCard {μ X : M} (hμ : IsHartogsZ μ X) : IsCardZ μ :=
  ⟨hμ.1, fun α hαμ hμα => hμ.2.1 (injects_trans hM hμα (hμ.2.2 α hαμ))⟩

private lemma exists_beta (X : M) : ∃ B : M, IsBetaZ B X := by
  obtain ⟨PX, hPX⟩ := ax_pow hM X
  obtain ⟨PPX, hPPX⟩ := ax_pow hM PX
  let ufF : SFormulaJ := incl.onBoundedFormula (isUfF 0 2)
  have hSafe : SafeJ ufF := bandJ_of_band (band_isUfF (Or.inl (by omega)) (Or.inl (by omega)))
  obtain ⟨B, hB⟩ := ax_sepJ hM ufF 0 (by omega) hSafe PPX (Function.update (fun _ => X) 2 X)
  refine ⟨B, fun U => ?_⟩
  rw [hB U]
  have hspec : Formula.Realize ufF (Function.update (Function.update (fun _ => X) 2 X) 0 U) ↔ IsUltrafilterZ U X := by
    simp [ufF, realize_onBoundedFormula_formula, r_isUfF (u := 0) (x := 2) _ (Or.inl (by omega)) (Or.inl (by omega))]
  rw [hspec]
  exact ⟨fun h => h.2, fun hU => ⟨(hPPX U).mpr fun A hAU => (hPX A).mpr (hU.1 A hAU), hU⟩⟩

private lemma exists_betaComplete {ν : M} (hν : IsOrdZ ν) (X : M) : ∃ B : M, IsBetaCompleteZ B ν X := by
  obtain ⟨PX, hPX⟩ := ax_pow hM X
  obtain ⟨PPX, hPPX⟩ := ax_pow hM PX
  let cufF : SFormulaJ := incl.onBoundedFormula (isCompleteUfF 0 2 3)
  have hSafe : SafeJ cufF :=
    bandJ_of_band (band_isCompleteUfF (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega)))
  let v : ℕ → M := Function.update (Function.update (fun _ => X) 2 ν) 3 X
  obtain ⟨B, hB⟩ := ax_sepJ hM cufF 0 (by omega) hSafe PPX v
  refine ⟨B, hν, fun U => ?_⟩
  rw [hB U]
  have hspec : Formula.Realize cufF (Function.update v 0 U) ↔ IsCompleteUfZ U ν X := by
    simp [cufF, realize_onBoundedFormula_formula,
      r_isCompleteUfF (u := 0) (ν := 2) (x := 3) _ (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega)), v]
  rw [hspec]
  exact ⟨fun h => h.2, fun hU => ⟨(hPPX U).mpr fun A hAU => (hPX A).mpr (hU.2.1.1 A hAU), hU⟩⟩

omit hM in
private lemma betaComplete_sub_of_nu_le {ν₁ ν₂ α B₁ B₂ : M}
    (hsub : SubZ ν₁ ν₂) (hB₁ : IsBetaCompleteZ B₁ ν₁ α) (hB₂ : IsBetaCompleteZ B₂ ν₂ α) :
    SubZ B₂ B₁ := by
  intro U hUB₂
  obtain ⟨_, hUf, hcomp⟩ := (hB₂.2 U).mp hUB₂
  exact (hB₁.2 U).mpr ⟨hB₁.1, hUf, fun γ F D hγ => hcomp γ F D (hsub γ hγ)⟩

private lemma betaComplete_injects_of_alpha_sub {ν α₁ α₂ B₁ B₂ : M}
    (hsub : SubZ α₁ α₂) (hB₁ : IsBetaCompleteZ B₁ ν α₁) (hB₂ : IsBetaCompleteZ B₂ ν α₂) :
    InjectsZ B₁ B₂ := by
  obtain ⟨P2, hP2⟩ := ax_pow hM α₂
  -- Map `U ∈ B₁` to `ext(U) = {Y ∈ 𝒫(α₂) | Y ∩ α₁ ∈ U} ∈ B₂`.
  let extSpecF : SFormulaJ :=
    allJ 20 (memJ 20 1 ⇔
      (memJ 20 2 ⊓ exJ 21 (memJ 21 0 ⊓ allJ 22 (memJ 22 21 ⇔ (memJ 22 20 ⊓ memJ 22 3)))))
  have hStepExt : StepSafeJ extSpecF :=
    bandJ_allJ (bandJ_iff (bandJ_memJ (Or.inl (by omega)) (Or.inl (by omega)))
      (bandJ_inf (bandJ_memJ (Or.inl (by omega)) (Or.inl (by omega)))
        (bandJ_exJ (bandJ_inf (bandJ_memJ (Or.inl (by omega)) (Or.inl (by omega)))
          (bandJ_allJ (bandJ_iff (bandJ_memJ (Or.inl (by omega)) (Or.inl (by omega)))
            (bandJ_inf (bandJ_memJ (Or.inl (by omega)) (Or.inl (by omega)))
              (bandJ_memJ (Or.inl (by omega)) (Or.inl (by omega))))))))))
  let v : ℕ → M := Function.update (Function.update (fun _ => α₁) 2 P2) 3 α₁
  have hextSpec : ∀ U W : M, Formula.Realize extSpecF (Function.update (Function.update v 0 U) 1 W) ↔
      ∀ Y : M, MemZ Y W ↔ SubZ Y α₂ ∧ ∃ Z : M, MemZ Z U ∧ ∀ z : M, MemZ z Z ↔ MemZ z Y ∧ MemZ z α₁ := by
    intro U W
    simp only [extSpecF, realize_allJ, realize_exJ, Formula.realize_iff, Formula.realize_inf,
      realize_memJ, v, Function.update_self,
      Function.update_of_ne (by omega : (20 : ℕ) ≠ 21),
      Function.update_of_ne (by omega : (20 : ℕ) ≠ 22),
      Function.update_of_ne (by omega : (21 : ℕ) ≠ 22),
      Function.update_of_ne (by omega : (0 : ℕ) ≠ 1),
      Function.update_of_ne (by omega : (0 : ℕ) ≠ 20),
      Function.update_of_ne (by omega : (0 : ℕ) ≠ 21),
      Function.update_of_ne (by omega : (1 : ℕ) ≠ 20),
      Function.update_of_ne (by omega : (2 : ℕ) ≠ 0),
      Function.update_of_ne (by omega : (2 : ℕ) ≠ 1),
      Function.update_of_ne (by omega : (2 : ℕ) ≠ 20),
      Function.update_of_ne (by omega : (3 : ℕ) ≠ 0),
      Function.update_of_ne (by omega : (3 : ℕ) ≠ 1),
      Function.update_of_ne (by omega : (3 : ℕ) ≠ 20),
      Function.update_of_ne (by omega : (3 : ℕ) ≠ 21),
      Function.update_of_ne (by omega : (3 : ℕ) ≠ 22)]
    exact forall_congr' fun Y => iff_congr Iff.rfl (and_congr_left fun _ => hP2 Y)
  have hExtEx : ∀ U : M, MemZ U B₁ → ∃ W : M,
      (∀ Y : M, MemZ Y W ↔ SubZ Y α₂ ∧ ∃ Z : M, MemZ Z U ∧ ∀ z : M, MemZ z Z ↔ MemZ z Y ∧ MemZ z α₁) ∧
      MemZ W B₂ := by
    intro U hUB₁
    obtain ⟨_, hUf, hcomp⟩ := (hB₁.2 U).mp hUB₁
    let memW : SFormulaJ := exJ 21 (memJ 21 2 ⊓ allJ 22 (memJ 22 21 ⇔ (memJ 22 0 ⊓ memJ 22 3)))
    have hSafeW : SafeJ memW :=
      bandJ_exJ (bandJ_inf (bandJ_memJ (Or.inl (by omega)) (Or.inl (by omega)))
        (bandJ_allJ (bandJ_iff (bandJ_memJ (Or.inl (by omega)) (Or.inl (by omega)))
          (bandJ_inf (bandJ_memJ (Or.inl (by omega)) (Or.inl (by omega)))
            (bandJ_memJ (Or.inl (by omega)) (Or.inl (by omega)))))))
    let vU : ℕ → M := Function.update (Function.update (fun _ => U) 2 U) 3 α₁
    obtain ⟨W, hW⟩ := ax_sepJ hM memW 0 (by omega) hSafeW P2 vU
    have hWspec : ∀ Y : M, MemZ Y W ↔ SubZ Y α₂ ∧ ∃ Z : M, MemZ Z U ∧ ∀ z : M, MemZ z Z ↔ MemZ z Y ∧ MemZ z α₁ := by
      intro Y
      rw [hW Y, hP2 Y]
      refine and_congr_right fun _ => ?_
      simp [memW, realize_exJ, realize_allJ, Formula.realize_inf, Formula.realize_iff, realize_memJ, vU]
    have hWuf : IsUltrafilterZ W α₂ := by
      refine ⟨fun Y hYW => ((hWspec Y).mp hYW).1, fun e he heW => ?_, ?_, ?_, ?_, ?_⟩
      · obtain ⟨_, Z, hZU, hZ⟩ := (hWspec e).mp heW
        have hZe : IsEmpZ Z := fun z hz => he z ((hZ z).mp hz).1
        exact hUf.2.1 Z hZe hZU
      · exact (hWspec α₂).mpr ⟨fun _ h => h, α₁, hUf.2.2.1, fun z => ⟨fun h => ⟨hsub z h, h⟩, fun h => h.2⟩⟩
      · intro A B hAW hAB hB2
        obtain ⟨_, Z, hZU, hZ⟩ := (hWspec A).mp hAW
        obtain ⟨Z', hZ'⟩ := ax_sepJ hM (memJ 0 2) 0 (by omega)
          (bandJ_memJ (Or.inl (by omega)) (Or.inl (by omega))) B (Function.update (fun _ => α₁) 2 α₁)
        have hZ'spec : ∀ z : M, MemZ z Z' ↔ MemZ z B ∧ MemZ z α₁ := fun z => by
          rw [hZ' z]; simp [realize_memJ]
        have hZZ' : SubZ Z Z' := fun z hz => (hZ'spec z).mpr ⟨hAB z ((hZ z).mp hz).1, ((hZ z).mp hz).2⟩
        have hZ'1 : SubZ Z' α₁ := fun z hz => ((hZ'spec z).mp hz).2
        exact (hWspec B).mpr ⟨hB2, Z', hUf.2.2.2.1 Z Z' hZU hZZ' hZ'1, hZ'spec⟩
      · intro A B C hAW hBW hC
        obtain ⟨_, ZA, hZAU, hZA⟩ := (hWspec A).mp hAW
        obtain ⟨_, ZB, hZBU, hZB⟩ := (hWspec B).mp hBW
        obtain ⟨ZC, hZC⟩ := ax_sepJ hM (memJ 0 2) 0 (by omega)
          (bandJ_memJ (Or.inl (by omega)) (Or.inl (by omega))) ZA (Function.update (fun _ => ZB) 2 ZB)
        have hZCspec : ∀ z : M, MemZ z ZC ↔ MemZ z ZA ∧ MemZ z ZB := fun z => by
          rw [hZC z]; simp [realize_memJ]
        refine (hWspec C).mpr ⟨fun z hz => ((hWspec A).mp hAW).1 z ((hC z).mp hz).1,
          ZC, hUf.2.2.2.2.1 ZA ZB ZC hZAU hZBU hZCspec, fun z => ?_⟩
        rw [hZCspec z, hZA z, hZB z, hC z]; tauto
      · intro A B hA2 hBdiff
        obtain ⟨ZA, hZA⟩ := ax_sepJ hM (memJ 0 2) 0 (by omega)
          (bandJ_memJ (Or.inl (by omega)) (Or.inl (by omega))) A (Function.update (fun _ => α₁) 2 α₁)
        have hZAspec : ∀ z : M, MemZ z ZA ↔ MemZ z A ∧ MemZ z α₁ := fun z => by
          rw [hZA z]; simp [realize_memJ]
        obtain ⟨ZB, hZB⟩ := ax_sepJ hM (memJ 0 2) 0 (by omega)
          (bandJ_memJ (Or.inl (by omega)) (Or.inl (by omega))) B (Function.update (fun _ => α₁) 2 α₁)
        have hZBspec : ∀ z : M, MemZ z ZB ↔ MemZ z B ∧ MemZ z α₁ := fun z => by
          rw [hZB z]; simp [realize_memJ]
        have hcompZ : ∀ z : M, MemZ z ZB ↔ MemZ z α₁ ∧ ¬ MemZ z ZA := fun z => by
          rw [hZBspec z, hBdiff z, hZAspec z]
          exact ⟨fun ⟨⟨_, hna⟩, h1⟩ => ⟨h1, fun ⟨ha, _⟩ => hna ha⟩,
            fun ⟨h1, hna⟩ => ⟨⟨hsub z h1, fun ha => hna ⟨ha, h1⟩⟩, h1⟩⟩
        rcases hUf.2.2.2.2.2 ZA ZB (fun z hz => ((hZAspec z).mp hz).2) hcompZ with h | h
        · exact Or.inl ((hWspec A).mpr ⟨hA2, ZA, h, hZAspec⟩)
        · exact Or.inr ((hWspec B).mpr ⟨fun z hz => ((hBdiff z).mp hz).1, ZB, h, hZBspec⟩)
    have hWcomp : IsCompleteUfZ W ν α₂ := by
      refine ⟨hB₂.1, hWuf, fun γ F D hγν hF hD => ?_⟩
      -- Map `i ∈ γ` to `F(i) ∩ α₁ ∈ U`.
      let capStepF : SFormulaJ := exJ 20 (incl.onBoundedFormula (pairIn 2 0 20) ⊓
        allJ 21 (memJ 21 1 ⇔ (memJ 21 20 ⊓ memJ 21 3)))
      have hStepCap : StepSafeJ capStepF :=
        bandJ_exJ (bandJ_inf
          (bandJ_of_band (band_pairIn (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega))))
          (bandJ_allJ (bandJ_iff (bandJ_memJ (Or.inl (by omega)) (Or.inl (by omega)))
            (bandJ_inf (bandJ_memJ (Or.inl (by omega)) (Or.inl (by omega)))
              (bandJ_memJ (Or.inl (by omega)) (Or.inl (by omega)))))))
      let vF : ℕ → M := Function.update (Function.update (fun _ => α₁) 2 F) 3 α₁
      have hcap : ∀ i Z : M, Formula.Realize capStepF (Function.update (Function.update vF 0 i) 1 Z) ↔
          ∃ A : M, PairInZ F i A ∧ ∀ z : M, MemZ z Z ↔ MemZ z A ∧ MemZ z α₁ := fun i Z => by
        simp only [capStepF, realize_exJ, realize_allJ, Formula.realize_inf, Formula.realize_iff,
          realize_memJ, realize_onBoundedFormula_formula,
          r_pairIn (f := 2) (a := 0) (b := 20) _ (by omega)
            ⟨by omega, by omega, by omega, by omega⟩ ⟨by omega, by omega, by omega⟩, vF]
        simp
      obtain ⟨F', _, hF'⟩ := ax_graphJ hM capStepF hStepCap γ vF fun i hiγ => by
        obtain ⟨A, hAW, hFiA⟩ := hF.1 i hiγ
        obtain ⟨_, Z, _, hZ⟩ := (hWspec A).mp hAW
        refine ⟨Z, (hcap i Z).mpr ⟨A, hFiA, hZ⟩, fun Z' hZ' => ?_⟩
        obtain ⟨A', hFiA', hZ'spec⟩ := (hcap i Z').mp hZ'
        have hAA' : A' = A := hF.2 i A' A hiγ hFiA' hFiA
        exact ax_ext hM Z' Z fun z => by rw [hZ'spec z, hAA', hZ z]
      have hF'fun : IsFunZ F' γ U := by
        refine ⟨fun i hiγ => ?_, fun i Z₁ Z₂ hiγ p1 p2 => ?_⟩
        · obtain ⟨A, hAW, hFiA⟩ := hF.1 i hiγ
          obtain ⟨_, Z, hZU, hZ⟩ := (hWspec A).mp hAW
          exact ⟨Z, hZU, (hF' i Z).mpr ⟨hiγ, (hcap i Z).mpr ⟨A, hFiA, hZ⟩⟩⟩
        · obtain ⟨A₁, h1, hZ1⟩ := (hcap i Z₁).mp ((hF' i Z₁).mp p1).2
          obtain ⟨A₂, h2, hZ2⟩ := (hcap i Z₂).mp ((hF' i Z₂).mp p2).2
          have hAA : A₁ = A₂ := hF.2 i A₁ A₂ hiγ h1 h2
          exact ax_ext hM Z₁ Z₂ fun z => by rw [hZ1 z, hAA, hZ2 z]
      obtain ⟨D', hD'⟩ := ax_sepJ hM (memJ 0 2) 0 (by omega)
        (bandJ_memJ (Or.inl (by omega)) (Or.inl (by omega))) D (Function.update (fun _ => α₁) 2 α₁)
      have hD'spec : ∀ z : M, MemZ z D' ↔ MemZ z D ∧ MemZ z α₁ := fun z => by
        rw [hD' z]; simp [realize_memJ]
      have hD'int : ∀ ξ : M, MemZ ξ D' ↔ MemZ ξ α₁ ∧ ∀ i Z : M, MemZ i γ → PairInZ F' i Z → MemZ ξ Z := by
        intro ξ
        rw [hD'spec ξ, hD ξ]
        constructor
        · rintro ⟨⟨_, hall⟩, hξ1⟩
          refine ⟨hξ1, fun i Z hiγ hF'iZ => ?_⟩
          obtain ⟨A, hFiA, hZ⟩ := (hcap i Z).mp ((hF' i Z).mp hF'iZ).2
          exact (hZ ξ).mpr ⟨hall i A hiγ hFiA, hξ1⟩
        · rintro ⟨hξ1, hall⟩
          refine ⟨⟨hsub ξ hξ1, fun i A hiγ hFiA => ?_⟩, hξ1⟩
          obtain ⟨A₀, hA₀W, hFiA₀⟩ := hF.1 i hiγ
          have hAA₀ : A = A₀ := hF.2 i A A₀ hiγ hFiA hFiA₀
          subst hAA₀
          obtain ⟨_, Z, _, hZ⟩ := (hWspec A).mp hA₀W
          exact ((hZ ξ).mp (hall i Z hiγ ((hF' i Z).mpr ⟨hiγ, (hcap i Z).mpr ⟨A, hFiA, hZ⟩⟩))).1
      exact (hWspec D).mpr ⟨fun z hz => ((hD z).mp hz).1, D', hcomp γ F' D' hγν hF'fun hD'int, hD'spec⟩
    exact ⟨W, hWspec, (hB₂.2 W).mpr hWcomp⟩
  obtain ⟨Φ, _, hΦ⟩ := ax_graphJ hM extSpecF hStepExt B₁ v fun U hUB₁ => by
    obtain ⟨W, hWspec, _⟩ := hExtEx U hUB₁
    refine ⟨W, (hextSpec U W).mpr hWspec, fun W' hW' => ?_⟩
    exact ax_ext hM W' W fun Y => ((hextSpec U W').mp hW' Y).trans (hWspec Y).symm
  refine ⟨Φ, ⟨fun U hUB₁ => ?_, fun U W₁ W₂ _ p1 p2 => ?_⟩, fun U₁ U₂ W hU1 hU2 p1 p2 => ?_⟩
  · obtain ⟨W, hWspec, hWB₂⟩ := hExtEx U hUB₁
    exact ⟨W, hWB₂, (hΦ U W).mpr ⟨hUB₁, (hextSpec U W).mpr hWspec⟩⟩
  · have h1 := (hextSpec U W₁).mp ((hΦ U W₁).mp p1).2
    have h2 := (hextSpec U W₂).mp ((hΦ U W₂).mp p2).2
    exact ax_ext hM W₁ W₂ fun Y => (h1 Y).trans (h2 Y).symm
  · have h1 := (hextSpec U₁ W).mp ((hΦ U₁ W).mp p1).2
    have h2 := (hextSpec U₂ W).mp ((hΦ U₂ W).mp p2).2
    have hUf1 := ((hB₁.2 U₁).mp hU1).2.1
    have hUf2 := ((hB₁.2 U₂).mp hU2).2.1
    refine ax_ext hM U₁ U₂ fun A => ?_
    constructor
    · intro hAU1
      have hA1 : SubZ A α₁ := hUf1.1 A hAU1
      have hAW : MemZ A W := (h1 A).mpr ⟨fun z hz => hsub z (hA1 z hz), A, hAU1,
        fun z => ⟨fun h => ⟨h, hA1 z h⟩, fun h => h.1⟩⟩
      obtain ⟨_, Z, hZU2, hZ⟩ := (h2 A).mp hAW
      have hZA : Z = A := ax_ext hM Z A fun z => by rw [hZ z]; exact ⟨fun h => h.1, fun h => ⟨h, hA1 z h⟩⟩
      exact hZA ▸ hZU2
    · intro hAU2
      have hA1 : SubZ A α₁ := hUf2.1 A hAU2
      have hAW : MemZ A W := (h2 A).mpr ⟨fun z hz => hsub z (hA1 z hz), A, hAU2,
        fun z => ⟨fun h => ⟨h, hA1 z h⟩, fun h => h.1⟩⟩
      obtain ⟨_, Z, hZU1, hZ⟩ := (h1 A).mp hAW
      have hZA : Z = A := ax_ext hM Z A fun z => by rw [hZ z]; exact ⟨fun h => h.1, fun h => ⟨h, hA1 z h⟩⟩
      exact hZA ▸ hZU1

/-- Principal ultrafilters give an injection `X ↪ β(X)` in pure `ZF`. -/
private lemma principal_injects_beta {X B : M} (hB : IsBetaZ B X) : InjectsZ X B := by
  obtain ⟨PX, hPX⟩ := ax_pow hM X
  let prinF : SFormulaJ := allJ 20 (memJ 20 1 ⇔ (memJ 20 2 ⊓ memJ 0 20))
  have hStep : StepSafeJ prinF :=
    bandJ_allJ (bandJ_iff (bandJ_memJ (Or.inl (by omega)) (Or.inl (by omega)))
      (bandJ_inf (bandJ_memJ (Or.inl (by omega)) (Or.inl (by omega)))
        (bandJ_memJ (Or.inl (by omega)) (Or.inl (by omega)))))
  let v : ℕ → M := Function.update (fun _ => PX) 2 PX
  have hprin : ∀ x U : M, Formula.Realize prinF (Function.update (Function.update v 0 x) 1 U) ↔
      ∀ A : M, MemZ A U ↔ SubZ A X ∧ MemZ x A := fun x U => by
    simp only [prinF, realize_allJ, Formula.realize_iff, Formula.realize_inf, realize_memJ, v,
      Function.update_self,
      Function.update_of_ne (by omega : (0 : ℕ) ≠ 1),
      Function.update_of_ne (by omega : (0 : ℕ) ≠ 20),
      Function.update_of_ne (by omega : (1 : ℕ) ≠ 20),
      Function.update_of_ne (by omega : (2 : ℕ) ≠ 0),
      Function.update_of_ne (by omega : (2 : ℕ) ≠ 1),
      Function.update_of_ne (by omega : (2 : ℕ) ≠ 20)]
    exact forall_congr' fun A => iff_congr Iff.rfl (and_congr_left fun _ => hPX A)
  have hPrinEx : ∀ x : M, MemZ x X → ∃ U : M, (∀ A : M, MemZ A U ↔ SubZ A X ∧ MemZ x A) ∧ MemZ U B := by
    intro x hxX
    obtain ⟨U, hU⟩ := ax_sepJ hM (memJ 2 0) 0 (by omega)
      (bandJ_memJ (Or.inl (by omega)) (Or.inl (by omega))) PX (Function.update (fun _ => x) 2 x)
    have hUspec : ∀ A : M, MemZ A U ↔ SubZ A X ∧ MemZ x A := fun A => by
      rw [hU A, hPX A]; simp [realize_memJ]
    have hUuf : IsUltrafilterZ U X := by
      refine ⟨fun A hA => ((hUspec A).mp hA).1, fun e he h => he x ((hUspec e).mp h).2,
        (hUspec X).mpr ⟨fun _ h => h, hxX⟩,
        fun A₁ A₂ h1 h12 h2X => (hUspec A₂).mpr ⟨h2X, h12 x ((hUspec A₁).mp h1).2⟩,
        fun A₁ A₂ C h1 h2 hC => (hUspec C).mpr ⟨fun z hz => ((hUspec A₁).mp h1).1 z ((hC z).mp hz).1,
          (hC x).mpr ⟨((hUspec A₁).mp h1).2, ((hUspec A₂).mp h2).2⟩⟩,
        fun A₁ A₂ hA1 hdiff => ?_⟩
      by_cases h : MemZ x A₁
      · exact Or.inl ((hUspec A₁).mpr ⟨hA1, h⟩)
      · exact Or.inr ((hUspec A₂).mpr ⟨fun z hz => ((hdiff z).mp hz).1, (hdiff x).mpr ⟨hxX, h⟩⟩)
    exact ⟨U, hUspec, (hB U).mpr hUuf⟩
  obtain ⟨f, _, hf⟩ := ax_graphJ hM prinF hStep X v fun x hxX => by
    obtain ⟨U, hUspec, _⟩ := hPrinEx x hxX
    refine ⟨U, (hprin x U).mpr hUspec, fun U' hU' => ax_ext hM U' U fun A => ((hprin x U').mp hU' A).trans (hUspec A).symm⟩
  refine ⟨f, ⟨fun x hxX => ?_, fun x U₁ U₂ _ p1 p2 => ?_⟩, fun x₁ x₂ U hx1 _ p1 p2 => ?_⟩
  · obtain ⟨U, hUspec, hUB⟩ := hPrinEx x hxX
    exact ⟨U, hUB, (hf x U).mpr ⟨hxX, (hprin x U).mpr hUspec⟩⟩
  · exact ax_ext hM U₁ U₂ fun A =>
      ((hprin x U₁).mp ((hf x U₁).mp p1).2 A).trans ((hprin x U₂).mp ((hf x U₂).mp p2).2 A).symm
  · obtain ⟨s, hs⟩ := exists_sing hM x₁
    have hsU : MemZ s U := ((hprin x₁ U).mp ((hf x₁ U).mp p1).2 s).mpr
      ⟨fun z hz => (hs z).mp hz ▸ hx1, (hs x₁).mpr rfl⟩
    exact ((hs x₂).mp (((hprin x₂ U).mp ((hf x₂ U).mp p2).2 s).mp hsU).2).symm

/-! ### Part 3: `IsDeltaSeq` transfinite recursion, uniqueness, existence, and strict monotonicity -/

private lemma injects_of_sub {A B : M} (hsub : SubZ A B) : InjectsZ A B := by
  let idF : SFormulaJ := eqJ 0 1
  have hStep : StepSafeJ idF := bandJ_eqJ (Or.inl (by omega)) (Or.inl (by omega))
  have hid : ∀ a b : M, Formula.Realize idF (Function.update (Function.update (fun _ => A) 0 a) 1 b) ↔ a = b := by
    intro a b
    simp only [idF, realize_eqJ, Function.update_self, Function.update_of_ne (by omega : (0 : ℕ) ≠ 1)]
  obtain ⟨f, _, hf⟩ := ax_graphJ hM idF hStep A (fun _ => A) fun a _ =>
    ⟨a, (hid a a).mpr rfl, fun b hb => ((hid a b).mp hb).symm⟩
  refine ⟨f, ⟨fun a ha => ⟨a, hsub a ha, (hf a a).mpr ⟨ha, (hid a a).mpr rfl⟩⟩,
    fun a b₁ b₂ _ p1 p2 => ?_⟩, fun a₁ a₂ b _ _ p1 p2 => ?_⟩
  · exact ((hid a b₁).mp ((hf a b₁).mp p1).2).symm.trans ((hid a b₂).mp ((hf a b₂).mp p2).2)
  · exact ((hid a₁ b).mp ((hf a₁ b).mp p1).2).trans ((hid a₂ b).mp ((hf a₂ b).mp p2).2).symm

private lemma deltaStep_uniq {prev next₁ next₂ : M}
    (h1 : IsDeltaStepZ prev next₁) (h2 : IsDeltaStepZ prev next₂) : next₁ = next₂ := by
  rcases ord_trichotomy hM h1.2.1 h2.2.1 with hlt | rfl | hgt
  · exact absurd h1.2.2.1 (h2.2.2.2 next₁ hlt)
  · rfl
  · exact absurd h2.2.2.1 (h1.2.2.2 next₂ hgt)

private lemma deltaStep_gt {prev next : M} (h : IsDeltaStepZ prev next) : MemZ prev next := by
  obtain ⟨B, H, hB, hH, hHnext⟩ := h.2.2.1.1
  have hinj : InjectsZ prev B := principal_injects_beta hM hB
  have hprevH : MemZ prev H := by
    rcases ord_trichotomy hM h.1 hH.1 with hlt | heq | hgt
    · exact hlt
    · exact absurd (heq ▸ hinj) hH.2.1
    · exact absurd (injects_sub_left (h.1.1 H hgt) hinj) hH.2.1
  exact h.2.1.1 H hHnext prev hprevH

private lemma exists_deltaStep
    (hno : ∀ ν : M, IsCardZ ν → ∃ α : M, IsOrdZ α ∧ ∃ Bc : M, IsBetaCompleteZ Bc ν α ∧ ¬ IsWellOrderableZ Bc)
    {prev : M} (hprev : IsOrdZ prev) : ∃ next : M, IsDeltaStepZ prev next := by
  obtain ⟨μ, hμ⟩ := exists_hartogs hM prev
  have hprev_sub_μ : SubZ prev μ := by
    rcases ord_trichotomy hM hprev hμ.1 with hlt | heq | hgt
    · exact hμ.1.1 prev hlt
    · exact absurd (injects_of_sub hM (fun z hz => heq ▸ hz)) hμ.2.1
    · exact absurd (injects_of_sub hM (hprev.1 μ hgt)) hμ.2.1
  obtain ⟨α₁, hα₁, Bc₁, hBc₁, hnotWO₁⟩ := hno μ (hartogs_isCard hM hμ)
  obtain ⟨Bc₁', hBc₁'⟩ := exists_betaComplete hM hprev α₁
  have hnotWO₁' : ¬ IsWellOrderableZ Bc₁' := fun hWO =>
    hnotWO₁ (wellOrderable_of_injects hM (injects_of_sub hM (betaComplete_sub_of_nu_le hprev_sub_μ hBc₁' hBc₁)) hWO)
  obtain ⟨B, hB⟩ := exists_beta hM prev
  obtain ⟨H, hH⟩ := exists_hartogs hM B
  obtain ⟨sH, hsH⟩ := exists_succ hM H
  obtain ⟨α₂, hα₂, hα₁_sub, hsH_sub⟩ := ord_max hM hα₁ (ord_succ hH.1 hsH)
  obtain ⟨Bc₂, hBc₂⟩ := exists_betaComplete hM hprev α₂
  have hnotWO₂ : ¬ IsWellOrderableZ Bc₂ := fun hWO =>
    hnotWO₁' (wellOrderable_of_injects hM (betaComplete_injects_of_alpha_sub hM hα₁_sub hBc₁' hBc₂) hWO)
  have hcond₂ : IsDeltaStepCondZ prev α₂ :=
    ⟨⟨B, H, hB, hH, hsH_sub H ((hsH H).mpr (Or.inr rfl))⟩, ⟨Bc₂, hBc₂, hnotWO₂⟩⟩
  obtain ⟨sα₂, hsα₂⟩ := exists_succ hM α₂
  let condF : SFormulaJ := incl.onBoundedFormula (isDeltaStepCondF 2 0)
  have hSafeCond : SafeJ condF :=
    bandJ_of_band (band_isDeltaStepCondF (Or.inl (by omega)) (Or.inl (by omega)))
  obtain ⟨S, hS⟩ := ax_sepJ hM condF 0 (by omega) hSafeCond sα₂ (Function.update (fun _ => prev) 2 prev)
  have hSspec : ∀ α : M, MemZ α S ↔ MemZ α sα₂ ∧ IsDeltaStepCondZ prev α := fun α => by
    rw [hS α]; refine and_congr_right fun _ => ?_
    simp [condF, realize_onBoundedFormula_formula,
      r_isDeltaStepCondF (prev := 2) (α := 0) _ (Or.inl (by omega)) (Or.inl (by omega))]
  obtain ⟨next, hnextS, hmin⟩ := ax_found hM S
    ⟨α₂, (hSspec α₂).mpr ⟨(hsα₂ α₂).mpr (Or.inr rfl), hcond₂⟩⟩
  obtain ⟨hnext_sα₂, hnext_cond⟩ := (hSspec next).mp hnextS
  have hsα₂Ord : IsOrdZ sα₂ := ord_succ hα₂ hsα₂
  refine ⟨next, hprev, ord_mem hsα₂Ord hnext_sα₂, hnext_cond, fun α hαnext hαcond => ?_⟩
  exact hmin α hαnext ((hSspec α).mpr ⟨hsα₂Ord.1 next hnext_sα₂ α hαnext, hαcond⟩)

private lemma deltaSeq_agree {s₁ s₂ θ₁ θ₂ a₁ a₂ : M}
    (h1 : IsDeltaSeqZ s₁ θ₁) (h2 : IsDeltaSeqZ s₂ θ₂)
    (ha₁ : IsSuccZ a₁ θ₁) (ha₂ : IsSuccZ a₂ θ₂) :
    ∀ ξ y₁ y₂ : M, MemZ ξ a₁ → MemZ ξ a₂ → PairInZ s₁ ξ y₁ → PairInZ s₂ ξ y₂ → y₁ = y₂ := by
  obtain ⟨a₁', ha₁', h1dom, h1tot, h1uniq, h1zero, h1succ, h1lim⟩ := h1.2
  rcases succ_uniq hM ha₁ ha₁' with rfl
  obtain ⟨a₂', ha₂', h2dom, h2tot, h2uniq, h2zero, h2succ, h2lim⟩ := h2.2
  rcases succ_uniq hM ha₂ ha₂' with rfl
  let diffF : SFormulaJ := memJ 0 4 ⊓ exJ 20 (exJ 21
    (incl.onBoundedFormula (pairIn 2 0 20) ⊓ incl.onBoundedFormula (pairIn 3 0 21) ⊓ ∼(eqJ 20 21)))
  have hSafe : SafeJ diffF :=
    bandJ_inf (bandJ_memJ (Or.inl (by omega)) (Or.inl (by omega)))
      (bandJ_exJ (bandJ_exJ (bandJ_inf (bandJ_inf
        (bandJ_of_band (band_pairIn (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega))))
        (bandJ_of_band (band_pairIn (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega)))))
        (bandJ_not (bandJ_eqJ (Or.inl (by omega)) (Or.inl (by omega)))))))
  let v : ℕ → M := Function.update (Function.update (Function.update (fun _ => a₁) 2 s₁) 3 s₂) 4 a₂
  obtain ⟨X, hX⟩ := ax_sepJ hM diffF 0 (by omega) hSafe a₁ v
  have hXspec : ∀ ξ : M, MemZ ξ X ↔
      MemZ ξ a₁ ∧ MemZ ξ a₂ ∧ ∃ y₁ y₂ : M, PairInZ s₁ ξ y₁ ∧ PairInZ s₂ ξ y₂ ∧ y₁ ≠ y₂ := fun ξ => by
    rw [hX ξ]
    simp only [diffF, realize_exJ, Formula.realize_inf, Formula.realize_not, realize_memJ, realize_eqJ,
      realize_onBoundedFormula_formula,
      r_pairIn (f := 2) (a := 0) (b := 20) _ (by omega)
        ⟨by omega, by omega, by omega, by omega⟩ ⟨by omega, by omega, by omega⟩,
      r_pairIn (f := 3) (a := 0) (b := 21) _ (by omega)
        ⟨by omega, by omega, by omega, by omega⟩ ⟨by omega, by omega, by omega⟩, v]
    simp [and_assoc]
  intro ξ y₁ y₂ hξ1 hξ2 p1 p2
  by_contra hne
  obtain ⟨m, hmX, hmin⟩ := ax_found hM X ⟨ξ, (hXspec ξ).mpr ⟨hξ1, hξ2, y₁, y₂, p1, p2, hne⟩⟩
  obtain ⟨hm1, hm2, u₁, u₂, hu1, hu2, hune⟩ := (hXspec m).mp hmX
  have ha₁Ord : IsOrdZ a₁ := ord_succ h1.1 ha₁
  have ha₂Ord : IsOrdZ a₂ := ord_succ h2.1 ha₂
  have hmOrd : IsOrdZ m := ord_mem ha₁Ord hm1
  rcases ord_zero_or_succ_or_lim hM hmOrd with hemp | ⟨α, _, hs⟩ | hlim
  · exact hune (emp_uniq hM (h1zero m u₁ hemp hu1) (h2zero m u₂ hemp hu2))
  · have hαm : MemZ α m := (hs α).mpr (Or.inr rfl)
    have hα1 : MemZ α a₁ := ha₁Ord.1 m hm1 α hαm
    have hα2 : MemZ α a₂ := ha₂Ord.1 m hm2 α hαm
    obtain ⟨v₁, hv1, _⟩ := h1tot α hα1
    obtain ⟨v₂, hv2, _⟩ := h2tot α hα2
    have hveq : v₁ = v₂ := by
      by_contra hvne
      exact hmin α hαm ((hXspec α).mpr ⟨hα1, hα2, v₁, v₂, hv1, hv2, hvne⟩)
    have hs1 : IsDeltaStepZ v₁ u₁ := h1succ α m v₁ u₁ hm1 hs hv1 hu1
    have hs2 : IsDeltaStepZ v₁ u₂ := h2succ α m v₁ u₂ hm2 hs (hveq ▸ hv2) hu2
    exact hune (deltaStep_uniq hM hs1 hs2)
  · refine hune (ax_ext hM u₁ u₂ fun z => ?_)
    rw [h1lim m u₁ hm1 hlim hu1 z, h2lim m u₂ hm2 hlim hu2 z]
    constructor
    · rintro ⟨β, v₁, hβm, hp1, hzv1⟩
      have hβ1 : MemZ β a₁ := ha₁Ord.1 m hm1 β hβm
      have hβ2 : MemZ β a₂ := ha₂Ord.1 m hm2 β hβm
      obtain ⟨v₂, hp2, _⟩ := h2tot β hβ2
      have hveq : v₁ = v₂ := by
        by_contra hvne
        exact hmin β hβm ((hXspec β).mpr ⟨hβ1, hβ2, v₁, v₂, hp1, hp2, hvne⟩)
      exact ⟨β, v₂, hβm, hp2, hveq ▸ hzv1⟩
    · rintro ⟨β, v₂, hβm, hp2, hzv2⟩
      have hβ1 : MemZ β a₁ := ha₁Ord.1 m hm1 β hβm
      have hβ2 : MemZ β a₂ := ha₂Ord.1 m hm2 β hβm
      obtain ⟨v₁, hp1, _⟩ := h1tot β hβ1
      have hveq : v₁ = v₂ := by
        by_contra hvne
        exact hmin β hβm ((hXspec β).mpr ⟨hβ1, hβ2, v₁, v₂, hp1, hp2, hvne⟩)
      exact ⟨β, v₁, hβm, hp1, hveq.symm ▸ hzv2⟩

private lemma deltaSeq_uniq {s₁ s₂ θ : M} (h1 : IsDeltaSeqZ s₁ θ) (h2 : IsDeltaSeqZ s₂ θ) :
    s₁ = s₂ := by
  obtain ⟨a, ha, h1dom, h1tot, _, _, _, _⟩ := h1.2
  obtain ⟨a₂, ha₂, h2dom, h2tot, _, _, _, _⟩ := h2.2
  rcases succ_uniq hM ha ha₂ with rfl
  refine ax_ext hM s₁ s₂ fun p => ⟨fun hp1 => ?_, fun hp2 => ?_⟩
  · obtain ⟨ξ, y₁, hξa, hp⟩ := h1dom p hp1
    obtain ⟨y₂, hp2y, _⟩ := h2tot ξ hξa
    have hy : y₁ = y₂ := deltaSeq_agree hM h1 h2 ha ha ξ y₁ y₂ hξa hξa ⟨p, hp, hp1⟩ hp2y
    obtain ⟨p', hp', hp's2⟩ := hy ▸ hp2y
    exact kpair_uniq hM hp hp' ▸ hp's2
  · obtain ⟨ξ, y₂, hξa, hp⟩ := h2dom p hp2
    obtain ⟨y₁, hp1y, _⟩ := h1tot ξ hξa
    have hy : y₁ = y₂ := deltaSeq_agree hM h1 h2 ha ha ξ y₁ y₂ hξa hξa hp1y ⟨p, hp, hp2⟩
    obtain ⟨p', hp', hp's1⟩ := hy.symm ▸ hp1y
    exact kpair_uniq hM hp hp' ▸ hp's1

private lemma deltaSeq_ex
    (hno : ∀ ν : M, IsCardZ ν → ∃ α : M, IsOrdZ α ∧ ∃ Bc : M, IsBetaCompleteZ Bc ν α ∧ ¬ IsWellOrderableZ Bc)
    {θ : M} (hθ : IsOrdZ θ) : ∃ s : M, IsDeltaSeqZ s θ := by
  obtain ⟨a, ha⟩ := exists_succ hM θ
  let badF : SFormulaJ := ∼(exJ 20 (incl.onBoundedFormula (isDeltaSeqF 20 0)))
  have hSafeBad : SafeJ badF :=
    bandJ_not (bandJ_exJ (bandJ_of_band (band_isDeltaSeqF (Or.inl (by omega)) (Or.inl (by omega)))))
  obtain ⟨X, hX⟩ := ax_sepJ hM badF 0 (by omega) hSafeBad a (fun _ => θ)
  have hXspec : ∀ ξ : M, MemZ ξ X ↔ MemZ ξ a ∧ ¬ ∃ s : M, IsDeltaSeqZ s ξ := fun ξ => by
    rw [hX ξ]; refine and_congr_right fun _ => ?_
    simp [badF, realize_exJ, realize_onBoundedFormula_formula,
      r_isDeltaSeqF (s := 20) (θ := 0) _ (Or.inl (by omega)) (Or.inl (by omega))]
  by_contra hnoθ
  obtain ⟨m, hmX, hmin⟩ := ax_found hM X ⟨θ, (hXspec θ).mpr ⟨(ha θ).mpr (Or.inr rfl), hnoθ⟩⟩
  obtain ⟨hma, hmno⟩ := (hXspec m).mp hmX
  have haOrd : IsOrdZ a := ord_succ hθ ha
  have hmOrd : IsOrdZ m := ord_mem haOrd hma
  obtain ⟨sm, hsm⟩ := exists_succ hM m
  rcases ord_zero_or_succ_or_lim hM hmOrd with hemp | ⟨α, hαOrd, hmα⟩ | hlim
  · obtain ⟨pm, hpm⟩ := exists_kpair hM m m
    obtain ⟨s, hs⟩ := exists_sing hM pm
    have hpair : ∀ ξ y : M, PairInZ s ξ y ↔ ξ = m ∧ y = m := fun ξ y => by
      constructor
      · rintro ⟨p, hp, hps⟩; rw [(hs p).mp hps] at hp; exact kpair_inj hM hp hpm
      · rintro ⟨rfl, rfl⟩; exact ⟨pm, hpm, (hs pm).mpr rfl⟩
    refine hmno ⟨s, hmOrd, sm, hsm, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro p hps; rw [(hs p).mp hps]; exact ⟨m, m, (hsm m).mpr (Or.inr rfl), hpm⟩
    · intro ξ hξsm
      rcases (hsm ξ).mp hξsm with h | hξeq
      · exact absurd h (hemp ξ)
      · rw [hξeq]; exact ⟨m, (hpair m m).mpr ⟨rfl, rfl⟩, hmOrd⟩
    · intro ξ y₁ y₂ h1 h2; exact ((hpair ξ y₁).mp h1).2.trans ((hpair ξ y₂).mp h2).2.symm
    · intro e y _ h1; exact ((hpair e y).mp h1).2 ▸ hemp
    · intro ξ ξ' y y' hξ'sm hsucc _ _
      rcases (hsm ξ').mp hξ'sm with h | rfl
      · exact absurd h (hemp ξ')
      · exact absurd ((hsucc ξ).mpr (Or.inr rfl)) (hemp ξ)
    · intro η _ hηsm hηlim _
      rcases (hsm η).mp hηsm with h | rfl
      · exact absurd h (hemp η)
      · obtain ⟨z, hzm⟩ := hηlim.2.1; exact absurd hzm (hemp z)
  · have hαm : MemZ α m := (hmα α).mpr (Or.inr rfl)
    have hα_ex : ∃ s₀ : M, IsDeltaSeqZ s₀ α := by
      by_contra hnoα
      exact hmin α hαm ((hXspec α).mpr ⟨haOrd.1 m hma α hαm, hnoα⟩)
    obtain ⟨s₀, hs₀⟩ := hα_ex
    obtain ⟨m', hm', hs0dom, hs0tot, hs0uniq, hs0zero, hs0succ, hs0lim⟩ := hs₀.2
    rcases succ_uniq hM hmα hm' with rfl
    obtain ⟨y₀, hy0p, hy0Ord⟩ := hs0tot α hαm
    obtain ⟨y₁, hy1step⟩ := exists_deltaStep hM hno hy0Ord
    obtain ⟨pm, hpm⟩ := exists_kpair hM m y₁
    obtain ⟨spm, hspm⟩ := exists_sing hM pm
    obtain ⟨s, hs⟩ := exists_bunion hM s₀ spm
    have hs_pair : ∀ ξ y : M, PairInZ s ξ y ↔ PairInZ s₀ ξ y ∨ (ξ = m ∧ y = y₁) := fun ξ y => by
      constructor
      · rintro ⟨p, hp, hps⟩
        rcases (hs p).mp hps with hp0 | hpm'
        · exact Or.inl ⟨p, hp, hp0⟩
        · rw [(hspm p).mp hpm'] at hp; exact Or.inr (kpair_inj hM hp hpm)
      · rintro (⟨p, hp, hp0⟩ | ⟨rfl, rfl⟩)
        · exact ⟨p, hp, (hs p).mpr (Or.inl hp0)⟩
        · exact ⟨pm, hpm, (hs pm).mpr (Or.inr ((hspm pm).mpr rfl))⟩
    have hm_not_dom : ∀ y : M, ¬ PairInZ s₀ m y := fun y ⟨p, hp, hp0⟩ => by
      obtain ⟨ξ, _, hξm, hp'⟩ := hs0dom p hp0
      have hξeq : m = ξ := (kpair_inj hM hp hp').1
      exact mem_irrefl hM m (hξeq ▸ hξm)
    refine hmno ⟨s, hmOrd, sm, hsm, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro p hps
      rcases (hs p).mp hps with hp0 | hpm'
      · obtain ⟨ξ, y, hξm, hp⟩ := hs0dom p hp0
        exact ⟨ξ, y, (hsm ξ).mpr (Or.inl hξm), hp⟩
      · rw [(hspm p).mp hpm']; exact ⟨m, y₁, (hsm m).mpr (Or.inr rfl), hpm⟩
    · intro ξ hξsm
      rcases (hsm ξ).mp hξsm with hξm | hξeq
      · obtain ⟨y, hyp, hyOrd⟩ := hs0tot ξ hξm
        exact ⟨y, (hs_pair ξ y).mpr (Or.inl hyp), hyOrd⟩
      · rw [hξeq]; exact ⟨y₁, (hs_pair m y₁).mpr (Or.inr ⟨rfl, rfl⟩), hy1step.2.1⟩
    · intro ξ y₁' y₂' h1 h2
      rcases (hs_pair ξ y₁').mp h1 with h10 | ⟨hξm, hy1'⟩
      · rcases (hs_pair ξ y₂').mp h2 with h20 | ⟨hξm, _⟩
        · exact hs0uniq ξ y₁' y₂' h10 h20
        · rw [hξm] at h10; exact absurd h10 (hm_not_dom y₁')
      · rw [hξm] at h2
        rcases (hs_pair m y₂').mp h2 with h20 | ⟨_, hy2'⟩
        · exact absurd h20 (hm_not_dom y₂')
        · exact hy1'.trans hy2'.symm
    · intro e y he hy
      rcases (hs_pair e y).mp hy with h0 | ⟨hem, _⟩
      · exact hs0zero e y he h0
      · exact absurd (hem ▸ hαm) (he α)
    · intro ξ ξ' y y' hξ'sm hsucc hy hy'
      rcases (hsm ξ').mp hξ'sm with hξ'm | hξ'eq
      · have hξm : MemZ ξ m := hmOrd.1 ξ' hξ'm ξ ((hsucc ξ).mpr (Or.inr rfl))
        have hy0 : PairInZ s₀ ξ y := ((hs_pair ξ y).mp hy).resolve_right fun ⟨h, _⟩ => mem_irrefl hM m (h ▸ hξm)
        have hy'0 : PairInZ s₀ ξ' y' := ((hs_pair ξ' y').mp hy').resolve_right fun ⟨h, _⟩ => mem_irrefl hM m (h ▸ hξ'm)
        exact hs0succ ξ ξ' y y' hξ'm hsucc hy0 hy'0
      · rw [hξ'eq] at hsucc hy'
        have hξeq : ξ = α := by
          have h1 : MemZ ξ m := (hsucc ξ).mpr (Or.inr rfl)
          have h2 : MemZ α m := (hmα α).mpr (Or.inr rfl)
          rcases (hmα ξ).mp h1 with hlt | heq
          · have : MemZ α ξ ∨ α = ξ := (hsucc α).mp h2
            rcases this with h | h
            · exact absurd h (fun h' => mem_asymm hM h' hlt)
            · exact h.symm
          · exact heq
        rw [hξeq] at hy
        have hy0 : PairInZ s₀ α y := ((hs_pair α y).mp hy).resolve_right fun ⟨h, _⟩ => mem_irrefl hM m (h ▸ hαm)
        have hyeq : y = y₀ := hs0uniq α y y₀ hy0 hy0p
        have hy'eq : y' = y₁ := by
          rcases (hs_pair m y').mp hy' with h0 | ⟨_, heq⟩
          · exact absurd h0 (hm_not_dom y')
          · exact heq
        rw [hyeq, hy'eq]; exact hy1step
    · intro η y hηsm hηlim hy
      rcases (hsm η).mp hηsm with hηm | hηeq
      · have hy0 : PairInZ s₀ η y := ((hs_pair η y).mp hy).resolve_right fun ⟨h, _⟩ => mem_irrefl hM m (h ▸ hηm)
        intro z
        rw [hs0lim η y hηm hηlim hy0 z]
        constructor
        · rintro ⟨ξ, v, hξη, hp0, hzv⟩
          exact ⟨ξ, v, hξη, (hs_pair ξ v).mpr (Or.inl hp0), hzv⟩
        · rintro ⟨ξ, v, hξη, hps, hzv⟩
          have hξm : MemZ ξ m := hmOrd.1 η hηm ξ hξη
          have hp0 : PairInZ s₀ ξ v := ((hs_pair ξ v).mp hps).resolve_right fun ⟨h, _⟩ => mem_irrefl hM m (h ▸ hξm)
          exact ⟨ξ, v, hξη, hp0, hzv⟩
      · rw [hηeq] at hηlim
        obtain ⟨sα, hsα, hsαm⟩ := hηlim.2.2 α hαm
        have heq : sα = m := succ_uniq hM hsα hmα
        exact absurd (heq ▸ hsαm) (mem_irrefl hM m)
  · -- Limit stage `m`: glue unique values `δ(ξ)` over `ξ ∈ m` via `ax_graphJ` and take union!
    let valF : SFormulaJ := exJ 20 (incl.onBoundedFormula (isDeltaSeqF 20 0) ⊓
      incl.onBoundedFormula (pairIn 20 0 1))
    have hStepVal : StepSafeJ valF :=
      bandJ_exJ (bandJ_inf
        (bandJ_of_band (band_isDeltaSeqF (Or.inl (by omega)) (Or.inl (by omega))))
        (bandJ_of_band (band_pairIn (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega)))))
    have hval : ∀ ξ y : M, Formula.Realize valF (Function.update (Function.update (fun _ => m) 0 ξ) 1 y) ↔
        ∃ t : M, IsDeltaSeqZ t ξ ∧ PairInZ t ξ y := fun ξ y => by
      simp only [valF, realize_exJ, Formula.realize_inf, realize_onBoundedFormula_formula,
        r_isDeltaSeqF (s := 20) (θ := 0) _ (Or.inl (by omega)) (Or.inl (by omega)),
        r_pairIn (f := 20) (a := 0) (b := 1) _ (by omega)
          ⟨by omega, by omega, by omega, by omega⟩ ⟨by omega, by omega, by omega⟩]
      simp
    have hmUniq : ∀ ξ : M, MemZ ξ m →
        ∃ y : M, Formula.Realize valF (Function.update (Function.update (fun _ => m) 0 ξ) 1 y) ∧
          ∀ y' : M, Formula.Realize valF (Function.update (Function.update (fun _ => m) 0 ξ) 1 y') → y' = y := by
      intro ξ hξm
      have hξex : ∃ t : M, IsDeltaSeqZ t ξ := by
        by_contra hnoξ
        exact hmin ξ hξm ((hXspec ξ).mpr ⟨haOrd.1 m hma ξ hξm, hnoξ⟩)
      obtain ⟨t, ht⟩ := hξex
      obtain ⟨aξ, haξ, _, htot, _, _, _, _⟩ := ht.2
      obtain ⟨y, hyp, _⟩ := htot ξ ((haξ ξ).mpr (Or.inr rfl))
      refine ⟨y, (hval ξ y).mpr ⟨t, ht, hyp⟩, fun y' hy' => ?_⟩
      obtain ⟨t', ht', hyp'⟩ := (hval ξ y').mp hy'
      exact deltaSeq_agree hM ht' ht haξ haξ ξ y' y ((haξ ξ).mpr (Or.inr rfl)) ((haξ ξ).mpr (Or.inr rfl)) hyp' hyp
    obtain ⟨s₀, hs0_mem, hs0_pair⟩ := ax_graphJ hM valF hStepVal m (fun _ => m) hmUniq
    obtain ⟨Img, hImg⟩ := ax_repl_exactJ hM valF hStepVal m (fun _ => m) hmUniq
    obtain ⟨ym, hym⟩ := ax_union hM Img
    have hym_ord : IsOrdZ ym := by
      refine ord_union (fun y hyImg => ?_) hym
      obtain ⟨ξ, hξm, hyval⟩ := (hImg y).mp hyImg
      obtain ⟨t, ht, hyp⟩ := (hval ξ y).mp hyval
      obtain ⟨aξ, haξ, _, htot, huniq, _, _, _⟩ := ht.2
      obtain ⟨y₀, hyp₀, hy₀Ord⟩ := htot ξ ((haξ ξ).mpr (Or.inr rfl))
      exact huniq ξ y y₀ hyp hyp₀ ▸ hy₀Ord
    obtain ⟨pm, hpm⟩ := exists_kpair hM m ym
    obtain ⟨spm, hspm⟩ := exists_sing hM pm
    obtain ⟨s, hs⟩ := exists_bunion hM s₀ spm
    have hs_pair : ∀ ξ y : M, PairInZ s ξ y ↔ PairInZ s₀ ξ y ∨ (ξ = m ∧ y = ym) := fun ξ y => by
      constructor
      · rintro ⟨p, hp, hps⟩
        rcases (hs p).mp hps with hp0 | hpm'
        · exact Or.inl ⟨p, hp, hp0⟩
        · rw [(hspm p).mp hpm'] at hp; exact Or.inr (kpair_inj hM hp hpm)
      · rintro (⟨p, hp, hp0⟩ | ⟨rfl, rfl⟩)
        · exact ⟨p, hp, (hs p).mpr (Or.inl hp0)⟩
        · exact ⟨pm, hpm, (hs pm).mpr (Or.inr ((hspm pm).mpr rfl))⟩
    have hm_not_s0 : ∀ y : M, ¬ PairInZ s₀ m y := fun y hp0 =>
      mem_irrefl hM m ((hs0_pair m y).mp hp0).1
    have hs0_from_t : ∀ ξ t : M, MemZ ξ m → IsDeltaSeqZ t ξ →
        ∀ β y : M, MemZ β ξ → (PairInZ t β y ↔ PairInZ s₀ β y) := by
      intro ξ t hξm ht β y hβξ
      have hβm : MemZ β m := hmOrd.1 ξ hξm β hβξ
      obtain ⟨aξ, haξ, _, _, _, _, _, _⟩ := ht.2
      constructor
      · intro hp
        obtain ⟨y₀, hy0, huniq⟩ := hmUniq β hβm
        obtain ⟨t', ht', hp'⟩ := (hval β y₀).mp hy0
        obtain ⟨aβ, haβ, _, _, _, _, _, _⟩ := ht'.2
        have hy_eq : y = y₀ := deltaSeq_agree hM ht ht' haξ haβ β y y₀ ((haξ β).mpr (Or.inl hβξ))
          ((haβ β).mpr (Or.inr rfl)) hp hp'
        exact (hs0_pair β y).mpr ⟨hβm, hy_eq ▸ hy0⟩
      · intro hp0
        obtain ⟨_, hyval⟩ := (hs0_pair β y).mp hp0
        obtain ⟨t', ht', hp'⟩ := (hval β y).mp hyval
        obtain ⟨aβ, haβ, _, _, _, _, _, _⟩ := ht'.2
        obtain ⟨y₀, hp0', _⟩ := ht.2.choose_spec.2.2.1 β ((ht.2.choose_spec.1 β).mpr (Or.inl hβξ))
        have hy_eq : y = y₀ := deltaSeq_agree hM ht' ht haβ ht.2.choose_spec.1 β y y₀
          ((haβ β).mpr (Or.inr rfl)) ((ht.2.choose_spec.1 β).mpr (Or.inl hβξ)) hp' hp0'
        exact hy_eq ▸ hp0'
    refine hmno ⟨s, hmOrd, sm, hsm, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro p hps
      rcases (hs p).mp hps with hp0 | hpm'
      · obtain ⟨ξ, y, hξm, hp, _⟩ := (hs0_mem p).mp hp0
        exact ⟨ξ, y, (hsm ξ).mpr (Or.inl hξm), hp⟩
      · rw [(hspm p).mp hpm']; exact ⟨m, ym, (hsm m).mpr (Or.inr rfl), hpm⟩
    · intro ξ hξsm
      rcases (hsm ξ).mp hξsm with hξm | hξeq
      · obtain ⟨y, hyval, _⟩ := hmUniq ξ hξm
        obtain ⟨t, ht, hyp⟩ := (hval ξ y).mp hyval
        obtain ⟨aξ, haξ, _, htot, huniq, _, _, _⟩ := ht.2
        obtain ⟨y₀, hyp₀, hy₀Ord⟩ := htot ξ ((haξ ξ).mpr (Or.inr rfl))
        exact ⟨y, (hs_pair ξ y).mpr (Or.inl ((hs0_pair ξ y).mpr ⟨hξm, hyval⟩)),
          huniq ξ y y₀ hyp hyp₀ ▸ hy₀Ord⟩
      · rw [hξeq]; exact ⟨ym, (hs_pair m ym).mpr (Or.inr ⟨rfl, rfl⟩), hym_ord⟩
    · intro ξ y₁ y₂ h1 h2
      rcases (hs_pair ξ y₁).mp h1 with h10 | ⟨hξm, hy1'⟩
      · rcases (hs_pair ξ y₂).mp h2 with h20 | ⟨hξm, _⟩
        · obtain ⟨hξm, hv1⟩ := (hs0_pair ξ y₁).mp h10
          obtain ⟨_, hv2⟩ := (hs0_pair ξ y₂).mp h20
          obtain ⟨_, _, huniq⟩ := hmUniq ξ hξm
          exact (huniq y₁ hv1).trans (huniq y₂ hv2).symm
        · rw [hξm] at h10; exact absurd h10 (hm_not_s0 y₁)
      · rw [hξm] at h2
        rcases (hs_pair m y₂).mp h2 with h20 | ⟨_, hy2'⟩
        · exact absurd h20 (hm_not_s0 y₂)
        · exact hy1'.trans hy2'.symm
    · intro e y he hy
      rcases (hs_pair e y).mp hy with h0 | ⟨hem, _⟩
      · obtain ⟨hem, hyval⟩ := (hs0_pair e y).mp h0
        obtain ⟨t, ht, hyp⟩ := (hval e y).mp hyval
        exact ht.2.choose_spec.2.2.2.2.1 e y he hyp
      · obtain ⟨z, hzm⟩ := hlim.2.1; exact absurd (hem ▸ hzm) (he z)
    · intro ξ ξ' y y' hξ'sm hsucc hy hy'
      rcases (hsm ξ').mp hξ'sm with hξ'm | hξ'eq
      · have hξm : MemZ ξ m := hmOrd.1 ξ' hξ'm ξ ((hsucc ξ).mpr (Or.inr rfl))
        have hy0 : PairInZ s₀ ξ y := ((hs_pair ξ y).mp hy).resolve_right fun ⟨h, _⟩ => mem_irrefl hM m (h ▸ hξm)
        have hy'0 : PairInZ s₀ ξ' y' := ((hs_pair ξ' y').mp hy').resolve_right fun ⟨h, _⟩ => mem_irrefl hM m (h ▸ hξ'm)
        obtain ⟨_, hy'val⟩ := (hs0_pair ξ' y').mp hy'0
        obtain ⟨t, ht, hp'⟩ := (hval ξ' y').mp hy'val
        have hp : PairInZ t ξ y := (hs0_from_t ξ' t hξ'm ht ξ y ((hsucc ξ).mpr (Or.inr rfl))).mpr hy0
        obtain ⟨a', ha', _, _, _, _, htsucc, _⟩ := ht.2
        exact htsucc ξ ξ' y y' ((ha' ξ').mpr (Or.inr rfl)) hsucc hp hp'
      · rw [hξ'eq] at hsucc
        have hξm : MemZ ξ m := (hsucc ξ).mpr (Or.inr rfl)
        obtain ⟨sξ, hsξ, hsξm⟩ := hlim.2.2 ξ hξm
        exact absurd (succ_uniq hM hsξ hsucc ▸ hsξm) (mem_irrefl hM m)
    · intro η y hηsm hηlim hy z
      rcases (hsm η).mp hηsm with hηm | hηeq
      · have hy0 : PairInZ s₀ η y := ((hs_pair η y).mp hy).resolve_right fun ⟨h, _⟩ => mem_irrefl hM m (h ▸ hηm)
        obtain ⟨_, hyval⟩ := (hs0_pair η y).mp hy0
        obtain ⟨t, ht, hpt⟩ := (hval η y).mp hyval
        obtain ⟨aη, haη, _, _, _, _, _, htlim⟩ := ht.2
        rw [htlim η y ((haη η).mpr (Or.inr rfl)) hηlim hpt z]
        constructor
        · rintro ⟨ξ, v, hξη, hptξ, hzv⟩
          exact ⟨ξ, v, hξη, (hs_pair ξ v).mpr (Or.inl ((hs0_from_t η t hηm ht ξ v hξη).mp hptξ)), hzv⟩
        · rintro ⟨ξ, v, hξη, hpsξ, hzv⟩
          have hξm : MemZ ξ m := hmOrd.1 η hηm ξ hξη
          have hp0 : PairInZ s₀ ξ v := ((hs_pair ξ v).mp hpsξ).resolve_right fun ⟨h, _⟩ => mem_irrefl hM m (h ▸ hξm)
          exact ⟨ξ, v, hξη, (hs0_from_t η t hηm ht ξ v hξη).mpr hp0, hzv⟩
      · rw [hηeq] at hy
        have hyeq : y = ym := ((hs_pair m y).mp hy).resolve_left (hm_not_s0 y) |>.2
        rw [hyeq, hηeq, hym z]
        constructor
        · rintro ⟨v, hvImg, hzv⟩
          obtain ⟨ξ, hξm, hvval⟩ := (hImg v).mp hvImg
          exact ⟨ξ, v, hξm, (hs_pair ξ v).mpr (Or.inl ((hs0_pair ξ v).mpr ⟨hξm, hvval⟩)), hzv⟩
        · rintro ⟨ξ, v, hξm, hps, hzv⟩
          have hp0 : PairInZ s₀ ξ v := ((hs_pair ξ v).mp hps).resolve_right fun ⟨h, _⟩ => mem_irrefl hM m (h ▸ hξm)
          exact ⟨v, (hImg v).mpr ⟨ξ, hξm, ((hs0_pair ξ v).mp hp0).2⟩, hzv⟩

private lemma deltaSeq_mono {s θ a : M} (hs : IsDeltaSeqZ s θ) (ha : IsSuccZ a θ) :
    ∀ ξ₁ ξ₂ y₁ y₂ : M, MemZ ξ₂ a → MemZ ξ₁ ξ₂ → PairInZ s ξ₁ y₁ → PairInZ s ξ₂ y₂ →
      MemZ y₁ y₂ := by
  obtain ⟨a', ha', _, htot, huniq, _, hsucc, hlim⟩ := hs.2
  rcases succ_uniq hM ha ha' with rfl
  have haOrd : IsOrdZ a := ord_succ hs.1 ha
  let badF : SFormulaJ := exJ 20 (exJ 21 (exJ 22
    (memJ 20 0 ⊓ incl.onBoundedFormula (pairIn 2 20 21) ⊓
      incl.onBoundedFormula (pairIn 2 0 22) ⊓ ∼(memJ 21 22))))
  have hSafeBad : SafeJ badF :=
    bandJ_exJ (bandJ_exJ (bandJ_exJ (bandJ_inf (bandJ_inf (bandJ_inf
      (bandJ_memJ (Or.inl (by omega)) (Or.inl (by omega)))
      (bandJ_of_band (band_pairIn (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega)))))
      (bandJ_of_band (band_pairIn (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega)))))
      (bandJ_not (bandJ_memJ (Or.inl (by omega)) (Or.inl (by omega)))))))
  obtain ⟨X, hX⟩ := ax_sepJ hM badF 0 (by omega) hSafeBad a (Function.update (fun _ => s) 2 s)
  have hXspec : ∀ ξ₂ : M, MemZ ξ₂ X ↔
      MemZ ξ₂ a ∧ ∃ ξ₁ y₁ y₂ : M, MemZ ξ₁ ξ₂ ∧ PairInZ s ξ₁ y₁ ∧ PairInZ s ξ₂ y₂ ∧ ¬ MemZ y₁ y₂ := fun ξ₂ => by
    rw [hX ξ₂]; refine and_congr_right fun _ => ?_
    simp only [badF, realize_exJ, Formula.realize_inf, Formula.realize_not, realize_memJ,
      realize_onBoundedFormula_formula,
      r_pairIn (f := 2) (a := 20) (b := 21) _ (by omega)
        ⟨by omega, by omega, by omega, by omega⟩ ⟨by omega, by omega, by omega⟩,
      r_pairIn (f := 2) (a := 0) (b := 22) _ (by omega)
        ⟨by omega, by omega, by omega, by omega⟩ ⟨by omega, by omega, by omega⟩]
    simp [and_assoc]
  intro ξ₁ ξ₂ y₁ y₂ hξ2a h12 p1 p2
  by_contra hnot
  obtain ⟨m, hmX, hmin⟩ := ax_found hM X ⟨ξ₂, (hXspec ξ₂).mpr ⟨hξ2a, ξ₁, y₁, y₂, h12, p1, p2, hnot⟩⟩
  obtain ⟨hma, β, u₁, u₂, hβm, hu1, hu2, hnotu⟩ := (hXspec m).mp hmX
  have hmOrd : IsOrdZ m := ord_mem haOrd hma
  rcases ord_zero_or_succ_or_lim hM hmOrd with hemp | ⟨α, _, hmα⟩ | hmlim
  · exact absurd hβm (hemp β)
  · have hαm : MemZ α m := (hmα α).mpr (Or.inr rfl)
    have hαa : MemZ α a := haOrd.1 m hma α hαm
    obtain ⟨vα, hvα, _⟩ := htot α hαa
    have hstep : IsDeltaStepZ vα u₂ := hsucc α m vα u₂ hma hmα hvα hu2
    have hvα_lt : MemZ vα u₂ := deltaStep_gt hM hstep
    rcases (hmα β).mp hβm with hβα | hβαeq
    · have hu1_lt_vα : MemZ u₁ vα := by
        by_contra hno'
        exact hmin α hαm ((hXspec α).mpr ⟨hαa, β, u₁, vα, hβα, hu1, hvα, hno'⟩)
      exact hnotu (hstep.2.1.1 vα hvα_lt u₁ hu1_lt_vα)
    · rw [hβαeq] at hu1
      exact hnotu (huniq α u₁ vα hu1 hvα ▸ hvα_lt)
  · obtain ⟨sβ, hsβ, hsβm⟩ := hmlim.2.2 β hβm
    have hsβa : MemZ sβ a := haOrd.1 m hma sβ hsβm
    obtain ⟨vsβ, hvsβ, _⟩ := htot sβ hsβa
    have hu1_lt : MemZ u₁ vsβ := by
      by_contra hno'
      exact hmin sβ hsβm ((hXspec sβ).mpr ⟨hsβa, β, u₁, vsβ, (hsβ β).mpr (Or.inr rfl), hu1, hvsβ, hno'⟩)
    exact hnotu ((hlim m u₂ hma hmlim hu2 u₁).mpr ⟨sβ, vsβ, hsβm, hvsβ, hu1_lt⟩)

/-! ### Part 4: Derived ultrafilter surjection `β_{δ_κ}(δ_{κ+1}) ⊆ ran(D)` and Goldberg Lemma 2.1 -/

private lemma j_inter {A B C : M}
    (hC : ∀ z : M, MemZ z C ↔ MemZ z A ∧ MemZ z B) :
    ∀ z : M, MemZ z (jApp C) ↔ MemZ z (jApp A) ∧ MemZ z (jApp B) := by
  let interF : SFormula := all 20 (mem 20 2 ⇔ (mem 20 0 ⊓ mem 20 1))
  let v : ℕ → M := Function.update (Function.update (fun _ => C) 0 A) 1 B
  have h := (ax_elem hM interF v).mp
  simp only [interF, realize_all, Formula.realize_iff, Formula.realize_inf, realize_mem,
    Function.comp_apply, Function.update_self,
    Function.update_of_ne (by omega : (0 : ℕ) ≠ 20),
    Function.update_of_ne (by omega : (1 : ℕ) ≠ 20),
    Function.update_of_ne (by omega : (2 : ℕ) ≠ 20),
    Function.update_of_ne (by omega : (0 : ℕ) ≠ 1),
    Function.update_of_ne (by omega : (2 : ℕ) ≠ 0),
    Function.update_of_ne (by omega : (2 : ℕ) ≠ 1), v] at h
  exact h hC

private lemma j_diff {X A B : M}
    (hB : ∀ z : M, MemZ z B ↔ MemZ z X ∧ ¬ MemZ z A) :
    ∀ z : M, MemZ z (jApp B) ↔ MemZ z (jApp X) ∧ ¬ MemZ z (jApp A) := by
  let diffF : SFormula := all 20 (mem 20 1 ⇔ (mem 20 2 ⊓ ∼(mem 20 0)))
  let v : ℕ → M := Function.update (Function.update (fun _ => X) 0 A) 1 B
  have h := (ax_elem hM diffF v).mp
  simp only [diffF, realize_all, Formula.realize_iff, Formula.realize_inf, Formula.realize_not,
    realize_mem, Function.comp_apply, Function.update_self,
    Function.update_of_ne (by omega : (0 : ℕ) ≠ 20),
    Function.update_of_ne (by omega : (1 : ℕ) ≠ 20),
    Function.update_of_ne (by omega : (2 : ℕ) ≠ 20),
    Function.update_of_ne (by omega : (0 : ℕ) ≠ 1),
    Function.update_of_ne (by omega : (2 : ℕ) ≠ 0),
    Function.update_of_ne (by omega : (2 : ℕ) ≠ 1), v] at h
  exact h hB

private lemma main_beta_wellorderable [Nonempty M] :
    ∃ ν₀ : M, IsCardZ ν₀ ∧
      ∀ α : M, IsOrdZ α → ∃ B : M, IsBetaCompleteZ B ν₀ α ∧ IsWellOrderableZ B := by
  by_contra hcon
  have hno : ∀ ν : M, IsCardZ ν → ∃ α : M, IsOrdZ α ∧ ∃ Bc : M, IsBetaCompleteZ Bc ν α ∧ ¬ IsWellOrderableZ Bc := by
    intro ν hν
    have hnot : ¬ ∀ α : M, IsOrdZ α → ∃ B : M, IsBetaCompleteZ B ν α ∧ IsWellOrderableZ B :=
      fun h => hcon ⟨ν, hν, h⟩
    push Not at hnot
    obtain ⟨α, hα, hnoWO⟩ := hnot
    obtain ⟨Bc, hBc⟩ := exists_betaComplete hM hν.1 α
    exact ⟨α, hα, Bc, hBc, hnoWO Bc hBc⟩
  -- Step 1: Extract `κ = crit(j)` and `κ < κ+1 < κ+2 < j(κ)` from Camp 3a!
  obtain ⟨w, _, κ, _, hcs, hκ_lt_jκ, _, _, _, _, _, _, _⟩ :=
    KunenZF.reinhardt_critical_seq_measurable hM
  have hw : IsOmegaZ w := hcs.1
  have hκ : IsCritPointJ κ := hcs.2.1
  have hκOrd : IsOrdZ κ := hκ.1
  have hκLim : IsLimOrdZ κ := crit_limOrd hM hw hκ
  have hjκOrd : IsOrdZ (jApp κ) := (j_ord hM κ).mp hκOrd
  have hjκLim : IsLimOrdZ (jApp κ) := (j_limOrd hM κ).mp hκLim
  obtain ⟨κ1, hκ1⟩ := exists_succ hM κ
  obtain ⟨κ2, hκ2⟩ := exists_succ hM κ1
  have hκ1Ord : IsOrdZ κ1 := ord_succ hκOrd hκ1
  have hκ2Ord : IsOrdZ κ2 := ord_succ hκ1Ord hκ2
  have hκ1_lt_jκ : MemZ κ1 (jApp κ) := by
    obtain ⟨s', hs', hs'lt⟩ := hjκLim.2.2 κ hκ_lt_jκ
    exact succ_uniq hM hκ1 hs' ▸ hs'lt
  have hκ2_lt_jκ : MemZ κ2 (jApp κ) := by
    obtain ⟨s', hs', hs'lt⟩ := hjκLim.2.2 κ1 hκ1_lt_jκ
    exact succ_uniq hM hκ2 hs' ▸ hs'lt
  -- Step 2: Build `s₁ = ⟨δ_ξ | ξ ≤ κ+1⟩`, `s = j(s₁) = ⟨δ_ξ | ξ ≤ j(κ)+1⟩`, and extract `H₁ < j(δ_κ)`.
  obtain ⟨s₁, hs₁⟩ := deltaSeq_ex hM hno hκ1Ord
  have hs : IsDeltaSeqZ (jApp s₁) (jApp κ1) := (j_deltaSeq hM s₁ κ1).mp hs₁
  let s := jApp s₁
  have hjκ1 : IsSuccZ (jApp κ1) (jApp κ) := j_succ hM hκ1
  obtain ⟨ajκ1, hajκ1⟩ := exists_succ hM (jApp κ1)
  have hajκ1Ord : IsOrdZ ajκ1 := ord_succ (ord_succ hjκOrd hjκ1) hajκ1
  have hjκ_mem : MemZ (jApp κ) ajκ1 := (hajκ1 (jApp κ)).mpr (Or.inl ((hjκ1 (jApp κ)).mpr (Or.inr rfl)))
  have hjκ1_mem : MemZ (jApp κ1) ajκ1 := (hajκ1 (jApp κ1)).mpr (Or.inr rfl)
  have hκ2_mem : MemZ κ2 ajκ1 := hajκ1Ord.1 (jApp κ) hjκ_mem κ2 hκ2_lt_jκ
  have hκ1_mem : MemZ κ1 ajκ1 := hajκ1Ord.1 (jApp κ) hjκ_mem κ1 hκ1_lt_jκ
  have hκ_mem : MemZ κ ajκ1 := hajκ1Ord.1 (jApp κ) hjκ_mem κ hκ_lt_jκ
  obtain ⟨a', ha', _, hstot, hsuniq, _, hssucc, _⟩ := hs.2
  rcases succ_uniq hM hajκ1 ha' with rfl
  obtain ⟨δκ, hδκ_p, hδκOrd⟩ := hstot κ hκ_mem
  obtain ⟨δκ1, hδκ1_p, hδκ1Ord⟩ := hstot κ1 hκ1_mem
  obtain ⟨δκ2, hδκ2_p, _⟩ := hstot κ2 hκ2_mem
  obtain ⟨δjκ, hδjκ_p, hδjκOrd⟩ := hstot (jApp κ) hjκ_mem
  obtain ⟨δjκ1, hδjκ1_p, _⟩ := hstot (jApp κ1) hjκ1_mem
  -- Relate `s₁` and `s = j(s₁)` on `κ` and `κ1`, giving `j(δ_κ) = δ_{j(κ)}` and `j(δ_{κ+1}) = δ_{j(κ)+1}`!
  obtain ⟨a1, ha1, _, hs1tot, _, _, _, _⟩ := hs₁.2
  have hκ_a1 : MemZ κ a1 := (ha1 κ).mpr (Or.inl ((hκ1 κ).mpr (Or.inr rfl)))
  have hκ1_a1 : MemZ κ1 a1 := (ha1 κ1).mpr (Or.inr rfl)
  obtain ⟨δκ', hδκ'_p, _⟩ := hs1tot κ hκ_a1
  obtain ⟨δκ1', hδκ1'_p, _⟩ := hs1tot κ1 hκ1_a1
  have hδκ_eq : δκ' = δκ := deltaSeq_agree hM hs₁ hs ha1 hajκ1 κ δκ' δκ hκ_a1 hκ_mem hδκ'_p hδκ_p
  have hδκ1_eq : δκ1' = δκ1 := deltaSeq_agree hM hs₁ hs ha1 hajκ1 κ1 δκ1' δκ1 hκ1_a1 hκ1_mem hδκ1'_p hδκ1_p
  have hjδκ_eq : jApp δκ = δjκ :=
    hsuniq (jApp κ) (jApp δκ) δjκ ((j_pairIn hM s₁ κ δκ).mp (hδκ_eq ▸ hδκ'_p)) hδjκ_p
  have hjδκ1_eq : jApp δκ1 = δjκ1 :=
    hsuniq (jApp κ1) (jApp δκ1) δjκ1 ((j_pairIn hM s₁ κ1 δκ1).mp (hδκ1_eq ▸ hδκ1'_p)) hδjκ1_p
  -- Extract `H₁ = ℵ(β(δ_{κ+1})) < δ_{κ+2} < j(δ_κ)` and `¬ IsWellOrderableZ Bc` for `Bc = β_{δ_κ}(δ_{κ+1})`.
  have hstep1 : IsDeltaStepZ δκ δκ1 := hssucc κ κ1 δκ δκ1 hκ1_mem hκ1 hδκ_p hδκ1_p
  have hstep2 : IsDeltaStepZ δκ1 δκ2 := hssucc κ1 κ2 δκ1 δκ2 hκ2_mem hκ2 hδκ1_p hδκ2_p
  obtain ⟨B₁, H₁, hB₁, hH₁, hH₁_lt_δκ2⟩ := hstep2.2.2.1.1
  obtain ⟨Bc, hBc, hnotWO_Bc⟩ := hstep1.2.2.1.2
  have hδκ2_lt_jδκ : MemZ δκ2 (jApp δκ) :=
    hjδκ_eq.symm ▸ deltaSeq_mono hM hs hajκ1 κ2 (jApp κ) δκ2 δjκ hjκ_mem hκ2_lt_jκ hδκ2_p hδjκ_p
  have hH₁_lt_jδκ : MemZ H₁ (jApp δκ) := (hjδκ_eq.symm ▸ hδjκOrd).1 δκ2 hδκ2_lt_jδκ H₁ hH₁_lt_δκ2
  -- Step 3: Build derived ultrafilter map `D : j(δ_{κ+1}) → B₁`, `D(γ) = {A ∈ 𝒫(δ_{κ+1}) | γ ∈ j(A)}`.
  obtain ⟨P, hP⟩ := ax_pow hM δκ1
  let derSpecF : SFormulaJ :=
    allJ 20 (memJ 20 1 ⇔ (memJ 20 2 ⊓
      Relations.formula₂ (L := setLangJ) (SetRel.mem : setLangJ.Relations 2) (Term.var 0) (jTerm 20)))
  have hStepDer : StepSafeJ derSpecF :=
    bandJ_allJ (bandJ_iff (bandJ_memJ (Or.inl (by omega)) (Or.inl (by omega)))
      (bandJ_inf (bandJ_memJ (Or.inl (by omega)) (Or.inl (by omega)))
        (bandJ_varMemJ (Or.inl (by omega)) (Or.inl (by omega)))))
  let vP : ℕ → M := Function.update (fun _ => P) 2 P
  have hderSpec : ∀ γ u : M, Formula.Realize derSpecF (Function.update (Function.update vP 0 γ) 1 u) ↔
      ∀ A : M, MemZ A u ↔ SubZ A δκ1 ∧ MemZ γ (jApp A) := fun γ u => by
    simp only [derSpecF, realize_allJ, Formula.realize_iff, Formula.realize_inf, realize_memJ,
      realize_varMemJ, vP, Function.update_self,
      Function.update_of_ne (by omega : (0 : ℕ) ≠ 1),
      Function.update_of_ne (by omega : (0 : ℕ) ≠ 20),
      Function.update_of_ne (by omega : (1 : ℕ) ≠ 20),
      Function.update_of_ne (by omega : (2 : ℕ) ≠ 0),
      Function.update_of_ne (by omega : (2 : ℕ) ≠ 1),
      Function.update_of_ne (by omega : (2 : ℕ) ≠ 20)]
    exact forall_congr' fun A => iff_congr Iff.rfl (and_congr_left fun _ => hP A)
  have hDerEx : ∀ γ : M, MemZ γ (jApp δκ1) →
      ∃ u : M, (∀ A : M, MemZ A u ↔ SubZ A δκ1 ∧ MemZ γ (jApp A)) ∧ MemZ u B₁ := by
    intro γ hγ
    let memDerF : SFormulaJ :=
      Relations.formula₂ (L := setLangJ) (SetRel.mem : setLangJ.Relations 2) (Term.var 2) (jTerm 0)
    have hSafeMD : SafeJ memDerF := bandJ_varMemJ (Or.inl (by omega)) (Or.inl (by omega))
    obtain ⟨u, hu⟩ := ax_sepJ hM memDerF 0 (by omega) hSafeMD P (Function.update (fun _ => γ) 2 γ)
    have huspec : ∀ A : M, MemZ A u ↔ SubZ A δκ1 ∧ MemZ γ (jApp A) := fun A => by
      rw [hu A, hP A]; simp only [memDerF, realize_varMemJ, Function.update_self, Function.update_of_ne (by omega : (2 : ℕ) ≠ 0)]
    have hu_uf : IsUltrafilterZ u δκ1 := by
      refine ⟨fun A hAu => ((huspec A).mp hAu).1,
        fun e he heu => j_emp hM he γ ((huspec e).mp heu).2,
        (huspec δκ1).mpr ⟨fun _ h => h, hγ⟩,
        fun A B hAu hAB hBsub => (huspec B).mpr ⟨hBsub, (j_sub hM A B).mp hAB γ ((huspec A).mp hAu).2⟩,
        fun A B C hAu hBu hC => (huspec C).mpr ⟨fun z hz => ((huspec A).mp hAu).1 z ((hC z).mp hz).1,
          (j_inter hM hC γ).mpr ⟨((huspec A).mp hAu).2, ((huspec B).mp hBu).2⟩⟩,
        fun A B hAsub hBdiff => ?_⟩
      by_cases hA : MemZ γ (jApp A)
      · exact Or.inl ((huspec A).mpr ⟨hAsub, hA⟩)
      · exact Or.inr ((huspec B).mpr ⟨fun z hz => ((hBdiff z).mp hz).1, (j_diff hM hBdiff γ).mpr ⟨hγ, hA⟩⟩)
    exact ⟨u, huspec, (hB₁ u).mpr hu_uf⟩
  obtain ⟨D, _, hD_pair⟩ := ax_graphJ hM derSpecF hStepDer (jApp δκ1) vP fun γ hγ => by
    obtain ⟨u, huspec, _⟩ := hDerEx γ hγ
    refine ⟨u, (hderSpec γ u).mpr huspec, fun u' hu' =>
      ax_ext hM u' u fun A => ((hderSpec γ u').mp hu' A).trans (huspec A).symm⟩
  have hD_fun : IsFunZ D (jApp δκ1) B₁ := by
    refine ⟨fun γ hγ => ?_, fun γ u₁ u₂ _ p1 p2 => ?_⟩
    · obtain ⟨u, huspec, huB1⟩ := hDerEx γ hγ
      exact ⟨u, huB1, (hD_pair γ u).mpr ⟨hγ, (hderSpec γ u).mpr huspec⟩⟩
    · exact ax_ext hM u₁ u₂ fun A =>
        ((hderSpec γ u₁).mp ((hD_pair γ u₁).mp p1).2 A).trans ((hderSpec γ u₂).mp ((hD_pair γ u₂).mp p2).2 A).symm
  -- Step 4: Separate `R = ran(D) ⊆ B₁`, inject `invD : R ↪ j(δ_{κ+1})`, and collapse `R` to `θ < H₁ < j(δ_κ)`.
  let ranDF : SFormulaJ := exJ 20 (memJ 20 2 ⊓ incl.onBoundedFormula (pairIn 3 20 0))
  have hSafeRanD : SafeJ ranDF :=
    bandJ_exJ (bandJ_inf (bandJ_memJ (Or.inl (by omega)) (Or.inl (by omega)))
      (bandJ_of_band (band_pairIn (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega)))))
  let vRD : ℕ → M := Function.update (Function.update (fun _ => D) 2 (jApp δκ1)) 3 D
  obtain ⟨R, hR⟩ := ax_sepJ hM ranDF 0 (by omega) hSafeRanD B₁ vRD
  have hRspec : ∀ u : M, MemZ u R ↔ MemZ u B₁ ∧ ∃ γ : M, MemZ γ (jApp δκ1) ∧ PairInZ D γ u := fun u => by
    rw [hR u]; refine and_congr_right fun _ => ?_
    simp only [ranDF, realize_exJ, Formula.realize_inf, realize_memJ,
      realize_onBoundedFormula_formula,
      r_pairIn (f := 3) (a := 20) (b := 0) _ (by omega)
        ⟨by omega, by omega, by omega, by omega⟩ ⟨by omega, by omega, by omega⟩, vRD]
    simp
  let minPreF : SFormulaJ := memJ 1 2 ⊓ incl.onBoundedFormula (pairIn 3 1 0) ⊓
    allJ 20 (memJ 20 1 ⟹ ∼(incl.onBoundedFormula (pairIn 3 20 0)))
  have hStepMin : StepSafeJ minPreF :=
    bandJ_inf (bandJ_inf (bandJ_memJ (Or.inl (by omega)) (Or.inl (by omega)))
      (bandJ_of_band (band_pairIn (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega)))))
      (bandJ_allJ (bandJ_imp (bandJ_memJ (Or.inl (by omega)) (Or.inl (by omega)))
        (bandJ_not (bandJ_of_band (band_pairIn (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega)))))))
  have hminPre : ∀ u γ : M, Formula.Realize minPreF (Function.update (Function.update vRD 0 u) 1 γ) ↔
      MemZ γ (jApp δκ1) ∧ PairInZ D γ u ∧ ∀ β : M, MemZ β γ → ¬ PairInZ D β u := fun u γ => by
    simp only [minPreF, realize_allJ, Formula.realize_inf, Formula.realize_imp, Formula.realize_not,
      realize_memJ, realize_onBoundedFormula_formula,
      r_pairIn (f := 3) (a := 1) (b := 0) _ (by omega)
        ⟨by omega, by omega, by omega, by omega⟩ ⟨by omega, by omega, by omega⟩,
      r_pairIn (f := 3) (a := 20) (b := 0) _ (by omega)
        ⟨by omega, by omega, by omega, by omega⟩ ⟨by omega, by omega, by omega⟩, vRD]
    simp [and_assoc]
  have hjδκ1Ord : IsOrdZ (jApp δκ1) := (j_ord hM δκ1).mp hδκ1Ord
  have hMinEx : ∀ u : M, MemZ u R →
      ∃ γ : M, Formula.Realize minPreF (Function.update (Function.update vRD 0 u) 1 γ) ∧
        ∀ γ' : M, Formula.Realize minPreF (Function.update (Function.update vRD 0 u) 1 γ') → γ' = γ := by
    intro u huR
    obtain ⟨_, γ₀, hγ₀, hDγ₀⟩ := (hRspec u).mp huR
    let preUF : SFormulaJ := incl.onBoundedFormula (pairIn 3 0 4)
    have hSafePreU : SafeJ preUF :=
      bandJ_of_band (band_pairIn (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega)))
    obtain ⟨Su, hSu⟩ := ax_sepJ hM preUF 0 (by omega) hSafePreU (jApp δκ1) (Function.update vRD 4 u)
    have hSuspec : ∀ γ : M, MemZ γ Su ↔ MemZ γ (jApp δκ1) ∧ PairInZ D γ u := fun γ => by
      rw [hSu γ]; refine and_congr_right fun _ => ?_
      simp [preUF, realize_onBoundedFormula_formula,
        r_pairIn (f := 3) (a := 0) (b := 4) _ (by omega)
          ⟨by omega, by omega, by omega, by omega⟩ ⟨by omega, by omega, by omega⟩, vRD]
    obtain ⟨γ, hγSu, hγmin⟩ := ax_found hM Su ⟨γ₀, (hSuspec γ₀).mpr ⟨hγ₀, hDγ₀⟩⟩
    obtain ⟨hγ_lt, hDγ⟩ := (hSuspec γ).mp hγSu
    refine ⟨γ, (hminPre u γ).mpr ⟨hγ_lt, hDγ, fun β hβγ hDβ =>
      hγmin β hβγ ((hSuspec β).mpr ⟨hjδκ1Ord.1 γ hγ_lt β hβγ, hDβ⟩)⟩, fun γ' hγ' => ?_⟩
    obtain ⟨hγ'_lt, hDγ', hγ'min⟩ := (hminPre u γ').mp hγ'
    rcases ord_trichotomy hM (ord_mem hjδκ1Ord hγ'_lt) (ord_mem hjδκ1Ord hγ_lt) with h | rfl | h
    · exact absurd hDγ' (fun h' => hγmin γ' h ((hSuspec γ').mpr ⟨hγ'_lt, h'⟩))
    · rfl
    · exact absurd hDγ (hγ'min γ h)
  obtain ⟨invD, _, hinvD_pair⟩ := ax_graphJ hM minPreF hStepMin R vRD hMinEx
  have hinvD_inj : IsInjZ invD R (jApp δκ1) := by
    refine ⟨⟨fun u huR => ?_, fun u γ₁ γ₂ huR p1 p2 => ?_⟩, fun u₁ u₂ γ _ _ p1 p2 => ?_⟩
    · obtain ⟨γ, hγ, _⟩ := hMinEx u huR
      exact ⟨γ, ((hminPre u γ).mp hγ).1, (hinvD_pair u γ).mpr ⟨huR, hγ⟩⟩
    · obtain ⟨_, _, huniq⟩ := hMinEx u huR
      exact (huniq γ₁ ((hinvD_pair u γ₁).mp p1).2).trans (huniq γ₂ ((hinvD_pair u γ₂).mp p2).2).symm
    · obtain ⟨hγ, hD1, _⟩ := (hminPre u₁ γ).mp ((hinvD_pair u₁ γ).mp p1).2
      obtain ⟨_, hD2, _⟩ := (hminPre u₂ γ).mp ((hinvD_pair u₂ γ).mp p2).2
      exact hD_fun.2 γ u₁ u₂ hγ hD1 hD2
  obtain ⟨θ, e, g, hθOrd, he_inj, hg_inj, heg⟩ := exists_ord_bij_of_inj hM hjδκ1Ord hinvD_inj
  have hθ_inj_B1 : InjectsZ θ B₁ := injects_sub_right ⟨g, hg_inj⟩ fun u huR => ((hRspec u).mp huR).1
  have hθ_lt_H1 : MemZ θ H₁ := by
    rcases ord_trichotomy hM hθOrd hH₁.1 with h | heq | h
    · exact h
    · exact absurd (heq ▸ hθ_inj_B1) hH₁.2.1
    · exact absurd (injects_sub_left (hθOrd.1 H₁ h) hθ_inj_B1) hH₁.2.1
  have hθ_lt_jδκ : MemZ θ (jApp δκ) := (hjδκ_eq.symm ▸ hδjκOrd).1 H₁ hH₁_lt_jδκ θ hθ_lt_H1
  -- Step 5: Show `SubZ Bc R`, contradicting `¬ IsWellOrderableZ Bc`!
  have hBc_sub_R : SubZ Bc R := by
    intro U hUBc
    have hUcomp : IsCompleteUfZ U δκ δκ1 := (hBc.2 U).mp hUBc
    have hjUcomp : IsCompleteUfZ (jApp U) (jApp δκ) (jApp δκ1) := (j_completeUf hM U δκ δκ1).mp hUcomp
    have hfib_in : ∃ ξ u X : M, MemZ ξ θ ∧ MemZ u R ∧ PairInZ g ξ u ∧
        (∀ γ : M, MemZ γ X ↔ MemZ γ (jApp δκ1) ∧ PairInZ D γ u) ∧ MemZ X (jApp U) := by
      by_contra hnofib
      push Not at hnofib
      -- Every complement fiber `Y_ξ = {γ ∈ j(δ_{κ+1}) | ¬ D(γ) = g(ξ)}` belongs to `j(U)`!
      let compFibF : SFormulaJ := allJ 20 (memJ 20 1 ⇔
        (memJ 20 2 ⊓ allJ 21 (incl.onBoundedFormula (pairIn 4 0 21) ⟹ ∼(incl.onBoundedFormula (pairIn 3 20 21)))))
      have hStepCF : StepSafeJ compFibF :=
        bandJ_allJ (bandJ_iff (bandJ_memJ (Or.inl (by omega)) (Or.inl (by omega)))
          (bandJ_inf (bandJ_memJ (Or.inl (by omega)) (Or.inl (by omega)))
            (bandJ_allJ (bandJ_imp
              (bandJ_of_band (band_pairIn (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega))))
              (bandJ_not (bandJ_of_band (band_pairIn (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega)))))))))
      let vCF : ℕ → M := Function.update vRD 4 g
      have hCF : ∀ ξ Y : M, Formula.Realize compFibF (Function.update (Function.update vCF 0 ξ) 1 Y) ↔
          ∀ γ : M, MemZ γ Y ↔ MemZ γ (jApp δκ1) ∧ ∀ u : M, PairInZ g ξ u → ¬ PairInZ D γ u := fun ξ Y => by
        simp only [compFibF, realize_allJ, Formula.realize_iff, Formula.realize_inf,
          Formula.realize_imp, Formula.realize_not, realize_memJ, realize_onBoundedFormula_formula,
          r_pairIn (f := 4) (a := 0) (b := 21) _ (by omega)
            ⟨by omega, by omega, by omega, by omega⟩ ⟨by omega, by omega, by omega⟩,
          r_pairIn (f := 3) (a := 20) (b := 21) _ (by omega)
            ⟨by omega, by omega, by omega, by omega⟩ ⟨by omega, by omega, by omega⟩, vCF, vRD]
        simp
      have hYex : ∀ ξ : M, MemZ ξ θ → ∃ Y : M,
          (∀ γ : M, MemZ γ Y ↔ MemZ γ (jApp δκ1) ∧ ∀ u : M, PairInZ g ξ u → ¬ PairInZ D γ u) ∧
          MemZ Y (jApp U) := by
        intro ξ hξθ
        obtain ⟨u, huR, hgξu⟩ := hg_inj.1.1 ξ hξθ
        let eqFibF : SFormulaJ := incl.onBoundedFormula (pairIn 3 0 5)
        have hSafeEF : SafeJ eqFibF :=
          bandJ_of_band (band_pairIn (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega)))
        obtain ⟨X, hX⟩ := ax_sepJ hM eqFibF 0 (by omega) hSafeEF (jApp δκ1) (Function.update vCF 5 u)
        have hXspec : ∀ γ : M, MemZ γ X ↔ MemZ γ (jApp δκ1) ∧ PairInZ D γ u := fun γ => by
          rw [hX γ]; refine and_congr_right fun _ => ?_
          simp [eqFibF, realize_onBoundedFormula_formula,
            r_pairIn (f := 3) (a := 0) (b := 5) _ (by omega)
              ⟨by omega, by omega, by omega, by omega⟩ ⟨by omega, by omega, by omega⟩, vCF, vRD]
        obtain ⟨Y, hY⟩ := ax_sepJ hM (∼(memJ 0 5)) 0 (by omega)
          (bandJ_not (bandJ_memJ (Or.inl (by omega)) (Or.inl (by omega)))) (jApp δκ1)
          (Function.update (fun _ => X) 5 X)
        have hYdiff : ∀ γ : M, MemZ γ Y ↔ MemZ γ (jApp δκ1) ∧ ¬ MemZ γ X := fun γ => by
          rw [hY γ]; simp [realize_memJ]
        have hYin : MemZ Y (jApp U) :=
          (hjUcomp.2.1.2.2.2.2.2 X Y (fun γ hγ => ((hXspec γ).mp hγ).1) hYdiff).resolve_left
            (hnofib ξ u X hξθ huR hgξu hXspec)
        refine ⟨Y, fun γ => ?_, hYin⟩
        rw [hYdiff γ, hXspec γ]
        constructor
        · rintro ⟨hγ, hnotX⟩; refine ⟨hγ, fun u' hgu' hDγu' => hnotX ⟨hγ, ?_⟩⟩
          exact hg_inj.1.2 ξ u' u hξθ hgu' hgξu ▸ hDγu'
        · rintro ⟨hγ, hall⟩; exact ⟨hγ, fun ⟨_, hDγu⟩ => hall u hgξu hDγu⟩
      obtain ⟨F, _, hF_pair⟩ := ax_graphJ hM compFibF hStepCF θ vCF fun ξ hξθ => by
        obtain ⟨Y, hYspec, _⟩ := hYex ξ hξθ
        refine ⟨Y, (hCF ξ Y).mpr hYspec, fun Y' hY' =>
          ax_ext hM Y' Y fun γ => ((hCF ξ Y').mp hY' γ).trans (hYspec γ).symm⟩
      have hF_fun : IsFunZ F θ (jApp U) := by
        refine ⟨fun ξ hξθ => ?_, fun ξ Y₁ Y₂ _ p1 p2 => ?_⟩
        · obtain ⟨Y, hYspec, hYin⟩ := hYex ξ hξθ
          exact ⟨Y, hYin, (hF_pair ξ Y).mpr ⟨hξθ, (hCF ξ Y).mpr hYspec⟩⟩
        · exact ax_ext hM Y₁ Y₂ fun γ =>
            ((hCF ξ Y₁).mp ((hF_pair ξ Y₁).mp p1).2 γ).trans ((hCF ξ Y₂).mp ((hF_pair ξ Y₂).mp p2).2 γ).symm
      obtain ⟨e0, he0⟩ := exists_emp hM θ
      have he0_int : ∀ γ : M, MemZ γ e0 ↔
          MemZ γ (jApp δκ1) ∧ ∀ ξ Y : M, MemZ ξ θ → PairInZ F ξ Y → MemZ γ Y := fun γ => by
        refine ⟨fun h => absurd h (he0 γ), fun ⟨hγ, hall⟩ => ?_⟩
        obtain ⟨u, huB1, hDγu⟩ := hD_fun.1 γ hγ
        have huR : MemZ u R := (hRspec u).mpr ⟨huB1, γ, hγ, hDγu⟩
        obtain ⟨ξ, hξθ, heuξ⟩ := he_inj.1.1 u huR
        have hgξu : PairInZ g ξ u := (heg u ξ huR hξθ).mp heuξ
        obtain ⟨Y, _, hFξY⟩ := hF_fun.1 ξ hξθ
        have hγY : MemZ γ Y := hall ξ Y hξθ hFξY
        exact absurd hDγu ((((hCF ξ Y).mp ((hF_pair ξ Y).mp hFξY).2 γ).mp hγY).2 u hgξu)
      exact hjUcomp.2.1.2.1 e0 he0 (hjUcomp.2.2 θ F e0 hθ_lt_jδκ hF_fun he0_int)
    obtain ⟨ξ, u, X, _, huR, _, hXspec, hXin⟩ := hfib_in
    have hu_uf : IsUltrafilterZ u δκ1 := (hB₁ u).mp ((hRspec u).mp huR).1
    have hUsubu : SubZ U u := by
      intro A hAU
      have hAsub : SubZ A δκ1 := hUcomp.2.1.1 A hAU
      have hjA_in : MemZ (jApp A) (jApp U) := (j_mem hM A U).mp hAU
      obtain ⟨C, hC⟩ := ax_sepJ hM (memJ 0 2) 0 (by omega)
        (bandJ_memJ (Or.inl (by omega)) (Or.inl (by omega))) (jApp A) (Function.update (fun _ => X) 2 X)
      have hCspec : ∀ z : M, MemZ z C ↔ MemZ z (jApp A) ∧ MemZ z X := fun z => by
        rw [hC z]; simp [realize_memJ]
      have hCin : MemZ C (jApp U) := hjUcomp.2.1.2.2.2.2.1 (jApp A) X C hjA_in hXin hCspec
      have hCne : ∃ γ : M, MemZ γ C := by
        by_contra hemp
        push Not at hemp
        exact hjUcomp.2.1.2.1 C hemp hCin
      obtain ⟨γ, hγC⟩ := hCne
      obtain ⟨hγjA, hγX⟩ := (hCspec γ).mp hγC
      obtain ⟨_, hDγu⟩ := (hXspec γ).mp hγX
      exact ((hderSpec γ u).mp ((hD_pair γ u).mp hDγu).2 A).mpr ⟨hAsub, hγjA⟩
    have hUeq : U = u := by
      refine ax_ext hM U u fun A => ⟨hUsubu A, fun hAu => ?_⟩
      by_contra hAnU
      have hAsub : SubZ A δκ1 := hu_uf.1 A hAu
      obtain ⟨B, hB⟩ := ax_sepJ hM (∼(memJ 0 2)) 0 (by omega)
        (bandJ_not (bandJ_memJ (Or.inl (by omega)) (Or.inl (by omega)))) δκ1 (Function.update (fun _ => A) 2 A)
      have hBdiff : ∀ z : M, MemZ z B ↔ MemZ z δκ1 ∧ ¬ MemZ z A := fun z => by
        rw [hB z]; simp [realize_memJ]
      have hBinU : MemZ B U := (hUcomp.2.1.2.2.2.2.2 A B hAsub hBdiff).resolve_left hAnU
      have hBinu : MemZ B u := hUsubu B hBinU
      obtain ⟨e0, he0⟩ := exists_emp hM A
      have he0int : ∀ z : M, MemZ z e0 ↔ MemZ z A ∧ MemZ z B := fun z =>
        ⟨fun h => absurd h (he0 z), fun ⟨hzA, hzB⟩ => absurd hzA ((hBdiff z).mp hzB).2⟩
      exact hu_uf.2.1 e0 he0 (hu_uf.2.2.2.2.1 A B e0 hAu hBinu he0int)
    exact hUeq.symm ▸ huR
  exact hnotWO_Bc ⟨jApp δκ1, hjδκ1Ord, injects_sub_left hBc_sub_R ⟨invD, hinvD_inj⟩⟩

end ZFjEngine

end Goldberg2021bLemma21Proof

/-- Goldberg (2021b, `arXiv:2107.13119`) Lemma 2.1 in pure `ZF(j)`:
in any nonempty model `M ⊨ reinhardtTheory`, for all sufficiently large cardinals `ν`
and every ordinal `α`, the set `β_ν(α)` of `ν`-complete ultrafilters on `α` exists and
is well-orderable. -/
theorem solution {M : Type u} [KunenZF.setLangJ.Structure M] [Nonempty M]
    (hM : M ⊨ KunenZF.reinhardtTheory) :
    let _ : ContinuumHypothesis.setLang.Structure M := KunenZF.incl.reduct M
    ∃ ν₀ : M, KunenZF.IsCardZ ν₀ ∧
      ∀ ν α : M, KunenZF.IsCardZ ν → (KunenZF.MemZ ν₀ ν ∨ ν₀ = ν) → KunenZF.IsOrdZ α →
        ∃ B : M, KunenZF.IsBetaCompleteZ B ν α ∧ KunenZF.IsWellOrderableZ B := by
  let _ : ContinuumHypothesis.setLang.Structure M := KunenZF.incl.reduct M
  obtain ⟨ν₀, hν₀, hall⟩ := Goldberg2021bLemma21Proof.main_beta_wellorderable hM
  refine ⟨ν₀, hν₀, fun ν α hν hle hα => ?_⟩
  obtain ⟨B₀, hB₀, hWO₀⟩ := hall α hα
  obtain ⟨B, hB⟩ := Goldberg2021bLemma21Proof.exists_betaComplete hM hν.1 α
  have hsub : KunenZF.SubZ ν₀ ν := by
    rcases hle with hlt | rfl
    · exact hν.1.1 ν₀ hlt
    · exact fun _ h => h
  exact ⟨B, hB, Goldberg2021bLemma21Proof.wellOrderable_of_injects hM
    (Goldberg2021bLemma21Proof.injects_of_sub hM
      (Goldberg2021bLemma21Proof.betaComplete_sub_of_nu_le hsub hB₀ hB)) hWO₀⟩

