import Mathlib.ModelTheory.Semantics
import Definitions.Def_CH_SetTheoryLanguage
import Definitions.Def_CH_ZFC
import Definitions.Def_KunenZF_language
import Definitions.Def_KunenZF_theory
import Definitions.Def_KunenZF_stationary
import Definitions.Def_KunenZF_critical

set_option autoImplicit false

universe u

open FirstOrder FirstOrder.Language ContinuumHypothesis ContinuumHypothesis.SFormula
open KunenZF KunenZF.SFormulaJ

namespace MohammdThm22Proof

/-! ### Part 1: Generic `freeVarFinset`, `Safe`/`SafeJ`/`StepSafeJ`, and variable hygiene -/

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

noncomputable def jMemVar (x y : ℕ) : SFormulaJ :=
  Relations.formula₂ (ContinuumHypothesis.SetRel.mem : setLangJ.Relations 2) (jTerm x) (Term.var y)

noncomputable def varMemJ (x y : ℕ) : SFormulaJ :=
  Relations.formula₂ (ContinuumHypothesis.SetRel.mem : setLangJ.Relations 2) (Term.var x) (jTerm y)

private lemma mem_freeVarFinset_jMemVar {x y v : ℕ} (hv : v ∈ (jMemVar x y).freeVarFinset) :
    v = x ∨ v = y := by
  simp only [jMemVar, Relations.formula₂, Relations.formula, Relations.boundedFormula,
    BoundedFormula.freeVarFinset, Finset.mem_biUnion, Finset.mem_univ, true_and] at hv
  obtain ⟨⟨i, hi⟩, hmem⟩ := hv
  match i with
  | 0 => simp [jTerm, Term.relabel, Term.varFinsetLeft] at hmem; exact Or.inl hmem
  | 1 => simp [Term.relabel, Term.varFinsetLeft] at hmem; exact Or.inr hmem
  | _ + 2 => omega

private lemma mem_freeVarFinset_varMemJ {x y v : ℕ} (hv : v ∈ (varMemJ x y).freeVarFinset) :
    v = x ∨ v = y := by
  simp only [varMemJ, Relations.formula₂, Relations.formula, Relations.boundedFormula,
    BoundedFormula.freeVarFinset, Finset.mem_biUnion, Finset.mem_univ, true_and] at hv
  obtain ⟨⟨i, hi⟩, hmem⟩ := hv
  match i with
  | 0 => simp [Term.relabel, Term.varFinsetLeft] at hmem; exact Or.inl hmem
  | 1 => simp [jTerm, Term.relabel, Term.varFinsetLeft] at hmem; exact Or.inr hmem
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

/-- Predicate on allowed free variables: parameterized by an upper bound `B` below `1000`. -/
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

private lemma bandJ_jMemVar {B x y : ℕ} (hx : BandVar B x) (hy : BandVar B y) :
    BandJ B (jMemVar x y) :=
  fun _ hv => (mem_freeVarFinset_jMemVar hv).elim (· ▸ hx) (· ▸ hy)

private lemma bandJ_varMemJ {B x y : ℕ} (hx : BandVar B x) (hy : BandVar B y) :
    BandJ B (varMemJ x y) :=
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

private lemma band_isInductive {B w : ℕ} (hw : BandVar B w) : Band B (isInductive w) :=
  band_inf
    (band_ex (band_inf (band_isEmpty (Or.inr (by omega))) (band_mem (Or.inr (by omega)) hw)))
    (band_all (band_imp (band_mem (Or.inr (by omega)) hw)
      (band_ex (band_inf (band_isSucc (Or.inr (by omega)) (Or.inr (by omega)))
        (band_mem (Or.inr (by omega)) hw)))))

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

/-! ### Part 2: Pure `{∈}`-formulas for ordinals, limit ordinals, normal sequences, and clubs -/

noncomputable section PureFormulas

def isTransF (t : ℕ) : SFormula := all 2000 (mem 2000 t ⟹ subset 2000 t)

def isOrdF (α : ℕ) : SFormula := isTransF α ⊓ all 2001 (mem 2001 α ⟹ isTransF 2001)

def isLimOrdF (η : ℕ) : SFormula :=
  isOrdF η ⊓ ex 2002 (mem 2002 η) ⊓
  all 2003 (mem 2003 η ⟹ ex 2004 (isSucc 2004 2003 ⊓ mem 2004 η))

def isFunF (f A B : ℕ) : SFormula :=
  all 2010 (mem 2010 A ⟹ ex 2011 (mem 2011 B ⊓ pairIn f 2010 2011)) ⊓
  all 2010 (all 2011 (all 2012
    ((mem 2010 A ⊓ pairIn f 2010 2011 ⊓ pairIn f 2010 2012) ⟹ eq 2011 2012)))

def isAddSeqF (e γ₀ θ δ : ℕ) : SFormula :=
  ex 2020 (isSucc 2020 θ ⊓
    isFunF e 2020 δ ⊓
    all 2021 (isEmpty 2021 ⟹ pairIn e 2021 γ₀) ⊓
    all 2022 (all 2023 (all 2024 (all 2025
      ((mem 2022 θ ⊓ isSucc 2023 2022 ⊓ pairIn e 2022 2024 ⊓ pairIn e 2023 2025) ⟹
        isSucc 2025 2024)))) ⊓
    all 2026 (all 2027 ((mem 2026 2020 ⊓ isLimOrdF 2026 ⊓ pairIn e 2026 2027) ⟹
      all 2028 (mem 2028 2027 ⇔ ex 2029 (ex 2030 (mem 2029 2026 ⊓ pairIn e 2029 2030 ⊓ mem 2028 2030))))))

def isNormSeqF (x f α₀ δ : ℕ) : SFormula :=
  isFunF x δ δ ⊓
  all 2040 (isEmpty 2040 ⟹ pairIn x 2040 α₀) ⊓
  all 2041 (all 2042 (all 2043 (all 2044
    ((mem 2041 δ ⊓ isSucc 2042 2041 ⊓ pairIn x 2041 2043 ⊓ pairIn x 2042 2044) ⟹
      ex 2045 (mem 2045 δ ⊓ (mem 2043 2045 ⊔ eq 2043 2045) ⊓ pairIn f 2045 2044 ⊓ mem 2045 2044 ⊓
        all 2046 (all 2047
          ((mem 2046 2045 ⊓ (mem 2043 2046 ⊔ eq 2043 2046) ⊓ pairIn f 2046 2047) ⟹
            ∼(mem 2046 2047)))))))) ⊓
  all 2048 (all 2043 ((mem 2048 δ ⊓ isLimOrdF 2048 ⊓ pairIn x 2048 2043) ⟹
    all 2049 (mem 2049 2043 ⇔ ex 2041 (ex 2050 (mem 2041 2048 ⊓ pairIn x 2041 2050 ⊓ mem 2049 2050)))))

def isContIncSeqF (c κ δ : ℕ) : SFormula :=
  ex 2060 (isSucc 2060 κ ⊓
    isFunF c 2060 δ ⊓
    all 2061 (all 2062 (all 2063 (all 2064
      ((mem 2061 2060 ⊓ mem 2062 2060 ⊓ mem 2061 2062 ⊓ pairIn c 2061 2063 ⊓ pairIn c 2062 2064) ⟹
        mem 2063 2064)))) ⊓
    all 2065 (all 2066 ((mem 2065 2060 ⊓ isLimOrdF 2065 ⊓ pairIn c 2065 2066) ⟹
      all 2067 (mem 2067 2066 ⇔ ex 2068 (ex 2069 (mem 2068 2065 ⊓ pairIn c 2068 2069 ⊓ mem 2067 2069))))))

def unionImgF (v η s : ℕ) : SFormula :=
  all 2080 (mem 2080 v ⇔ ex 2081 (ex 2082 (mem 2081 η ⊓ pairIn s 2081 2082 ⊓ mem 2080 2082)))

def unbMoveF (f δ : ℕ) : SFormula :=
  all 2070 (mem 2070 δ ⟹
    ex 2071 (ex 2072 (mem 2071 δ ⊓ (mem 2070 2071 ⊔ eq 2070 2071) ⊓ pairIn f 2071 2072 ⊓ mem 2071 2072)))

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

end PureFormulas

/-! ### Part 3: Semantics on `M ⊨ reinhardtTheory` -/

section Semantics

variable {M : Type u} [setLangJ.Structure M]

local instance setLangReduct : setLang.Structure M := incl.reduct M

def IsLimOrdZ (η : M) : Prop :=
  IsOrdZ η ∧ (∃ z : M, MemZ z η) ∧ ∀ τ : M, MemZ τ η → ∃ s : M, IsSuccZ s τ ∧ MemZ s η

def IsAddSeq (e γ₀ θ δ : M) : Prop :=
  ∃ sθ : M, IsSuccZ sθ θ ∧
    IsFunZ e sθ δ ∧
    (∀ z : M, IsEmpZ z → PairInZ e z γ₀) ∧
    (∀ ξ ξ' v w : M, MemZ ξ θ → IsSuccZ ξ' ξ → PairInZ e ξ v → PairInZ e ξ' w → IsSuccZ w v) ∧
    (∀ η v : M, MemZ η sθ → IsLimOrdZ η → PairInZ e η v →
      ∀ z : M, MemZ z v ↔ ∃ τ u : M, MemZ τ η ∧ PairInZ e τ u ∧ MemZ z u)

def IsNormSeq (x f α₀ δ : M) : Prop :=
  IsFunZ x δ δ ∧
  (∀ z : M, IsEmpZ z → PairInZ x z α₀) ∧
  (∀ ξ ξ' v w : M, MemZ ξ δ → IsSuccZ ξ' ξ → PairInZ x ξ v → PairInZ x ξ' w →
    ∃ β : M, MemZ β δ ∧ (MemZ v β ∨ v = β) ∧ PairInZ f β w ∧ MemZ β w ∧
      ∀ β' w' : M, MemZ β' β → (MemZ v β' ∨ v = β') → PairInZ f β' w' → ¬ MemZ β' w') ∧
  (∀ η v : M, MemZ η δ → IsLimOrdZ η → PairInZ x η v →
    ∀ z : M, MemZ z v ↔ ∃ τ u : M, MemZ τ η ∧ PairInZ x τ u ∧ MemZ z u)

def IsContIncSeq (c κ δ : M) : Prop :=
  ∃ sκ : M, IsSuccZ sκ κ ∧
    IsFunZ c sκ δ ∧
    (∀ ξ₁ ξ₂ v₁ v₂ : M, MemZ ξ₁ sκ → MemZ ξ₂ sκ → MemZ ξ₁ ξ₂ →
      PairInZ c ξ₁ v₁ → PairInZ c ξ₂ v₂ → MemZ v₁ v₂) ∧
    (∀ η v : M, MemZ η sκ → IsLimOrdZ η → PairInZ c η v →
      ∀ z : M, MemZ z v ↔ ∃ τ u : M, MemZ τ η ∧ PairInZ c τ u ∧ MemZ z u)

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
  · intro h a
    convert h (fun _ => a) using 2
    ext n; by_cases hn : n = x <;> simp [hn, Function.update]
  · intro h i
    convert h (i ()) using 2
    ext n; by_cases hn : n = x <;> simp [hn, Function.update]

private lemma realize_ex (v : ℕ → M) (x : ℕ) (φ : SFormula) :
    Formula.Realize (ex x φ) v ↔ ∃ a : M, Formula.Realize φ (Function.update v x a) := by
  simp only [ex, Formula.realize_iExs, Formula.realize_relabel]
  constructor
  · rintro ⟨i, h⟩
    refine ⟨i (), ?_⟩
    convert h using 2
    ext n; by_cases hn : n = x <;> simp [hn, Function.update]
  · rintro ⟨a, h⟩
    refine ⟨fun _ => a, ?_⟩
    convert h using 2
    ext n; by_cases hn : n = x <;> simp [hn, Function.update]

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

private lemma realize_jMemVar (v : ℕ → M) (x y : ℕ) :
    Formula.Realize (jMemVar x y) v ↔ MemZ (jApp (v x)) (v y) := by
  rw [jMemVar, Formula.realize_rel₂, realize_jTerm]; rfl

private lemma realize_varMemJ (v : ℕ → M) (x y : ℕ) :
    Formula.Realize (varMemJ x y) v ↔ MemZ (v x) (jApp (v y)) := by
  rw [varMemJ, Formula.realize_rel₂, realize_jTerm]; rfl

private lemma realize_allJ (v : ℕ → M) (x : ℕ) (φ : SFormulaJ) :
    Formula.Realize (allJ x φ) v ↔ ∀ a : M, Formula.Realize φ (Function.update v x a) := by
  simp only [allJ, Formula.realize_iAlls, Formula.realize_relabel]
  constructor
  · intro h a
    convert h (fun _ => a) using 2
    ext n; by_cases hn : n = x <;> simp [hn, Function.update]
  · intro h i
    convert h (i ()) using 2
    ext n; by_cases hn : n = x <;> simp [hn, Function.update]

private lemma realize_exJ (v : ℕ → M) (x : ℕ) (φ : SFormulaJ) :
    Formula.Realize (exJ x φ) v ↔ ∃ a : M, Formula.Realize φ (Function.update v x a) := by
  simp only [exJ, Formula.realize_iExs, Formula.realize_relabel]
  constructor
  · rintro ⟨i, h⟩
    refine ⟨i (), ?_⟩
    convert h using 2
    ext n; by_cases hn : n = x <;> simp [hn, Function.update]
  · rintro ⟨a, h⟩
    refine ⟨fun _ => a, ?_⟩
    convert h using 2
    ext n; by_cases hn : n = x <;> simp [hn, Function.update]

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

/-! #### Realization lemmas -/

private lemma r_subset (v : ℕ → M) {x y : ℕ} (hx : x ≠ 1000) (hy : y ≠ 1000) :
    Formula.Realize (subset x y) v ↔ SubZ (v x) (v y) := by
  simp [subset, SubZ, realize_all, realize_mem, Function.update_of_ne hx, Function.update_of_ne hy]

private lemma r_isEmpty (v : ℕ → M) {x : ℕ} (hx : x ≠ 1001) :
    Formula.Realize (isEmpty x) v ↔ IsEmpZ (v x) := by
  simp [isEmpty, IsEmpZ, realize_all, realize_mem, Function.update_of_ne hx]

private lemma r_isSucc (v : ℕ → M) {s z : ℕ} (hs : s ≠ 1002) (hz : z ≠ 1002) :
    Formula.Realize (isSucc s z) v ↔ IsSuccZ (v s) (v z) := by
  simp [isSucc, IsSuccZ, realize_all, realize_mem, realize_eq,
    Function.update_of_ne hs, Function.update_of_ne hz]

private lemma r_isInductive (v : ℕ → M) {w : ℕ} (hw : w < 1000 ∨ 1006 ≤ w) :
    Formula.Realize (isInductive w) v ↔ IsIndZ (v w) := by
  simp only [isInductive, IsIndZ, Formula.realize_inf, realize_ex, realize_all,
    Formula.realize_imp, realize_mem,
    r_isEmpty _ (by omega : (1003 : ℕ) ≠ 1001),
    r_isSucc _ (by omega : (1005 : ℕ) ≠ 1002) (by omega : (1004 : ℕ) ≠ 1002)]
  simp [Function.update_of_ne (by omega : w ≠ 1003),
    Function.update_of_ne (by omega : w ≠ 1004),
    Function.update_of_ne (by omega : w ≠ 1005)]

private lemma r_isOmega (v : ℕ → M) {w : ℕ} (hw : w < 1000 ∨ 1007 ≤ w) :
    Formula.Realize (isOmega w) v ↔ IsOmegaZ (v w) := by
  simp only [isOmega, IsOmegaZ, Formula.realize_inf, realize_all, Formula.realize_imp,
    r_isInductive _ (by omega : w < 1000 ∨ 1006 ≤ w),
    r_isInductive _ (Or.inr (by omega) : (1006 : ℕ) < 1000 ∨ 1006 ≤ 1006),
    r_subset _ (by omega : w ≠ 1000) (by omega : (1006 : ℕ) ≠ 1000)]
  simp [Function.update_of_ne (by omega : w ≠ 1006)]

private lemma r_isSingleton (v : ℕ → M) {t a : ℕ} (ht : t ≠ 1008) (ha : a ≠ 1008) :
    Formula.Realize (isSingleton t a) v ↔ IsSingZ (v t) (v a) := by
  simp [isSingleton, IsSingZ, realize_all, realize_mem, realize_eq,
    Function.update_of_ne ht, Function.update_of_ne ha]

private lemma r_isDoubleton (v : ℕ → M) {t a b : ℕ} (ht : t ≠ 1009) (ha : a ≠ 1009) (hb : b ≠ 1009) :
    Formula.Realize (isDoubleton t a b) v ↔ IsDblZ (v t) (v a) (v b) := by
  simp [isDoubleton, IsDblZ, realize_all, realize_mem, realize_eq,
    Function.update_of_ne ht, Function.update_of_ne ha, Function.update_of_ne hb]

private lemma r_isPair (v : ℕ → M) {z a b : ℕ}
    (hz : z ≠ 1010) (ha : a ≠ 1008 ∧ a ≠ 1009 ∧ a ≠ 1010) (hb : b ≠ 1009 ∧ b ≠ 1010) :
    Formula.Realize (isPair z a b) v ↔ IsPairZ (v z) (v a) (v b) := by
  simp only [isPair, IsPairZ, realize_all, Formula.realize_iff, realize_mem,
    Formula.realize_sup,
    r_isSingleton _ (by omega : (1010 : ℕ) ≠ 1008) ha.1,
    r_isDoubleton _ (by omega : (1010 : ℕ) ≠ 1009) ha.2.1 hb.1]
  simp [Function.update_of_ne hz, Function.update_of_ne ha.2.2, Function.update_of_ne hb.2]

private lemma r_pairIn (v : ℕ → M) {f a b : ℕ}
    (hf : f ≠ 1011)
    (ha : a ≠ 1008 ∧ a ≠ 1009 ∧ a ≠ 1010 ∧ a ≠ 1011)
    (hb : b ≠ 1009 ∧ b ≠ 1010 ∧ b ≠ 1011) :
    Formula.Realize (pairIn f a b) v ↔ PairInZ (v f) (v a) (v b) := by
  simp only [pairIn, PairInZ, realize_ex, Formula.realize_inf, realize_mem,
    r_isPair _ (by omega : (1011 : ℕ) ≠ 1010) ⟨ha.1, ha.2.1, ha.2.2.1⟩ ⟨hb.1, hb.2.1⟩]
  simp [Function.update_of_ne hf, Function.update_of_ne ha.2.2.2, Function.update_of_ne hb.2.2]

private lemma r_isTransF (v : ℕ → M) {t : ℕ} (ht : t < 1000 ∨ 2001 ≤ t) :
    Formula.Realize (isTransF t) v ↔ IsTransZ (v t) := by
  simp [isTransF, IsTransZ, realize_all, realize_mem,
    r_subset _ (by omega : (2000 : ℕ) ≠ 1000) (by omega : t ≠ 1000),
    Function.update_of_ne (by omega : t ≠ 2000)]

private lemma r_isOrdF (v : ℕ → M) {α : ℕ} (hα : α < 1000 ∨ 2002 ≤ α) :
    Formula.Realize (isOrdF α) v ↔ IsOrdZ (v α) := by
  simp [isOrdF, IsOrdZ, realize_all, realize_mem,
    r_isTransF (t := α) _ (by omega),
    r_isTransF (t := 2001) _ (Or.inr (by omega)),
    Function.update_of_ne (by omega : α ≠ 2001)]

private lemma r_isLimOrdF (v : ℕ → M) {η : ℕ} (hη : η < 1000 ∨ 2005 ≤ η) :
    Formula.Realize (isLimOrdF η) v ↔ IsLimOrdZ (v η) := by
  simp only [isLimOrdF, IsLimOrdZ, Formula.realize_inf, realize_ex, realize_all,
    Formula.realize_imp, realize_mem,
    r_isOrdF (α := η) _ (by omega),
    r_isSucc (s := 2004) (z := 2003) _ (by omega) (by omega)]
  simp only [Function.update_self,
    Function.update_of_ne (by omega : η ≠ 2002),
    Function.update_of_ne (by omega : η ≠ 2003),
    Function.update_of_ne (by omega : η ≠ 2004),
    Function.update_of_ne (by omega : (2003 : ℕ) ≠ 2004),
    and_assoc]

private lemma r_isFunF (v : ℕ → M) {f A B : ℕ}
    (hf : f < 1000 ∨ 2013 ≤ f) (hA : A < 1000 ∨ 2013 ≤ A) (hB : B < 1000 ∨ 2013 ≤ B) :
    Formula.Realize (isFunF f A B) v ↔ IsFunZ (v f) (v A) (v B) := by
  simp only [isFunF, IsFunZ, Formula.realize_inf, realize_all, realize_ex,
    Formula.realize_imp, realize_mem, realize_eq,
    r_pairIn (f := f) (a := 2010) (b := 2011) _ (by omega)
      ⟨by omega, by omega, by omega, by omega⟩ ⟨by omega, by omega, by omega⟩,
    r_pairIn (f := f) (a := 2010) (b := 2012) _ (by omega)
      ⟨by omega, by omega, by omega, by omega⟩ ⟨by omega, by omega, by omega⟩]
  simp only [Function.update_self,
    Function.update_of_ne (by omega : f ≠ 2010),
    Function.update_of_ne (by omega : f ≠ 2011),
    Function.update_of_ne (by omega : f ≠ 2012),
    Function.update_of_ne (by omega : A ≠ 2010),
    Function.update_of_ne (by omega : A ≠ 2011),
    Function.update_of_ne (by omega : A ≠ 2012),
    Function.update_of_ne (by omega : B ≠ 2010),
    Function.update_of_ne (by omega : B ≠ 2011),
    Function.update_of_ne (by omega : (2010 : ℕ) ≠ 2011),
    Function.update_of_ne (by omega : (2010 : ℕ) ≠ 2012),
    Function.update_of_ne (by omega : (2011 : ℕ) ≠ 2012)]
  constructor
  · rintro ⟨h1, h2⟩; exact ⟨h1, fun a b₁ b₂ ha p1 p2 => h2 a b₁ b₂ ⟨⟨ha, p1⟩, p2⟩⟩
  · rintro ⟨h1, h2⟩; exact ⟨h1, fun a b₁ b₂ ⟨⟨ha, p1⟩, p2⟩ => h2 a b₁ b₂ ha p1 p2⟩

private lemma r_isAddSeqF (v : ℕ → M) {e γ₀ θ δ : ℕ}
    (he : e < 1000) (hγ : γ₀ < 1000) (hθ : θ < 1000) (hδ : δ < 1000) :
    Formula.Realize (isAddSeqF e γ₀ θ δ) v ↔ IsAddSeq (v e) (v γ₀) (v θ) (v δ) := by
  simp only [isAddSeqF, IsAddSeq, realize_ex, realize_all, Formula.realize_inf,
    Formula.realize_imp, Formula.realize_iff, realize_mem,
    r_isSucc (s := 2020) (z := θ) _ (by omega) (by omega),
    r_isFunF (f := e) (A := 2020) (B := δ) _ (Or.inl (by omega)) (Or.inr (by omega)) (Or.inl (by omega)),
    r_isEmpty (x := 2021) _ (by omega),
    r_pairIn (f := e) (a := 2021) (b := γ₀) _ (by omega)
      ⟨by omega, by omega, by omega, by omega⟩ ⟨by omega, by omega, by omega⟩,
    r_isSucc (s := 2023) (z := 2022) _ (by omega) (by omega),
    r_pairIn (f := e) (a := 2022) (b := 2024) _ (by omega)
      ⟨by omega, by omega, by omega, by omega⟩ ⟨by omega, by omega, by omega⟩,
    r_pairIn (f := e) (a := 2023) (b := 2025) _ (by omega)
      ⟨by omega, by omega, by omega, by omega⟩ ⟨by omega, by omega, by omega⟩,
    r_isSucc (s := 2025) (z := 2024) _ (by omega) (by omega),
    r_isLimOrdF (η := 2026) _ (Or.inr (by omega)),
    r_pairIn (f := e) (a := 2026) (b := 2027) _ (by omega)
      ⟨by omega, by omega, by omega, by omega⟩ ⟨by omega, by omega, by omega⟩,
    r_pairIn (f := e) (a := 2029) (b := 2030) _ (by omega)
      ⟨by omega, by omega, by omega, by omega⟩ ⟨by omega, by omega, by omega⟩]
  simp only [Function.update_self,
    Function.update_of_ne (by omega : e ≠ 2020),
    Function.update_of_ne (by omega : e ≠ 2021),
    Function.update_of_ne (by omega : e ≠ 2022),
    Function.update_of_ne (by omega : e ≠ 2023),
    Function.update_of_ne (by omega : e ≠ 2024),
    Function.update_of_ne (by omega : e ≠ 2025),
    Function.update_of_ne (by omega : e ≠ 2026),
    Function.update_of_ne (by omega : e ≠ 2027),
    Function.update_of_ne (by omega : e ≠ 2028),
    Function.update_of_ne (by omega : e ≠ 2029),
    Function.update_of_ne (by omega : e ≠ 2030),
    Function.update_of_ne (by omega : γ₀ ≠ 2020),
    Function.update_of_ne (by omega : γ₀ ≠ 2021),
    Function.update_of_ne (by omega : θ ≠ 2020),
    Function.update_of_ne (by omega : θ ≠ 2022),
    Function.update_of_ne (by omega : θ ≠ 2023),
    Function.update_of_ne (by omega : θ ≠ 2024),
    Function.update_of_ne (by omega : θ ≠ 2025),
    Function.update_of_ne (by omega : δ ≠ 2020),
    Function.update_of_ne (by omega : (2020 : ℕ) ≠ 2026),
    Function.update_of_ne (by omega : (2020 : ℕ) ≠ 2027),
    Function.update_of_ne (by omega : (2022 : ℕ) ≠ 2023),
    Function.update_of_ne (by omega : (2022 : ℕ) ≠ 2024),
    Function.update_of_ne (by omega : (2022 : ℕ) ≠ 2025),
    Function.update_of_ne (by omega : (2023 : ℕ) ≠ 2024),
    Function.update_of_ne (by omega : (2023 : ℕ) ≠ 2025),
    Function.update_of_ne (by omega : (2024 : ℕ) ≠ 2025),
    Function.update_of_ne (by omega : (2026 : ℕ) ≠ 2027),
    Function.update_of_ne (by omega : (2026 : ℕ) ≠ 2028),
    Function.update_of_ne (by omega : (2026 : ℕ) ≠ 2029),
    Function.update_of_ne (by omega : (2026 : ℕ) ≠ 2030),
    Function.update_of_ne (by omega : (2027 : ℕ) ≠ 2028),
    Function.update_of_ne (by omega : (2028 : ℕ) ≠ 2029),
    Function.update_of_ne (by omega : (2028 : ℕ) ≠ 2030),
    Function.update_of_ne (by omega : (2029 : ℕ) ≠ 2030)]
  refine exists_congr fun sθ => ?_
  constructor
  · rintro ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩
    refine ⟨h1, h2, h3, fun ξ ξ' v0 w0 a b c d => h4 ξ ξ' v0 w0 ⟨⟨⟨a, b⟩, c⟩, d⟩,
      fun η v0 a b c z => ?_⟩
    simpa [and_assoc] using h5 η v0 ⟨⟨a, b⟩, c⟩ z
  · rintro ⟨h1, h2, h3, h4, h5⟩
    refine ⟨⟨⟨⟨h1, h2⟩, h3⟩, fun ξ ξ' v0 w0 ⟨⟨⟨a, b⟩, c⟩, d⟩ => h4 ξ ξ' v0 w0 a b c d⟩,
      fun η v0 ⟨⟨a, b⟩, c⟩ z => ?_⟩
    simpa [and_assoc] using h5 η v0 a b c z

private lemma r_isNormSeqF (v : ℕ → M) {x f α₀ δ : ℕ}
    (hx : x < 1000) (hf : f < 1000) (hα : α₀ < 1000) (hδ : δ < 1000) :
    Formula.Realize (isNormSeqF x f α₀ δ) v ↔ IsNormSeq (v x) (v f) (v α₀) (v δ) := by
  simp only [isNormSeqF, IsNormSeq, realize_ex, realize_all, Formula.realize_inf,
    Formula.realize_sup, Formula.realize_not, Formula.realize_imp, Formula.realize_iff,
    realize_mem, realize_eq,
    r_isFunF (f := x) (A := δ) (B := δ) _ (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega)),
    r_isEmpty (x := 2040) _ (by omega),
    r_pairIn (f := x) (a := 2040) (b := α₀) _ (by omega)
      ⟨by omega, by omega, by omega, by omega⟩ ⟨by omega, by omega, by omega⟩,
    r_isSucc (s := 2042) (z := 2041) _ (by omega) (by omega),
    r_pairIn (f := x) (a := 2041) (b := 2043) _ (by omega)
      ⟨by omega, by omega, by omega, by omega⟩ ⟨by omega, by omega, by omega⟩,
    r_pairIn (f := x) (a := 2042) (b := 2044) _ (by omega)
      ⟨by omega, by omega, by omega, by omega⟩ ⟨by omega, by omega, by omega⟩,
    r_pairIn (f := f) (a := 2045) (b := 2044) _ (by omega)
      ⟨by omega, by omega, by omega, by omega⟩ ⟨by omega, by omega, by omega⟩,
    r_pairIn (f := f) (a := 2046) (b := 2047) _ (by omega)
      ⟨by omega, by omega, by omega, by omega⟩ ⟨by omega, by omega, by omega⟩,
    r_isLimOrdF (η := 2048) _ (Or.inr (by omega)),
    r_pairIn (f := x) (a := 2048) (b := 2043) _ (by omega)
      ⟨by omega, by omega, by omega, by omega⟩ ⟨by omega, by omega, by omega⟩,
    r_pairIn (f := x) (a := 2041) (b := 2050) _ (by omega)
      ⟨by omega, by omega, by omega, by omega⟩ ⟨by omega, by omega, by omega⟩]
  simp only [Function.update_self,
    Function.update_of_ne (by omega : x ≠ 2040),
    Function.update_of_ne (by omega : x ≠ 2041),
    Function.update_of_ne (by omega : x ≠ 2042),
    Function.update_of_ne (by omega : x ≠ 2043),
    Function.update_of_ne (by omega : x ≠ 2044),
    Function.update_of_ne (by omega : x ≠ 2048),
    Function.update_of_ne (by omega : x ≠ 2049),
    Function.update_of_ne (by omega : x ≠ 2050),
    Function.update_of_ne (by omega : f ≠ 2041),
    Function.update_of_ne (by omega : f ≠ 2042),
    Function.update_of_ne (by omega : f ≠ 2043),
    Function.update_of_ne (by omega : f ≠ 2044),
    Function.update_of_ne (by omega : f ≠ 2045),
    Function.update_of_ne (by omega : f ≠ 2046),
    Function.update_of_ne (by omega : f ≠ 2047),
    Function.update_of_ne (by omega : α₀ ≠ 2040),
    Function.update_of_ne (by omega : δ ≠ 2041),
    Function.update_of_ne (by omega : δ ≠ 2042),
    Function.update_of_ne (by omega : δ ≠ 2043),
    Function.update_of_ne (by omega : δ ≠ 2044),
    Function.update_of_ne (by omega : δ ≠ 2045),
    Function.update_of_ne (by omega : δ ≠ 2048),
    Function.update_of_ne (by omega : (2041 : ℕ) ≠ 2042),
    Function.update_of_ne (by omega : (2041 : ℕ) ≠ 2043),
    Function.update_of_ne (by omega : (2041 : ℕ) ≠ 2044),
    Function.update_of_ne (by omega : (2041 : ℕ) ≠ 2050),
    Function.update_of_ne (by omega : (2042 : ℕ) ≠ 2043),
    Function.update_of_ne (by omega : (2042 : ℕ) ≠ 2044),
    Function.update_of_ne (by omega : (2043 : ℕ) ≠ 2044),
    Function.update_of_ne (by omega : (2043 : ℕ) ≠ 2045),
    Function.update_of_ne (by omega : (2043 : ℕ) ≠ 2046),
    Function.update_of_ne (by omega : (2043 : ℕ) ≠ 2047),
    Function.update_of_ne (by omega : (2043 : ℕ) ≠ 2049),
    Function.update_of_ne (by omega : (2044 : ℕ) ≠ 2045),
    Function.update_of_ne (by omega : (2045 : ℕ) ≠ 2046),
    Function.update_of_ne (by omega : (2045 : ℕ) ≠ 2047),
    Function.update_of_ne (by omega : (2046 : ℕ) ≠ 2047),
    Function.update_of_ne (by omega : (2048 : ℕ) ≠ 2043),
    Function.update_of_ne (by omega : (2048 : ℕ) ≠ 2049),
    Function.update_of_ne (by omega : (2048 : ℕ) ≠ 2041),
    Function.update_of_ne (by omega : (2048 : ℕ) ≠ 2050),
    Function.update_of_ne (by omega : (2049 : ℕ) ≠ 2041),
    Function.update_of_ne (by omega : (2049 : ℕ) ≠ 2050)]
  constructor
  · rintro ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩
    refine ⟨h1, h2, fun ξ ξ' v0 w0 a b c d => ?_, fun η v0 a b c z => ?_⟩
    · obtain ⟨β, ⟨⟨⟨hβδ, hvβ⟩, hfw⟩, hβw⟩, hmin⟩ := h3 ξ ξ' v0 w0 ⟨⟨⟨a, b⟩, c⟩, d⟩
      exact ⟨β, hβδ, hvβ, hfw, hβw, fun β' w' h1' h2' h3' => hmin β' w' ⟨⟨h1', h2'⟩, h3'⟩⟩
    · simpa [and_assoc] using h4 η v0 ⟨⟨a, b⟩, c⟩ z
  · rintro ⟨h1, h2, h3, h4⟩
    refine ⟨⟨⟨h1, h2⟩, fun ξ ξ' v0 w0 ⟨⟨⟨a, b⟩, c⟩, d⟩ => ?_⟩, fun η v0 ⟨⟨a, b⟩, c⟩ z => ?_⟩
    · obtain ⟨β, hβδ, hvβ, hfw, hβw, hmin⟩ := h3 ξ ξ' v0 w0 a b c d
      exact ⟨β, ⟨⟨⟨hβδ, hvβ⟩, hfw⟩, hβw⟩, fun β' w' ⟨⟨h1', h2'⟩, h3'⟩ => hmin β' w' h1' h2' h3'⟩
    · simpa [and_assoc] using h4 η v0 a b c z

private lemma r_isContIncSeqF (v : ℕ → M) {c κ δ : ℕ}
    (hc : c < 1000) (hκ : κ < 1000) (hδ : δ < 1000) :
    Formula.Realize (isContIncSeqF c κ δ) v ↔ IsContIncSeq (v c) (v κ) (v δ) := by
  simp only [isContIncSeqF, IsContIncSeq, realize_ex, realize_all, Formula.realize_inf,
    Formula.realize_imp, Formula.realize_iff, realize_mem,
    r_isSucc (s := 2060) (z := κ) _ (by omega) (by omega),
    r_isFunF (f := c) (A := 2060) (B := δ) _ (Or.inl (by omega)) (Or.inr (by omega)) (Or.inl (by omega)),
    r_pairIn (f := c) (a := 2061) (b := 2063) _ (by omega)
      ⟨by omega, by omega, by omega, by omega⟩ ⟨by omega, by omega, by omega⟩,
    r_pairIn (f := c) (a := 2062) (b := 2064) _ (by omega)
      ⟨by omega, by omega, by omega, by omega⟩ ⟨by omega, by omega, by omega⟩,
    r_isLimOrdF (η := 2065) _ (Or.inr (by omega)),
    r_pairIn (f := c) (a := 2065) (b := 2066) _ (by omega)
      ⟨by omega, by omega, by omega, by omega⟩ ⟨by omega, by omega, by omega⟩,
    r_pairIn (f := c) (a := 2068) (b := 2069) _ (by omega)
      ⟨by omega, by omega, by omega, by omega⟩ ⟨by omega, by omega, by omega⟩]
  simp only [Function.update_self,
    Function.update_of_ne (by omega : c ≠ 2060),
    Function.update_of_ne (by omega : c ≠ 2061),
    Function.update_of_ne (by omega : c ≠ 2062),
    Function.update_of_ne (by omega : c ≠ 2063),
    Function.update_of_ne (by omega : c ≠ 2064),
    Function.update_of_ne (by omega : c ≠ 2065),
    Function.update_of_ne (by omega : c ≠ 2066),
    Function.update_of_ne (by omega : c ≠ 2067),
    Function.update_of_ne (by omega : c ≠ 2068),
    Function.update_of_ne (by omega : c ≠ 2069),
    Function.update_of_ne (by omega : κ ≠ 2060),
    Function.update_of_ne (by omega : δ ≠ 2060),
    Function.update_of_ne (by omega : (2060 : ℕ) ≠ 2061),
    Function.update_of_ne (by omega : (2060 : ℕ) ≠ 2062),
    Function.update_of_ne (by omega : (2060 : ℕ) ≠ 2063),
    Function.update_of_ne (by omega : (2060 : ℕ) ≠ 2064),
    Function.update_of_ne (by omega : (2060 : ℕ) ≠ 2065),
    Function.update_of_ne (by omega : (2060 : ℕ) ≠ 2066),
    Function.update_of_ne (by omega : (2061 : ℕ) ≠ 2062),
    Function.update_of_ne (by omega : (2061 : ℕ) ≠ 2063),
    Function.update_of_ne (by omega : (2061 : ℕ) ≠ 2064),
    Function.update_of_ne (by omega : (2062 : ℕ) ≠ 2063),
    Function.update_of_ne (by omega : (2062 : ℕ) ≠ 2064),
    Function.update_of_ne (by omega : (2063 : ℕ) ≠ 2064),
    Function.update_of_ne (by omega : (2065 : ℕ) ≠ 2066),
    Function.update_of_ne (by omega : (2065 : ℕ) ≠ 2067),
    Function.update_of_ne (by omega : (2065 : ℕ) ≠ 2068),
    Function.update_of_ne (by omega : (2065 : ℕ) ≠ 2069),
    Function.update_of_ne (by omega : (2066 : ℕ) ≠ 2067),
    Function.update_of_ne (by omega : (2067 : ℕ) ≠ 2068),
    Function.update_of_ne (by omega : (2067 : ℕ) ≠ 2069),
    Function.update_of_ne (by omega : (2068 : ℕ) ≠ 2069)]
  refine exists_congr fun sκ => ?_
  constructor
  · rintro ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩
    refine ⟨h1, h2, fun a b c0 d0 h1' h2' h3' h4' h5' => h3 a b c0 d0 ⟨⟨⟨⟨h1', h2'⟩, h3'⟩, h4'⟩, h5'⟩,
      fun η v0 a b c0 z => ?_⟩
    simpa [and_assoc] using h4 η v0 ⟨⟨a, b⟩, c0⟩ z
  · rintro ⟨h1, h2, h3, h4⟩
    refine ⟨⟨⟨h1, h2⟩, fun a b c0 d0 ⟨⟨⟨⟨h1', h2'⟩, h3'⟩, h4'⟩, h5'⟩ => h3 a b c0 d0 h1' h2' h3' h4' h5'⟩,
      fun η v0 ⟨⟨a, b⟩, c0⟩ z => ?_⟩
    simpa [and_assoc] using h4 η v0 a b c0 z

private lemma r_unionImgF (v : ℕ → M) {u η s : ℕ}
    (hu : u < 1000) (hη : η < 1000) (hs : s < 1000) :
    Formula.Realize (unionImgF u η s) v ↔
      ∀ z : M, MemZ z (v u) ↔ ∃ τ a : M, MemZ τ (v η) ∧ PairInZ (v s) τ a ∧ MemZ z a := by
  simp only [unionImgF, realize_all, realize_ex, Formula.realize_iff, Formula.realize_inf, realize_mem,
    r_pairIn (f := s) (a := 2081) (b := 2082) _ (by omega)
      ⟨by omega, by omega, by omega, by omega⟩ ⟨by omega, by omega, by omega⟩]
  simp only [Function.update_self,
    Function.update_of_ne (by omega : u ≠ 2080),
    Function.update_of_ne (by omega : η ≠ 2080),
    Function.update_of_ne (by omega : η ≠ 2081),
    Function.update_of_ne (by omega : η ≠ 2082),
    Function.update_of_ne (by omega : s ≠ 2080),
    Function.update_of_ne (by omega : s ≠ 2081),
    Function.update_of_ne (by omega : s ≠ 2082),
    Function.update_of_ne (by omega : (2080 : ℕ) ≠ 2081),
    Function.update_of_ne (by omega : (2080 : ℕ) ≠ 2082),
    Function.update_of_ne (by omega : (2081 : ℕ) ≠ 2082),
    and_assoc]

private lemma r_unbMoveF (v : ℕ → M) {f δ : ℕ} (hf : f < 1000) (hδ : δ < 1000) :
    Formula.Realize (unbMoveF f δ) v ↔
      ∀ γ : M, MemZ γ (v δ) →
        ∃ β y : M, MemZ β (v δ) ∧ (MemZ γ β ∨ γ = β) ∧ PairInZ (v f) β y ∧ MemZ β y := by
  simp only [unbMoveF, realize_all, realize_ex, Formula.realize_imp, Formula.realize_inf,
    Formula.realize_sup, realize_mem, realize_eq,
    r_pairIn (f := f) (a := 2071) (b := 2072) _ (by omega)
      ⟨by omega, by omega, by omega, by omega⟩ ⟨by omega, by omega, by omega⟩]
  simp only [Function.update_self,
    Function.update_of_ne (by omega : δ ≠ 2070),
    Function.update_of_ne (by omega : δ ≠ 2071),
    Function.update_of_ne (by omega : δ ≠ 2072),
    Function.update_of_ne (by omega : f ≠ 2070),
    Function.update_of_ne (by omega : f ≠ 2071),
    Function.update_of_ne (by omega : f ≠ 2072),
    Function.update_of_ne (by omega : (2070 : ℕ) ≠ 2071),
    Function.update_of_ne (by omega : (2070 : ℕ) ≠ 2072),
    Function.update_of_ne (by omega : (2071 : ℕ) ≠ 2072),
    and_assoc]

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

/-! #### Axioms extracted from `hM : M ⊨ reinhardtTheory` (pure `ZF(j)`, no AC) -/

variable (hM : M ⊨ reinhardtTheory)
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
    ∃ y : M, MemZ y x ∧ ∀ z : M, ¬ (MemZ z y ∧ MemZ z x) := by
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

private lemma ax_infinity [Nonempty M] : ∃ w : M, IsIndZ w := by
  have h0 := model_zf_axiom (φ := infinity) hM (Or.inl (Or.inl (by simp)))
    (fun _ => Classical.arbitrary M)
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
  refine realize_congr_freeVar fun n _ => ?_
  exact realize_jTerm v n

/-! #### Basic set operations, ordinals, `ω`, and elementarity transport -/

private lemma exists_sing (a : M) : ∃ s : M, IsSingZ s a := by
  obtain ⟨s, hs⟩ := ax_pair hM a a
  exact ⟨s, fun z => by simp [hs z]⟩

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
  ax_ext hM s₁ s₂ fun z => by rw [h1 z, h2 z]

private lemma emp_uniq {e₁ e₂ : M} (h1 : IsEmpZ e₁) (h2 : IsEmpZ e₂) : e₁ = e₂ :=
  ax_ext hM e₁ e₂ fun z => ⟨fun h => absurd h (h1 z), fun h => absurd h (h2 z)⟩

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
    · exact Or.inl (ax_ext hM w s fun z => by rw [hw z, hs z])
    · exact Or.inr (ax_ext hM w d fun z => by rw [hw z, hd z])

private lemma kpair_inj {p a₁ b₁ a₂ b₂ : M}
    (h1 : IsPairZ p a₁ b₁) (h2 : IsPairZ p a₂ b₂) : a₁ = a₂ ∧ b₁ = b₂ := by
  obtain ⟨s₁, hs₁⟩ := exists_sing hM a₁
  obtain ⟨d₁, hd₁⟩ := ax_pair hM a₁ b₁
  obtain ⟨s₂, hs₂⟩ := exists_sing hM a₂
  obtain ⟨d₂, hd₂⟩ := ax_pair hM a₂ b₂
  have ha : a₁ = a₂ := by
    rcases (h2 s₁).mp ((h1 s₁).mpr (Or.inl hs₁)) with hs | hd
    · exact (hs a₁).mp ((hs₁ a₁).mpr rfl)
    · exact ((hs₁ a₂).mp ((hd a₂).mpr (Or.inl rfl))).symm
  subst ha
  refine ⟨rfl, ?_⟩
  rcases (h2 d₁).mp ((h1 d₁).mpr (Or.inr hd₁)) with hs | hd
  · have hb1 : b₁ = a₁ := (hs b₁).mp ((hd₁ b₁).mpr (Or.inr rfl))
    subst hb1
    rcases (h1 d₂).mp ((h2 d₂).mpr (Or.inr hd₂)) with hs' | hd'
    · exact ((hs' b₂).mp ((hd₂ b₂).mpr (Or.inr rfl))).symm
    · rcases (hd' b₂).mp ((hd₂ b₂).mpr (Or.inr rfl)) with h | h <;> exact h.symm
  · rcases (hd b₁).mp ((hd₁ b₁).mpr (Or.inr rfl)) with hba | hbb
    · subst hba
      rcases (h1 d₂).mp ((h2 d₂).mpr (Or.inr hd₂)) with hs' | hd'
      · exact ((hs' b₂).mp ((hd₂ b₂).mpr (Or.inr rfl))).symm
      · rcases (hd' b₂).mp ((hd₂ b₂).mpr (Or.inr rfl)) with h | h <;> exact h.symm
    · exact hbb

private lemma mem_irrefl (x : M) : ¬ MemZ x x := by
  intro hxx
  obtain ⟨s, hs⟩ := exists_sing hM x
  obtain ⟨y, hys, hdisj⟩ := ax_found hM s ⟨x, (hs x).mpr rfl⟩
  rw [(hs y).mp hys] at hdisj
  exact hdisj x ⟨hxx, (hs x).mpr rfl⟩

private lemma mem_asymm {x y : M} (h1 : MemZ x y) (h2 : MemZ y x) : False := by
  obtain ⟨d, hd⟩ := ax_pair hM x y
  obtain ⟨z, hzd, hdisj⟩ := ax_found hM d ⟨x, (hd x).mpr (Or.inl rfl)⟩
  rcases (hd z).mp hzd with hzx | hzy
  · rw [hzx] at hdisj; exact hdisj y ⟨h2, (hd y).mpr (Or.inr rfl)⟩
  · rw [hzy] at hdisj; exact hdisj x ⟨h1, (hd x).mpr (Or.inl rfl)⟩

private lemma ord_trichotomy {α β : M} (hα : IsOrdZ α) (hβ : IsOrdZ β) :
    MemZ α β ∨ α = β ∨ MemZ β α := by
  obtain ⟨sα, hsα⟩ := exists_succ hM α
  obtain ⟨sβ, hsβ⟩ := exists_succ hM β
  have hsα_ord : IsOrdZ sα := ord_succ hα hsα
  have hsβ_ord : IsOrdZ sβ := ord_succ hβ hsβ
  let badF : SFormulaJ := exJ 20 (memJ 20 1 ⊓ ∼(memJ 0 20 ⊔ eqJ 0 20 ⊔ memJ 20 0))
  have hSafeBad : SafeJ badF :=
    bandJ_exJ (bandJ_inf (bandJ_memJ (Or.inl (by omega)) (Or.inl (by omega)))
      (bandJ_not (bandJ_sup (bandJ_sup (bandJ_memJ (Or.inl (by omega)) (Or.inl (by omega)))
        (bandJ_eqJ (Or.inl (by omega)) (Or.inl (by omega))))
        (bandJ_memJ (Or.inl (by omega)) (Or.inl (by omega))))))
  let v1 : ℕ → M := Function.update (fun _ => sα) 1 sβ
  obtain ⟨B, hB⟩ := ax_sepJ hM badF 0 (by omega) hSafeBad sα v1
  have hBspec : ∀ x : M, MemZ x B ↔
      MemZ x sα ∧ ∃ y : M, MemZ y sβ ∧ ¬ (MemZ x y ∨ x = y ∨ MemZ y x) := fun x => by
    rw [hB x]; simp [badF, v1, realize_exJ, realize_memJ, realize_eqJ, not_or, and_assoc]
  by_cases hBne : ∃ x : M, MemZ x B
  · exfalso
    obtain ⟨x, hxB, hxdisj⟩ := ax_found hM B hBne
    obtain ⟨hxsα, y₀, hy₀sβ, hnc₀⟩ := (hBspec x).mp hxB
    let badYF : SFormulaJ := ∼(memJ 1 0 ⊔ eqJ 1 0 ⊔ memJ 0 1)
    have hSafeBadY : SafeJ badYF :=
      bandJ_not (bandJ_sup (bandJ_sup (bandJ_memJ (Or.inl (by omega)) (Or.inl (by omega)))
        (bandJ_eqJ (Or.inl (by omega)) (Or.inl (by omega))))
        (bandJ_memJ (Or.inl (by omega)) (Or.inl (by omega))))
    obtain ⟨C, hC⟩ := ax_sepJ hM badYF 0 (by omega) hSafeBadY sβ (Function.update (fun _ => x) 1 x)
    have hCspec : ∀ y : M, MemZ y C ↔ MemZ y sβ ∧ ¬ (MemZ x y ∨ x = y ∨ MemZ y x) := fun y => by
      rw [hC y]; simp [badYF, realize_memJ, realize_eqJ, not_or, and_assoc]
    obtain ⟨y, hyC, hydisj⟩ := ax_found hM C ⟨y₀, (hCspec y₀).mpr ⟨hy₀sβ, hnc₀⟩⟩
    obtain ⟨hysβ, hnc⟩ := (hCspec y).mp hyC
    have hx_ord : IsOrdZ x := ord_mem hsα_ord hxsα
    have hy_ord : IsOrdZ y := ord_mem hsβ_ord hysβ
    refine hnc (Or.inr (Or.inl (ax_ext hM x y fun z => ?_)))
    constructor
    · intro hzx
      have hzsα : MemZ z sα := hsα_ord.1 x hxsα z hzx
      have hcomp : MemZ z y ∨ z = y ∨ MemZ y z := by
        by_contra h; exact hxdisj z ⟨hzx, (hBspec z).mpr ⟨hzsα, y, hysβ, h⟩⟩
      rcases hcomp with hzy | rfl | hyz
      · exact hzy
      · exact absurd (Or.inr (Or.inr hzx)) hnc
      · exact absurd (Or.inr (Or.inr (hx_ord.1 z hzx y hyz))) hnc
    · intro hzy
      have hzsβ : MemZ z sβ := hsβ_ord.1 y hysβ z hzy
      have hcomp : MemZ x z ∨ x = z ∨ MemZ z x := by
        by_contra h; exact hydisj z ⟨hzy, (hCspec z).mpr ⟨hzsβ, h⟩⟩
      rcases hcomp with hxz | rfl | hzx
      · exact absurd (Or.inl (hy_ord.1 z hzy x hxz)) hnc
      · exact absurd (Or.inl hzy) hnc
      · exact hzx
  · by_contra h
    exact hBne ⟨α, (hBspec α).mpr ⟨(hsα α).mpr (Or.inr rfl), β, (hsβ β).mpr (Or.inr rfl), h⟩⟩

private lemma ord_zero_or_succ_or_lim {ξ : M} (hξ : IsOrdZ ξ) :
    IsEmpZ ξ ∨ (∃ τ : M, IsSuccZ ξ τ) ∨ IsLimOrdZ ξ := by
  by_cases hemp : ∃ z : M, MemZ z ξ
  · by_cases hlim : ∀ τ : M, MemZ τ ξ → ∃ s : M, IsSuccZ s τ ∧ MemZ s ξ
    · exact Or.inr (Or.inr ⟨hξ, hemp, hlim⟩)
    · push Not at hlim
      obtain ⟨τ, hτξ, hno⟩ := hlim
      obtain ⟨s, hs⟩ := exists_succ hM τ
      have hs_ord : IsOrdZ s := ord_succ (ord_mem hξ hτξ) hs
      rcases ord_trichotomy hM hs_ord hξ with hlt | rfl | hgt
      · exact absurd hlt (hno s hs)
      · exact Or.inr (Or.inl ⟨τ, hs⟩)
      · rcases (hs ξ).mp hgt with hξτ | rfl
        · exact absurd hξτ (fun h => mem_asymm hM hτξ h)
        · exact absurd hτξ (mem_irrefl hM ξ)
  · push Not at hemp
    exact Or.inl hemp

private lemma ord_le_of_sub {α β : M} (hα : IsOrdZ α) (hβ : IsOrdZ β) (hsub : SubZ α β) :
    MemZ α β ∨ α = β := by
  rcases ord_trichotomy hM hα hβ with h | h | h
  · exact Or.inl h
  · exact Or.inr h
  · exact absurd (hsub β h) (mem_irrefl hM β)

private lemma ord_succ_le_of_lt {α β s : M} (hα : IsOrdZ α) (hβ : IsOrdZ β) (hs : IsSuccZ s α)
    (hlt : MemZ α β) : MemZ s β ∨ s = β :=
  ord_le_of_sub hM (ord_succ hα hs) hβ fun z hz => by
    rcases (hs z).mp hz with hza | rfl
    · exact hβ.1 α hlt z hza
    · exact hlt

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
    rw [emp_uniq hM he he']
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
    have hSafe := bandJ_of_band (band_isOrdF (B := 500) (α := 0) (Or.inl (by omega)))
    have h := omega_indJ hM hw (incl.onBoundedFormula (isOrdF 0)) hSafe (fun _ => w)
      (fun e he => by simpa [realize_onBoundedFormula_formula, r_isOrdF (α := 0) _ (Or.inl (by omega))] using ord_emp he)
      (fun n s _ hs ih => by
        have ihn : IsOrdZ n := by simpa [realize_onBoundedFormula_formula, r_isOrdF (α := 0) _ (Or.inl (by omega))] using ih
        simpa [realize_onBoundedFormula_formula, r_isOrdF (α := 0) _ (Or.inl (by omega))] using ord_succ ihn hs)
    intro n hnw
    simpa [realize_onBoundedFormula_formula, r_isOrdF (α := 0) _ (Or.inl (by omega))] using h n hnw
  have hsub : ∀ n : M, MemZ n w → SubZ n w := by
    have hSafe := bandJ_of_band (band_subset (B := 500) (x := 0) (y := 1) (Or.inl (by omega)) (Or.inl (by omega)))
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

private lemma omega_limOrd {w : M} (hw : IsOmegaZ w) : IsLimOrdZ w :=
  ⟨omega_ord hM hw, by obtain ⟨e, _, hew⟩ := hw.1.1; exact ⟨e, hew⟩, hw.1.2⟩

private lemma j_mem (x y : M) : MemZ x y ↔ MemZ (jApp x) (jApp y) := by
  have h := ax_elem hM (mem 0 1) (Function.update (fun _ => y) 0 x)
  simpa [realize_mem, Function.comp] using h

private lemma j_emp {e : M} (he : IsEmpZ e) : jApp e = e := by
  have hel := (ax_elem hM (isEmpty 0) (fun _ => e)).mp
  have hje : IsEmpZ (jApp e) := by
    simpa [r_isEmpty (x := 0) _ (by omega), Function.comp] using
      hel (by simpa [r_isEmpty (x := 0) _ (by omega)] using he)
  exact emp_uniq hM hje he

private lemma j_succ {s a : M} (hs : IsSuccZ s a) : IsSuccZ (jApp s) (jApp a) := by
  have hel := (ax_elem hM (isSucc 0 1) (Function.update (fun _ => a) 0 s)).mp
  simpa [r_isSucc (s := 0) (z := 1) _ (by omega) (by omega), Function.comp] using
    hel (by simpa [r_isSucc (s := 0) (z := 1) _ (by omega) (by omega)] using hs)

private lemma j_omega {w : M} (hw : IsOmegaZ w) : jApp w = w := by
  have hel := (ax_elem hM (isOmega 0) (fun _ => w)).mp
  have hjw : IsOmegaZ (jApp w) := by
    simpa [r_isOmega (w := 0) _ (Or.inl (by omega)), Function.comp] using
      hel (by simpa [r_isOmega (w := 0) _ (Or.inl (by omega))] using hw)
  exact ax_ext hM (jApp w) w fun z => ⟨fun h => hjw.2 w hw.1 z h, fun h => hw.2 (jApp w) hjw.1 z h⟩

private lemma j_pairIn (f a b : M) : PairInZ f a b ↔ PairInZ (jApp f) (jApp a) (jApp b) := by
  let v : ℕ → M := Function.update (Function.update (fun _ => b) 0 f) 1 a
  have hel := ax_elem hM (pairIn 0 1 2) v
  simpa [v, r_pairIn (f := 0) (a := 1) (b := 2) _ (by omega)
    ⟨by omega, by omega, by omega, by omega⟩ ⟨by omega, by omega, by omega⟩, Function.comp] using hel

private lemma j_fun_iff (f A B : M) : IsFunZ f A B ↔ IsFunZ (jApp f) (jApp A) (jApp B) := by
  let v : ℕ → M := Function.update (Function.update (fun _ => B) 0 f) 1 A
  have hel := ax_elem hM (isFunF 0 1 2) v
  have h1 := r_isFunF (M := M) v (f := 0) (A := 1) (B := 2) (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega))
  have h2 := r_isFunF (M := M) (jApp ∘ v) (f := 0) (A := 1) (B := 2) (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega))
  rw [h1, h2] at hel
  simpa [v, Function.comp] using hel

private lemma j_ord (α : M) : IsOrdZ α ↔ IsOrdZ (jApp α) := by
  have hel := ax_elem hM (isOrdF 0) (fun _ => α)
  simpa [r_isOrdF (α := 0) _ (Or.inl (by omega)), Function.comp] using hel

private lemma j_limOrd (η : M) : IsLimOrdZ η ↔ IsLimOrdZ (jApp η) := by
  have hel := ax_elem hM (isLimOrdF 0) (fun _ => η)
  simpa [r_isLimOrdF (η := 0) _ (Or.inl (by omega)), Function.comp] using hel

private lemma j_addSeq {e γ₀ θ δ : M} (h : IsAddSeq e γ₀ θ δ) :
    IsAddSeq (jApp e) (jApp γ₀) (jApp θ) (jApp δ) := by
  let v : ℕ → M := Function.update (Function.update (Function.update (fun _ => δ) 0 e) 1 γ₀) 2 θ
  have h0 : Formula.Realize (isAddSeqF 0 1 2 3) v := by
    rw [r_isAddSeqF v (e := 0) (γ₀ := 1) (θ := 2) (δ := 3) (by omega) (by omega) (by omega) (by omega)]
    simpa [v] using h
  have h1 := (ax_elem hM (isAddSeqF 0 1 2 3) v).mp h0
  rw [r_isAddSeqF (jApp ∘ v) (e := 0) (γ₀ := 1) (θ := 2) (δ := 3) (by omega) (by omega) (by omega) (by omega)] at h1
  simpa [v, Function.comp] using h1

private lemma j_normSeq {x f α₀ δ : M} (h : IsNormSeq x f α₀ δ) :
    IsNormSeq (jApp x) (jApp f) (jApp α₀) (jApp δ) := by
  let v : ℕ → M := Function.update (Function.update (Function.update (fun _ => δ) 0 x) 1 f) 2 α₀
  have h0 : Formula.Realize (isNormSeqF 0 1 2 3) v := by
    rw [r_isNormSeqF v (x := 0) (f := 1) (α₀ := 2) (δ := 3) (by omega) (by omega) (by omega) (by omega)]
    simpa [v] using h
  have h1 := (ax_elem hM (isNormSeqF 0 1 2 3) v).mp h0
  rw [r_isNormSeqF (jApp ∘ v) (x := 0) (f := 1) (α₀ := 2) (δ := 3) (by omega) (by omega) (by omega) (by omega)] at h1
  simpa [v, Function.comp] using h1

private lemma j_contIncSeq {c κ δ : M} (h : IsContIncSeq c κ δ) :
    IsContIncSeq (jApp c) (jApp κ) (jApp δ) := by
  let v : ℕ → M := Function.update (Function.update (fun _ => δ) 0 c) 1 κ
  have h0 : Formula.Realize (isContIncSeqF 0 1 2) v := by
    rw [r_isContIncSeqF v (c := 0) (κ := 1) (δ := 2) (by omega) (by omega) (by omega)]
    simpa [v] using h
  have h1 := (ax_elem hM (isContIncSeqF 0 1 2) v).mp h0
  rw [r_isContIncSeqF (jApp ∘ v) (c := 0) (κ := 1) (δ := 2) (by omega) (by omega) (by omega)] at h1
  simpa [v, Function.comp] using h1

private lemma j_union_img {u η s : M}
    (h : ∀ z : M, MemZ z u ↔ ∃ τ a : M, MemZ τ η ∧ PairInZ s τ a ∧ MemZ z a) :
    ∀ z : M, MemZ z (jApp u) ↔ ∃ τ a : M, MemZ τ (jApp η) ∧ PairInZ (jApp s) τ a ∧ MemZ z a := by
  let v : ℕ → M := Function.update (Function.update (fun _ => s) 0 u) 1 η
  have h0 : Formula.Realize (unionImgF 0 1 2) v := by
    rw [r_unionImgF v (u := 0) (η := 1) (s := 2) (by omega) (by omega) (by omega)]
    simpa [v] using h
  have h1 := (ax_elem hM (unionImgF 0 1 2) v).mp h0
  rw [r_unionImgF (jApp ∘ v) (u := 0) (η := 1) (s := 2) (by omega) (by omega) (by omega)] at h1
  simpa [v, Function.comp] using h1

private lemma j_unb_move {f δ : M}
    (h : ∀ γ : M, MemZ γ (jApp δ) →
      ∃ β y : M, MemZ β (jApp δ) ∧ (MemZ γ β ∨ γ = β) ∧ PairInZ (jApp f) β y ∧ MemZ β y) :
    ∀ γ : M, MemZ γ δ →
      ∃ β y : M, MemZ β δ ∧ (MemZ γ β ∨ γ = β) ∧ PairInZ f β y ∧ MemZ β y := by
  let v : ℕ → M := Function.update (fun _ => δ) 0 f
  have h1 : Formula.Realize (unbMoveF 0 1) (jApp ∘ v) := by
    rw [r_unbMoveF (jApp ∘ v) (f := 0) (δ := 1) (by omega) (by omega)]
    simpa [v, Function.comp] using h
  have h0 := (ax_elem hM (unbMoveF 0 1) v).mpr h1
  rw [r_unbMoveF v (f := 0) (δ := 1) (by omega) (by omega)] at h0
  simpa [v] using h0

private lemma j_fixes_omega {w : M} (hw : IsOmegaZ w) : ∀ n : M, MemZ n w → jApp n = n := by
  let fixF : SFormulaJ := Term.equal (jTerm 0) (Term.var 0)
  have hSafe : SafeJ fixF := bandJ_jEq (Or.inl (by omega)) (Or.inl (by omega))
  have h := omega_indJ hM hw fixF hSafe (fun _ => w)
    (fun e he => by simpa [fixF, Formula.realize_equal, realize_jTerm] using j_emp hM he)
    (fun n s _ hs ih => by
      have hjn : jApp n = n := by simpa [fixF, Formula.realize_equal, realize_jTerm] using ih
      have hjs : IsSuccZ (jApp s) n := hjn ▸ j_succ hM hs
      have hjeq : jApp s = s := succ_uniq hM hjs hs
      simpa [fixF, Formula.realize_equal, realize_jTerm] using hjeq)
  intro n hnw
  simpa [fixF, Formula.realize_equal, realize_jTerm] using h n hnw

private lemma j_ord_le {α : M} (hα : IsOrdZ α) : MemZ α (jApp α) ∨ α = jApp α := by
  by_contra hno
  have hlt0 : MemZ (jApp α) α := by
    rcases ord_trichotomy hM hα ((j_ord hM α).mp hα) with h | h | h
    · exact absurd (Or.inl h) hno
    · exact absurd (Or.inr h) hno
    · exact h
  obtain ⟨s, hs⟩ := exists_succ hM α
  let downF : SFormulaJ := jMemVar 0 0
  have hSafe : SafeJ downF := bandJ_jMemVar (Or.inl (by omega)) (Or.inl (by omega))
  obtain ⟨B, hB⟩ := ax_sepJ hM downF 0 (by omega) hSafe s (fun _ => α)
  have hBspec : ∀ γ : M, MemZ γ B ↔ MemZ γ s ∧ MemZ (jApp γ) γ := fun γ => by
    rw [hB γ, realize_jMemVar]; simp
  obtain ⟨γ, hγB, hmin⟩ := ax_found hM B ⟨α, (hBspec α).mpr ⟨(hs α).mpr (Or.inr rfl), hlt0⟩⟩
  obtain ⟨hγs, hjγlt⟩ := (hBspec γ).mp hγB
  have hjγs : MemZ (jApp γ) s := (ord_succ hα hs).1 γ hγs (jApp γ) hjγlt
  exact hmin (jApp γ) ⟨hjγlt, (hBspec (jApp γ)).mpr ⟨hjγs, (j_mem hM (jApp γ) γ).mp hjγlt⟩⟩

private lemma omega_mem_crit {w κ : M} (hw : IsOmegaZ w) (hκ : IsCritPointJ κ) : MemZ w κ := by
  rcases ord_trichotomy hM (omega_ord hM hw) hκ.1 with hlt | rfl | hgt
  · exact hlt
  · exact absurd (j_omega hM hw) hκ.2.1
  · exact absurd (j_fixes_omega hM hw κ hgt) hκ.2.1

private lemma crit_limOrd {w κ : M} (hw : IsOmegaZ w) (hκ : IsCritPointJ κ) : IsLimOrdZ κ := by
  have hwκ : MemZ w κ := omega_mem_crit hM hw hκ
  refine ⟨hκ.1, ⟨w, hwκ⟩, fun τ hτκ => ?_⟩
  obtain ⟨s, hs⟩ := exists_succ hM τ
  rcases ord_succ_le_of_lt hM (ord_mem hκ.1 hτκ) hκ.1 hs hτκ with hlt | rfl
  · exact ⟨s, hs, hlt⟩
  · have hjs : IsSuccZ (jApp s) τ := hκ.2.2 τ hτκ ▸ j_succ hM hs
    exact absurd (succ_uniq hM hjs hs) hκ.2.1

private lemma reg_limOrd {w δ : M} (hw : IsOmegaZ w) (hδ : IsRegularCardZ δ) : IsLimOrdZ δ := by
  obtain ⟨e, he, hew⟩ := hw.1.1
  obtain ⟨one, hone, honew⟩ := hw.1.2 e hew
  obtain ⟨w', hw', hw'δ⟩ := hδ.2.1
  have hweq : w = w' := ax_ext hM w w' fun z => ⟨fun h => hw.2 w' hw'.1 z h, fun h => hw'.2 w hw.1 z h⟩
  subst hweq
  have honeδ : MemZ one δ := by
    obtain ⟨two, htwo, htwow⟩ := hw.1.2 one honew
    exact hw'δ one honew
  refine ⟨hδ.1.1, ⟨e, hw'δ e hew⟩, fun γ hγδ => ?_⟩
  obtain ⟨p, hp⟩ := exists_kpair hM e γ
  obtain ⟨g, hg⟩ := exists_sing hM p
  have hg_fun : IsFunZ g one δ := by
    refine ⟨fun a ha => ?_, fun a b₁ b₂ ha ⟨p1, hp1, h1⟩ ⟨p2, hp2, h2⟩ => ?_⟩
    · rcases (hone a).mp ha with hae | rfl
      · exact absurd hae (he a)
      · exact ⟨γ, hγδ, p, hp, (hg p).mpr rfl⟩
    · rw [(hg p1).mp h1] at hp1; rw [(hg p2).mp h2] at hp2
      exact (kpair_inj hM hp1 hp2).2
  obtain ⟨η, hηδ, hbd⟩ := hδ.2.2 one honeδ g hg_fun
  have hγη : MemZ γ η := hbd e γ ((hone e).mpr (Or.inr rfl)) ⟨p, hp, (hg p).mpr rfl⟩
  obtain ⟨s, hs⟩ := exists_succ hM γ
  rcases ord_succ_le_of_lt hM (ord_mem hδ.1.1 hγδ) (ord_mem hδ.1.1 hηδ) hs hγη with hlt | rfl
  · exact ⟨s, hs, hδ.1.1.1 η hηδ s hlt⟩
  · exact ⟨s, hs, hηδ⟩

/-! ### Part 4: Generic transfinite recursion below a regular cardinal `δ` in pure `ZF(j)` -/

/-- Partial recursive sequence on `succ η` with values in `δ`, base `a₀`, successor step `Step`,
and union at nonzero limit stages. -/
def IsRecSeq (Step : M → M → Prop) (a₀ δ η s : M) : Prop :=
  IsOrdZ η ∧
  ∃ a : M, IsSuccZ a η ∧
    (∀ p : M, MemZ p s → ∃ ξ : M, MemZ ξ a ∧ ∃ y : M, IsPairZ p ξ y) ∧
    (∀ ξ : M, MemZ ξ a → ∃ y : M, MemZ y δ ∧ PairInZ s ξ y) ∧
    (∀ ξ y₁ y₂ : M, PairInZ s ξ y₁ → PairInZ s ξ y₂ → y₁ = y₂) ∧
    (∀ e : M, IsEmpZ e → PairInZ s e a₀) ∧
    (∀ ξ ξ' y₁ y₂ : M, MemZ ξ η → IsSuccZ ξ' ξ → PairInZ s ξ y₁ → PairInZ s ξ' y₂ → Step y₁ y₂) ∧
    (∀ lam y : M, MemZ lam a → IsLimOrdZ lam → PairInZ s lam y →
      ∀ z : M, MemZ z y ↔ ∃ τ u : M, MemZ τ lam ∧ PairInZ s τ u ∧ MemZ z u)

private lemma rec_restrict {Step : M → M → Prop} {a₀ δ η β a s : M}
    (hs : IsRecSeq Step a₀ δ η s) (ha : IsSuccZ a η) (hβa : MemZ β a) :
    ∃ s' : M, IsRecSeq Step a₀ δ β s' ∧
      ∀ ξ y : M, PairInZ s' ξ y ↔ ∃ b : M, IsSuccZ b β ∧ MemZ ξ b ∧ PairInZ s ξ y := by
  obtain ⟨hηOrd, a', ha', hs_p, hs_d, hs_f, hs_0, hs_st, hs_lim⟩ := hs
  rw [succ_uniq hM ha' ha] at hs_p hs_d hs_lim
  have haOrd : IsOrdZ a := ord_succ hηOrd ha
  have hβOrd : IsOrdZ β := ord_mem haOrd hβa
  obtain ⟨b, hb⟩ := exists_succ hM β
  have hbOrd : IsOrdZ b := ord_succ hβOrd hb
  have hb_sub_a : SubZ b a := fun ξ hξb => by
    rcases (hb ξ).mp hξb with hξβ | rfl
    · exact haOrd.1 β hβa ξ hξβ
    · exact hβa
  let φ : SFormulaJ := exJ 20 (memJ 20 1 ⊓ exJ 21 (incl.onBoundedFormula (isPair 0 20 21)))
  have hSafe : SafeJ φ :=
    bandJ_exJ (bandJ_inf (bandJ_memJ (Or.inl (by omega)) (Or.inl (by omega)))
      (bandJ_exJ (bandJ_of_band (band_isPair (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega))))))
  obtain ⟨s', hs'⟩ := ax_sepJ hM φ 0 (by omega) hSafe s (Function.update (fun _ => s) 1 b)
  have hs'_mem : ∀ p : M, MemZ p s' ↔ MemZ p s ∧ ∃ ξ : M, MemZ ξ b ∧ ∃ y : M, IsPairZ p ξ y := fun p => by
    rw [hs' p]
    refine and_congr_right fun _ => ?_
    simp [φ, realize_exJ, Formula.realize_inf, realize_memJ, realize_onBoundedFormula_formula,
      r_isPair (z := 0) (a := 20) (b := 21) _ (by omega)
        ⟨by omega, by omega, by omega⟩ ⟨by omega, by omega⟩]
  have hs'_pair : ∀ ξ y : M, PairInZ s' ξ y ↔ MemZ ξ b ∧ PairInZ s ξ y := by
    intro ξ y
    constructor
    · rintro ⟨p, hp, hps'⟩
      obtain ⟨hps, ξ', hξ'b, y', hp'⟩ := (hs'_mem p).mp hps'
      have hξeq : ξ = ξ' := (kpair_inj hM hp hp').1
      exact ⟨hξeq ▸ hξ'b, p, hp, hps⟩
    · rintro ⟨hξb, p, hp, hps⟩
      exact ⟨p, hp, (hs'_mem p).mpr ⟨hps, ξ, hξb, y, hp⟩⟩
  refine ⟨s', ⟨hβOrd, b, hb, ?_, ?_, ?_, ?_, ?_, ?_⟩, fun ξ y => ?_⟩
  · intro p hps'; exact ((hs'_mem p).mp hps').2
  · intro ξ hξb
    obtain ⟨y, hyδ, hy⟩ := hs_d ξ (hb_sub_a ξ hξb)
    exact ⟨y, hyδ, (hs'_pair ξ y).mpr ⟨hξb, hy⟩⟩
  · intro ξ y₁ y₂ h1 h2
    exact hs_f ξ y₁ y₂ ((hs'_pair ξ y₁).mp h1).2 ((hs'_pair ξ y₂).mp h2).2
  · intro e he
    have heb : MemZ e b := by
      rcases ord_trichotomy hM (ord_emp he) hβOrd with hlt | rfl | hgt
      · exact (hb e).mpr (Or.inl hlt)
      · exact (hb e).mpr (Or.inr rfl)
      · exact absurd hgt (he β)
    exact (hs'_pair e a₀).mpr ⟨heb, hs_0 e he⟩
  · intro ξ ξ' y₁ y₂ hξβ hξ' h1 h2
    have hξη : MemZ ξ η := by
      rcases (ha β).mp hβa with hβη | rfl
      · exact hηOrd.1 β hβη ξ hξβ
      · exact hξβ
    exact hs_st ξ ξ' y₁ y₂ hξη hξ' ((hs'_pair ξ y₁).mp h1).2 ((hs'_pair ξ' y₂).mp h2).2
  · intro lam y hlam hlim hy z
    rw [hs_lim lam y (hb_sub_a lam hlam) hlim ((hs'_pair lam y).mp hy).2 z]
    constructor
    · rintro ⟨τ, u, hτl, hτu, hzu⟩
      exact ⟨τ, u, hτl, (hs'_pair τ u).mpr ⟨hbOrd.1 lam hlam τ hτl, hτu⟩, hzu⟩
    · rintro ⟨τ, u, hτl, hτu, hzu⟩
      exact ⟨τ, u, hτl, ((hs'_pair τ u).mp hτu).2, hzu⟩
  · rw [hs'_pair]
    exact ⟨fun ⟨h1, h2⟩ => ⟨b, hb, h1, h2⟩, fun ⟨b', hb', h1, h2⟩ => ⟨succ_uniq hM hb' hb ▸ h1, h2⟩⟩

private lemma rec_uniq {Step : M → M → Prop} {a₀ δ η s₁ s₂ : M}
    (hStep_uniq : ∀ x y₁ y₂ : M, MemZ x δ → Step x y₁ → Step x y₂ → y₁ = y₂)
    (h1 : IsRecSeq Step a₀ δ η s₁) (h2 : IsRecSeq Step a₀ δ η s₂) : s₁ = s₂ := by
  obtain ⟨hηOrd, a, ha, h1_p, h1_d, h1_f, h1_0, h1_st, h1_lim⟩ := h1
  obtain ⟨_, a₂, ha₂, h2_p, h2_d, h2_f, h2_0, h2_st, h2_lim⟩ := h2
  rw [succ_uniq hM ha₂ ha] at h2_p h2_d h2_lim
  have haOrd : IsOrdZ a := ord_succ hηOrd ha
  let φ : SFormulaJ := exJ 20 (exJ 21
    (incl.onBoundedFormula (pairIn 1 0 20) ⊓ incl.onBoundedFormula (pairIn 2 0 21) ⊓ ∼(eqJ 20 21)))
  have hSafe : SafeJ φ :=
    bandJ_exJ (bandJ_exJ (bandJ_inf (bandJ_inf
      (bandJ_of_band (band_pairIn (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega))))
      (bandJ_of_band (band_pairIn (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega)))))
      (bandJ_not (bandJ_eqJ (Or.inl (by omega)) (Or.inl (by omega))))))
  let env : ℕ → M := Function.update (Function.update (fun _ => a) 1 s₁) 2 s₂
  obtain ⟨D, hD⟩ := ax_sepJ hM φ 0 (by omega) hSafe a env
  have hD_mem : ∀ ξ : M, MemZ ξ D ↔
      MemZ ξ a ∧ ∃ y₁ y₂ : M, PairInZ s₁ ξ y₁ ∧ PairInZ s₂ ξ y₂ ∧ y₁ ≠ y₂ := fun ξ => by
    rw [hD ξ]
    refine and_congr_right fun _ => ?_
    simp only [φ, realize_exJ, Formula.realize_inf, Formula.realize_not, realize_eqJ,
      realize_onBoundedFormula_formula,
      r_pairIn (f := 1) (a := 0) (b := 20) _ (by omega)
        ⟨by omega, by omega, by omega, by omega⟩ ⟨by omega, by omega, by omega⟩,
      r_pairIn (f := 2) (a := 0) (b := 21) _ (by omega)
        ⟨by omega, by omega, by omega, by omega⟩ ⟨by omega, by omega, by omega⟩, env]
    simp [and_assoc]
  have hD_emp : ∀ ξ : M, ¬ MemZ ξ D := by
    intro ξ₀ hξ₀
    obtain ⟨ξ, hξD, hmin⟩ := ax_found hM D ⟨ξ₀, hξ₀⟩
    obtain ⟨hξa, y₁, y₂, hy₁, hy₂, hne⟩ := (hD_mem ξ).mp hξD
    have hagree : ∀ τ u₁ u₂ : M, MemZ τ ξ → PairInZ s₁ τ u₁ → PairInZ s₂ τ u₂ → u₁ = u₂ := by
      intro τ u₁ u₂ hτξ hu₁ hu₂
      by_contra hune
      exact hmin τ ⟨hτξ, (hD_mem τ).mpr ⟨haOrd.1 ξ hξa τ hτξ, u₁, u₂, hu₁, hu₂, hune⟩⟩
    apply hne
    rcases ord_zero_or_succ_or_lim hM (ord_mem haOrd hξa) with hemp | ⟨τ, hτ⟩ | hlim
    · exact (h1_f ξ y₁ a₀ hy₁ (h1_0 ξ hemp)).trans (h2_f ξ y₂ a₀ hy₂ (h2_0 ξ hemp)).symm
    · have hτξ : MemZ τ ξ := (hτ τ).mpr (Or.inr rfl)
      have hτη : MemZ τ η := by
        rcases (ha ξ).mp hξa with hξη | rfl
        · exact hηOrd.1 ξ hξη τ hτξ
        · exact hτξ
      obtain ⟨u₁, hu₁δ, hu₁⟩ := h1_d τ (haOrd.1 ξ hξa τ hτξ)
      obtain ⟨u₂, _, hu₂⟩ := h2_d τ (haOrd.1 ξ hξa τ hτξ)
      have hu_eq : u₁ = u₂ := hagree τ u₁ u₂ hτξ hu₁ hu₂
      subst hu_eq
      exact hStep_uniq u₁ y₁ y₂ hu₁δ (h1_st τ ξ u₁ y₁ hτη hτ hu₁ hy₁) (h2_st τ ξ u₁ y₂ hτη hτ hu₂ hy₂)
    · apply ax_ext hM y₁ y₂
      intro z
      rw [h1_lim ξ y₁ hξa hlim hy₁ z, h2_lim ξ y₂ hξa hlim hy₂ z]
      constructor
      · rintro ⟨τ, u₁, hτξ, hu₁, hzu⟩
        obtain ⟨u₂, _, hu₂⟩ := h2_d τ (haOrd.1 ξ hξa τ hτξ)
        exact ⟨τ, u₂, hτξ, hu₂, hagree τ u₁ u₂ hτξ hu₁ hu₂ ▸ hzu⟩
      · rintro ⟨τ, u₂, hτξ, hu₂, hzu⟩
        obtain ⟨u₁, _, hu₁⟩ := h1_d τ (haOrd.1 ξ hξa τ hτξ)
        exact ⟨τ, u₁, hτξ, hu₁, (hagree τ u₁ u₂ hτξ hu₁ hu₂).symm ▸ hzu⟩
  apply ax_ext hM s₁ s₂
  intro p
  constructor
  · intro hp1
    obtain ⟨ξ, hξa, y₁, hpv₁⟩ := h1_p p hp1
    obtain ⟨y₂, _, p₂, hp₂, hp₂s2⟩ := h2_d ξ hξa
    have hyEq : y₁ = y₂ := by
      by_contra hne
      exact hD_emp ξ ((hD_mem ξ).mpr ⟨hξa, y₁, y₂, ⟨p, hpv₁, hp1⟩, ⟨p₂, hp₂, hp₂s2⟩, hne⟩)
    subst hyEq
    have hpEq : p = p₂ := ax_ext hM p p₂ fun w => (hpv₁ w).trans (hp₂ w).symm
    exact hpEq ▸ hp₂s2
  · intro hp2
    obtain ⟨ξ, hξa, y₂, hpv₂⟩ := h2_p p hp2
    obtain ⟨y₁, _, p₁, hp₁, hp₁s1⟩ := h1_d ξ hξa
    have hyEq : y₁ = y₂ := by
      by_contra hne
      exact hD_emp ξ ((hD_mem ξ).mpr ⟨hξa, y₁, y₂, ⟨p₁, hp₁, hp₁s1⟩, ⟨p, hpv₂, hp2⟩, hne⟩)
    subst hyEq
    have hpEq : p = p₁ := ax_ext hM p p₁ fun w => (hpv₂ w).trans (hp₁ w).symm
    exact hpEq ▸ hp₁s1

private lemma rec_agree {Step : M → M → Prop} {a₀ δ η₁ η₂ s₁ s₂ ξ y₁ y₂ : M}
    (hStep_uniq : ∀ x y₁ y₂ : M, MemZ x δ → Step x y₁ → Step x y₂ → y₁ = y₂)
    (h1 : IsRecSeq Step a₀ δ η₁ s₁) (h2 : IsRecSeq Step a₀ δ η₂ s₂)
    (hp₁ : PairInZ s₁ ξ y₁) (hp₂ : PairInZ s₂ ξ y₂) : y₁ = y₂ := by
  have ⟨_, a₁, ha₁, h1_p, _, _, _, _, _⟩ := h1
  have ⟨_, a₂, ha₂, h2_p, _, _, _, _, _⟩ := h2
  have hξa1 : MemZ ξ a₁ := by
    obtain ⟨p, hp, hps⟩ := hp₁
    obtain ⟨ξ', hξ', _, hp'⟩ := h1_p p hps
    rwa [(kpair_inj hM hp hp').1]
  have hξa2 : MemZ ξ a₂ := by
    obtain ⟨p, hp, hps⟩ := hp₂
    obtain ⟨ξ', hξ', _, hp'⟩ := h2_p p hps
    rwa [(kpair_inj hM hp hp').1]
  obtain ⟨r₁, hr₁, hr₁_p⟩ := rec_restrict hM h1 ha₁ hξa1
  obtain ⟨r₂, hr₂, hr₂_p⟩ := rec_restrict hM h2 ha₂ hξa2
  have hrEq : r₁ = r₂ := rec_uniq hM hStep_uniq hr₁ hr₂
  subst hrEq
  obtain ⟨b, hb⟩ := exists_succ hM ξ
  have hp1' : PairInZ r₁ ξ y₁ := (hr₁_p ξ y₁).mpr ⟨b, hb, (hb ξ).mpr (Or.inr rfl), hp₁⟩
  have hp2' : PairInZ r₁ ξ y₂ := (hr₂_p ξ y₂).mpr ⟨b, hb, (hb ξ).mpr (Or.inr rfl), hp₂⟩
  exact hr₁.2.choose_spec.2.2.2.1 ξ y₁ y₂ hp1' hp2'

/-- Formula `recF stepF` expressing `IsRecSeq Step a₀ δ η s` with `100 = η`, `101 = s`, `102 = a₀`, `103 = δ`. -/
noncomputable def recF (stepF : SFormulaJ) : SFormulaJ :=
  incl.onBoundedFormula (isOrdF 100) ⊓
  exJ 200 (incl.onBoundedFormula (isSucc 200 100) ⊓
    allJ 201 (memJ 201 101 ⟹ exJ 202 (memJ 202 200 ⊓ exJ 203 (incl.onBoundedFormula (isPair 201 202 203)))) ⊓
    allJ 202 (memJ 202 200 ⟹ exJ 203 (memJ 203 103 ⊓ incl.onBoundedFormula (pairIn 101 202 203))) ⊓
    allJ 202 (allJ 203 (allJ 204
      ((incl.onBoundedFormula (pairIn 101 202 203) ⊓ incl.onBoundedFormula (pairIn 101 202 204)) ⟹
        eqJ 203 204))) ⊓
    allJ 205 (incl.onBoundedFormula (isEmpty 205) ⟹ incl.onBoundedFormula (pairIn 101 205 102)) ⊓
    allJ 202 (allJ 206 (allJ 0 (allJ 1
      ((memJ 202 100 ⊓ incl.onBoundedFormula (isSucc 206 202) ⊓
        incl.onBoundedFormula (pairIn 101 202 0) ⊓ incl.onBoundedFormula (pairIn 101 206 1)) ⟹
        stepF)))) ⊓
    allJ 207 (allJ 203 ((memJ 207 200 ⊓ incl.onBoundedFormula (isLimOrdF 207) ⊓
      incl.onBoundedFormula (pairIn 101 207 203)) ⟹
      allJ 208 (memJ 208 203 ⇔
        exJ 209 (exJ 210 (memJ 209 207 ⊓ incl.onBoundedFormula (pairIn 101 209 210) ⊓ memJ 208 210))))))

omit [setLangJ.Structure M] hM in
private lemma safeJ_recF {stepF : SFormulaJ} (hStepSafe : StepSafeJ stepF) : SafeJ (recF stepF) :=
  bandJ_inf (bandJ_of_band (band_isOrdF (Or.inl (by omega))))
    (bandJ_exJ (bandJ_inf (bandJ_inf (bandJ_inf (bandJ_inf (bandJ_inf (bandJ_inf
      (bandJ_of_band (band_isSucc (Or.inl (by omega)) (Or.inl (by omega))))
      (bandJ_allJ (bandJ_imp (bandJ_memJ (Or.inl (by omega)) (Or.inl (by omega)))
        (bandJ_exJ (bandJ_inf (bandJ_memJ (Or.inl (by omega)) (Or.inl (by omega)))
          (bandJ_exJ (bandJ_of_band (band_isPair (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega))))))))))
      (bandJ_allJ (bandJ_imp (bandJ_memJ (Or.inl (by omega)) (Or.inl (by omega)))
        (bandJ_exJ (bandJ_inf (bandJ_memJ (Or.inl (by omega)) (Or.inl (by omega)))
          (bandJ_of_band (band_pairIn (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega)))))))))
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
        (bandJ_mono (by omega) hStepSafe)))))))
      (bandJ_allJ (bandJ_allJ (bandJ_imp
        (bandJ_inf (bandJ_inf (bandJ_memJ (Or.inl (by omega)) (Or.inl (by omega)))
          (bandJ_of_band (band_isLimOrdF (Or.inl (by omega)))))
          (bandJ_of_band (band_pairIn (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega)))))
        (bandJ_allJ (bandJ_iff (bandJ_memJ (Or.inl (by omega)) (Or.inl (by omega)))
          (bandJ_exJ (bandJ_exJ (bandJ_inf (bandJ_inf (bandJ_memJ (Or.inl (by omega)) (Or.inl (by omega)))
            (bandJ_of_band (band_pairIn (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega)))))
            (bandJ_memJ (Or.inl (by omega)) (Or.inl (by omega)))))))))))))

omit hM in
private lemma r_recF {stepF : SFormulaJ} (hStepSafe : StepSafeJ stepF) (vP : ℕ → M)
    (Step : M → M → Prop)
    (hStep_r : ∀ x y : M, Formula.Realize stepF (Function.update (Function.update vP 0 x) 1 y) ↔ Step x y)
    (v : ℕ → M) (a₀ δ η s : M)
    (hband : ∀ r : ℕ, BandVar 100 r → v r = vP r) (h102 : v 102 = a₀) (h103 : v 103 = δ) :
    Formula.Realize (recF stepF) (Function.update (Function.update v 100 η) 101 s) ↔
      IsRecSeq Step a₀ δ η s := by
  have hstep_congr : ∀ a ξ ξ' y₁ y₂ : M,
      Formula.Realize stepF
        (Function.update (Function.update (Function.update (Function.update (Function.update
          (Function.update (Function.update v 100 η) 101 s) 200 a) 202 ξ) 206 ξ') 0 y₁) 1 y₂) ↔
      Step y₁ y₂ := by
    intro a ξ ξ' y₁ y₂
    rw [← hStep_r y₁ y₂]
    refine realize_congr_freeVar fun r hr => ?_
    have hbr := hStepSafe r hr
    by_cases h1 : r = 1
    · subst h1; simp
    · by_cases h0 : r = 0
      · subst h0; simp [h1]
      · have hne100 : r ≠ 100 := by rcases hbr with h | h <;> omega
        have hne101 : r ≠ 101 := by rcases hbr with h | h <;> omega
        have hne200 : r ≠ 200 := by rcases hbr with h | h <;> omega
        have hne202 : r ≠ 202 := by rcases hbr with h | h <;> omega
        have hne206 : r ≠ 206 := by rcases hbr with h | h <;> omega
        simp only [Function.update_of_ne h1, Function.update_of_ne h0,
          Function.update_of_ne hne206, Function.update_of_ne hne202,
          Function.update_of_ne hne200, Function.update_of_ne hne101,
          Function.update_of_ne hne100]
        exact hband r hbr
  simp only [recF, IsRecSeq, Formula.realize_inf, Formula.realize_imp, Formula.realize_iff,
    realize_exJ, realize_allJ, realize_memJ, realize_eqJ, realize_onBoundedFormula_formula,
    r_isOrdF (α := 100) _ (Or.inl (by omega)),
    r_isSucc (s := 200) (z := 100) _ (by omega) (by omega),
    r_isPair (z := 201) (a := 202) (b := 203) _ (by omega)
      ⟨by omega, by omega, by omega⟩ ⟨by omega, by omega⟩,
    r_pairIn (f := 101) (a := 202) (b := 203) _ (by omega)
      ⟨by omega, by omega, by omega, by omega⟩ ⟨by omega, by omega, by omega⟩,
    r_pairIn (f := 101) (a := 202) (b := 204) _ (by omega)
      ⟨by omega, by omega, by omega, by omega⟩ ⟨by omega, by omega, by omega⟩,
    r_isEmpty (x := 205) _ (by omega),
    r_pairIn (f := 101) (a := 205) (b := 102) _ (by omega)
      ⟨by omega, by omega, by omega, by omega⟩ ⟨by omega, by omega, by omega⟩,
    r_isSucc (s := 206) (z := 202) _ (by omega) (by omega),
    r_pairIn (f := 101) (a := 202) (b := 0) _ (by omega)
      ⟨by omega, by omega, by omega, by omega⟩ ⟨by omega, by omega, by omega⟩,
    r_pairIn (f := 101) (a := 206) (b := 1) _ (by omega)
      ⟨by omega, by omega, by omega, by omega⟩ ⟨by omega, by omega, by omega⟩,
    r_isLimOrdF (η := 207) _ (Or.inl (by omega)),
    r_pairIn (f := 101) (a := 207) (b := 203) _ (by omega)
      ⟨by omega, by omega, by omega, by omega⟩ ⟨by omega, by omega, by omega⟩,
    r_pairIn (f := 101) (a := 209) (b := 210) _ (by omega)
      ⟨by omega, by omega, by omega, by omega⟩ ⟨by omega, by omega, by omega⟩,
    hstep_congr]
  simp only [Function.update_self,
    Function.update_of_ne (by omega : (100 : ℕ) ≠ 101),
    Function.update_of_ne (by omega : (100 : ℕ) ≠ 200),
    Function.update_of_ne (by omega : (100 : ℕ) ≠ 202),
    Function.update_of_ne (by omega : (100 : ℕ) ≠ 206),
    Function.update_of_ne (by omega : (100 : ℕ) ≠ 0),
    Function.update_of_ne (by omega : (100 : ℕ) ≠ 1),
    Function.update_of_ne (by omega : (101 : ℕ) ≠ 200),
    Function.update_of_ne (by omega : (101 : ℕ) ≠ 201),
    Function.update_of_ne (by omega : (101 : ℕ) ≠ 202),
    Function.update_of_ne (by omega : (101 : ℕ) ≠ 203),
    Function.update_of_ne (by omega : (101 : ℕ) ≠ 204),
    Function.update_of_ne (by omega : (101 : ℕ) ≠ 205),
    Function.update_of_ne (by omega : (101 : ℕ) ≠ 206),
    Function.update_of_ne (by omega : (101 : ℕ) ≠ 207),
    Function.update_of_ne (by omega : (101 : ℕ) ≠ 208),
    Function.update_of_ne (by omega : (101 : ℕ) ≠ 209),
    Function.update_of_ne (by omega : (101 : ℕ) ≠ 210),
    Function.update_of_ne (by omega : (101 : ℕ) ≠ 0),
    Function.update_of_ne (by omega : (101 : ℕ) ≠ 1),
    Function.update_of_ne (by omega : (102 : ℕ) ≠ 100),
    Function.update_of_ne (by omega : (102 : ℕ) ≠ 101),
    Function.update_of_ne (by omega : (102 : ℕ) ≠ 200),
    Function.update_of_ne (by omega : (102 : ℕ) ≠ 205),
    Function.update_of_ne (by omega : (103 : ℕ) ≠ 100),
    Function.update_of_ne (by omega : (103 : ℕ) ≠ 101),
    Function.update_of_ne (by omega : (103 : ℕ) ≠ 200),
    Function.update_of_ne (by omega : (103 : ℕ) ≠ 202),
    Function.update_of_ne (by omega : (103 : ℕ) ≠ 203),
    Function.update_of_ne (by omega : (200 : ℕ) ≠ 201),
    Function.update_of_ne (by omega : (200 : ℕ) ≠ 202),
    Function.update_of_ne (by omega : (200 : ℕ) ≠ 203),
    Function.update_of_ne (by omega : (200 : ℕ) ≠ 207),
    Function.update_of_ne (by omega : (201 : ℕ) ≠ 202),
    Function.update_of_ne (by omega : (201 : ℕ) ≠ 203),
    Function.update_of_ne (by omega : (202 : ℕ) ≠ 203),
    Function.update_of_ne (by omega : (202 : ℕ) ≠ 204),
    Function.update_of_ne (by omega : (202 : ℕ) ≠ 206),
    Function.update_of_ne (by omega : (202 : ℕ) ≠ 0),
    Function.update_of_ne (by omega : (202 : ℕ) ≠ 1),
    Function.update_of_ne (by omega : (203 : ℕ) ≠ 204),
    Function.update_of_ne (by omega : (203 : ℕ) ≠ 208),
    Function.update_of_ne (by omega : (206 : ℕ) ≠ 0),
    Function.update_of_ne (by omega : (206 : ℕ) ≠ 1),
    Function.update_of_ne (by omega : (0 : ℕ) ≠ 1),
    Function.update_of_ne (by omega : (207 : ℕ) ≠ 203),
    Function.update_of_ne (by omega : (207 : ℕ) ≠ 208),
    Function.update_of_ne (by omega : (207 : ℕ) ≠ 209),
    Function.update_of_ne (by omega : (207 : ℕ) ≠ 210),
    Function.update_of_ne (by omega : (208 : ℕ) ≠ 209),
    Function.update_of_ne (by omega : (208 : ℕ) ≠ 210),
    Function.update_of_ne (by omega : (209 : ℕ) ≠ 210),
    h102, h103]
  refine and_congr_right fun _ => exists_congr fun a => ?_
  constructor
  · rintro ⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩
    refine ⟨h1, h2, h3, fun ξ y₁ y₂ p1 p2 => h4 ξ y₁ y₂ ⟨p1, p2⟩, h5,
      fun ξ ξ' y₁ y₂ a1 a2 a3 a4 => h6 ξ ξ' y₁ y₂ ⟨⟨⟨a1, a2⟩, a3⟩, a4⟩,
      fun lam y a1 a2 a3 z => ?_⟩
    simpa [and_assoc] using h7 lam y ⟨⟨a1, a2⟩, a3⟩ z
  · rintro ⟨h1, h2, h3, h4, h5, h6, h7⟩
    refine ⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, fun ξ y₁ y₂ ⟨p1, p2⟩ => h4 ξ y₁ y₂ p1 p2⟩, h5⟩,
      fun ξ ξ' y₁ y₂ ⟨⟨⟨a1, a2⟩, a3⟩, a4⟩ => h6 ξ ξ' y₁ y₂ a1 a2 a3 a4⟩,
      fun lam y ⟨⟨a1, a2⟩, a3⟩ z => ?_⟩
    simpa [and_assoc] using h7 lam y a1 a2 a3 z

private lemma rec_zero {Step : M → M → Prop} {a₀ δ e : M} (ha₀ : MemZ a₀ δ) (he : IsEmpZ e) :
    ∃ s : M, IsRecSeq Step a₀ δ e s := by
  obtain ⟨a, ha⟩ := exists_succ hM e
  obtain ⟨p₀, hp₀⟩ := exists_kpair hM e a₀
  obtain ⟨s, hs⟩ := exists_sing hM p₀
  have hsp : ∀ ξ y : M, PairInZ s ξ y ↔ ξ = e ∧ y = a₀ := fun ξ y => by
    constructor
    · rintro ⟨p, hp, hps⟩
      rw [(hs p).mp hps] at hp
      exact kpair_inj hM hp hp₀
    · rintro ⟨rfl, rfl⟩
      exact ⟨p₀, hp₀, (hs p₀).mpr rfl⟩
  refine ⟨s, ord_emp he, a, ha, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro p hps
    rw [(hs p).mp hps]
    exact ⟨e, (ha e).mpr (Or.inr rfl), a₀, hp₀⟩
  · intro ξ hξa
    rcases (ha ξ).mp hξa with hξe | hξeq
    · exact absurd hξe (he ξ)
    · exact ⟨a₀, ha₀, (hsp ξ a₀).mpr ⟨hξeq, rfl⟩⟩
  · intro ξ y₁ y₂ h1 h2
    rw [((hsp ξ y₁).mp h1).2, ((hsp ξ y₂).mp h2).2]
  · intro e' he'
    exact (hsp e' a₀).mpr ⟨emp_uniq hM he' he, rfl⟩
  · intro ξ _ _ _ hξe; exact absurd hξe (he ξ)
  · intro lam _ hlam hlim
    rcases (ha lam).mp hlam with hle | rfl
    · exact absurd hle (he lam)
    · obtain ⟨z, hz⟩ := hlim.2.1; exact absurd hz (he z)

private lemma rec_succ_step {Step : M → M → Prop} {a₀ δ τ η sτ : M}
    (hsτ : IsRecSeq Step a₀ δ τ sτ) (hη : IsSuccZ η τ)
    (hStep_tot : ∀ x : M, MemZ x δ → ∃ y : M, MemZ y δ ∧ Step x y) :
    ∃ s : M, IsRecSeq Step a₀ δ η s := by
  obtain ⟨hτOrd, aτ, haτ, hτ_p, hτ_d, hτ_f, hτ_0, hτ_st, hτ_lim⟩ := hsτ
  rw [succ_uniq hM haτ hη] at hτ_p hτ_d hτ_lim
  have hηOrd : IsOrdZ η := ord_succ hτOrd hη
  obtain ⟨aη, haη⟩ := exists_succ hM η
  obtain ⟨yτ, hyτδ, hyτ⟩ := hτ_d τ ((hη τ).mpr (Or.inr rfl))
  obtain ⟨yη, hyηδ, hstep⟩ := hStep_tot yτ hyτδ
  obtain ⟨pη, hpη⟩ := exists_kpair hM η yη
  obtain ⟨spη, hspη⟩ := exists_sing hM pη
  obtain ⟨s, hs⟩ := exists_bunion hM sτ spη
  have hpair_s : ∀ ξ y : M, PairInZ s ξ y ↔ PairInZ sτ ξ y ∨ (ξ = η ∧ y = yη) := fun ξ y => by
    constructor
    · rintro ⟨p, hp, hps⟩
      rcases (hs p).mp hps with hp1 | hp2
      · exact Or.inl ⟨p, hp, hp1⟩
      · rw [(hspη p).mp hp2] at hp
        exact Or.inr (kpair_inj hM hp hpη)
    · rintro (⟨p, hp, hp1⟩ | ⟨rfl, rfl⟩)
      · exact ⟨p, hp, (hs p).mpr (Or.inl hp1)⟩
      · exact ⟨pη, hpη, (hs pη).mpr (Or.inr ((hspη pη).mpr rfl))⟩
  have hdom_sτ : ∀ ξ y : M, PairInZ sτ ξ y → MemZ ξ η := by
    rintro ξ y ⟨p, hp, hps⟩
    obtain ⟨ξ', hξ', _, hp'⟩ := hτ_p p hps
    rwa [(kpair_inj hM hp hp').1]
  have hpair_lt : ∀ ξ y : M, MemZ ξ η → (PairInZ s ξ y ↔ PairInZ sτ ξ y) := fun ξ y hξη => by
    rw [hpair_s]
    constructor
    · rintro (h | ⟨hξeq, _⟩)
      · exact h
      · rw [hξeq] at hξη; exact absurd hξη (mem_irrefl hM η)
    · exact Or.inl
  refine ⟨s, hηOrd, aη, haη, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro p hps
    rcases (hs p).mp hps with hp1 | hp2
    · obtain ⟨ξ, hξη, y, hpv⟩ := hτ_p p hp1
      exact ⟨ξ, (haη ξ).mpr (Or.inl hξη), y, hpv⟩
    · rw [(hspη p).mp hp2]
      exact ⟨η, (haη η).mpr (Or.inr rfl), yη, hpη⟩
  · intro ξ hξa
    rcases (haη ξ).mp hξa with hξη | hξeq
    · obtain ⟨y, hyδ, hy⟩ := hτ_d ξ hξη
      exact ⟨y, hyδ, (hpair_s ξ y).mpr (Or.inl hy)⟩
    · exact ⟨yη, hyηδ, (hpair_s ξ yη).mpr (Or.inr ⟨hξeq, rfl⟩)⟩
  · intro ξ y₁ y₂ h1 h2
    rcases (hpair_s ξ y₁).mp h1 with h1' | ⟨hξeq, hy1⟩
    · rcases (hpair_s ξ y₂).mp h2 with h2' | ⟨hξeq2, _⟩
      · exact hτ_f ξ y₁ y₂ h1' h2'
      · rw [hξeq2] at h1'; exact absurd (hdom_sτ η y₁ h1') (mem_irrefl hM η)
    · rw [hξeq] at h2
      rcases (hpair_s η y₂).mp h2 with h2' | ⟨_, hy2⟩
      · exact absurd (hdom_sτ η y₂ h2') (mem_irrefl hM η)
      · exact hy1.trans hy2.symm
  · intro e he
    exact (hpair_s e a₀).mpr (Or.inl (hτ_0 e he))
  · intro ξ ξ' y₁ y₂ hξη hξ' h1 h2
    rcases (hη ξ).mp hξη with hξτ | hξeq
    · have hξ'η : MemZ ξ' η := by
        rcases ord_succ_le_of_lt hM (ord_mem hτOrd hξτ) hτOrd hξ' hξτ with hlt | hξ'eq
        · exact (hη ξ').mpr (Or.inl hlt)
        · exact (hη ξ').mpr (Or.inr hξ'eq)
      exact hτ_st ξ ξ' y₁ y₂ hξτ hξ' ((hpair_lt ξ y₁ hξη).mp h1) ((hpair_lt ξ' y₂ hξ'η).mp h2)
    · rw [hξeq] at hξ' h1 hξη
      have hξ'eq : ξ' = η := succ_uniq hM hξ' hη
      rw [hξ'eq] at h2
      have hy1 : y₁ = yτ := hτ_f τ y₁ yτ ((hpair_lt τ y₁ hξη).mp h1) hyτ
      have hy2 : y₂ = yη := by
        rcases (hpair_s η y₂).mp h2 with h2' | ⟨_, rfl⟩
        · exact absurd (hdom_sτ η y₂ h2') (mem_irrefl hM η)
        · rfl
      rw [hy1, hy2]
      exact hstep
  · intro lam y hlam hlim hy z
    have hlam_lt : MemZ lam η := by
      rcases (haη lam).mp hlam with hlt | hlameq
      · exact hlt
      · rw [hlameq] at hlim
        obtain ⟨s', hs', hs'η⟩ := hlim.2.2 τ ((hη τ).mpr (Or.inr rfl))
        rw [succ_uniq hM hs' hη] at hs'η
        exact absurd hs'η (mem_irrefl hM η)
    rw [hτ_lim lam y hlam_lt hlim ((hpair_lt lam y hlam_lt).mp hy) z]
    constructor
    · rintro ⟨ξ, u, hξl, hξu, hzu⟩
      exact ⟨ξ, u, hξl, (hpair_s ξ u).mpr (Or.inl hξu), hzu⟩
    · rintro ⟨ξ, u, hξl, hξu, hzu⟩
      exact ⟨ξ, u, hξl, (hpair_lt ξ u (hηOrd.1 lam hlam_lt ξ hξl)).mp hξu, hzu⟩

private lemma rec_lim_step {δ a₀ lam : M} (hδ : IsRegularCardZ δ)
    (hlamδ : MemZ lam δ) (hlim : IsLimOrdZ lam)
    (stepF : SFormulaJ) (hStepSafe : StepSafeJ stepF) (vP : ℕ → M)
    (Step : M → M → Prop)
    (hStep_r : ∀ x y : M, Formula.Realize stepF (Function.update (Function.update vP 0 x) 1 y) ↔ Step x y)
    (hStep_uniq : ∀ x y₁ y₂ : M, MemZ x δ → Step x y₁ → Step x y₂ → y₁ = y₂)
    (hprev : ∀ τ : M, MemZ τ lam → ∃ s : M, IsRecSeq Step a₀ δ τ s) :
    ∃ s : M, IsRecSeq Step a₀ δ lam s := by
  let vBase : ℕ → M := Function.update (Function.update vP 102 a₀) 103 δ
  have hvBase_band : ∀ r : ℕ, BandVar 100 r → vBase r = vP r := fun r hr => by
    have h1 : r ≠ 102 := by rcases hr with h | h <;> omega
    have h2 : r ≠ 103 := by rcases hr with h | h <;> omega
    simp [vBase, h1, h2]
  have hrec_base : ∀ τ s : M,
      Formula.Realize (recF stepF) (Function.update (Function.update vBase 100 τ) 101 s) ↔
        IsRecSeq Step a₀ δ τ s := fun τ s =>
    r_recF hStepSafe vP Step hStep_r vBase a₀ δ τ s hvBase_band
      (by simp [vBase]) (by simp [vBase])
  obtain ⟨C, hC⟩ := ax_collJ hM (recF stepF) 100 101 (by omega) (by omega) (by omega)
    (safeJ_recF hStepSafe) lam vBase (fun τ hτ => by
      obtain ⟨s, hs⟩ := hprev τ hτ
      exact ⟨s, (hrec_base τ s).mpr hs⟩)
  let keepF : SFormulaJ := exJ 100 (memJ 100 104 ⊓ recF stepF)
  have hSafeKeep : SafeJ keepF :=
    bandJ_exJ (bandJ_inf (bandJ_memJ (Or.inl (by omega)) (Or.inl (by omega))) (safeJ_recF hStepSafe))
  let vKeep : ℕ → M := Function.update vBase 104 lam
  obtain ⟨C', hC'⟩ := ax_sepJ hM keepF 101 (by omega) hSafeKeep C vKeep
  have hC'_spec : ∀ s : M, MemZ s C' ↔ MemZ s C ∧ ∃ τ : M, MemZ τ lam ∧ IsRecSeq Step a₀ δ τ s := fun s => by
    rw [hC' s]
    refine and_congr_right fun _ => ?_
    simp only [keepF, realize_exJ, Formula.realize_inf, realize_memJ]
    refine exists_congr fun τ => ?_
    have h104 : Function.update (Function.update vKeep 101 s) 100 τ 104 = lam := by
      simp [vKeep]
    rw [Function.update_self, h104]
    refine and_congr_right fun _ => ?_
    have heq : Function.update (Function.update vKeep 101 s) 100 τ =
        Function.update (Function.update vKeep 100 τ) 101 s :=
      Function.update_comm (by omega) _ _ _
    rw [heq]
    exact r_recF hStepSafe vP Step hStep_r vKeep a₀ δ τ s
      (fun r hr => by
        have h4 : r ≠ 104 := by rcases hr with h | h <;> omega
        simp [vKeep, h4, hvBase_band r hr])
      (by simp [vKeep, vBase]) (by simp [vKeep, vBase])
  obtain ⟨u, hu⟩ := ax_union hM C'
  have hu_pair_iff : ∀ ξ y : M, PairInZ u ξ y ↔ ∃ s : M, MemZ s C' ∧ PairInZ s ξ y := fun ξ y => by
    constructor
    · rintro ⟨p, hp, hpu⟩
      obtain ⟨s, hsC', hps⟩ := (hu p).mp hpu
      exact ⟨s, hsC', p, hp, hps⟩
    · rintro ⟨s, hsC', p, hp, hps⟩
      exact ⟨p, hp, (hu p).mpr ⟨s, hsC', hps⟩⟩
  have hu_elem : ∀ p : M, MemZ p u → ∃ ξ : M, MemZ ξ lam ∧ ∃ y : M, IsPairZ p ξ y := by
    intro p hpu
    obtain ⟨s, hsC', hps⟩ := (hu p).mp hpu
    obtain ⟨_, τ, hτl, hτOrd, aτ, haτ, hs_p, _⟩ := (hC'_spec s).mp hsC'
    obtain ⟨ξ, hξa, y, hpv⟩ := hs_p p hps
    obtain ⟨a', ha', ha'l⟩ := hlim.2.2 τ hτl
    rw [succ_uniq hM haτ ha'] at hξa
    exact ⟨ξ, hlim.1.1 a' ha'l ξ hξa, y, hpv⟩
  have hu_tot : ∀ ξ : M, MemZ ξ lam → ∃ y : M, MemZ y δ ∧ PairInZ u ξ y := by
    intro ξ hξl
    obtain ⟨s, hsC, hs⟩ := hC ξ hξl
    have hsRec : IsRecSeq Step a₀ δ ξ s := (hrec_base ξ s).mp hs
    have hsC' : MemZ s C' := (hC'_spec s).mpr ⟨hsC, ξ, hξl, hsRec⟩
    obtain ⟨_, aξ, haξ, _, hs_d, _⟩ := hsRec
    obtain ⟨y, hyδ, hy⟩ := hs_d ξ ((haξ ξ).mpr (Or.inr rfl))
    exact ⟨y, hyδ, (hu_pair_iff ξ y).mpr ⟨s, hsC', hy⟩⟩
  have hu_fun : ∀ ξ y₁ y₂ : M, PairInZ u ξ y₁ → PairInZ u ξ y₂ → y₁ = y₂ := by
    intro ξ y₁ y₂ h1 h2
    obtain ⟨s₁, hs₁C', hp₁⟩ := (hu_pair_iff ξ y₁).mp h1
    obtain ⟨s₂, hs₂C', hp₂⟩ := (hu_pair_iff ξ y₂).mp h2
    obtain ⟨_, τ₁, _, hrec₁⟩ := (hC'_spec s₁).mp hs₁C'
    obtain ⟨_, τ₂, _, hrec₂⟩ := (hC'_spec s₂).mp hs₂C'
    exact rec_agree hM hStep_uniq hrec₁ hrec₂ hp₁ hp₂
  have hu_isFun : IsFunZ u lam δ := ⟨hu_tot, fun ξ y₁ y₂ _ h1 h2 => hu_fun ξ y₁ y₂ h1 h2⟩
  obtain ⟨β, hβδ, hβbd⟩ := hδ.2.2 lam hlamδ u hu_isFun
  have hβOrd : IsOrdZ β := ord_mem hδ.1.1 hβδ
  let valF : SFormulaJ := exJ 20 (exJ 21 (memJ 20 1 ⊓ incl.onBoundedFormula (pairIn 2 20 21) ⊓ memJ 0 21))
  have hSafeVal : SafeJ valF :=
    bandJ_exJ (bandJ_exJ (bandJ_inf (bandJ_inf (bandJ_memJ (Or.inl (by omega)) (Or.inl (by omega)))
      (bandJ_of_band (band_pairIn (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega)))))
      (bandJ_memJ (Or.inl (by omega)) (Or.inl (by omega)))))
  let vVal : ℕ → M := Function.update (Function.update (fun _ => lam) 1 lam) 2 u
  obtain ⟨ylam, hylam⟩ := ax_sepJ hM valF 0 (by omega) hSafeVal β vVal
  have hylam_spec : ∀ z : M, MemZ z ylam ↔ ∃ τ v : M, MemZ τ lam ∧ PairInZ u τ v ∧ MemZ z v := fun z => by
    rw [hylam z]
    have hval : Formula.Realize valF (Function.update vVal 0 z) ↔
        ∃ τ v : M, MemZ τ lam ∧ PairInZ u τ v ∧ MemZ z v := by
      simp only [valF, realize_exJ, Formula.realize_inf, realize_memJ, realize_onBoundedFormula_formula,
        r_pairIn (f := 2) (a := 20) (b := 21) _ (by omega)
          ⟨by omega, by omega, by omega, by omega⟩ ⟨by omega, by omega, by omega⟩, vVal]
      simp [and_assoc]
    rw [hval]
    refine ⟨fun h => h.2, fun ⟨τ, v, hτl, hτv, hzv⟩ => ⟨?_, τ, v, hτl, hτv, hzv⟩⟩
    exact hβOrd.1 v (hβbd τ v hτl hτv) z hzv
  have hylam_ord : IsOrdZ ylam := by
    refine ⟨fun z hz w hwz => ?_, fun z hz => ?_⟩
    · obtain ⟨τ, v, hτl, hτv, hzv⟩ := (hylam_spec z).mp hz
      have hvOrd : IsOrdZ v := ord_mem hδ.1.1 (hδ.1.1.1 β hβδ v (hβbd τ v hτl hτv))
      exact (hylam_spec w).mpr ⟨τ, v, hτl, hτv, hvOrd.1 z hzv w hwz⟩
    · obtain ⟨τ, v, hτl, hτv, hzv⟩ := (hylam_spec z).mp hz
      have hvOrd : IsOrdZ v := ord_mem hδ.1.1 (hδ.1.1.1 β hβδ v (hβbd τ v hτl hτv))
      exact hvOrd.2 z hzv
  have hylam_δ : MemZ ylam δ := by
    have hsub : SubZ ylam β := fun z hz => ((hylam z).mp hz).1
    rcases ord_le_of_sub hM hylam_ord hβOrd hsub with hlt | rfl
    · exact hδ.1.1.1 β hβδ ylam hlt
    · exact hβδ
  obtain ⟨alam, halam⟩ := exists_succ hM lam
  obtain ⟨plam, hplam⟩ := exists_kpair hM lam ylam
  obtain ⟨splam, hsplam⟩ := exists_sing hM plam
  obtain ⟨s, hs⟩ := exists_bunion hM u splam
  have hpair_s : ∀ ξ y : M, PairInZ s ξ y ↔ PairInZ u ξ y ∨ (ξ = lam ∧ y = ylam) := fun ξ y => by
    constructor
    · rintro ⟨p, hp, hps⟩
      rcases (hs p).mp hps with hp1 | hp2
      · exact Or.inl ⟨p, hp, hp1⟩
      · rw [(hsplam p).mp hp2] at hp
        exact Or.inr (kpair_inj hM hp hplam)
    · rintro (⟨p, hp, hp1⟩ | ⟨rfl, rfl⟩)
      · exact ⟨p, hp, (hs p).mpr (Or.inl hp1)⟩
      · exact ⟨plam, hplam, (hs plam).mpr (Or.inr ((hsplam plam).mpr rfl))⟩
  have hdom_u : ∀ ξ y : M, PairInZ u ξ y → MemZ ξ lam := by
    rintro ξ y ⟨p, hp, hpu⟩
    obtain ⟨ξ', hξ', _, hp'⟩ := hu_elem p hpu
    rwa [(kpair_inj hM hp hp').1]
  have hpair_lt : ∀ ξ y : M, MemZ ξ lam → (PairInZ s ξ y ↔ PairInZ u ξ y) := fun ξ y hξl => by
    rw [hpair_s]
    constructor
    · rintro (h | ⟨hξeq, _⟩)
      · exact h
      · rw [hξeq] at hξl; exact absurd hξl (mem_irrefl hM lam)
    · exact Or.inl
  refine ⟨s, hlim.1, alam, halam, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro p hps
    rcases (hs p).mp hps with hp1 | hp2
    · obtain ⟨ξ, hξl, y, hpv⟩ := hu_elem p hp1
      exact ⟨ξ, (halam ξ).mpr (Or.inl hξl), y, hpv⟩
    · rw [(hsplam p).mp hp2]
      exact ⟨lam, (halam lam).mpr (Or.inr rfl), ylam, hplam⟩
  · intro ξ hξa
    rcases (halam ξ).mp hξa with hξl | hξeq
    · obtain ⟨y, hyδ, hy⟩ := hu_tot ξ hξl
      exact ⟨y, hyδ, (hpair_s ξ y).mpr (Or.inl hy)⟩
    · exact ⟨ylam, hylam_δ, (hpair_s ξ ylam).mpr (Or.inr ⟨hξeq, rfl⟩)⟩
  · intro ξ y₁ y₂ h1 h2
    rcases (hpair_s ξ y₁).mp h1 with h1' | ⟨hξeq, hy1⟩
    · rcases (hpair_s ξ y₂).mp h2 with h2' | ⟨hξeq2, _⟩
      · exact hu_fun ξ y₁ y₂ h1' h2'
      · rw [hξeq2] at h1'; exact absurd (hdom_u lam y₁ h1') (mem_irrefl hM lam)
    · rw [hξeq] at h2
      rcases (hpair_s lam y₂).mp h2 with h2' | ⟨_, hy2⟩
      · exact absurd (hdom_u lam y₂ h2') (mem_irrefl hM lam)
      · exact hy1.trans hy2.symm
  · intro e he
    have helam : MemZ e lam := by
      obtain ⟨z, hzl⟩ := hlim.2.1
      rcases ord_trichotomy hM (ord_emp he) hlim.1 with hlt | rfl | hgt
      · exact hlt
      · exact absurd hzl (he z)
      · exact absurd hgt (he lam)
    obtain ⟨se, hseC, hse⟩ := hC e helam
    have hseRec : IsRecSeq Step a₀ δ e se := (hrec_base e se).mp hse
    have hseC' : MemZ se C' := (hC'_spec se).mpr ⟨hseC, e, helam, hseRec⟩
    obtain ⟨_, _, _, _, _, _, hse_0, _⟩ := hseRec
    exact (hpair_s e a₀).mpr (Or.inl ((hu_pair_iff e a₀).mpr ⟨se, hseC', hse_0 e he⟩))
  · intro ξ ξ' y₁ y₂ hξl hξ' h1 h2
    obtain ⟨s', hs', hs'l⟩ := hlim.2.2 ξ hξl
    rw [succ_uniq hM hξ' hs'] at h2
    obtain ⟨r, hrC, hr⟩ := hC s' hs'l
    have hrRec : IsRecSeq Step a₀ δ s' r := (hrec_base s' r).mp hr
    have hrC' : MemZ r C' := (hC'_spec r).mpr ⟨hrC, s', hs'l, hrRec⟩
    obtain ⟨_, ar, har, _, hr_d, _, _, hr_st, _⟩ := hrRec
    have hξar : MemZ ξ ar := (har ξ).mpr (Or.inl ((hs' ξ).mpr (Or.inr rfl)))
    have hs'ar : MemZ s' ar := (har s').mpr (Or.inr rfl)
    obtain ⟨u₁, _, hu₁⟩ := hr_d ξ hξar
    obtain ⟨u₂, _, hu₂⟩ := hr_d s' hs'ar
    have hy1 : y₁ = u₁ := hu_fun ξ y₁ u₁ ((hpair_lt ξ y₁ hξl).mp h1) ((hu_pair_iff ξ u₁).mpr ⟨r, hrC', hu₁⟩)
    have hy2 : y₂ = u₂ := hu_fun s' y₂ u₂ ((hpair_lt s' y₂ hs'l).mp h2) ((hu_pair_iff s' u₂).mpr ⟨r, hrC', hu₂⟩)
    rw [hy1, hy2]
    exact hr_st ξ s' u₁ u₂ ((hs' ξ).mpr (Or.inr rfl)) hs' hu₁ hu₂
  · intro η y hηa hηlim hy z
    rcases (halam η).mp hηa with hηl | hηeq
    · obtain ⟨r, hrC, hr⟩ := hC η hηl
      have hrRec : IsRecSeq Step a₀ δ η r := (hrec_base η r).mp hr
      have hrC' : MemZ r C' := (hC'_spec r).mpr ⟨hrC, η, hηl, hrRec⟩
      obtain ⟨_, ar, har, _, hr_d, _, _, _, hr_lim⟩ := hrRec
      obtain ⟨y', _, hy'⟩ := hr_d η ((har η).mpr (Or.inr rfl))
      have hyEq : y = y' := hu_fun η y y' ((hpair_lt η y hηl).mp hy) ((hu_pair_iff η y').mpr ⟨r, hrC', hy'⟩)
      subst hyEq
      rw [hr_lim η y ((har η).mpr (Or.inr rfl)) hηlim hy' z]
      constructor
      · rintro ⟨τ, v, hτη, hτv, hzv⟩
        exact ⟨τ, v, hτη, (hpair_s τ v).mpr (Or.inl ((hu_pair_iff τ v).mpr ⟨r, hrC', hτv⟩)), hzv⟩
      · rintro ⟨τ, v, hτη, hτv, hzv⟩
        obtain ⟨v', _, hv'⟩ := hr_d τ ((har τ).mpr (Or.inl hτη))
        have hvEq : v = v' := hu_fun τ v v' ((hpair_lt τ v (hlim.1.1 η hηl τ hτη)).mp hτv)
          ((hu_pair_iff τ v').mpr ⟨r, hrC', hv'⟩)
        exact ⟨τ, v', hτη, hv', hvEq ▸ hzv⟩
    · rw [hηeq] at hy ⊢
      have hyEq : y = ylam := by
        rcases (hpair_s lam y).mp hy with hyu | ⟨_, rfl⟩
        · exact absurd (hdom_u lam y hyu) (mem_irrefl hM lam)
        · rfl
      subst hyEq
      rw [hylam_spec z]
      refine exists_congr fun τ => exists_congr fun v => ?_
      exact and_congr_right fun hτl => and_congr_left fun _ => (hpair_lt τ v hτl).symm

/-- Generic transfinite recursion below a regular cardinal `δ` for any `StepSafeJ` functional step
relation `stepF` (`0` = input, `1` = output, parameters in `2..99`). -/
private lemma transfinite_rec_delta {δ a₀ θ : M} (hδ : IsRegularCardZ δ)
    (ha₀ : MemZ a₀ δ) (hθ : MemZ θ δ)
    (stepF : SFormulaJ) (hStepSafe : StepSafeJ stepF) (vP : ℕ → M)
    (Step : M → M → Prop)
    (hStep_r : ∀ x y : M, Formula.Realize stepF (Function.update (Function.update vP 0 x) 1 y) ↔ Step x y)
    (hStep_tot : ∀ x : M, MemZ x δ → ∃ y : M, MemZ y δ ∧ Step x y)
    (hStep_uniq : ∀ x y₁ y₂ : M, MemZ x δ → Step x y₁ → Step x y₂ → y₁ = y₂) :
    ∃ s : M, IsRecSeq Step a₀ δ θ s := by
  have hθOrd : IsOrdZ θ := ord_mem hδ.1.1 hθ
  obtain ⟨sθ, hsθ⟩ := exists_succ hM θ
  have hsθOrd : IsOrdZ sθ := ord_succ hθOrd hsθ
  let badF : SFormulaJ := ∼(exJ 101 (recF stepF))
  have hSafeBad : SafeJ badF := bandJ_not (bandJ_exJ (safeJ_recF hStepSafe))
  let vBase : ℕ → M := Function.update (Function.update vP 102 a₀) 103 δ
  obtain ⟨B, hB⟩ := ax_sepJ hM badF 100 (by omega) hSafeBad sθ vBase
  have hB_spec : ∀ η : M, MemZ η B ↔ MemZ η sθ ∧ ¬ ∃ s : M, IsRecSeq Step a₀ δ η s := fun η => by
    rw [hB η]
    refine and_congr_right fun _ => ?_
    simp only [badF, Formula.realize_not, realize_exJ]
    refine not_congr (exists_congr fun s => ?_)
    exact r_recF hStepSafe vP Step hStep_r vBase a₀ δ η s
      (fun r hr => by
        have h1 : r ≠ 102 := by rcases hr with h | h <;> omega
        have h2 : r ≠ 103 := by rcases hr with h | h <;> omega
        simp [vBase, h1, h2])
      (by simp [vBase]) (by simp [vBase])
  by_contra hno
  obtain ⟨η, hηB, hmin⟩ := ax_found hM B ⟨θ, (hB_spec θ).mpr ⟨(hsθ θ).mpr (Or.inr rfl), hno⟩⟩
  obtain ⟨hηsθ, hηno⟩ := (hB_spec η).mp hηB
  have hηOrd : IsOrdZ η := ord_mem hsθOrd hηsθ
  have hηδ : MemZ η δ := by
    rcases (hsθ η).mp hηsθ with hηθ | rfl
    · exact hδ.1.1.1 θ hθ η hηθ
    · exact hθ
  have hprev : ∀ τ : M, MemZ τ η → ∃ s : M, IsRecSeq Step a₀ δ τ s := by
    intro τ hτη
    by_contra hτno
    exact hmin τ ⟨hτη, (hB_spec τ).mpr ⟨hsθOrd.1 η hηsθ τ hτη, hτno⟩⟩
  rcases ord_zero_or_succ_or_lim hM hηOrd with hemp | ⟨τ, hτ⟩ | hlim
  · exact hηno (rec_zero hM ha₀ hemp)
  · obtain ⟨sτ, hsτ⟩ := hprev τ ((hτ τ).mpr (Or.inr rfl))
    exact hηno (rec_succ_step hM hsτ hτ hStep_tot)
  · exact hηno (rec_lim_step hM hδ hηδ hlim stepF hStepSafe vP Step hStep_r hStep_uniq hprev)

/-- Gluing all partial recursive sequences below `δ` into a single function `x : δ → δ`. -/
private lemma transfinite_rec_on_delta {w δ a₀ : M} (hw : IsOmegaZ w) (hδ : IsRegularCardZ δ)
    (ha₀ : MemZ a₀ δ)
    (stepF : SFormulaJ) (hStepSafe : StepSafeJ stepF) (vP : ℕ → M)
    (Step : M → M → Prop)
    (hStep_r : ∀ x y : M, Formula.Realize stepF (Function.update (Function.update vP 0 x) 1 y) ↔ Step x y)
    (hStep_tot : ∀ x : M, MemZ x δ → ∃ y : M, MemZ y δ ∧ Step x y)
    (hStep_uniq : ∀ x y₁ y₂ : M, MemZ x δ → Step x y₁ → Step x y₂ → y₁ = y₂) :
    ∃ x : M, IsFunZ x δ δ ∧
      (∀ e : M, IsEmpZ e → PairInZ x e a₀) ∧
      (∀ ξ ξ' y₁ y₂ : M, MemZ ξ δ → IsSuccZ ξ' ξ → PairInZ x ξ y₁ → PairInZ x ξ' y₂ → Step y₁ y₂) ∧
      (∀ lam y : M, MemZ lam δ → IsLimOrdZ lam → PairInZ x lam y →
        ∀ z : M, MemZ z y ↔ ∃ τ u : M, MemZ τ lam ∧ PairInZ x τ u ∧ MemZ z u) := by
  have hδLim : IsLimOrdZ δ := reg_limOrd hM hw hδ
  let vBase : ℕ → M := Function.update (Function.update vP 102 a₀) 103 δ
  have hvBase_band : ∀ r : ℕ, BandVar 100 r → vBase r = vP r := fun r hr => by
    have h1 : r ≠ 102 := by rcases hr with h | h <;> omega
    have h2 : r ≠ 103 := by rcases hr with h | h <;> omega
    simp [vBase, h1, h2]
  have hrec_base : ∀ θ s : M,
      Formula.Realize (recF stepF) (Function.update (Function.update vBase 100 θ) 101 s) ↔
        IsRecSeq Step a₀ δ θ s := fun θ s =>
    r_recF hStepSafe vP Step hStep_r vBase a₀ δ θ s hvBase_band
      (by simp [vBase]) (by simp [vBase])
  obtain ⟨C, hC⟩ := ax_collJ hM (recF stepF) 100 101 (by omega) (by omega) (by omega)
    (safeJ_recF hStepSafe) δ vBase (fun θ hθ => by
      obtain ⟨s, hs⟩ := transfinite_rec_delta hM hδ ha₀ hθ stepF hStepSafe vP Step hStep_r hStep_tot hStep_uniq
      exact ⟨s, (hrec_base θ s).mpr hs⟩)
  let keepF : SFormulaJ := exJ 100 (memJ 100 103 ⊓ recF stepF)
  have hSafeKeep : SafeJ keepF :=
    bandJ_exJ (bandJ_inf (bandJ_memJ (Or.inl (by omega)) (Or.inl (by omega))) (safeJ_recF hStepSafe))
  obtain ⟨C', hC'⟩ := ax_sepJ hM keepF 101 (by omega) hSafeKeep C vBase
  have hC'_spec : ∀ s : M, MemZ s C' ↔ MemZ s C ∧ ∃ θ : M, MemZ θ δ ∧ IsRecSeq Step a₀ δ θ s := fun s => by
    rw [hC' s]
    refine and_congr_right fun _ => ?_
    simp only [keepF, realize_exJ, Formula.realize_inf, realize_memJ]
    refine exists_congr fun θ => ?_
    have h103 : Function.update (Function.update vBase 101 s) 100 θ 103 = δ := by simp [vBase]
    rw [Function.update_self, h103]
    refine and_congr_right fun _ => ?_
    rw [Function.update_comm (by omega : (101 : ℕ) ≠ 100)]
    exact hrec_base θ s
  obtain ⟨x, hx⟩ := ax_union hM C'
  have hx_pair : ∀ ξ y : M, PairInZ x ξ y ↔ ∃ s : M, MemZ s C' ∧ PairInZ s ξ y := fun ξ y => by
    constructor
    · rintro ⟨p, hp, hpx⟩
      obtain ⟨s, hsC', hps⟩ := (hx p).mp hpx
      exact ⟨s, hsC', p, hp, hps⟩
    · rintro ⟨s, hsC', p, hp, hps⟩
      exact ⟨p, hp, (hx p).mpr ⟨s, hsC', hps⟩⟩
  have hx_fun : ∀ ξ y₁ y₂ : M, PairInZ x ξ y₁ → PairInZ x ξ y₂ → y₁ = y₂ := by
    intro ξ y₁ y₂ h1 h2
    obtain ⟨s₁, hs₁, hp₁⟩ := (hx_pair ξ y₁).mp h1
    obtain ⟨s₂, hs₂, hp₂⟩ := (hx_pair ξ y₂).mp h2
    obtain ⟨_, _, _, hrec₁⟩ := (hC'_spec s₁).mp hs₁
    obtain ⟨_, _, _, hrec₂⟩ := (hC'_spec s₂).mp hs₂
    exact rec_agree hM hStep_uniq hrec₁ hrec₂ hp₁ hp₂
  refine ⟨x, ⟨?_, fun ξ y₁ y₂ _ h1 h2 => hx_fun ξ y₁ y₂ h1 h2⟩, ?_, ?_, ?_⟩
  · intro ξ hξδ
    obtain ⟨s, hsC, hs⟩ := hC ξ hξδ
    have hsRec : IsRecSeq Step a₀ δ ξ s := (hrec_base ξ s).mp hs
    have hsC' : MemZ s C' := (hC'_spec s).mpr ⟨hsC, ξ, hξδ, hsRec⟩
    obtain ⟨_, a, ha, _, hs_d, _⟩ := hsRec
    obtain ⟨y, hyδ, hy⟩ := hs_d ξ ((ha ξ).mpr (Or.inr rfl))
    exact ⟨y, hyδ, (hx_pair ξ y).mpr ⟨s, hsC', hy⟩⟩
  · intro e he
    have heδ : MemZ e δ := by
      obtain ⟨z, hzδ⟩ := hδLim.2.1
      rcases ord_trichotomy hM (ord_emp he) hδ.1.1 with hlt | rfl | hgt
      · exact hlt
      · exact absurd hzδ (he z)
      · exact absurd hgt (he δ)
    obtain ⟨s, hsC, hs⟩ := hC e heδ
    have hsRec : IsRecSeq Step a₀ δ e s := (hrec_base e s).mp hs
    have hsC' : MemZ s C' := (hC'_spec s).mpr ⟨hsC, e, heδ, hsRec⟩
    obtain ⟨_, _, _, _, _, _, hs_0, _⟩ := hsRec
    exact (hx_pair e a₀).mpr ⟨s, hsC', hs_0 e he⟩
  · intro ξ ξ' y₁ y₂ hξδ hξ' h1 h2
    obtain ⟨s', hs', hs'δ⟩ := hδLim.2.2 ξ hξδ
    rw [succ_uniq hM hξ' hs'] at h2
    obtain ⟨r, hrC, hr⟩ := hC s' hs'δ
    have hrRec : IsRecSeq Step a₀ δ s' r := (hrec_base s' r).mp hr
    have hrC' : MemZ r C' := (hC'_spec r).mpr ⟨hrC, s', hs'δ, hrRec⟩
    obtain ⟨_, ar, har, _, hr_d, _, _, hr_st, _⟩ := hrRec
    obtain ⟨u₁, _, hu₁⟩ := hr_d ξ ((har ξ).mpr (Or.inl ((hs' ξ).mpr (Or.inr rfl))))
    obtain ⟨u₂, _, hu₂⟩ := hr_d s' ((har s').mpr (Or.inr rfl))
    have hy1 : y₁ = u₁ := hx_fun ξ y₁ u₁ h1 ((hx_pair ξ u₁).mpr ⟨r, hrC', hu₁⟩)
    have hy2 : y₂ = u₂ := hx_fun s' y₂ u₂ h2 ((hx_pair s' u₂).mpr ⟨r, hrC', hu₂⟩)
    rw [hy1, hy2]
    exact hr_st ξ s' u₁ u₂ ((hs' ξ).mpr (Or.inr rfl)) hs' hu₁ hu₂
  · intro lam y hlamδ hlim hy z
    obtain ⟨r, hrC, hr⟩ := hC lam hlamδ
    have hrRec : IsRecSeq Step a₀ δ lam r := (hrec_base lam r).mp hr
    have hrC' : MemZ r C' := (hC'_spec r).mpr ⟨hrC, lam, hlamδ, hrRec⟩
    obtain ⟨_, ar, har, _, hr_d, _, _, _, hr_lim⟩ := hrRec
    obtain ⟨y', _, hy'⟩ := hr_d lam ((har lam).mpr (Or.inr rfl))
    have hyEq : y = y' := hx_fun lam y y' hy ((hx_pair lam y').mpr ⟨r, hrC', hy'⟩)
    subst hyEq
    rw [hr_lim lam y ((har lam).mpr (Or.inr rfl)) hlim hy' z]
    constructor
    · rintro ⟨τ, u, hτl, hτu, hzu⟩
      exact ⟨τ, u, hτl, (hx_pair τ u).mpr ⟨r, hrC', hτu⟩, hzu⟩
    · rintro ⟨τ, u, hτl, hτu, hzu⟩
      obtain ⟨u', _, hu'⟩ := hr_d τ ((har τ).mpr (Or.inl hτl))
      have huEq : u = u' := hx_fun τ u u' hτu ((hx_pair τ u').mpr ⟨r, hrC', hu'⟩)
      exact ⟨τ, u', hτl, hu', huEq ▸ hzu⟩

/-! ### Part 5: Unboundedly many fixed points of `j`, ordinals moved by `j`, and pullback to `f` -/

private lemma crit_lt_jcrit {κ : M} (hκ : IsCritPointJ κ) : MemZ κ (jApp κ) := by
  rcases j_ord_le hM hκ.1 with hlt | heq
  · exact hlt
  · exact absurd heq.symm hκ.2.1

private lemma exists_jfix_above {w δ γ : M} (hw : IsOmegaZ w) (hδ : IsRegularCardZ δ)
    (hwδ : MemZ w δ) (hjδ : jApp δ = δ) (hγδ : MemZ γ δ) :
    ∃ γ₀ : M, MemZ γ₀ δ ∧ MemZ γ γ₀ ∧ jApp γ₀ = γ₀ := by
  have hδLim : IsLimOrdZ δ := reg_limOrd hM hw hδ
  obtain ⟨sγ, hsγ, hsγδ⟩ := hδLim.2.2 γ hγδ
  let stepJF : SFormulaJ := Term.equal (jTerm 0) (Term.var 1)
  have hStepSafe : StepSafeJ stepJF := bandJ_jEq (Or.inl (by omega)) (Or.inl (by omega))
  obtain ⟨s, hs⟩ := transfinite_rec_delta hM hδ hsγδ hwδ stepJF hStepSafe (fun _ => δ)
    (fun x y => jApp x = y)
    (fun x y => by simp [stepJF, Formula.realize_equal, realize_jTerm])
    (fun x hxδ => ⟨jApp x, hjδ ▸ (j_mem hM x δ).mp hxδ, rfl⟩)
    (fun _ _ _ _ h1 h2 => h1.symm.trans h2)
  obtain ⟨_, sw, hsw, _, hs_d, hs_f, hs_0, hs_st, hs_lim⟩ := hs
  have hs_fun : IsFunZ s sw δ := ⟨hs_d, fun ξ y₁ y₂ _ h1 h2 => hs_f ξ y₁ y₂ h1 h2⟩
  have hjs_fun : IsFunZ (jApp s) (jApp sw) δ := by
    simpa [hjδ] using (j_fun_iff hM s sw δ).mp hs_fun
  obtain ⟨γ₀, hγ₀δ, hγ₀⟩ := hs_d w ((hsw w).mpr (Or.inr rfl))
  have hlim_char : ∀ z : M, MemZ z γ₀ ↔ ∃ n u : M, MemZ n w ∧ PairInZ s n u ∧ MemZ z u :=
    hs_lim w γ₀ ((hsw w).mpr (Or.inr rfl)) (omega_limOrd hM hw) hγ₀
  have hγ_lt : MemZ γ γ₀ := by
    obtain ⟨e, he, hew⟩ := hw.1.1
    exact (hlim_char γ).mpr ⟨e, sγ, hew, hs_0 e he, (hsγ γ).mpr (Or.inr rfl)⟩
  have hj_char : ∀ z : M, MemZ z (jApp γ₀) ↔ ∃ n u : M, MemZ n w ∧ PairInZ (jApp s) n u ∧ MemZ z u := by
    simpa [j_omega hM hw] using j_union_img hM hlim_char
  have hjγ₀ : jApp γ₀ = γ₀ := by
    apply ax_ext hM (jApp γ₀) γ₀
    intro z
    rw [hj_char z, hlim_char z]
    constructor
    · rintro ⟨n, u, hnw, hjnu, hzu⟩
      have hjn : jApp n = n := j_fixes_omega hM hw n hnw
      have hnsw : MemZ n sw := (hsw n).mpr (Or.inl hnw)
      have hnjsw : MemZ n (jApp sw) := hjn ▸ (j_mem hM n sw).mp hnsw
      obtain ⟨u₀, _, hu₀⟩ := hs_d n hnsw
      have hju₀ : PairInZ (jApp s) n (jApp u₀) := hjn ▸ (j_pairIn hM s n u₀).mp hu₀
      have hueq : u = jApp u₀ := hjs_fun.2 n u (jApp u₀) hnjsw hjnu hju₀
      obtain ⟨n', hn', hn'w⟩ := hw.1.2 n hnw
      obtain ⟨u', _, hu'⟩ := hs_d n' ((hsw n').mpr (Or.inl hn'w))
      have hju0_eq : jApp u₀ = u' := hs_st n n' u₀ u' hnw hn' hu₀ hu'
      exact ⟨n', u', hn'w, hu', (hueq.trans hju0_eq) ▸ hzu⟩
    · rintro ⟨n, u, hnw, hnu, hzu⟩
      have hjn : jApp n = n := j_fixes_omega hM hw n hnw
      have hnsw : MemZ n sw := (hsw n).mpr (Or.inl hnw)
      obtain ⟨u₀, hu₀δ, hu₀⟩ := hs_d n hnsw
      have hueq : u = u₀ := hs_f n u u₀ hnu hu₀
      subst hueq
      have huOrd : IsOrdZ u := ord_mem hδ.1.1 hu₀δ
      have hzju : MemZ z (jApp u) := by
        rcases j_ord_le hM huOrd with hlt | heq
        · exact ((j_ord hM u).mp huOrd).1 u hlt z hzu
        · exact heq ▸ hzu
      exact ⟨n, jApp u, hnw, hjn ▸ (j_pairIn hM s n u).mp hnu, hzju⟩
  exact ⟨γ₀, hγ₀δ, hγ_lt, hjγ₀⟩

private lemma addSeq_ex {w δ γ₀ θ : M} (hw : IsOmegaZ w) (hδ : IsRegularCardZ δ)
    (hγ₀δ : MemZ γ₀ δ) (hθδ : MemZ θ δ) :
    ∃ e : M, IsAddSeq e γ₀ θ δ := by
  have hδLim : IsLimOrdZ δ := reg_limOrd hM hw hδ
  let stepAddF : SFormulaJ := incl.onBoundedFormula (isSucc 1 0)
  have hStepSafe : StepSafeJ stepAddF :=
    bandJ_of_band (band_isSucc (Or.inl (by omega)) (Or.inl (by omega)))
  obtain ⟨e, _, sθ, hsθ, _, he_d, he_f, he_0, he_st, he_lim⟩ :=
    transfinite_rec_delta hM hδ hγ₀δ hθδ stepAddF hStepSafe (fun _ => δ)
      (fun x y => IsSuccZ y x)
      (fun x y => by
        simp [stepAddF, realize_onBoundedFormula_formula,
          r_isSucc (s := 1) (z := 0) _ (by omega) (by omega)])
      (fun x hxδ => let ⟨s, hs, hsδ⟩ := hδLim.2.2 x hxδ; ⟨s, hsδ, hs⟩)
      (fun _ _ _ _ h1 h2 => succ_uniq hM h1 h2)
  exact ⟨e, sθ, hsθ, ⟨he_d, fun ξ y₁ y₂ _ h1 h2 => he_f ξ y₁ y₂ h1 h2⟩, he_0, he_st, he_lim⟩

private lemma addSeq_strict_mono {e γ₀ θ δ sθ : M} (hδ : IsOrdZ δ) (hθ : IsOrdZ θ)
    (hsθ : IsSuccZ sθ θ) (he : IsAddSeq e γ₀ θ δ) :
    ∀ ξ₁ ξ₂ v₁ v₂ : M, MemZ ξ₁ sθ → MemZ ξ₂ sθ → MemZ ξ₁ ξ₂ →
      PairInZ e ξ₁ v₁ → PairInZ e ξ₂ v₂ → MemZ v₁ v₂ := by
  obtain ⟨sθ', hsθ', he_fun, _, he_st, he_lim⟩ := he
  rw [succ_uniq hM hsθ' hsθ] at he_fun he_lim
  have hsθOrd : IsOrdZ sθ := ord_succ hθ hsθ
  let badF : SFormulaJ := exJ 20 (exJ 21 (exJ 22
    (memJ 20 0 ⊓ incl.onBoundedFormula (pairIn 1 20 21) ⊓
      incl.onBoundedFormula (pairIn 1 0 22) ⊓ ∼(memJ 21 22))))
  have hSafe : SafeJ badF :=
    bandJ_exJ (bandJ_exJ (bandJ_exJ (bandJ_inf (bandJ_inf (bandJ_inf
      (bandJ_memJ (Or.inl (by omega)) (Or.inl (by omega)))
      (bandJ_of_band (band_pairIn (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega)))))
      (bandJ_of_band (band_pairIn (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega)))))
      (bandJ_not (bandJ_memJ (Or.inl (by omega)) (Or.inl (by omega)))))))
  obtain ⟨B, hB⟩ := ax_sepJ hM badF 0 (by omega) hSafe sθ (Function.update (fun _ => e) 1 e)
  have hB_spec : ∀ ξ₂ : M, MemZ ξ₂ B ↔ MemZ ξ₂ sθ ∧
      ∃ ξ₁ v₁ v₂ : M, MemZ ξ₁ ξ₂ ∧ PairInZ e ξ₁ v₁ ∧ PairInZ e ξ₂ v₂ ∧ ¬ MemZ v₁ v₂ := fun ξ₂ => by
    rw [hB ξ₂]
    refine and_congr_right fun _ => ?_
    simp only [badF, realize_exJ, Formula.realize_inf, Formula.realize_not, realize_memJ,
      realize_onBoundedFormula_formula,
      r_pairIn (f := 1) (a := 20) (b := 21) _ (by omega)
        ⟨by omega, by omega, by omega, by omega⟩ ⟨by omega, by omega, by omega⟩,
      r_pairIn (f := 1) (a := 0) (b := 22) _ (by omega)
        ⟨by omega, by omega, by omega, by omega⟩ ⟨by omega, by omega, by omega⟩]
    simp [and_assoc]
  intro ξ₁₀ ξ₂₀ v₁₀ v₂₀ _ hξ₂₀ hlt hv₁₀ hv₂₀
  by_contra hno
  obtain ⟨ξ₂, hξ₂B, hmin⟩ := ax_found hM B ⟨ξ₂₀, (hB_spec ξ₂₀).mpr ⟨hξ₂₀, ξ₁₀, v₁₀, v₂₀, hlt, hv₁₀, hv₂₀, hno⟩⟩
  obtain ⟨hξ₂s, ξ₁, v₁, v₂, hξ₁ξ₂, hv₁, hv₂, hnot⟩ := (hB_spec ξ₂).mp hξ₂B
  obtain ⟨v₂', hv₂'δ, hv₂'⟩ := he_fun.1 ξ₂ hξ₂s
  have hv₂eq : v₂ = v₂' := he_fun.2 ξ₂ v₂ v₂' hξ₂s hv₂ hv₂'
  have hv₂Ord : IsOrdZ v₂ := ord_mem hδ (hv₂eq ▸ hv₂'δ)
  apply hnot
  rcases ord_zero_or_succ_or_lim hM (ord_mem hsθOrd hξ₂s) with hemp | ⟨τ, hτ⟩ | hlim
  · exact absurd hξ₁ξ₂ (hemp ξ₁)
  · have hτs : MemZ τ sθ := hsθOrd.1 ξ₂ hξ₂s τ ((hτ τ).mpr (Or.inr rfl))
    have hτθ : MemZ τ θ := by
      rcases (hsθ ξ₂).mp hξ₂s with hlt2 | hEq2
      · exact hθ.1 ξ₂ hlt2 τ ((hτ τ).mpr (Or.inr rfl))
      · rw [hEq2] at hτ; exact (hτ τ).mpr (Or.inr rfl)
    obtain ⟨u, _, hu⟩ := he_fun.1 τ hτs
    have hsucc_v : IsSuccZ v₂ u := he_st τ ξ₂ u v₂ hτθ hτ hu hv₂
    have huv2 : MemZ u v₂ := (hsucc_v u).mpr (Or.inr rfl)
    rcases (hτ ξ₁).mp hξ₁ξ₂ with hξ₁τ | hξ₁eq
    · have hv1u : MemZ v₁ u := by
        by_contra hnu
        exact hmin τ ⟨(hτ τ).mpr (Or.inr rfl), (hB_spec τ).mpr ⟨hτs, ξ₁, v₁, u, hξ₁τ, hv₁, hu, hnu⟩⟩
      exact hv₂Ord.1 u huv2 v₁ hv1u
    · rw [hξ₁eq] at hv₁
      rw [he_fun.2 τ v₁ u hτs hv₁ hu]
      exact huv2
  · obtain ⟨s₁, hs₁, hs₁ξ₂⟩ := hlim.2.2 ξ₁ hξ₁ξ₂
    have hs₁s : MemZ s₁ sθ := hsθOrd.1 ξ₂ hξ₂s s₁ hs₁ξ₂
    have hξ₁θ : MemZ ξ₁ θ := by
      rcases (hsθ ξ₂).mp hξ₂s with hlt2 | hEq2
      · exact hθ.1 ξ₂ hlt2 ξ₁ hξ₁ξ₂
      · rw [hEq2] at hξ₁ξ₂; exact hξ₁ξ₂
    obtain ⟨w₁, _, hw₁⟩ := he_fun.1 s₁ hs₁s
    have hsucc_w : IsSuccZ w₁ v₁ := he_st ξ₁ s₁ v₁ w₁ hξ₁θ hs₁ hv₁ hw₁
    exact (he_lim ξ₂ v₂ hξ₂s hlim hv₂ v₁).mpr ⟨s₁, w₁, hs₁ξ₂, hw₁, (hsucc_w v₁).mpr (Or.inr rfl)⟩

private lemma addSeq_agree {e₁ e₂ γ₀ θ₁ θ₂ δ sθ₁ : M} (hθ₁ : IsOrdZ θ₁) (hθ₂ : IsOrdZ θ₂)
    (hsθ₁ : IsSuccZ sθ₁ θ₁) (hθle : MemZ θ₁ θ₂ ∨ θ₁ = θ₂)
    (h1 : IsAddSeq e₁ γ₀ θ₁ δ) (h2 : IsAddSeq e₂ γ₀ θ₂ δ) :
    ∀ ξ v₁ v₂ : M, MemZ ξ sθ₁ → PairInZ e₁ ξ v₁ → PairInZ e₂ ξ v₂ → v₁ = v₂ := by
  obtain ⟨s₁', hs₁', h1_fun, h1_0, h1_st, h1_lim⟩ := h1
  obtain ⟨s₂, hs₂, h2_fun, h2_0, h2_st, h2_lim⟩ := h2
  rw [succ_uniq hM hs₁' hsθ₁] at h1_fun h1_lim
  have hs₁Ord : IsOrdZ sθ₁ := ord_succ hθ₁ hsθ₁
  have hsub : SubZ sθ₁ s₂ := fun ξ hξ => by
    rcases (hsθ₁ ξ).mp hξ with hξθ₁ | rfl
    · rcases hθle with hlt | rfl
      · exact (hs₂ ξ).mpr (Or.inl (hθ₂.1 θ₁ hlt ξ hξθ₁))
      · exact (hs₂ ξ).mpr (Or.inl hξθ₁)
    · rcases hθle with hlt | rfl
      · exact (hs₂ ξ).mpr (Or.inl hlt)
      · exact (hs₂ ξ).mpr (Or.inr rfl)
  let badF : SFormulaJ := exJ 20 (exJ 21
    (incl.onBoundedFormula (pairIn 1 0 20) ⊓ incl.onBoundedFormula (pairIn 2 0 21) ⊓ ∼(eqJ 20 21)))
  have hSafe : SafeJ badF :=
    bandJ_exJ (bandJ_exJ (bandJ_inf (bandJ_inf
      (bandJ_of_band (band_pairIn (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega))))
      (bandJ_of_band (band_pairIn (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega)))))
      (bandJ_not (bandJ_eqJ (Or.inl (by omega)) (Or.inl (by omega))))))
  let env : ℕ → M := Function.update (Function.update (fun _ => e₁) 1 e₁) 2 e₂
  obtain ⟨B, hB⟩ := ax_sepJ hM badF 0 (by omega) hSafe sθ₁ env
  have hB_spec : ∀ ξ : M, MemZ ξ B ↔
      MemZ ξ sθ₁ ∧ ∃ v₁ v₂ : M, PairInZ e₁ ξ v₁ ∧ PairInZ e₂ ξ v₂ ∧ v₁ ≠ v₂ := fun ξ => by
    rw [hB ξ]
    refine and_congr_right fun _ => ?_
    simp only [badF, realize_exJ, Formula.realize_inf, Formula.realize_not, realize_eqJ,
      realize_onBoundedFormula_formula,
      r_pairIn (f := 1) (a := 0) (b := 20) _ (by omega)
        ⟨by omega, by omega, by omega, by omega⟩ ⟨by omega, by omega, by omega⟩,
      r_pairIn (f := 2) (a := 0) (b := 21) _ (by omega)
        ⟨by omega, by omega, by omega, by omega⟩ ⟨by omega, by omega, by omega⟩, env]
    simp [and_assoc]
  intro ξ₀ v₁₀ v₂₀ hξ₀ hv₁₀ hv₂₀
  by_contra hne₀
  obtain ⟨ξ, hξB, hmin⟩ := ax_found hM B ⟨ξ₀, (hB_spec ξ₀).mpr ⟨hξ₀, v₁₀, v₂₀, hv₁₀, hv₂₀, hne₀⟩⟩
  obtain ⟨hξs₁, v₁, v₂, hv₁, hv₂, hne⟩ := (hB_spec ξ).mp hξB
  have hagree : ∀ τ u₁ u₂ : M, MemZ τ ξ → PairInZ e₁ τ u₁ → PairInZ e₂ τ u₂ → u₁ = u₂ := by
    intro τ u₁ u₂ hτξ hu₁ hu₂
    by_contra hune
    exact hmin τ ⟨hτξ, (hB_spec τ).mpr ⟨hs₁Ord.1 ξ hξs₁ τ hτξ, u₁, u₂, hu₁, hu₂, hune⟩⟩
  apply hne
  rcases ord_zero_or_succ_or_lim hM (ord_mem hs₁Ord hξs₁) with hemp | ⟨τ, hτ⟩ | hlim
  · exact (h1_fun.2 ξ v₁ γ₀ hξs₁ hv₁ (h1_0 ξ hemp)).trans
      (h2_fun.2 ξ v₂ γ₀ (hsub ξ hξs₁) hv₂ (h2_0 ξ hemp)).symm
  · have hτξ : MemZ τ ξ := (hτ τ).mpr (Or.inr rfl)
    have hτs₁ : MemZ τ sθ₁ := hs₁Ord.1 ξ hξs₁ τ hτξ
    have hτθ₁ : MemZ τ θ₁ := by
      rcases (hsθ₁ ξ).mp hξs₁ with hlt | hEq
      · exact hθ₁.1 ξ hlt τ hτξ
      · rw [hEq] at hτξ; exact hτξ
    have hτθ₂ : MemZ τ θ₂ := by
      rcases hθle with hlt | rfl
      · exact hθ₂.1 θ₁ hlt τ hτθ₁
      · exact hτθ₁
    obtain ⟨u₁, _, hu₁⟩ := h1_fun.1 τ hτs₁
    obtain ⟨u₂, _, hu₂⟩ := h2_fun.1 τ (hsub τ hτs₁)
    have hueq : u₁ = u₂ := hagree τ u₁ u₂ hτξ hu₁ hu₂
    subst hueq
    exact succ_uniq hM (h1_st τ ξ u₁ v₁ hτθ₁ hτ hu₁ hv₁) (h2_st τ ξ u₁ v₂ hτθ₂ hτ hu₂ hv₂)
  · apply ax_ext hM v₁ v₂
    intro z
    rw [h1_lim ξ v₁ hξs₁ hlim hv₁ z, h2_lim ξ v₂ (hsub ξ hξs₁) hlim hv₂ z]
    constructor
    · rintro ⟨τ, u₁, hτξ, hu₁, hzu⟩
      obtain ⟨u₂, _, hu₂⟩ := h2_fun.1 τ (hsub τ (hs₁Ord.1 ξ hξs₁ τ hτξ))
      exact ⟨τ, u₂, hτξ, hu₂, hagree τ u₁ u₂ hτξ hu₁ hu₂ ▸ hzu⟩
    · rintro ⟨τ, u₂, hτξ, hu₂, hzu⟩
      obtain ⟨u₁, _, hu₁⟩ := h1_fun.1 τ (hs₁Ord.1 ξ hξs₁ τ hτξ)
      exact ⟨τ, u₁, hτξ, hu₁, (hagree τ u₁ u₂ hτξ hu₁ hu₂).symm ▸ hzu⟩

private lemma exists_j_gt_above {w κ δ γ : M} (hw : IsOmegaZ w) (hκ : IsCritPointJ κ)
    (hδ : IsRegularCardZ δ) (hκδ : MemZ κ δ) (hjδ : jApp δ = δ) (hγδ : MemZ γ δ) :
    ∃ β : M, MemZ β δ ∧ MemZ γ β ∧ MemZ β (jApp β) := by
  have hwδ : MemZ w δ := hδ.1.1.1 κ hκδ w (omega_mem_crit hM hw hκ)
  obtain ⟨γ₀, hγ₀δ, hγγ₀, hjγ₀⟩ := exists_jfix_above hM hw hδ hwδ hjδ hγδ
  obtain ⟨e, he⟩ := addSeq_ex hM hw hδ hγ₀δ hκδ
  have hje : IsAddSeq (jApp e) γ₀ (jApp κ) δ := by
    simpa [hjγ₀, hjδ] using j_addSeq hM he
  have ⟨sκ, hsκ, he_fun, he_0, _, _⟩ := he
  have ⟨sjκ, hsjκ, hje_fun, _, _, _⟩ := hje
  have hκ_lt_jκ : MemZ κ (jApp κ) := crit_lt_jcrit hM hκ
  obtain ⟨β, hβδ, hβ⟩ := he_fun.1 κ ((hsκ κ).mpr (Or.inr rfl))
  have hγβ : MemZ γ β := by
    obtain ⟨e0, he0, he0w⟩ := hw.1.1
    have he0κ : MemZ e0 κ := hκ.1.1 w (omega_mem_crit hM hw hκ) e0 he0w
    have hγ₀_lt_β : MemZ γ₀ β :=
      addSeq_strict_mono hM hδ.1.1 hκ.1 hsκ he
        e0 κ γ₀ β ((hsκ e0).mpr (Or.inl he0κ)) ((hsκ κ).mpr (Or.inr rfl)) he0κ (he_0 e0 he0) hβ
    exact (ord_mem hδ.1.1 hβδ).1 γ₀ hγ₀_lt_β γ hγγ₀
  obtain ⟨v, _, hv⟩ := hje_fun.1 κ ((hsjκ κ).mpr (Or.inl hκ_lt_jκ))
  have hveq : β = v :=
    addSeq_agree hM hκ.1 ((j_ord hM κ).mp hκ.1) hsκ (Or.inl hκ_lt_jκ) he hje κ β v
      ((hsκ κ).mpr (Or.inr rfl)) hβ hv
  have hje_κβ : PairInZ (jApp e) κ β := hveq ▸ hv
  have hje_jκjβ : PairInZ (jApp e) (jApp κ) (jApp β) := (j_pairIn hM e κ β).mp hβ
  have hβ_lt_jβ : MemZ β (jApp β) :=
    addSeq_strict_mono hM hδ.1.1 ((j_ord hM κ).mp hκ.1) hsjκ hje
      κ (jApp κ) β (jApp β)
      ((hsjκ κ).mpr (Or.inl hκ_lt_jκ)) ((hsjκ (jApp κ)).mpr (Or.inr rfl)) hκ_lt_jκ
      hje_κβ hje_jκjβ
  exact ⟨β, hβδ, hγβ, hβ_lt_jβ⟩

private lemma exists_f_gt_above {w κ δ f g α₀ : M} (hw : IsOmegaZ w) (hκ : IsCritPointJ κ)
    (hδ : IsRegularCardZ δ) (hκδ : MemZ κ δ) (hjδ : jApp δ = δ)
    (hfg : jApp f = g) (hg_fun : IsFunZ g δ δ) (hα₀δ : MemZ α₀ δ)
    (hdom : ∀ β y : M, MemZ β δ → (MemZ α₀ β ∨ α₀ = β) → PairInZ g β y →
      MemZ (jApp β) y ∨ jApp β = y) :
    ∀ γ : M, MemZ γ δ →
      ∃ β y : M, MemZ β δ ∧ (MemZ γ β ∨ γ = β) ∧ PairInZ f β y ∧ MemZ β y := by
  have hg_unb : ∀ γ : M, MemZ γ (jApp δ) →
      ∃ β y : M, MemZ β (jApp δ) ∧ (MemZ γ β ∨ γ = β) ∧ PairInZ (jApp f) β y ∧ MemZ β y := by
    rw [hjδ, hfg]
    intro γ hγδ
    have hm : ∃ m : M, MemZ m δ ∧ (MemZ γ m ∨ γ = m) ∧ (MemZ α₀ m ∨ α₀ = m) := by
      rcases ord_trichotomy hM (ord_mem hδ.1.1 hγδ) (ord_mem hδ.1.1 hα₀δ) with hlt | rfl | hgt
      · exact ⟨α₀, hα₀δ, Or.inl hlt, Or.inr rfl⟩
      · exact ⟨γ, hγδ, Or.inr rfl, Or.inr rfl⟩
      · exact ⟨γ, hγδ, Or.inr rfl, Or.inl hgt⟩
    obtain ⟨m, hmδ, hγm, hα₀m⟩ := hm
    obtain ⟨β, hβδ, hmβ, hβjβ⟩ := exists_j_gt_above hM hw hκ hδ hκδ hjδ hmδ
    have hβOrd : IsOrdZ β := ord_mem hδ.1.1 hβδ
    have hγβ : MemZ γ β := by
      rcases hγm with hlt | rfl
      · exact hβOrd.1 m hmβ γ hlt
      · exact hmβ
    have hα₀β : MemZ α₀ β := by
      rcases hα₀m with hlt | rfl
      · exact hβOrd.1 m hmβ α₀ hlt
      · exact hmβ
    obtain ⟨y, hyδ, hgy⟩ := hg_fun.1 β hβδ
    have hdom_β := hdom β y hβδ (Or.inl hα₀β) hgy
    have hβy : MemZ β y := by
      rcases hdom_β with hlt | rfl
      · exact (ord_mem hδ.1.1 hyδ).1 (jApp β) hlt β hβjβ
      · exact hβjβ
    exact ⟨β, y, hβδ, Or.inl hγβ, hgy, hβy⟩
  exact j_unb_move hM hg_unb

/-! ### Part 6: Normal sequence `x` for `f`, its image `y = j(x)` for `g`, and normal sequence helpers -/

def StepNorm (f δ v w : M) : Prop :=
  ∃ β : M, MemZ β δ ∧ (MemZ v β ∨ v = β) ∧ PairInZ f β w ∧ MemZ β w ∧
    ∀ β' w' : M, MemZ β' β → (MemZ v β' ∨ v = β') → PairInZ f β' w' → ¬ MemZ β' w'

noncomputable def stepNormF : SFormulaJ :=
  exJ 20 (memJ 20 3 ⊓ (memJ 0 20 ⊔ eqJ 0 20) ⊓ incl.onBoundedFormula (pairIn 2 20 1) ⊓ memJ 20 1 ⊓
    allJ 21 (allJ 22
      ((memJ 21 20 ⊓ (memJ 0 21 ⊔ eqJ 0 21) ⊓ incl.onBoundedFormula (pairIn 2 21 22)) ⟹
        ∼(memJ 21 22))))

omit [setLangJ.Structure M] hM in
private lemma stepSafe_stepNormF : StepSafeJ stepNormF :=
  bandJ_exJ (bandJ_inf (bandJ_inf (bandJ_inf (bandJ_inf
    (bandJ_memJ (Or.inl (by omega)) (Or.inl (by omega)))
    (bandJ_sup (bandJ_memJ (Or.inl (by omega)) (Or.inl (by omega)))
      (bandJ_eqJ (Or.inl (by omega)) (Or.inl (by omega)))))
    (bandJ_of_band (band_pairIn (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega)))))
    (bandJ_memJ (Or.inl (by omega)) (Or.inl (by omega))))
    (bandJ_allJ (bandJ_allJ (bandJ_imp
      (bandJ_inf (bandJ_inf (bandJ_memJ (Or.inl (by omega)) (Or.inl (by omega)))
        (bandJ_sup (bandJ_memJ (Or.inl (by omega)) (Or.inl (by omega)))
          (bandJ_eqJ (Or.inl (by omega)) (Or.inl (by omega)))))
        (bandJ_of_band (band_pairIn (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega)))))
      (bandJ_not (bandJ_memJ (Or.inl (by omega)) (Or.inl (by omega))))))))

private lemma normSeq_ex {w δ f α₀ : M} (hw : IsOmegaZ w) (hδ : IsRegularCardZ δ)
    (hf_fun : IsFunZ f δ δ) (hα₀δ : MemZ α₀ δ)
    (hf_unb : ∀ γ : M, MemZ γ δ →
      ∃ β y : M, MemZ β δ ∧ (MemZ γ β ∨ γ = β) ∧ PairInZ f β y ∧ MemZ β y) :
    ∃ x : M, IsNormSeq x f α₀ δ := by
  let vP : ℕ → M := Function.update (Function.update (fun _ => δ) 2 f) 3 δ
  have hr : ∀ v0 w0 : M,
      Formula.Realize stepNormF (Function.update (Function.update vP 0 v0) 1 w0) ↔
        StepNorm f δ v0 w0 := fun v0 w0 => by
    simp only [stepNormF, StepNorm, realize_exJ, realize_allJ, Formula.realize_inf,
      Formula.realize_sup, Formula.realize_imp, Formula.realize_not, realize_memJ, realize_eqJ,
      realize_onBoundedFormula_formula,
      r_pairIn (f := 2) (a := 20) (b := 1) _ (by omega)
        ⟨by omega, by omega, by omega, by omega⟩ ⟨by omega, by omega, by omega⟩,
      r_pairIn (f := 2) (a := 21) (b := 22) _ (by omega)
        ⟨by omega, by omega, by omega, by omega⟩ ⟨by omega, by omega, by omega⟩, vP]
    simp only [Function.update_self,
      Function.update_of_ne (by omega : (0 : ℕ) ≠ 1),
      Function.update_of_ne (by omega : (0 : ℕ) ≠ 20),
      Function.update_of_ne (by omega : (0 : ℕ) ≠ 21),
      Function.update_of_ne (by omega : (0 : ℕ) ≠ 22),
      Function.update_of_ne (by omega : (1 : ℕ) ≠ 20),
      Function.update_of_ne (by omega : (2 : ℕ) ≠ 0),
      Function.update_of_ne (by omega : (2 : ℕ) ≠ 1),
      Function.update_of_ne (by omega : (2 : ℕ) ≠ 3),
      Function.update_of_ne (by omega : (2 : ℕ) ≠ 20),
      Function.update_of_ne (by omega : (2 : ℕ) ≠ 21),
      Function.update_of_ne (by omega : (2 : ℕ) ≠ 22),
      Function.update_of_ne (by omega : (3 : ℕ) ≠ 0),
      Function.update_of_ne (by omega : (3 : ℕ) ≠ 1),
      Function.update_of_ne (by omega : (3 : ℕ) ≠ 20),
      Function.update_of_ne (by omega : (20 : ℕ) ≠ 21),
      Function.update_of_ne (by omega : (20 : ℕ) ≠ 22),
      Function.update_of_ne (by omega : (21 : ℕ) ≠ 22)]
    refine exists_congr fun β => ?_
    constructor
    · rintro ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩
      exact ⟨h1, h2, h3, h4, fun β' w' a b c => h5 β' w' ⟨⟨a, b⟩, c⟩⟩
    · rintro ⟨h1, h2, h3, h4, h5⟩
      exact ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, fun β' w' ⟨⟨a, b⟩, c⟩ => h5 β' w' a b c⟩
  have htot : ∀ v0 : M, MemZ v0 δ → ∃ w0 : M, MemZ w0 δ ∧ StepNorm f δ v0 w0 := by
    intro v0 hv0δ
    let candF : SFormulaJ := (memJ 1 0 ⊔ eqJ 1 0) ⊓ exJ 20 (incl.onBoundedFormula (pairIn 2 0 20) ⊓ memJ 0 20)
    have hSafeCand : SafeJ candF :=
      bandJ_inf (bandJ_sup (bandJ_memJ (Or.inl (by omega)) (Or.inl (by omega)))
        (bandJ_eqJ (Or.inl (by omega)) (Or.inl (by omega))))
        (bandJ_exJ (bandJ_inf
          (bandJ_of_band (band_pairIn (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega))))
          (bandJ_memJ (Or.inl (by omega)) (Or.inl (by omega)))))
    let vc : ℕ → M := Function.update (Function.update (fun _ => f) 1 v0) 2 f
    obtain ⟨E, hE⟩ := ax_sepJ hM candF 0 (by omega) hSafeCand δ vc
    have hE_spec : ∀ β : M, MemZ β E ↔
        MemZ β δ ∧ (MemZ v0 β ∨ v0 = β) ∧ ∃ w : M, PairInZ f β w ∧ MemZ β w := fun β => by
      rw [hE β]
      refine and_congr_right fun _ => ?_
      simp only [candF, realize_exJ, Formula.realize_inf, Formula.realize_sup, realize_memJ, realize_eqJ,
        realize_onBoundedFormula_formula,
        r_pairIn (f := 2) (a := 0) (b := 20) _ (by omega)
          ⟨by omega, by omega, by omega, by omega⟩ ⟨by omega, by omega, by omega⟩, vc]
      simp
    obtain ⟨β₀, w₀, hβ₀δ, hvβ₀, hfw₀, hβ₀w₀⟩ := hf_unb v0 hv0δ
    obtain ⟨β, hβE, hmin⟩ := ax_found hM E ⟨β₀, (hE_spec β₀).mpr ⟨hβ₀δ, hvβ₀, w₀, hfw₀, hβ₀w₀⟩⟩
    obtain ⟨hβδ, hvβ, w, hfw, hβw⟩ := (hE_spec β).mp hβE
    obtain ⟨w', hw'δ, hfw'⟩ := hf_fun.1 β hβδ
    have hwδ : MemZ w δ := hf_fun.2 β w w' hβδ hfw hfw' ▸ hw'δ
    refine ⟨w, hwδ, β, hβδ, hvβ, hfw, hβw, fun β' w' hβ'β hvβ' hfw' hβ'w' => ?_⟩
    exact hmin β' ⟨hβ'β, (hE_spec β').mpr ⟨hδ.1.1.1 β hβδ β' hβ'β, hvβ', w', hfw', hβ'w'⟩⟩
  have huniq : ∀ v0 w₁ w₂ : M, MemZ v0 δ → StepNorm f δ v0 w₁ → StepNorm f δ v0 w₂ → w₁ = w₂ := by
    rintro v0 w₁ w₂ _ ⟨β₁, hβ₁δ, hvβ₁, hfw₁, hβ₁w₁, hmin₁⟩ ⟨β₂, hβ₂δ, hvβ₂, hfw₂, hβ₂w₂, hmin₂⟩
    have hβeq : β₁ = β₂ := by
      rcases ord_trichotomy hM (ord_mem hδ.1.1 hβ₁δ) (ord_mem hδ.1.1 hβ₂δ) with hlt | heq | hgt
      · exact absurd hβ₁w₁ (hmin₂ β₁ w₁ hlt hvβ₁ hfw₁)
      · exact heq
      · exact absurd hβ₂w₂ (hmin₁ β₂ w₂ hgt hvβ₂ hfw₂)
    subst hβeq
    exact hf_fun.2 β₁ w₁ w₂ hβ₁δ hfw₁ hfw₂
  obtain ⟨x, hx_fun, hx_0, hx_st, hx_lim⟩ :=
    transfinite_rec_on_delta hM hw hδ hα₀δ stepNormF stepSafe_stepNormF vP (StepNorm f δ) hr htot huniq
  exact ⟨x, hx_fun, hx_0, hx_st, hx_lim⟩

private lemma normSeq_strict_mono {z h b₀ δ : M} (hδ : IsOrdZ δ) (hz : IsNormSeq z h b₀ δ) :
    ∀ ξ₁ ξ₂ v₁ v₂ : M, MemZ ξ₁ δ → MemZ ξ₂ δ → MemZ ξ₁ ξ₂ →
      PairInZ z ξ₁ v₁ → PairInZ z ξ₂ v₂ → MemZ v₁ v₂ := by
  obtain ⟨hz_fun, _, hz_st, hz_lim⟩ := hz
  let badF : SFormulaJ := exJ 20 (exJ 21 (exJ 22
    (memJ 20 0 ⊓ incl.onBoundedFormula (pairIn 1 20 21) ⊓
      incl.onBoundedFormula (pairIn 1 0 22) ⊓ ∼(memJ 21 22))))
  have hSafe : SafeJ badF :=
    bandJ_exJ (bandJ_exJ (bandJ_exJ (bandJ_inf (bandJ_inf (bandJ_inf
      (bandJ_memJ (Or.inl (by omega)) (Or.inl (by omega)))
      (bandJ_of_band (band_pairIn (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega)))))
      (bandJ_of_band (band_pairIn (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega)))))
      (bandJ_not (bandJ_memJ (Or.inl (by omega)) (Or.inl (by omega)))))))
  obtain ⟨B, hB⟩ := ax_sepJ hM badF 0 (by omega) hSafe δ (Function.update (fun _ => z) 1 z)
  have hB_spec : ∀ ξ₂ : M, MemZ ξ₂ B ↔ MemZ ξ₂ δ ∧
      ∃ ξ₁ v₁ v₂ : M, MemZ ξ₁ ξ₂ ∧ PairInZ z ξ₁ v₁ ∧ PairInZ z ξ₂ v₂ ∧ ¬ MemZ v₁ v₂ := fun ξ₂ => by
    rw [hB ξ₂]
    refine and_congr_right fun _ => ?_
    simp only [badF, realize_exJ, Formula.realize_inf, Formula.realize_not, realize_memJ,
      realize_onBoundedFormula_formula,
      r_pairIn (f := 1) (a := 20) (b := 21) _ (by omega)
        ⟨by omega, by omega, by omega, by omega⟩ ⟨by omega, by omega, by omega⟩,
      r_pairIn (f := 1) (a := 0) (b := 22) _ (by omega)
        ⟨by omega, by omega, by omega, by omega⟩ ⟨by omega, by omega, by omega⟩]
    simp [and_assoc]
  have hstep_gt : ∀ ξ ξ' v w : M, MemZ ξ δ → MemZ ξ' δ → IsSuccZ ξ' ξ →
      PairInZ z ξ v → PairInZ z ξ' w → MemZ v w := by
    intro ξ ξ' v w hξδ hξ'δ hξ' hv hw
    obtain ⟨w', hw'δ, hzw'⟩ := hz_fun.1 ξ' hξ'δ
    have hwOrd : IsOrdZ w := ord_mem hδ (hz_fun.2 ξ' w w' hξ'δ hw hzw' ▸ hw'δ)
    obtain ⟨β, _, hvβ, _, hβw, _⟩ := hz_st ξ ξ' v w hξδ hξ' hv hw
    rcases hvβ with hlt | rfl
    · exact hwOrd.1 β hβw v hlt
    · exact hβw
  intro ξ₁₀ ξ₂₀ v₁₀ v₂₀ _ hξ₂₀ hlt hv₁₀ hv₂₀
  by_contra hno
  obtain ⟨ξ₂, hξ₂B, hmin⟩ := ax_found hM B ⟨ξ₂₀, (hB_spec ξ₂₀).mpr ⟨hξ₂₀, ξ₁₀, v₁₀, v₂₀, hlt, hv₁₀, hv₂₀, hno⟩⟩
  obtain ⟨hξ₂δ, ξ₁, v₁, v₂, hξ₁ξ₂, hv₁, hv₂, hnot⟩ := (hB_spec ξ₂).mp hξ₂B
  obtain ⟨v₂', hv₂'δ, hv₂'⟩ := hz_fun.1 ξ₂ hξ₂δ
  have hv₂Ord : IsOrdZ v₂ := ord_mem hδ (hz_fun.2 ξ₂ v₂ v₂' hξ₂δ hv₂ hv₂' ▸ hv₂'δ)
  apply hnot
  rcases ord_zero_or_succ_or_lim hM (ord_mem hδ hξ₂δ) with hemp | ⟨τ, hτ⟩ | hlim
  · exact absurd hξ₁ξ₂ (hemp ξ₁)
  · have hτδ : MemZ τ δ := hδ.1 ξ₂ hξ₂δ τ ((hτ τ).mpr (Or.inr rfl))
    obtain ⟨u, _, hu⟩ := hz_fun.1 τ hτδ
    have huv2 : MemZ u v₂ := hstep_gt τ ξ₂ u v₂ hτδ hξ₂δ hτ hu hv₂
    rcases (hτ ξ₁).mp hξ₁ξ₂ with hξ₁τ | hξ₁eq
    · have hv1u : MemZ v₁ u := by
        by_contra hnu
        exact hmin τ ⟨(hτ τ).mpr (Or.inr rfl), (hB_spec τ).mpr ⟨hτδ, ξ₁, v₁, u, hξ₁τ, hv₁, hu, hnu⟩⟩
      exact hv₂Ord.1 u huv2 v₁ hv1u
    · rw [hξ₁eq] at hv₁
      rw [hz_fun.2 τ v₁ u hτδ hv₁ hu]
      exact huv2
  · obtain ⟨s₁, hs₁, hs₁ξ₂⟩ := hlim.2.2 ξ₁ hξ₁ξ₂
    have hξ₁δ : MemZ ξ₁ δ := hδ.1 ξ₂ hξ₂δ ξ₁ hξ₁ξ₂
    have hs₁δ : MemZ s₁ δ := hδ.1 ξ₂ hξ₂δ s₁ hs₁ξ₂
    obtain ⟨w₁, _, hw₁⟩ := hz_fun.1 s₁ hs₁δ
    have hv₁w₁ : MemZ v₁ w₁ := hstep_gt ξ₁ s₁ v₁ w₁ hξ₁δ hs₁δ hs₁ hv₁ hw₁
    exact (hz_lim ξ₂ v₂ hξ₂δ hlim hv₂ v₁).mpr ⟨s₁, w₁, hs₁ξ₂, hw₁, hv₁w₁⟩

private lemma normSeq_ge_arg {z h b₀ δ : M} (hδ : IsOrdZ δ) (hz : IsNormSeq z h b₀ δ) :
    ∀ ξ v : M, MemZ ξ δ → PairInZ z ξ v → MemZ ξ v ∨ ξ = v := by
  let badF : SFormulaJ := exJ 20 (incl.onBoundedFormula (pairIn 1 0 20) ⊓ memJ 20 0)
  have hSafe : SafeJ badF :=
    bandJ_exJ (bandJ_inf
      (bandJ_of_band (band_pairIn (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega))))
      (bandJ_memJ (Or.inl (by omega)) (Or.inl (by omega))))
  obtain ⟨B, hB⟩ := ax_sepJ hM badF 0 (by omega) hSafe δ (Function.update (fun _ => z) 1 z)
  have hB_spec : ∀ ξ : M, MemZ ξ B ↔ MemZ ξ δ ∧ ∃ v : M, PairInZ z ξ v ∧ MemZ v ξ := fun ξ => by
    rw [hB ξ]
    refine and_congr_right fun _ => ?_
    simp only [badF, realize_exJ, Formula.realize_inf, realize_memJ, realize_onBoundedFormula_formula,
      r_pairIn (f := 1) (a := 0) (b := 20) _ (by omega)
        ⟨by omega, by omega, by omega, by omega⟩ ⟨by omega, by omega, by omega⟩]
    simp
  intro ξ₀ v₀ hξ₀ hv₀
  obtain ⟨v₀', hv₀'δ, hv₀'⟩ := hz.1.1 ξ₀ hξ₀
  have hv₀Ord : IsOrdZ v₀ := ord_mem hδ (hz.1.2 ξ₀ v₀ v₀' hξ₀ hv₀ hv₀' ▸ hv₀'δ)
  rcases ord_trichotomy hM (ord_mem hδ hξ₀) hv₀Ord with hlt | heq | hgt
  · exact Or.inl hlt
  · exact Or.inr heq
  · exfalso
    obtain ⟨ξ, hξB, hmin⟩ := ax_found hM B ⟨ξ₀, (hB_spec ξ₀).mpr ⟨hξ₀, v₀, hv₀, hgt⟩⟩
    obtain ⟨hξδ, v, hv, hvξ⟩ := (hB_spec ξ).mp hξB
    have hvδ : MemZ v δ := hδ.1 ξ hξδ v hvξ
    obtain ⟨u, _, hu⟩ := hz.1.1 v hvδ
    have huv : MemZ u v := normSeq_strict_mono hM hδ hz v ξ u v hvδ hξδ hvξ hu hv
    exact hmin v ⟨hvξ, (hB_spec v).mpr ⟨hvδ, u, hu, huv⟩⟩

private lemma normSeq_ge_base {w z h b₀ δ : M} (hw : IsOmegaZ w) (hδ : IsOrdZ δ)
    (hz : IsNormSeq z h b₀ δ) :
    ∀ ξ v : M, MemZ ξ δ → PairInZ z ξ v → MemZ b₀ v ∨ b₀ = v := by
  intro ξ v hξδ hv
  obtain ⟨e, he, _⟩ := hw.1.1
  rcases ord_trichotomy hM (ord_emp he) (ord_mem hδ hξδ) with hlt | heq | hgt
  · have heδ : MemZ e δ := hδ.1 ξ hξδ e hlt
    exact Or.inl (normSeq_strict_mono hM hδ hz e ξ b₀ v heδ hξδ hlt (hz.2.1 e he) hv)
  · rw [← heq] at hv hξδ
    exact Or.inr (hz.1.2 e b₀ v hξδ (hz.2.1 e he) hv)
  · exact absurd hgt (he ξ)

private lemma normSeq_fix_of_cofinal {z h b₀ δ γ : M} (hδ : IsOrdZ δ) (hz : IsNormSeq z h b₀ δ)
    (hγδ : MemZ γ δ) (hγlim : IsLimOrdZ γ)
    (hcof : ∀ α : M, MemZ α γ → ∃ β : M, MemZ β γ ∧ MemZ α β ∧ PairInZ z β β) :
    PairInZ z γ γ := by
  obtain ⟨v, _, hv⟩ := hz.1.1 γ hγδ
  have hveq : v = γ := by
    apply ax_ext hM v γ
    intro α
    rw [hz.2.2.2 γ v hγδ hγlim hv α]
    constructor
    · rintro ⟨τ, u, hτγ, hτu, hαu⟩
      obtain ⟨β, hβγ, hτβ, hβfix⟩ := hcof τ hτγ
      have huβ : MemZ u β :=
        normSeq_strict_mono hM hδ hz τ β u β (hδ.1 γ hγδ τ hτγ) (hδ.1 γ hγδ β hβγ) hτβ hτu hβfix
      exact hγlim.1.1 β hβγ α ((ord_mem hγlim.1 hβγ).1 u huβ α hαu)
    · intro hαγ
      obtain ⟨β, hβγ, hαβ, hβfix⟩ := hcof α hαγ
      exact ⟨β, β, hβγ, hβfix, hαβ⟩
  exact hveq ▸ hv

/-! ### Part 7: Common fixed points `D`, continuous enumeration `c` on `succ κ`, and contradiction -/

private lemma ord_bunion_mem {α β δ u : M} (hδ : IsOrdZ δ) (hα : MemZ α δ) (hβ : MemZ β δ)
    (hu : ∀ z : M, MemZ z u ↔ MemZ z α ∨ MemZ z β) : MemZ u δ := by
  have hαOrd : IsOrdZ α := ord_mem hδ hα
  have hβOrd : IsOrdZ β := ord_mem hδ hβ
  rcases ord_trichotomy hM hαOrd hβOrd with hlt | rfl | hgt
  · have hueq : u = β := ax_ext hM u β fun z => by
      rw [hu z]; exact ⟨fun h => h.elim (hβOrd.1 α hlt z) id, Or.inr⟩
    exact hueq ▸ hβ
  · have hueq : u = α := ax_ext hM u α fun z => by
      rw [hu z]; exact ⟨fun h => h.elim id id, Or.inl⟩
    exact hueq ▸ hα
  · have hueq : u = α := ax_ext hM u α fun z => by
      rw [hu z]; exact ⟨fun h => h.elim id (hαOrd.1 β hgt z), Or.inl⟩
    exact hueq ▸ hα

def StepH (x y a b : M) : Prop :=
  ∃ vx vy sa : M, PairInZ x a vx ∧ PairInZ y a vy ∧ IsSuccZ sa a ∧
    ∀ z : M, MemZ z b ↔ MemZ z vx ∨ MemZ z vy ∨ MemZ z (jApp a) ∨ MemZ z sa

noncomputable def stepHF : SFormulaJ :=
  exJ 20 (exJ 21 (exJ 22
    (incl.onBoundedFormula (pairIn 2 0 20) ⊓
     incl.onBoundedFormula (pairIn 3 0 21) ⊓
     incl.onBoundedFormula (isSucc 22 0) ⊓
     allJ 23 (memJ 23 1 ⇔ (memJ 23 20 ⊔ memJ 23 21 ⊔ varMemJ 23 0 ⊔ memJ 23 22)))))

omit [setLangJ.Structure M] hM in
private lemma stepSafe_stepHF : StepSafeJ stepHF :=
  bandJ_exJ (bandJ_exJ (bandJ_exJ (bandJ_inf (bandJ_inf (bandJ_inf
    (bandJ_of_band (band_pairIn (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega))))
    (bandJ_of_band (band_pairIn (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega)))))
    (bandJ_of_band (band_isSucc (Or.inl (by omega)) (Or.inl (by omega)))))
    (bandJ_allJ (bandJ_iff (bandJ_memJ (Or.inl (by omega)) (Or.inl (by omega)))
      (bandJ_sup (bandJ_sup (bandJ_sup
        (bandJ_memJ (Or.inl (by omega)) (Or.inl (by omega)))
        (bandJ_memJ (Or.inl (by omega)) (Or.inl (by omega))))
        (bandJ_varMemJ (Or.inl (by omega)) (Or.inl (by omega))))
        (bandJ_memJ (Or.inl (by omega)) (Or.inl (by omega)))))))))

def StepD (D v w : M) : Prop :=
  MemZ w D ∧ MemZ v w ∧ ∀ w' : M, MemZ w' w → ¬ (MemZ w' D ∧ MemZ v w')

noncomputable def stepDF : SFormulaJ :=
  memJ 1 2 ⊓ memJ 0 1 ⊓ allJ 20 (memJ 20 1 ⟹ ∼(memJ 20 2 ⊓ memJ 0 20))

omit [setLangJ.Structure M] hM in
private lemma stepSafe_stepDF : StepSafeJ stepDF :=
  bandJ_inf (bandJ_inf (bandJ_memJ (Or.inl (by omega)) (Or.inl (by omega)))
    (bandJ_memJ (Or.inl (by omega)) (Or.inl (by omega))))
    (bandJ_allJ (bandJ_imp (bandJ_memJ (Or.inl (by omega)) (Or.inl (by omega)))
      (bandJ_not (bandJ_inf (bandJ_memJ (Or.inl (by omega)) (Or.inl (by omega)))
        (bandJ_memJ (Or.inl (by omega)) (Or.inl (by omega)))))))

private lemma exists_common_fix_above {w δ f g x y α₀ γ : M} (hw : IsOmegaZ w)
    (hδ : IsRegularCardZ δ) (hwδ : MemZ w δ) (hjδ : jApp δ = δ)
    (hx : IsNormSeq x f α₀ δ) (hy : IsNormSeq y g (jApp α₀) δ) (hγδ : MemZ γ δ) :
    ∃ η : M, MemZ η δ ∧ MemZ γ η ∧ PairInZ x η η ∧ PairInZ y η η ∧ jApp η = η := by
  have hδLim : IsLimOrdZ δ := reg_limOrd hM hw hδ
  obtain ⟨sγ, hsγ, hsγδ⟩ := hδLim.2.2 γ hγδ
  let vP : ℕ → M := Function.update (Function.update (fun _ => δ) 2 x) 3 y
  have hr : ∀ a b : M,
      Formula.Realize stepHF (Function.update (Function.update vP 0 a) 1 b) ↔ StepH x y a b := fun a b => by
    simp only [stepHF, StepH, realize_exJ, realize_allJ, Formula.realize_inf, Formula.realize_iff,
      Formula.realize_sup, realize_memJ, realize_varMemJ, realize_onBoundedFormula_formula,
      r_pairIn (f := 2) (a := 0) (b := 20) _ (by omega)
        ⟨by omega, by omega, by omega, by omega⟩ ⟨by omega, by omega, by omega⟩,
      r_pairIn (f := 3) (a := 0) (b := 21) _ (by omega)
        ⟨by omega, by omega, by omega, by omega⟩ ⟨by omega, by omega, by omega⟩,
      r_isSucc (s := 22) (z := 0) _ (by omega) (by omega), vP]
    simp only [Function.update_self,
      Function.update_of_ne (by omega : (0 : ℕ) ≠ 1),
      Function.update_of_ne (by omega : (0 : ℕ) ≠ 20),
      Function.update_of_ne (by omega : (0 : ℕ) ≠ 21),
      Function.update_of_ne (by omega : (0 : ℕ) ≠ 22),
      Function.update_of_ne (by omega : (0 : ℕ) ≠ 23),
      Function.update_of_ne (by omega : (1 : ℕ) ≠ 20),
      Function.update_of_ne (by omega : (1 : ℕ) ≠ 21),
      Function.update_of_ne (by omega : (1 : ℕ) ≠ 22),
      Function.update_of_ne (by omega : (1 : ℕ) ≠ 23),
      Function.update_of_ne (by omega : (2 : ℕ) ≠ 0),
      Function.update_of_ne (by omega : (2 : ℕ) ≠ 1),
      Function.update_of_ne (by omega : (2 : ℕ) ≠ 3),
      Function.update_of_ne (by omega : (2 : ℕ) ≠ 20),
      Function.update_of_ne (by omega : (2 : ℕ) ≠ 21),
      Function.update_of_ne (by omega : (2 : ℕ) ≠ 22),
      Function.update_of_ne (by omega : (3 : ℕ) ≠ 0),
      Function.update_of_ne (by omega : (3 : ℕ) ≠ 1),
      Function.update_of_ne (by omega : (3 : ℕ) ≠ 20),
      Function.update_of_ne (by omega : (3 : ℕ) ≠ 21),
      Function.update_of_ne (by omega : (3 : ℕ) ≠ 22),
      Function.update_of_ne (by omega : (20 : ℕ) ≠ 21),
      Function.update_of_ne (by omega : (20 : ℕ) ≠ 22),
      Function.update_of_ne (by omega : (20 : ℕ) ≠ 23),
      Function.update_of_ne (by omega : (21 : ℕ) ≠ 22),
      Function.update_of_ne (by omega : (21 : ℕ) ≠ 23),
      Function.update_of_ne (by omega : (22 : ℕ) ≠ 23),
      and_assoc, or_assoc]
  have htot : ∀ a : M, MemZ a δ → ∃ b : M, MemZ b δ ∧ StepH x y a b := by
    intro a haδ
    obtain ⟨vx, hvxδ, hvx⟩ := hx.1.1 a haδ
    obtain ⟨vy, hvyδ, hvy⟩ := hy.1.1 a haδ
    obtain ⟨sa, hsa, hsaδ⟩ := hδLim.2.2 a haδ
    have hjaδ : MemZ (jApp a) δ := hjδ ▸ (j_mem hM a δ).mp haδ
    obtain ⟨u1, hu1⟩ := exists_bunion hM vx vy
    have hu1δ : MemZ u1 δ := ord_bunion_mem hM hδ.1.1 hvxδ hvyδ hu1
    obtain ⟨u2, hu2⟩ := exists_bunion hM u1 (jApp a)
    have hu2δ : MemZ u2 δ := ord_bunion_mem hM hδ.1.1 hu1δ hjaδ hu2
    obtain ⟨b, hb⟩ := exists_bunion hM u2 sa
    have hbδ : MemZ b δ := ord_bunion_mem hM hδ.1.1 hu2δ hsaδ hb
    refine ⟨b, hbδ, vx, vy, sa, hvx, hvy, hsa, fun z => ?_⟩
    rw [hb z, hu2 z, hu1 z]
    tauto
  have huniq : ∀ a b₁ b₂ : M, MemZ a δ → StepH x y a b₁ → StepH x y a b₂ → b₁ = b₂ := by
    rintro a b₁ b₂ haδ ⟨vx₁, vy₁, sa₁, hvx₁, hvy₁, hsa₁, hb₁⟩ ⟨vx₂, vy₂, sa₂, hvx₂, hvy₂, hsa₂, hb₂⟩
    rw [hx.1.2 a vx₁ vx₂ haδ hvx₁ hvx₂, hy.1.2 a vy₁ vy₂ haδ hvy₁ hvy₂, succ_uniq hM hsa₁ hsa₂] at hb₁
    exact ax_ext hM b₁ b₂ fun z => (hb₁ z).trans (hb₂ z).symm
  obtain ⟨s, _, sw, hsw, _, hs_d, hs_f, hs_0, hs_st, hs_lim⟩ :=
    transfinite_rec_delta hM hδ hsγδ hwδ stepHF stepSafe_stepHF vP (StepH x y) hr htot huniq
  have hs_fun : IsFunZ s sw δ := ⟨hs_d, fun ξ y₁ y₂ _ h1 h2 => hs_f ξ y₁ y₂ h1 h2⟩
  have hjs_fun : IsFunZ (jApp s) (jApp sw) δ := by
    simpa [hjδ] using (j_fun_iff hM s sw δ).mp hs_fun
  obtain ⟨η, hηδ, hη⟩ := hs_d w ((hsw w).mpr (Or.inr rfl))
  have hlim_char : ∀ z : M, MemZ z η ↔ ∃ n u : M, MemZ n w ∧ PairInZ s n u ∧ MemZ z u :=
    hs_lim w η ((hsw w).mpr (Or.inr rfl)) (omega_limOrd hM hw) hη
  have hγη : MemZ γ η := by
    obtain ⟨e, he, hew⟩ := hw.1.1
    exact (hlim_char γ).mpr ⟨e, sγ, hew, hs_0 e he, (hsγ γ).mpr (Or.inr rfl)⟩
  have hηlim : IsLimOrdZ η := by
    refine ⟨ord_mem hδ.1.1 hηδ, ⟨γ, hγη⟩, fun τ hτη => ?_⟩
    obtain ⟨n, a, hnw, hna, hτa⟩ := (hlim_char τ).mp hτη
    obtain ⟨n', hn', hn'w⟩ := hw.1.2 n hnw
    obtain ⟨b, hbδ, hnb⟩ := hs_d n' ((hsw n').mpr (Or.inl hn'w))
    obtain ⟨_, _, sa, _, _, hsa, hb_char⟩ := hs_st n n' a b hnw hn' hna hnb
    have hab : MemZ a b := (hb_char a).mpr (Or.inr (Or.inr (Or.inr ((hsa a).mpr (Or.inr rfl)))))
    obtain ⟨sτ, hsτ⟩ := exists_succ hM τ
    have haOrd : IsOrdZ a := ord_mem (ord_mem hδ.1.1 hbδ) hab
    have hsτb : MemZ sτ b := by
      rcases ord_succ_le_of_lt hM (ord_mem haOrd hτa) haOrd hsτ hτa with hlt | rfl
      · exact (ord_mem hδ.1.1 hbδ).1 a hab sτ hlt
      · exact hab
    exact ⟨sτ, hsτ, (hlim_char sτ).mpr ⟨n', b, hn'w, hnb, hsτb⟩⟩
  have hxη : PairInZ x η η := by
    obtain ⟨v, _, hv⟩ := hx.1.1 η hηδ
    have hveq : v = η := by
      apply ax_ext hM v η
      intro z
      rw [hx.2.2.2 η v hηδ hηlim hv z]
      constructor
      · rintro ⟨τ, u, hτη, hτu, hzu⟩
        obtain ⟨n, a, hnw, hna, hτa⟩ := (hlim_char τ).mp hτη
        obtain ⟨a', ha'δ, hna'⟩ := hs_d n ((hsw n).mpr (Or.inl hnw))
        have haδ : MemZ a δ := hs_f n a a' hna hna' ▸ ha'δ
        obtain ⟨n', hn', hn'w⟩ := hw.1.2 n hnw
        obtain ⟨b, hbδ, hnb⟩ := hs_d n' ((hsw n').mpr (Or.inl hn'w))
        obtain ⟨vx, _, _, hvx, _, _, hb_char⟩ := hs_st n n' a b hnw hn' hna hnb
        have huvx : MemZ u vx :=
          normSeq_strict_mono hM hδ.1.1 hx τ a u vx (hδ.1.1.1 η hηδ τ hτη) haδ hτa hτu hvx
        have hzv : MemZ z vx := (ord_mem hδ.1.1 (by
          obtain ⟨vx', hvx'δ, hvx'⟩ := hx.1.1 a haδ
          exact hx.1.2 a vx vx' haδ hvx hvx' ▸ hvx'δ)).1 u huvx z hzu
        exact (hlim_char z).mpr ⟨n', b, hn'w, hnb, (hb_char z).mpr (Or.inl hzv)⟩
      · intro hzη
        obtain ⟨sz, hsz, hszη⟩ := hηlim.2.2 z hzη
        obtain ⟨u, huδ, hu⟩ := hx.1.1 sz (hδ.1.1.1 η hηδ sz hszη)
        have hzu : MemZ z u := by
          rcases normSeq_ge_arg hM hδ.1.1 hx sz u (hδ.1.1.1 η hηδ sz hszη) hu with hlt | heq
          · exact (ord_mem hδ.1.1 huδ).1 sz hlt z ((hsz z).mpr (Or.inr rfl))
          · exact heq ▸ (hsz z).mpr (Or.inr rfl)
        exact ⟨sz, u, hszη, hu, hzu⟩
    exact hveq ▸ hv
  have hyη : PairInZ y η η := by
    obtain ⟨v, _, hv⟩ := hy.1.1 η hηδ
    have hveq : v = η := by
      apply ax_ext hM v η
      intro z
      rw [hy.2.2.2 η v hηδ hηlim hv z]
      constructor
      · rintro ⟨τ, u, hτη, hτu, hzu⟩
        obtain ⟨n, a, hnw, hna, hτa⟩ := (hlim_char τ).mp hτη
        obtain ⟨a', ha'δ, hna'⟩ := hs_d n ((hsw n).mpr (Or.inl hnw))
        have haδ : MemZ a δ := hs_f n a a' hna hna' ▸ ha'δ
        obtain ⟨n', hn', hn'w⟩ := hw.1.2 n hnw
        obtain ⟨b, hbδ, hnb⟩ := hs_d n' ((hsw n').mpr (Or.inl hn'w))
        obtain ⟨_, vy, _, _, hvy, _, hb_char⟩ := hs_st n n' a b hnw hn' hna hnb
        have huvy : MemZ u vy :=
          normSeq_strict_mono hM hδ.1.1 hy τ a u vy (hδ.1.1.1 η hηδ τ hτη) haδ hτa hτu hvy
        have hzv : MemZ z vy := (ord_mem hδ.1.1 (by
          obtain ⟨vy', hvy'δ, hvy'⟩ := hy.1.1 a haδ
          exact hy.1.2 a vy vy' haδ hvy hvy' ▸ hvy'δ)).1 u huvy z hzu
        exact (hlim_char z).mpr ⟨n', b, hn'w, hnb, (hb_char z).mpr (Or.inr (Or.inl hzv))⟩
      · intro hzη
        obtain ⟨sz, hsz, hszη⟩ := hηlim.2.2 z hzη
        obtain ⟨u, huδ, hu⟩ := hy.1.1 sz (hδ.1.1.1 η hηδ sz hszη)
        have hzu : MemZ z u := by
          rcases normSeq_ge_arg hM hδ.1.1 hy sz u (hδ.1.1.1 η hηδ sz hszη) hu with hlt | heq
          · exact (ord_mem hδ.1.1 huδ).1 sz hlt z ((hsz z).mpr (Or.inr rfl))
          · exact heq ▸ (hsz z).mpr (Or.inr rfl)
        exact ⟨sz, u, hszη, hu, hzu⟩
    exact hveq ▸ hv
  have hj_char : ∀ z : M, MemZ z (jApp η) ↔ ∃ n u : M, MemZ n w ∧ PairInZ (jApp s) n u ∧ MemZ z u := by
    simpa [j_omega hM hw] using j_union_img hM hlim_char
  have hjη : jApp η = η := by
    apply ax_ext hM (jApp η) η
    intro z
    rw [hj_char z, hlim_char z]
    constructor
    · rintro ⟨n, u, hnw, hjnu, hzu⟩
      have hjn : jApp n = n := j_fixes_omega hM hw n hnw
      have hnsw : MemZ n sw := (hsw n).mpr (Or.inl hnw)
      have hnjsw : MemZ n (jApp sw) := hjn ▸ (j_mem hM n sw).mp hnsw
      obtain ⟨a, _, ha⟩ := hs_d n hnsw
      have hja : PairInZ (jApp s) n (jApp a) := hjn ▸ (j_pairIn hM s n a).mp ha
      have hueq : u = jApp a := hjs_fun.2 n u (jApp a) hnjsw hjnu hja
      obtain ⟨n', hn', hn'w⟩ := hw.1.2 n hnw
      obtain ⟨b, _, hnb⟩ := hs_d n' ((hsw n').mpr (Or.inl hn'w))
      obtain ⟨_, _, _, _, _, _, hb_char⟩ := hs_st n n' a b hnw hn' ha hnb
      exact ⟨n', b, hn'w, hnb, (hb_char z).mpr (Or.inr (Or.inr (Or.inl (hueq ▸ hzu))))⟩
    · rintro ⟨n, a, hnw, hna, hza⟩
      have hjn : jApp n = n := j_fixes_omega hM hw n hnw
      obtain ⟨a', ha'δ, hna'⟩ := hs_d n ((hsw n).mpr (Or.inl hnw))
      have haOrd : IsOrdZ a := ord_mem hδ.1.1 (hs_f n a a' hna hna' ▸ ha'δ)
      have hzja : MemZ z (jApp a) := by
        rcases j_ord_le hM haOrd with hlt | heq
        · exact ((j_ord hM a).mp haOrd).1 a hlt z hza
        · exact heq ▸ hza
      exact ⟨n, jApp a, hnw, hjn ▸ (j_pairIn hM s n a).mp hna, hzja⟩
  exact ⟨η, hηδ, hγη, hxη, hyη, hjη⟩

private lemma cSeq_strict_mono {D d₀ κ δ c sκ : M} (hδ : IsOrdZ δ) (hκ : IsOrdZ κ)
    (hsκ : IsSuccZ sκ κ) (hc : IsRecSeq (StepD D) d₀ δ κ c) :
    ∀ ξ₁ ξ₂ v₁ v₂ : M, MemZ ξ₁ sκ → MemZ ξ₂ sκ → MemZ ξ₁ ξ₂ →
      PairInZ c ξ₁ v₁ → PairInZ c ξ₂ v₂ → MemZ v₁ v₂ := by
  obtain ⟨_, sκ', hsκ', _, hc_d, hc_f, _, hc_st, hc_lim⟩ := hc
  rw [succ_uniq hM hsκ' hsκ] at hc_d hc_lim
  have hsκOrd : IsOrdZ sκ := ord_succ hκ hsκ
  let badF : SFormulaJ := exJ 20 (exJ 21 (exJ 22
    (memJ 20 0 ⊓ incl.onBoundedFormula (pairIn 1 20 21) ⊓
      incl.onBoundedFormula (pairIn 1 0 22) ⊓ ∼(memJ 21 22))))
  have hSafe : SafeJ badF :=
    bandJ_exJ (bandJ_exJ (bandJ_exJ (bandJ_inf (bandJ_inf (bandJ_inf
      (bandJ_memJ (Or.inl (by omega)) (Or.inl (by omega)))
      (bandJ_of_band (band_pairIn (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega)))))
      (bandJ_of_band (band_pairIn (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega)))))
      (bandJ_not (bandJ_memJ (Or.inl (by omega)) (Or.inl (by omega)))))))
  obtain ⟨B, hB⟩ := ax_sepJ hM badF 0 (by omega) hSafe sκ (Function.update (fun _ => c) 1 c)
  have hB_spec : ∀ ξ₂ : M, MemZ ξ₂ B ↔ MemZ ξ₂ sκ ∧
      ∃ ξ₁ v₁ v₂ : M, MemZ ξ₁ ξ₂ ∧ PairInZ c ξ₁ v₁ ∧ PairInZ c ξ₂ v₂ ∧ ¬ MemZ v₁ v₂ := fun ξ₂ => by
    rw [hB ξ₂]
    refine and_congr_right fun _ => ?_
    simp only [badF, realize_exJ, Formula.realize_inf, Formula.realize_not, realize_memJ,
      realize_onBoundedFormula_formula,
      r_pairIn (f := 1) (a := 20) (b := 21) _ (by omega)
        ⟨by omega, by omega, by omega, by omega⟩ ⟨by omega, by omega, by omega⟩,
      r_pairIn (f := 1) (a := 0) (b := 22) _ (by omega)
        ⟨by omega, by omega, by omega, by omega⟩ ⟨by omega, by omega, by omega⟩]
    simp [and_assoc]
  intro ξ₁₀ ξ₂₀ v₁₀ v₂₀ _ hξ₂₀ hlt hv₁₀ hv₂₀
  by_contra hno
  obtain ⟨ξ₂, hξ₂B, hmin⟩ := ax_found hM B ⟨ξ₂₀, (hB_spec ξ₂₀).mpr ⟨hξ₂₀, ξ₁₀, v₁₀, v₂₀, hlt, hv₁₀, hv₂₀, hno⟩⟩
  obtain ⟨hξ₂s, ξ₁, v₁, v₂, hξ₁ξ₂, hv₁, hv₂, hnot⟩ := (hB_spec ξ₂).mp hξ₂B
  obtain ⟨v₂', hv₂'δ, hv₂'⟩ := hc_d ξ₂ hξ₂s
  have hv₂Ord : IsOrdZ v₂ := ord_mem hδ (hc_f ξ₂ v₂ v₂' hv₂ hv₂' ▸ hv₂'δ)
  apply hnot
  rcases ord_zero_or_succ_or_lim hM (ord_mem hsκOrd hξ₂s) with hemp | ⟨τ, hτ⟩ | hlim
  · exact absurd hξ₁ξ₂ (hemp ξ₁)
  · have hτs : MemZ τ sκ := hsκOrd.1 ξ₂ hξ₂s τ ((hτ τ).mpr (Or.inr rfl))
    have hτκ : MemZ τ κ := by
      rcases (hsκ ξ₂).mp hξ₂s with hlt2 | hEq2
      · exact hκ.1 ξ₂ hlt2 τ ((hτ τ).mpr (Or.inr rfl))
      · rw [hEq2] at hτ; exact (hτ τ).mpr (Or.inr rfl)
    obtain ⟨u, _, hu⟩ := hc_d τ hτs
    have huv2 : MemZ u v₂ := (hc_st τ ξ₂ u v₂ hτκ hτ hu hv₂).2.1
    rcases (hτ ξ₁).mp hξ₁ξ₂ with hξ₁τ | hξ₁eq
    · have hv1u : MemZ v₁ u := by
        by_contra hnu
        exact hmin τ ⟨(hτ τ).mpr (Or.inr rfl), (hB_spec τ).mpr ⟨hτs, ξ₁, v₁, u, hξ₁τ, hv₁, hu, hnu⟩⟩
      exact hv₂Ord.1 u huv2 v₁ hv1u
    · rw [hξ₁eq] at hv₁
      rw [hc_f τ v₁ u hv₁ hu]
      exact huv2
  · obtain ⟨s₁, hs₁, hs₁ξ₂⟩ := hlim.2.2 ξ₁ hξ₁ξ₂
    have hs₁s : MemZ s₁ sκ := hsκOrd.1 ξ₂ hξ₂s s₁ hs₁ξ₂
    have hξ₁κ : MemZ ξ₁ κ := by
      rcases (hsκ ξ₂).mp hξ₂s with hlt2 | hEq2
      · exact hκ.1 ξ₂ hlt2 ξ₁ hξ₁ξ₂
      · rw [hEq2] at hξ₁ξ₂; exact hξ₁ξ₂
    obtain ⟨w₁, _, hw₁⟩ := hc_d s₁ hs₁s
    have hv₁w₁ : MemZ v₁ w₁ := (hc_st ξ₁ s₁ v₁ w₁ hξ₁κ hs₁ hv₁ hw₁).2.1
    exact (hc_lim ξ₂ v₂ hξ₂s hlim hv₂ v₁).mpr ⟨s₁, w₁, hs₁ξ₂, hw₁, hv₁w₁⟩

/-- Main proof of Mohammd (2025), Theorem 2.2 in pure `ZF(j)`. -/
private lemma main_thm [Nonempty M] (κ δ g : M)
    (hκ : IsCritPointJ κ) (hδ : IsRegularCardZ δ) (hκδ : MemZ κ δ) (hjδ : jApp δ = δ)
    (hgrng : ∃ f : M, jApp f = g) (hg_fun : IsFunZ g δ δ) :
    ¬ ∃ α : M, MemZ α δ ∧
      ∀ β y : M, MemZ β δ → (MemZ α β ∨ α = β) → PairInZ g β y →
        MemZ (jApp β) y ∨ jApp β = y := by
  rintro ⟨α₀, hα₀δ, hdom⟩
  obtain ⟨w, hw⟩ := exists_omega hM
  obtain ⟨f, hfg⟩ := hgrng
  have hwδ : MemZ w δ := hδ.1.1.1 κ hκδ w (omega_mem_crit hM hw hκ)
  have hδLim : IsLimOrdZ δ := reg_limOrd hM hw hδ
  have hκLim : IsLimOrdZ κ := crit_limOrd hM hw hκ
  have hf_fun : IsFunZ f δ δ := (j_fun_iff hM f δ δ).mpr (by rw [hfg, hjδ]; exact hg_fun)
  have hf_unb := exists_f_gt_above hM hw hκ hδ hκδ hjδ hfg hg_fun hα₀δ hdom
  obtain ⟨x, hx⟩ := normSeq_ex hM hw hδ hf_fun hα₀δ hf_unb
  let y : M := jApp x
  have hy : IsNormSeq y g (jApp α₀) δ := by
    simpa [y, hfg, hjδ] using j_normSeq hM hx
  -- Separate the set `D` of common fixed points of `x`, `y`, and `j` below `δ`.
  let dF : SFormulaJ :=
    incl.onBoundedFormula (pairIn 1 0 0) ⊓ incl.onBoundedFormula (pairIn 2 0 0) ⊓
    Term.equal (jTerm 0) (Term.var 0)
  have hSafeD : SafeJ dF :=
    bandJ_inf (bandJ_inf
      (bandJ_of_band (band_pairIn (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega))))
      (bandJ_of_band (band_pairIn (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega)))))
      (bandJ_jEq (Or.inl (by omega)) (Or.inl (by omega)))
  let vD : ℕ → M := Function.update (Function.update (fun _ => x) 1 x) 2 y
  obtain ⟨D, hD⟩ := ax_sepJ hM dF 0 (by omega) hSafeD δ vD
  have hD_spec : ∀ ζ : M, MemZ ζ D ↔ MemZ ζ δ ∧ PairInZ x ζ ζ ∧ PairInZ y ζ ζ ∧ jApp ζ = ζ := fun ζ => by
    rw [hD ζ]
    refine and_congr_right fun _ => ?_
    simp only [dF, Formula.realize_inf, Formula.realize_equal, realize_jTerm,
      realize_onBoundedFormula_formula,
      r_pairIn (f := 1) (a := 0) (b := 0) _ (by omega)
        ⟨by omega, by omega, by omega, by omega⟩ ⟨by omega, by omega, by omega⟩,
      r_pairIn (f := 2) (a := 0) (b := 0) _ (by omega)
        ⟨by omega, by omega, by omega, by omega⟩ ⟨by omega, by omega, by omega⟩, vD]
    simp [and_assoc]
  have hD_unb : ∀ γ : M, MemZ γ δ → ∃ η : M, MemZ η D ∧ MemZ γ η := by
    intro γ hγδ
    obtain ⟨η, hηδ, hγη, hxη, hyη, hjη⟩ := exists_common_fix_above hM hw hδ hwδ hjδ hx hy hγδ
    exact ⟨η, (hD_spec η).mpr ⟨hηδ, hxη, hyη, hjη⟩, hγη⟩
  -- Pick `d₀ := min D` and run `transfinite_rec_delta` with `StepD D` up to `κ`.
  obtain ⟨e0, he0, he0w⟩ := hw.1.1
  obtain ⟨η₀, hη₀D, _⟩ := hD_unb e0 (hδ.1.1.1 w hwδ e0 he0w)
  obtain ⟨d₀, hd₀D, _⟩ := ax_found hM D ⟨η₀, hη₀D⟩
  have hd₀δ : MemZ d₀ δ := ((hD_spec d₀).mp hd₀D).1
  let vStepD : ℕ → M := Function.update (fun _ => D) 2 D
  have hStepD_r : ∀ v0 w0 : M,
      Formula.Realize stepDF (Function.update (Function.update vStepD 0 v0) 1 w0) ↔
        StepD D v0 w0 := fun v0 w0 => by
    simp only [stepDF, StepD, realize_allJ, Formula.realize_inf, Formula.realize_imp,
      Formula.realize_not, realize_memJ, vStepD]
    simp only [Function.update_self,
      Function.update_of_ne (by omega : (0 : ℕ) ≠ 1),
      Function.update_of_ne (by omega : (0 : ℕ) ≠ 20),
      Function.update_of_ne (by omega : (1 : ℕ) ≠ 20),
      Function.update_of_ne (by omega : (2 : ℕ) ≠ 0),
      Function.update_of_ne (by omega : (2 : ℕ) ≠ 1),
      Function.update_of_ne (by omega : (2 : ℕ) ≠ 20),
      and_assoc]
  have hStepD_tot : ∀ v0 : M, MemZ v0 δ → ∃ w0 : M, MemZ w0 δ ∧ StepD D v0 w0 := by
    intro v0 hv0δ
    let gtF : SFormulaJ := memJ 1 0
    have hSafeGt : SafeJ gtF := bandJ_memJ (Or.inl (by omega)) (Or.inl (by omega))
    obtain ⟨E, hE⟩ := ax_sepJ hM gtF 0 (by omega) hSafeGt D (Function.update (fun _ => v0) 1 v0)
    have hE_spec : ∀ w0 : M, MemZ w0 E ↔ MemZ w0 D ∧ MemZ v0 w0 := fun w0 => by
      rw [hE w0]; simp [gtF, realize_memJ]
    obtain ⟨η, hηD, hv0η⟩ := hD_unb v0 hv0δ
    obtain ⟨w0, hw0E, hmin⟩ := ax_found hM E ⟨η, (hE_spec η).mpr ⟨hηD, hv0η⟩⟩
    obtain ⟨hw0D, hv0w0⟩ := (hE_spec w0).mp hw0E
    exact ⟨w0, ((hD_spec w0).mp hw0D).1, hw0D, hv0w0,
      fun w' hw'w0 hbad => hmin w' ⟨hw'w0, (hE_spec w').mpr hbad⟩⟩
  have hStepD_uniq : ∀ v0 w₁ w₂ : M, MemZ v0 δ → StepD D v0 w₁ → StepD D v0 w₂ → w₁ = w₂ := by
    rintro v0 w₁ w₂ _ ⟨hw₁D, hv₁, hmin₁⟩ ⟨hw₂D, hv₂, hmin₂⟩
    rcases ord_trichotomy hM (ord_mem hδ.1.1 ((hD_spec w₁).mp hw₁D).1)
        (ord_mem hδ.1.1 ((hD_spec w₂).mp hw₂D).1) with hlt | heq | hgt
    · exact absurd ⟨hw₁D, hv₁⟩ (hmin₂ w₁ hlt)
    · exact heq
    · exact absurd ⟨hw₂D, hv₂⟩ (hmin₁ w₂ hgt)
  obtain ⟨c, hc⟩ := transfinite_rec_delta hM hδ hd₀δ hκδ stepDF stepSafe_stepDF vStepD
    (StepD D) hStepD_r hStepD_tot hStepD_uniq
  have ⟨_, sκ, hsκ, _, hc_d, hc_f, hc_0, hc_st, hc_lim⟩ := hc
  have hc_fun : IsFunZ c sκ δ := ⟨hc_d, fun ξ v₁ v₂ _ h1 h2 => hc_f ξ v₁ v₂ h1 h2⟩
  have hc_mono := cSeq_strict_mono hM hδ.1.1 hκ.1 hsκ hc
  have hc_cont : IsContIncSeq c κ δ := ⟨sκ, hsκ, hc_fun, hc_mono, hc_lim⟩
  have hjc_fun : IsFunZ (jApp c) (jApp sκ) δ := by
    simpa [hjδ] using (j_fun_iff hM c sκ δ).mp hc_fun
  -- Helper: at any limit ordinal `lam ≤ κ`, if `c(τ) ∈ D` for all `τ < lam`, then `c(lam)` is a limit
  -- ordinal and fixed point of both `x` and `y`.
  have hlim_xy : ∀ lam v : M, MemZ lam sκ → IsLimOrdZ lam → PairInZ c lam v →
      (∀ τ u : M, MemZ τ lam → PairInZ c τ u → MemZ u D) →
      IsLimOrdZ v ∧ PairInZ x v v ∧ PairInZ y v v := by
    intro lam v hlam hlim hv hltD
    obtain ⟨v', hv'δ, hv'⟩ := hc_d lam hlam
    have hvδ : MemZ v δ := hc_f lam v v' hv hv' ▸ hv'δ
    have hv_char := hc_lim lam v hlam hlim hv
    have hv_lim : IsLimOrdZ v := by
      refine ⟨ord_mem hδ.1.1 hvδ, ?_, fun z hzv => ?_⟩
      · obtain ⟨τ₀, hτ₀l⟩ := hlim.2.1
        obtain ⟨sτ₀, hsτ₀, hsτ₀l⟩ := hlim.2.2 τ₀ hτ₀l
        obtain ⟨u₀, _, hu₀⟩ := hc_d τ₀ ((ord_succ hκ.1 hsκ).1 lam hlam τ₀ hτ₀l)
        obtain ⟨u₁, _, hu₁⟩ := hc_d sτ₀ ((ord_succ hκ.1 hsκ).1 lam hlam sτ₀ hsτ₀l)
        have hu₀u₁ : MemZ u₀ u₁ :=
          hc_mono τ₀ sτ₀ u₀ u₁ ((ord_succ hκ.1 hsκ).1 lam hlam τ₀ hτ₀l)
            ((ord_succ hκ.1 hsκ).1 lam hlam sτ₀ hsτ₀l) ((hsτ₀ τ₀).mpr (Or.inr rfl)) hu₀ hu₁
        exact ⟨u₀, (hv_char u₀).mpr ⟨sτ₀, u₁, hsτ₀l, hu₁, hu₀u₁⟩⟩
      · obtain ⟨τ, u, hτl, hτu, hzu⟩ := (hv_char z).mp hzv
        obtain ⟨sτ, hsτ, hsτl⟩ := hlim.2.2 τ hτl
        obtain ⟨u₁, hu₁δ, hu₁⟩ := hc_d sτ ((ord_succ hκ.1 hsκ).1 lam hlam sτ hsτl)
        have huu₁ : MemZ u u₁ :=
          hc_mono τ sτ u u₁ ((ord_succ hκ.1 hsκ).1 lam hlam τ hτl)
            ((ord_succ hκ.1 hsκ).1 lam hlam sτ hsτl) ((hsτ τ).mpr (Or.inr rfl)) hτu hu₁
        obtain ⟨sz, hsz⟩ := exists_succ hM z
        have huOrd : IsOrdZ u := ord_mem (ord_mem hδ.1.1 hu₁δ) huu₁
        have hszu₁ : MemZ sz u₁ := by
          rcases ord_succ_le_of_lt hM (ord_mem huOrd hzu) huOrd hsz hzu with hlt | rfl
          · exact (ord_mem hδ.1.1 hu₁δ).1 u huu₁ sz hlt
          · exact huu₁
        exact ⟨sz, hsz, (hv_char sz).mpr ⟨sτ, u₁, hsτl, hu₁, hszu₁⟩⟩
    have hcof : ∀ α : M, MemZ α v → ∃ β : M, MemZ β v ∧ MemZ α β ∧ MemZ β D := by
      intro α hαv
      obtain ⟨τ, u, hτl, hτu, hαu⟩ := (hv_char α).mp hαv
      obtain ⟨sτ, hsτ, hsτl⟩ := hlim.2.2 τ hτl
      obtain ⟨u₁, _, hu₁⟩ := hc_d sτ ((ord_succ hκ.1 hsκ).1 lam hlam sτ hsτl)
      have huu₁ : MemZ u u₁ :=
        hc_mono τ sτ u u₁ ((ord_succ hκ.1 hsκ).1 lam hlam τ hτl)
          ((ord_succ hκ.1 hsκ).1 lam hlam sτ hsτl) ((hsτ τ).mpr (Or.inr rfl)) hτu hu₁
      exact ⟨u, (hv_char u).mpr ⟨sτ, u₁, hsτl, hu₁, huu₁⟩, hαu, hltD τ u hτl hτu⟩
    have hxv : PairInZ x v v := normSeq_fix_of_cofinal hM hδ.1.1 hx hvδ hv_lim fun α hαv => by
      obtain ⟨β, hβv, hαβ, hβD⟩ := hcof α hαv
      exact ⟨β, hβv, hαβ, ((hD_spec β).mp hβD).2.1⟩
    have hyv : PairInZ y v v := normSeq_fix_of_cofinal hM hδ.1.1 hy hvδ hv_lim fun α hαv => by
      obtain ⟨β, hβv, hαβ, hβD⟩ := hcof α hαv
      exact ⟨β, hβv, hαβ, ((hD_spec β).mp hβD).2.2.1⟩
    exact ⟨hv_lim, hxv, hyv⟩
  -- Prove `∀ ξ < κ, c(ξ) ∈ D` by Foundation on `κ`.
  have hc_lt_D : ∀ ξ v : M, MemZ ξ κ → PairInZ c ξ v → MemZ v D := by
    let badF : SFormulaJ := exJ 20 (incl.onBoundedFormula (pairIn 1 0 20) ⊓ ∼(memJ 20 2))
    have hSafe : SafeJ badF :=
      bandJ_exJ (bandJ_inf
        (bandJ_of_band (band_pairIn (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega))))
        (bandJ_not (bandJ_memJ (Or.inl (by omega)) (Or.inl (by omega)))))
    let env : ℕ → M := Function.update (Function.update (fun _ => c) 1 c) 2 D
    obtain ⟨B, hB⟩ := ax_sepJ hM badF 0 (by omega) hSafe κ env
    have hB_spec : ∀ ξ : M, MemZ ξ B ↔ MemZ ξ κ ∧ ∃ v : M, PairInZ c ξ v ∧ ¬ MemZ v D := fun ξ => by
      rw [hB ξ]
      refine and_congr_right fun _ => ?_
      simp only [badF, realize_exJ, Formula.realize_inf, Formula.realize_not, realize_memJ,
        realize_onBoundedFormula_formula,
        r_pairIn (f := 1) (a := 0) (b := 20) _ (by omega)
          ⟨by omega, by omega, by omega, by omega⟩ ⟨by omega, by omega, by omega⟩, env]
      simp
    intro ξ₀ v₀ hξ₀ hv₀
    by_contra hno
    obtain ⟨ξ, hξB, hmin⟩ := ax_found hM B ⟨ξ₀, (hB_spec ξ₀).mpr ⟨hξ₀, v₀, hv₀, hno⟩⟩
    obtain ⟨hξκ, v, hv, hvnotD⟩ := (hB_spec ξ).mp hξB
    have hξsκ : MemZ ξ sκ := (hsκ ξ).mpr (Or.inl hξκ)
    apply hvnotD
    rcases ord_zero_or_succ_or_lim hM (ord_mem hκ.1 hξκ) with hemp | ⟨τ, hτ⟩ | hlim
    · exact (hc_f ξ v d₀ hv (hc_0 ξ hemp)).symm ▸ hd₀D
    · have hτκ : MemZ τ κ := hκ.1.1 ξ hξκ τ ((hτ τ).mpr (Or.inr rfl))
      obtain ⟨u, _, hu⟩ := hc_d τ ((hsκ τ).mpr (Or.inl hτκ))
      exact (hc_st τ ξ u v hτκ hτ hu hv).1
    · have hltD : ∀ τ u : M, MemZ τ ξ → PairInZ c τ u → MemZ u D := by
        intro τ u hτξ hτu
        by_contra hnot
        exact hmin τ ⟨hτξ, (hB_spec τ).mpr ⟨hκ.1.1 ξ hξκ τ hτξ, u, hτu, hnot⟩⟩
      obtain ⟨_, hxv, hyv⟩ := hlim_xy ξ v hξsκ hlim hv hltD
      obtain ⟨v', hv'δ, hv'⟩ := hc_d ξ hξsκ
      have hvδ : MemZ v δ := hc_f ξ v v' hv hv' ▸ hv'δ
      have hjv : jApp v = v := by
        have hv_char := hc_lim ξ v hξsκ hlim hv
        have hjv_char : ∀ z : M, MemZ z (jApp v) ↔
            ∃ τ u : M, MemZ τ ξ ∧ PairInZ (jApp c) τ u ∧ MemZ z u := by
          simpa [hκ.2.2 ξ hξκ] using j_union_img hM hv_char
        apply ax_ext hM (jApp v) v
        intro z
        rw [hjv_char z, hv_char z]
        refine exists_congr fun τ => exists_congr fun u => and_congr_right fun hτξ =>
          and_congr_left fun _ => ?_
        have hτκ : MemZ τ κ := hκ.1.1 ξ hξκ τ hτξ
        have hjτ : jApp τ = τ := hκ.2.2 τ hτκ
        have hτsκ : MemZ τ sκ := (hsκ τ).mpr (Or.inl hτκ)
        have hτjsκ : MemZ τ (jApp sκ) := hjτ ▸ (j_mem hM τ sκ).mp hτsκ
        obtain ⟨u₀, _, hu₀⟩ := hc_d τ hτsκ
        have hju₀ : jApp u₀ = u₀ := ((hD_spec u₀).mp (hltD τ u₀ hτξ hu₀)).2.2.2
        have hjcu₀ : PairInZ (jApp c) τ u₀ := by
          simpa [hjτ, hju₀] using (j_pairIn hM c τ u₀).mp hu₀
        constructor
        · intro hjcu
          have hueq : u = u₀ := hjc_fun.2 τ u u₀ hτjsκ hjcu hjcu₀
          exact hueq ▸ hu₀
        · intro hcu
          have hueq : u = u₀ := hc_f τ u u₀ hcu hu₀
          exact hueq ▸ hjcu₀
      exact (hD_spec v).mpr ⟨hvδ, hxv, hyv, hjv⟩
  -- Let `γ := c(κ) ∈ δ`. Then `IsLimOrdZ γ`, `x(γ) = γ`, `y(γ) = γ`, and `γ < j(γ)`.
  obtain ⟨γ, hγδ, hγ⟩ := hc_d κ ((hsκ κ).mpr (Or.inr rfl))
  obtain ⟨hγlim, hxγ, hyγ⟩ := hlim_xy κ γ ((hsκ κ).mpr (Or.inr rfl)) hκLim hγ hc_lt_D
  have hjc_cont : IsContIncSeq (jApp c) (jApp κ) δ := by
    simpa [hjδ] using j_contIncSeq hM hc_cont
  obtain ⟨sjκ, hsjκ, hjc_fun', hjc_mono, hjc_lim⟩ := hjc_cont
  have hκ_lt_jκ : MemZ κ (jApp κ) := crit_lt_jcrit hM hκ
  have hκsjκ : MemZ κ sjκ := (hsjκ κ).mpr (Or.inl hκ_lt_jκ)
  obtain ⟨vκ, _, hvκ⟩ := hjc_fun'.1 κ hκsjκ
  have hvκ_eq : vκ = γ := by
    apply ax_ext hM vκ γ
    intro z
    rw [hjc_lim κ vκ hκsjκ hκLim hvκ z, hc_lim κ γ ((hsκ κ).mpr (Or.inr rfl)) hκLim hγ z]
    refine exists_congr fun τ => exists_congr fun u => and_congr_right fun hτκ =>
      and_congr_left fun _ => ?_
    have hjτ : jApp τ = τ := hκ.2.2 τ hτκ
    have hτsκ : MemZ τ sκ := (hsκ τ).mpr (Or.inl hτκ)
    have hτsjκ : MemZ τ sjκ := (ord_succ ((j_ord hM κ).mp hκ.1) hsjκ).1 κ hκsjκ τ hτκ
    obtain ⟨u₀, _, hu₀⟩ := hc_d τ hτsκ
    have hju₀ : jApp u₀ = u₀ := ((hD_spec u₀).mp (hc_lt_D τ u₀ hτκ hu₀)).2.2.2
    have hjcu₀ : PairInZ (jApp c) τ u₀ := by
      simpa [hjτ, hju₀] using (j_pairIn hM c τ u₀).mp hu₀
    constructor
    · intro hjcu; exact (hjc_fun'.2 τ u u₀ hτsjκ hjcu hjcu₀) ▸ hu₀
    · intro hcu; exact (hc_f τ u u₀ hcu hu₀) ▸ hjcu₀
  have hjc_κγ : PairInZ (jApp c) κ γ := hvκ_eq ▸ hvκ
  have hjc_jκjγ : PairInZ (jApp c) (jApp κ) (jApp γ) := (j_pairIn hM c κ γ).mp hγ
  have hγ_lt_jγ : MemZ γ (jApp γ) :=
    hjc_mono κ (jApp κ) γ (jApp γ) hκsjκ ((hsjκ (jApp κ)).mpr (Or.inr rfl)) hκ_lt_jκ hjc_κγ hjc_jκjγ
  -- Final contradiction at `γ` and `succ γ < j(γ)`.
  have hjγlim : IsLimOrdZ (jApp γ) := (j_limOrd hM γ).mp hγlim
  have hjγδ : MemZ (jApp γ) δ := hjδ ▸ (j_mem hM γ δ).mp hγδ
  obtain ⟨sγ, hsγ, hsγ_lt_jγ⟩ := hjγlim.2.2 γ hγ_lt_jγ
  have hsγδ : MemZ sγ δ := hδ.1.1.1 (jApp γ) hjγδ sγ hsγ_lt_jγ
  have hα₀_le_γ : MemZ α₀ γ ∨ α₀ = γ := by
    have h1 : MemZ α₀ (jApp α₀) ∨ α₀ = jApp α₀ := j_ord_le hM (ord_mem hδ.1.1 hα₀δ)
    have h2 : MemZ (jApp α₀) γ ∨ jApp α₀ = γ := normSeq_ge_base hM hw hδ.1.1 hy γ γ hγδ hyγ
    rcases h1 with hlt1 | heq1
    · rcases h2 with hlt2 | heq2
      · exact Or.inl (hγlim.1.1 (jApp α₀) hlt2 α₀ hlt1)
      · exact Or.inl (heq2 ▸ hlt1)
    · exact heq1.symm ▸ h2
  obtain ⟨gy, hgyδ, hgy⟩ := hg_fun.1 γ hγδ
  have hjγ_le_gy : MemZ (jApp γ) gy ∨ jApp γ = gy := hdom γ gy hγδ hα₀_le_γ hgy
  have hγ_lt_gy : MemZ γ gy := by
    rcases hjγ_le_gy with hlt | heq
    · exact (ord_mem hδ.1.1 hgyδ).1 (jApp γ) hlt γ hγ_lt_jγ
    · exact heq ▸ hγ_lt_jγ
  obtain ⟨ysγ, _, hysγ⟩ := hy.1.1 sγ hsγδ
  obtain ⟨β, _, hγ_le_β, hgβ, _, hmin_β⟩ := hy.2.2.1 γ sγ γ ysγ hγδ hsγ hyγ hysγ
  have hβeq : β = γ := by
    rcases hγ_le_β with hlt | heq
    · exact absurd hγ_lt_gy (hmin_β γ gy hlt (Or.inr rfl) hgy)
    · exact heq.symm
  rw [hβeq] at hgβ
  have hysγ_eq : ysγ = gy := hg_fun.2 γ ysγ gy hγδ hgβ hgy
  have hy_jγ : PairInZ y (jApp γ) (jApp γ) := (j_pairIn hM x γ γ).mp hxγ
  have hysγ_lt_jγ : MemZ ysγ (jApp γ) :=
    normSeq_strict_mono hM hδ.1.1 hy sγ (jApp γ) ysγ (jApp γ) hsγδ hjγδ hsγ_lt_jγ hysγ hy_jγ
  rw [hysγ_eq] at hysγ_lt_jγ
  rcases hjγ_le_gy with hlt | heq
  · exact mem_asymm hM hlt hysγ_lt_jγ
  · exact mem_irrefl hM (jApp γ) (heq ▸ hysγ_lt_jγ)

end Semantics

end MohammdThm22Proof

theorem solution {M : Type u} [KunenZF.setLangJ.Structure M] [Nonempty M]
    (hM : M ⊨ KunenZF.reinhardtTheory) :
    let _ : ContinuumHypothesis.setLang.Structure M := KunenZF.incl.reduct M
    ∀ κ δ g : M,
      KunenZF.IsCritPointJ κ →
      KunenZF.IsRegularCardZ δ →
      KunenZF.MemZ κ δ →
      KunenZF.jApp δ = δ →
      (∃ f : M, KunenZF.jApp f = g) →
      KunenZF.IsFunZ g δ δ →
      ¬ ∃ α : M, KunenZF.MemZ α δ ∧
        ∀ β y : M, KunenZF.MemZ β δ → (KunenZF.MemZ α β ∨ α = β) → KunenZF.PairInZ g β y →
          (KunenZF.MemZ (KunenZF.jApp β) y ∨ KunenZF.jApp β = y) :=
  fun κ δ g hκ hδ hκδ hjδ hgrng hg_fun =>
    MohammdThm22Proof.main_thm hM κ δ g hκ hδ hκδ hjδ hgrng hg_fun
