import Mathlib.ModelTheory.Semantics
import Definitions.Def_CH_SetTheoryLanguage
import Definitions.Def_CH_ZFC
import Definitions.Def_KunenZF_language
import Definitions.Def_KunenZF_theory
import Definitions.Def_KunenZF_stationary
import Definitions.Def_KunenZF_critical
import Theorems.Thm_KunenZF_reinhardt_critical_seq_measurable

set_option autoImplicit false

universe u

open FirstOrder FirstOrder.Language ContinuumHypothesis ContinuumHypothesis.SFormula
open KunenZF KunenZF.SFormulaJ

namespace GoldbergThm220Proof

/-! ### Part 1: Variable hygiene, pure `{∈}`-formulas, and `ZF(j)` axiom extractors -/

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

/-! ### Pure `{∈}`-formulas for ordinals, `V_α`, partial surjections, PWOs, and `IsGoodEmb` -/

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

/-- `q` is a partial surjection from `X` onto `β`: single-valued on `X`, every `ξ ∈ β` has `x ∈ X` with `⟨x, ξ⟩ ∈ q`. -/
def isPartSurjF (q X β : ℕ) : SFormula :=
  all 2013 (all 2014 (all 2015
    ((mem 2013 X ⊓ pairIn q 2013 2014 ⊓ pairIn q 2013 2015) ⟹ eq 2014 2015))) ⊓
  all 2016 (mem 2016 β ⟹ ex 2017 (mem 2017 X ⊓ pairIn q 2017 2016))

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

/-- Good partial Mostowski collapse `f` for a strict relation `R` on `A`. -/
def isGoodColF (f A R : ℕ) : SFormula :=
  all 2110 (mem 2110 f ⟹ ex 2111 (ex 2112 (mem 2111 A ⊓ isPair 2110 2111 2112))) ⊓
  all 2111 (all 2112 (all 2113 ((pairIn f 2111 2112 ⊓ pairIn f 2111 2113) ⟹ eq 2112 2113))) ⊓
  all 2111 (all 2114 ((mem 2111 A ⊓ mem 2114 A ⊓ pairIn R 2114 2111 ⊓ ex 2112 (pairIn f 2111 2112)) ⟹
    ex 2115 (pairIn f 2114 2115))) ⊓
  all 2111 (all 2112 ((mem 2111 A ⊓ pairIn f 2111 2112) ⟹
    all 2116 (mem 2116 2112 ⇔ ex 2114 (mem 2114 A ⊓ pairIn R 2114 2111 ⊓ pairIn f 2114 2116))))

/-- `r` is the canonical rank surjection of a prewellorder `E` on `fld(E) ⊆ X` with rank ordinal `α`. -/
def isRankFunF (r E X α : ℕ) : SFormula :=
  isOrdF α ⊓
  all 2130 ((mem 2130 X ⊓ pairIn E 2130 2130) ⟹ ex 2131 (mem 2131 α ⊓ pairIn r 2130 2131)) ⊓
  all 2130 (all 2131 (all 2132
    ((mem 2130 X ⊓ pairIn E 2130 2130 ⊓ pairIn r 2130 2131 ⊓ pairIn r 2130 2132) ⟹ eq 2131 2132))) ⊓
  all 2131 (mem 2131 α ⟹ ex 2130 (mem 2130 X ⊓ pairIn E 2130 2130 ⊓ pairIn r 2130 2131)) ⊓
  all 2130 (all 2133 (all 2131 (all 2132
    ((mem 2130 X ⊓ pairIn E 2130 2130 ⊓ mem 2133 X ⊓ pairIn E 2133 2133 ⊓
      pairIn r 2130 2131 ⊓ pairIn r 2133 2132) ⟹
      (pairIn E 2130 2133 ⇔ (mem 2131 2132 ⊔ eq 2131 2132))))))

/-- Basic preservation clauses of `IsGoodEmb h ν ν'` on `u = V_ν`, `u' = V_{ν'}` (bound vars `2200..2205`). -/
def goodEmbBasicF (h u u' : ℕ) : SFormula :=
  isFunF h u u' ⊓
  all 2200 (all 2201 (all 2202 (all 2203
    ((mem 2200 u ⊓ mem 2201 u ⊓ pairIn h 2200 2202 ⊓ pairIn h 2201 2203) ⟹
      (mem 2200 2201 ⇔ mem 2202 2203))))) ⊓
  all 2200 (all 2201 (all 2202
    ((mem 2200 u ⊓ mem 2201 u ⊓ pairIn h 2200 2202 ⊓ pairIn h 2201 2202) ⟹ eq 2200 2201))) ⊓
  all 2200 (all 2202 ((mem 2200 u ⊓ pairIn h 2200 2202 ⊓ isOrdF 2200) ⟹ isOrdF 2202)) ⊓
  all 2200 (all 2201 (all 2202 (all 2203
    ((mem 2200 u ⊓ mem 2201 u ⊓ pairIn h 2200 2202 ⊓ pairIn h 2201 2203 ⊓ subset 2200 2201) ⟹
      subset 2202 2203)))) ⊓
  all 2200 (all 2202 ((mem 2200 u ⊓ pairIn h 2200 2202 ⊓ isEmpty 2200) ⟹ isEmpty 2202)) ⊓
  all 2200 (all 2201 (all 2202 (all 2203
    ((mem 2200 u ⊓ mem 2201 u ⊓ pairIn h 2200 2202 ⊓ pairIn h 2201 2203 ⊓ isPowerset 2201 2200) ⟹
      isPowerset 2203 2202))))

/-- Filter preservation clauses of `IsGoodEmb`: binary intersections and principal fine sets (`2210..2216`). -/
def goodEmbFilterF (h u : ℕ) : SFormula :=
  all 2210 (all 2211 (all 2212 (all 2213 (all 2214 (all 2215
    ((mem 2210 u ⊓ mem 2211 u ⊓ mem 2212 u ⊓
      pairIn h 2210 2213 ⊓ pairIn h 2211 2214 ⊓ pairIn h 2212 2215 ⊓
      all 2216 (mem 2216 2212 ⇔ (mem 2216 2210 ⊓ mem 2216 2211))) ⟹
      all 2216 (mem 2216 2215 ⇔ (mem 2216 2213 ⊓ mem 2216 2214)))))))) ⊓
  all 2210 (all 2211 (all 2212 (all 2213 (all 2214 (all 2215
    ((mem 2210 u ⊓ mem 2211 u ⊓ mem 2212 u ⊓
      pairIn h 2210 2213 ⊓ pairIn h 2211 2214 ⊓ pairIn h 2212 2215 ⊓
      all 2216 (mem 2216 2212 ⇔ (subset 2216 2210 ⊓ mem 2211 2216))) ⟹
      all 2216 (mem 2216 2215 ⇔ (subset 2216 2213 ⊓ mem 2214 2216))))))))

/-- Sequence & intersection preservation clauses of `IsGoodEmb` (`2230..2243`). -/
def goodEmbSeqF (h u : ℕ) : SFormula :=
  all 2230 (all 2231 (all 2232 (all 2233 (all 2234 (all 2235
    ((mem 2230 u ⊓ mem 2231 u ⊓ mem 2232 u ⊓
      pairIn h 2230 2233 ⊓ pairIn h 2231 2234 ⊓ pairIn h 2232 2235 ⊓ pairIn 2230 2231 2232) ⟹
      pairIn 2233 2234 2235)))))) ⊓
  all 2230 (all 2231 (all 2232 (all 2233 (all 2234 (all 2235
    ((mem 2230 u ⊓ mem 2231 u ⊓ mem 2232 u ⊓
      pairIn h 2230 2233 ⊓ pairIn h 2231 2234 ⊓ pairIn h 2232 2235 ⊓ isFunF 2230 2231 2232) ⟹
      isFunF 2233 2234 2235)))))) ⊓
  all 2230 (all 2231 (all 2233 (all 2234
    ((mem 2230 u ⊓ mem 2231 u ⊓ pairIn h 2230 2233 ⊓ pairIn h 2231 2234 ⊓ isOrdF 2230 ⊓
      all 2236 (all 2237 (all 2238 (all 2239
        ((mem 2236 2230 ⊓ mem 2237 2230 ⊓ mem 2236 2237 ⊓
          pairIn 2231 2236 2238 ⊓ pairIn 2231 2237 2239) ⟹ subset 2239 2238))))) ⟹
      all 2236 (all 2237 (all 2238 (all 2239
        ((mem 2236 2233 ⊓ mem 2237 2233 ⊓ mem 2236 2237 ⊓
          pairIn 2234 2236 2238 ⊓ pairIn 2234 2237 2239) ⟹ subset 2239 2238)))))))) ⊓
  all 2230 (all 2231 (all 2232 (all 2240 (all 2233 (all 2234 (all 2235 (all 2241
    ((mem 2230 u ⊓ mem 2231 u ⊓ mem 2232 u ⊓ mem 2240 u ⊓
      pairIn h 2230 2233 ⊓ pairIn h 2231 2234 ⊓ pairIn h 2232 2235 ⊓ pairIn h 2240 2241 ⊓
      all 2242 (mem 2242 2240 ⇔ (mem 2242 2232 ⊓
        all 2236 (all 2238 ((mem 2236 2230 ⊓ pairIn 2231 2236 2238) ⟹ mem 2242 2238))))) ⟹
      all 2242 (mem 2242 2241 ⇔ (mem 2242 2235 ⊓
        all 2236 (all 2238 ((mem 2236 2233 ⊓ pairIn 2234 2236 2238) ⟹ mem 2242 2238))))))))))))

/-- `θ`-bounded subset family preservation clause of `IsGoodEmb` (`2250..2258`). -/
def goodEmbThetaF (h u : ℕ) : SFormula :=
  all 2250 (all 2251 (all 2252 (all 2253 (all 2254 (all 2255
    ((mem 2250 u ⊓ mem 2251 u ⊓ mem 2252 u ⊓
      pairIn h 2250 2253 ⊓ pairIn h 2251 2254 ⊓ pairIn h 2252 2255 ⊓
      all 2256 (mem 2256 2252 ⇔ (mem 2256 2250 ⊓
        ex 2257 (mem 2257 2251 ⊓ ∼(ex 2258 (isPartSurjF 2258 2256 2257)))))) ⟹
      all 2256 (mem 2256 2255 ⇔ (mem 2256 2253 ⊓
        ex 2257 (mem 2257 2254 ⊓ ∼(ex 2258 (isPartSurjF 2258 2256 2257)))))))))))

/-- Pure `{∈}`-formula `isGoodEmbF h ν ν'` (`2270..2271`). -/
def isGoodEmbF (h ν ν' : ℕ) : SFormula :=
  isOrdF ν ⊓ isOrdF ν' ⊓
  ex 2270 (ex 2271 (isVAtF 2270 ν ⊓ isVAtF 2271 ν' ⊓
    goodEmbBasicF h 2270 2271 ⊓ goodEmbFilterF h 2270 ⊓ goodEmbSeqF h 2270 ⊓ goodEmbThetaF h 2270))

/-- Pure `{∈}`-formula `isGammaExtF γ η`: `η` is a `(γ, ∞)`-good-extendible ordinal (`2275..2278`). -/
def isGammaExtF (γ η : ℕ) : SFormula :=
  isOrdF η ⊓ mem γ η ⊓
  all 2275 ((isOrdF 2275 ⊓ mem η 2275) ⟹
    ex 2276 (ex 2277 (isGoodEmbF 2277 2275 2276 ⊓ pairIn 2277 γ γ ⊓
      ex 2278 (pairIn 2277 η 2278 ⊓ mem 2275 2278))))

/-- Pure `{∈}`-formula `isExtSeqF e γ θ`: transfinite counterexample sequence on `succ θ` (`2280..2291`). -/
def isExtSeqF (e γ θ : ℕ) : SFormula :=
  isOrdF θ ⊓
  ex 2280 (isSucc 2280 θ ⊓
    all 2281 (mem 2281 e ⟹ ex 2282 (mem 2282 2280 ⊓ ex 2283 (isPair 2281 2282 2283))) ⊓
    all 2282 (mem 2282 2280 ⟹ ex 2283 (isOrdF 2283 ⊓ pairIn e 2282 2283)) ⊓
    all 2282 (all 2283 (all 2284 ((pairIn e 2282 2283 ⊓ pairIn e 2282 2284) ⟹ eq 2283 2284))) ⊓
    all 2285 (all 2283 ((isEmpty 2285 ⊓ isSucc 2283 γ) ⟹ pairIn e 2285 2283)) ⊓
    all 2282 (all 2286 (all 2283 (all 2284
      ((mem 2282 θ ⊓ isSucc 2286 2282 ⊓ pairIn e 2282 2283 ⊓ pairIn e 2286 2284) ⟹
        (isOrdF 2284 ⊓ mem 2283 2284 ⊓
          ∼(ex 2276 (ex 2277 (isGoodEmbF 2277 2284 2276 ⊓ pairIn 2277 γ γ ⊓
            ex 2278 (pairIn 2277 2283 2278 ⊓ mem 2284 2278)))) ⊓
          all 2287 ((mem 2287 2284 ⊓ mem 2283 2287) ⟹
            ex 2276 (ex 2277 (isGoodEmbF 2277 2287 2276 ⊓ pairIn 2277 γ γ ⊓
              ex 2278 (pairIn 2277 2283 2278 ⊓ mem 2287 2278))))))))) ⊓
    all 2288 (all 2283 ((mem 2288 2280 ⊓ isLimOrdF 2288 ⊓ pairIn e 2288 2283) ⟹
      all 2289 (mem 2289 2283 ⇔ ex 2290 (ex 2291 (mem 2290 2288 ⊓ pairIn e 2290 2291 ⊓ mem 2289 2291))))))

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

private lemma band_isPartSurjF {B q X β : ℕ} (hq : BandVar B q) (hX : BandVar B X) (hβ : BandVar B β) :
    Band B (isPartSurjF q X β) :=
  band_inf
    (band_all (band_all (band_all (band_imp
      (band_inf (band_inf (band_mem (Or.inr (by omega)) hX)
        (band_pairIn hq (Or.inr (by omega)) (Or.inr (by omega))))
        (band_pairIn hq (Or.inr (by omega)) (Or.inr (by omega))))
      (band_eq (Or.inr (by omega)) (Or.inr (by omega)))))))
    (band_all (band_imp (band_mem (Or.inr (by omega)) hβ)
      (band_ex (band_inf (band_mem (Or.inr (by omega)) hX)
        (band_pairIn hq (Or.inr (by omega)) (Or.inr (by omega)))))))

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

private lemma band_isVAtF {B v α : ℕ} (hv : BandVar B v) (hα : BandVar B α) : Band B (isVAtF v α) :=
  band_inf (band_isOrdF hα)
    (band_ex (band_inf (band_isVSeqF (Or.inr (by omega)) hα)
      (band_pairIn (Or.inr (by omega)) hα hv)))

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
      (band_inf (band_inf (band_inf (band_mem (Or.inr (by omega)) hA) (band_mem (Or.inr (by omega)) hA))
        (band_pairIn hR (Or.inr (by omega)) (Or.inr (by omega))))
        (band_ex (band_pairIn hf (Or.inr (by omega)) (Or.inr (by omega)))))
      (band_ex (band_pairIn hf (Or.inr (by omega)) (Or.inr (by omega))))))))
    (band_all (band_all (band_imp
      (band_inf (band_mem (Or.inr (by omega)) hA) (band_pairIn hf (Or.inr (by omega)) (Or.inr (by omega))))
      (band_all (band_iff (band_mem (Or.inr (by omega)) (Or.inr (by omega)))
        (band_ex (band_inf (band_inf (band_mem (Or.inr (by omega)) hA)
          (band_pairIn hR (Or.inr (by omega)) (Or.inr (by omega))))
          (band_pairIn hf (Or.inr (by omega)) (Or.inr (by omega))))))))))

private lemma band_isRankFunF {B r E X α : ℕ} (hr : BandVar B r) (hE : BandVar B E)
    (hX : BandVar B X) (hα : BandVar B α) : Band B (isRankFunF r E X α) :=
  band_inf (band_inf (band_inf (band_inf
    (band_isOrdF hα)
    (band_all (band_imp (band_inf (band_mem (Or.inr (by omega)) hX)
        (band_pairIn hE (Or.inr (by omega)) (Or.inr (by omega))))
      (band_ex (band_inf (band_mem (Or.inr (by omega)) hα)
        (band_pairIn hr (Or.inr (by omega)) (Or.inr (by omega))))))))
    (band_all (band_all (band_all (band_imp
      (band_inf (band_inf (band_inf (band_mem (Or.inr (by omega)) hX)
        (band_pairIn hE (Or.inr (by omega)) (Or.inr (by omega))))
        (band_pairIn hr (Or.inr (by omega)) (Or.inr (by omega))))
        (band_pairIn hr (Or.inr (by omega)) (Or.inr (by omega))))
      (band_eq (Or.inr (by omega)) (Or.inr (by omega))))))))
    (band_all (band_imp (band_mem (Or.inr (by omega)) hα)
      (band_ex (band_inf (band_inf (band_mem (Or.inr (by omega)) hX)
        (band_pairIn hE (Or.inr (by omega)) (Or.inr (by omega))))
        (band_pairIn hr (Or.inr (by omega)) (Or.inr (by omega))))))))
    (band_all (band_all (band_all (band_all (band_imp
      (band_inf (band_inf (band_inf (band_inf (band_inf
        (band_mem (Or.inr (by omega)) hX)
        (band_pairIn hE (Or.inr (by omega)) (Or.inr (by omega))))
        (band_mem (Or.inr (by omega)) hX))
        (band_pairIn hE (Or.inr (by omega)) (Or.inr (by omega))))
        (band_pairIn hr (Or.inr (by omega)) (Or.inr (by omega))))
        (band_pairIn hr (Or.inr (by omega)) (Or.inr (by omega))))
      (band_iff (band_pairIn hE (Or.inr (by omega)) (Or.inr (by omega)))
        (band_sup (band_mem (Or.inr (by omega)) (Or.inr (by omega)))
          (band_eq (Or.inr (by omega)) (Or.inr (by omega))))))))))

private lemma band_goodEmbBasicF {B h u u' : ℕ} (hh : BandVar B h) (hu : BandVar B u) (hu' : BandVar B u') :
    Band B (goodEmbBasicF h u u') :=
  band_inf (band_inf (band_inf (band_inf (band_inf (band_inf
    (band_isFunF hh hu hu')
    (band_all (band_all (band_all (band_all (band_imp
      (band_inf (band_inf (band_inf (band_mem (Or.inr (by omega)) hu) (band_mem (Or.inr (by omega)) hu))
        (band_pairIn hh (Or.inr (by omega)) (Or.inr (by omega))))
        (band_pairIn hh (Or.inr (by omega)) (Or.inr (by omega))))
      (band_iff (band_mem (Or.inr (by omega)) (Or.inr (by omega)))
        (band_mem (Or.inr (by omega)) (Or.inr (by omega))))))))))
    (band_all (band_all (band_all (band_imp
      (band_inf (band_inf (band_inf (band_mem (Or.inr (by omega)) hu) (band_mem (Or.inr (by omega)) hu))
        (band_pairIn hh (Or.inr (by omega)) (Or.inr (by omega))))
        (band_pairIn hh (Or.inr (by omega)) (Or.inr (by omega))))
      (band_eq (Or.inr (by omega)) (Or.inr (by omega))))))))
    (band_all (band_all (band_imp
      (band_inf (band_inf (band_mem (Or.inr (by omega)) hu)
        (band_pairIn hh (Or.inr (by omega)) (Or.inr (by omega))))
        (band_isOrdF (Or.inr (by omega))))
      (band_isOrdF (Or.inr (by omega)))))))
    (band_all (band_all (band_all (band_all (band_imp
      (band_inf (band_inf (band_inf (band_inf (band_mem (Or.inr (by omega)) hu)
        (band_mem (Or.inr (by omega)) hu))
        (band_pairIn hh (Or.inr (by omega)) (Or.inr (by omega))))
        (band_pairIn hh (Or.inr (by omega)) (Or.inr (by omega))))
        (band_subset (Or.inr (by omega)) (Or.inr (by omega))))
      (band_subset (Or.inr (by omega)) (Or.inr (by omega)))))))))
    (band_all (band_all (band_imp
      (band_inf (band_inf (band_mem (Or.inr (by omega)) hu)
        (band_pairIn hh (Or.inr (by omega)) (Or.inr (by omega))))
        (band_isEmpty (Or.inr (by omega))))
      (band_isEmpty (Or.inr (by omega)))))))
    (band_all (band_all (band_all (band_all (band_imp
      (band_inf (band_inf (band_inf (band_inf (band_mem (Or.inr (by omega)) hu)
        (band_mem (Or.inr (by omega)) hu))
        (band_pairIn hh (Or.inr (by omega)) (Or.inr (by omega))))
        (band_pairIn hh (Or.inr (by omega)) (Or.inr (by omega))))
        (band_isPowerset (Or.inr (by omega)) (Or.inr (by omega))))
      (band_isPowerset (Or.inr (by omega)) (Or.inr (by omega))))))))

private lemma band_goodEmbFilterF {B h u : ℕ} (hh : BandVar B h) (hu : BandVar B u) :
    Band B (goodEmbFilterF h u) :=
  band_inf
    (band_all (band_all (band_all (band_all (band_all (band_all (band_imp
      (band_inf (band_inf (band_inf (band_inf (band_inf (band_inf
        (band_mem (Or.inr (by omega)) hu) (band_mem (Or.inr (by omega)) hu))
        (band_mem (Or.inr (by omega)) hu))
        (band_pairIn hh (Or.inr (by omega)) (Or.inr (by omega))))
        (band_pairIn hh (Or.inr (by omega)) (Or.inr (by omega))))
        (band_pairIn hh (Or.inr (by omega)) (Or.inr (by omega))))
        (band_all (band_iff (band_mem (Or.inr (by omega)) (Or.inr (by omega)))
          (band_inf (band_mem (Or.inr (by omega)) (Or.inr (by omega)))
            (band_mem (Or.inr (by omega)) (Or.inr (by omega)))))))
      (band_all (band_iff (band_mem (Or.inr (by omega)) (Or.inr (by omega)))
        (band_inf (band_mem (Or.inr (by omega)) (Or.inr (by omega)))
          (band_mem (Or.inr (by omega)) (Or.inr (by omega)))))))))))))
    (band_all (band_all (band_all (band_all (band_all (band_all (band_imp
      (band_inf (band_inf (band_inf (band_inf (band_inf (band_inf
        (band_mem (Or.inr (by omega)) hu) (band_mem (Or.inr (by omega)) hu))
        (band_mem (Or.inr (by omega)) hu))
        (band_pairIn hh (Or.inr (by omega)) (Or.inr (by omega))))
        (band_pairIn hh (Or.inr (by omega)) (Or.inr (by omega))))
        (band_pairIn hh (Or.inr (by omega)) (Or.inr (by omega))))
        (band_all (band_iff (band_mem (Or.inr (by omega)) (Or.inr (by omega)))
          (band_inf (band_subset (Or.inr (by omega)) (Or.inr (by omega)))
            (band_mem (Or.inr (by omega)) (Or.inr (by omega)))))))
      (band_all (band_iff (band_mem (Or.inr (by omega)) (Or.inr (by omega)))
        (band_inf (band_subset (Or.inr (by omega)) (Or.inr (by omega)))
          (band_mem (Or.inr (by omega)) (Or.inr (by omega)))))))))))))

private lemma band_goodEmbSeqF {B h u : ℕ} (hh : BandVar B h) (hu : BandVar B u) :
    Band B (goodEmbSeqF h u) :=
  band_inf (band_inf (band_inf
    (band_all (band_all (band_all (band_all (band_all (band_all (band_imp
      (band_inf (band_inf (band_inf (band_inf (band_inf (band_inf
        (band_mem (Or.inr (by omega)) hu) (band_mem (Or.inr (by omega)) hu))
        (band_mem (Or.inr (by omega)) hu))
        (band_pairIn hh (Or.inr (by omega)) (Or.inr (by omega))))
        (band_pairIn hh (Or.inr (by omega)) (Or.inr (by omega))))
        (band_pairIn hh (Or.inr (by omega)) (Or.inr (by omega))))
        (band_pairIn (Or.inr (by omega)) (Or.inr (by omega)) (Or.inr (by omega))))
      (band_pairIn (Or.inr (by omega)) (Or.inr (by omega)) (Or.inr (by omega))))))))))
    (band_all (band_all (band_all (band_all (band_all (band_all (band_imp
      (band_inf (band_inf (band_inf (band_inf (band_inf (band_inf
        (band_mem (Or.inr (by omega)) hu) (band_mem (Or.inr (by omega)) hu))
        (band_mem (Or.inr (by omega)) hu))
        (band_pairIn hh (Or.inr (by omega)) (Or.inr (by omega))))
        (band_pairIn hh (Or.inr (by omega)) (Or.inr (by omega))))
        (band_pairIn hh (Or.inr (by omega)) (Or.inr (by omega))))
        (band_isFunF (Or.inr (by omega)) (Or.inr (by omega)) (Or.inr (by omega))))
      (band_isFunF (Or.inr (by omega)) (Or.inr (by omega)) (Or.inr (by omega)))))))))))
    (band_all (band_all (band_all (band_all (band_imp
      (band_inf (band_inf (band_inf (band_inf (band_inf
        (band_mem (Or.inr (by omega)) hu) (band_mem (Or.inr (by omega)) hu))
        (band_pairIn hh (Or.inr (by omega)) (Or.inr (by omega))))
        (band_pairIn hh (Or.inr (by omega)) (Or.inr (by omega))))
        (band_isOrdF (Or.inr (by omega))))
        (band_all (band_all (band_all (band_all (band_imp
          (band_inf (band_inf (band_inf (band_inf
            (band_mem (Or.inr (by omega)) (Or.inr (by omega)))
            (band_mem (Or.inr (by omega)) (Or.inr (by omega))))
            (band_mem (Or.inr (by omega)) (Or.inr (by omega))))
            (band_pairIn (Or.inr (by omega)) (Or.inr (by omega)) (Or.inr (by omega))))
            (band_pairIn (Or.inr (by omega)) (Or.inr (by omega)) (Or.inr (by omega))))
          (band_subset (Or.inr (by omega)) (Or.inr (by omega)))))))))
      (band_all (band_all (band_all (band_all (band_imp
        (band_inf (band_inf (band_inf (band_inf
          (band_mem (Or.inr (by omega)) (Or.inr (by omega)))
          (band_mem (Or.inr (by omega)) (Or.inr (by omega))))
          (band_mem (Or.inr (by omega)) (Or.inr (by omega))))
          (band_pairIn (Or.inr (by omega)) (Or.inr (by omega)) (Or.inr (by omega))))
          (band_pairIn (Or.inr (by omega)) (Or.inr (by omega)) (Or.inr (by omega))))
        (band_subset (Or.inr (by omega)) (Or.inr (by omega))))))))))))))
    (band_all (band_all (band_all (band_all (band_all (band_all (band_all (band_all (band_imp
      (band_inf (band_inf (band_inf (band_inf (band_inf (band_inf (band_inf (band_inf
        (band_mem (Or.inr (by omega)) hu) (band_mem (Or.inr (by omega)) hu))
        (band_mem (Or.inr (by omega)) hu)) (band_mem (Or.inr (by omega)) hu))
        (band_pairIn hh (Or.inr (by omega)) (Or.inr (by omega))))
        (band_pairIn hh (Or.inr (by omega)) (Or.inr (by omega))))
        (band_pairIn hh (Or.inr (by omega)) (Or.inr (by omega))))
        (band_pairIn hh (Or.inr (by omega)) (Or.inr (by omega))))
        (band_all (band_iff (band_mem (Or.inr (by omega)) (Or.inr (by omega)))
          (band_inf (band_mem (Or.inr (by omega)) (Or.inr (by omega)))
            (band_all (band_all (band_imp
              (band_inf (band_mem (Or.inr (by omega)) (Or.inr (by omega)))
                (band_pairIn (Or.inr (by omega)) (Or.inr (by omega)) (Or.inr (by omega))))
              (band_mem (Or.inr (by omega)) (Or.inr (by omega))))))))))
      (band_all (band_iff (band_mem (Or.inr (by omega)) (Or.inr (by omega)))
        (band_inf (band_mem (Or.inr (by omega)) (Or.inr (by omega)))
          (band_all (band_all (band_imp
            (band_inf (band_mem (Or.inr (by omega)) (Or.inr (by omega)))
              (band_pairIn (Or.inr (by omega)) (Or.inr (by omega)) (Or.inr (by omega))))
            (band_mem (Or.inr (by omega)) (Or.inr (by omega))))))))))))))))))

private lemma band_goodEmbThetaF {B h u : ℕ} (hh : BandVar B h) (hu : BandVar B u) :
    Band B (goodEmbThetaF h u) :=
  band_all (band_all (band_all (band_all (band_all (band_all (band_imp
    (band_inf (band_inf (band_inf (band_inf (band_inf (band_inf
      (band_mem (Or.inr (by omega)) hu) (band_mem (Or.inr (by omega)) hu))
      (band_mem (Or.inr (by omega)) hu))
      (band_pairIn hh (Or.inr (by omega)) (Or.inr (by omega))))
      (band_pairIn hh (Or.inr (by omega)) (Or.inr (by omega))))
      (band_pairIn hh (Or.inr (by omega)) (Or.inr (by omega))))
      (band_all (band_iff (band_mem (Or.inr (by omega)) (Or.inr (by omega)))
        (band_inf (band_mem (Or.inr (by omega)) (Or.inr (by omega)))
          (band_ex (band_inf (band_mem (Or.inr (by omega)) (Or.inr (by omega)))
            (band_not (band_ex (band_isPartSurjF (Or.inr (by omega)) (Or.inr (by omega)) (Or.inr (by omega)))))))))))
    (band_all (band_iff (band_mem (Or.inr (by omega)) (Or.inr (by omega)))
      (band_inf (band_mem (Or.inr (by omega)) (Or.inr (by omega)))
        (band_ex (band_inf (band_mem (Or.inr (by omega)) (Or.inr (by omega)))
          (band_not (band_ex (band_isPartSurjF (Or.inr (by omega)) (Or.inr (by omega)) (Or.inr (by omega))))))))))))))))

private lemma band_isGoodEmbF {B h ν ν' : ℕ} (hh : BandVar B h) (hν : BandVar B ν) (hν' : BandVar B ν') :
    Band B (isGoodEmbF h ν ν') :=
  band_inf (band_inf (band_isOrdF hν) (band_isOrdF hν'))
    (band_ex (band_ex (band_inf (band_inf (band_inf (band_inf (band_inf
      (band_isVAtF (Or.inr (by omega)) hν)
      (band_isVAtF (Or.inr (by omega)) hν'))
      (band_goodEmbBasicF hh (Or.inr (by omega)) (Or.inr (by omega))))
      (band_goodEmbFilterF hh (Or.inr (by omega))))
      (band_goodEmbSeqF hh (Or.inr (by omega))))
      (band_goodEmbThetaF hh (Or.inr (by omega))))))

private lemma band_isGammaExtF {B γ η : ℕ} (hγ : BandVar B γ) (hη : BandVar B η) :
    Band B (isGammaExtF γ η) :=
  band_inf (band_inf (band_isOrdF hη) (band_mem hγ hη))
    (band_all (band_imp (band_inf (band_isOrdF (Or.inr (by omega))) (band_mem hη (Or.inr (by omega))))
      (band_ex (band_ex (band_inf (band_inf
        (band_isGoodEmbF (Or.inr (by omega)) (Or.inr (by omega)) (Or.inr (by omega)))
        (band_pairIn (Or.inr (by omega)) hγ hγ))
        (band_ex (band_inf (band_pairIn (Or.inr (by omega)) hη (Or.inr (by omega)))
          (band_mem (Or.inr (by omega)) (Or.inr (by omega))))))))))

private lemma band_isExtSeqF {B e γ θ : ℕ} (he : BandVar B e) (hγ : BandVar B γ) (hθ : BandVar B θ) :
    Band B (isExtSeqF e γ θ) :=
  band_inf (band_isOrdF hθ)
    (band_ex (band_inf (band_inf (band_inf (band_inf (band_inf (band_inf
      (band_isSucc (Or.inr (by omega)) hθ)
      (band_all (band_imp (band_mem (Or.inr (by omega)) he)
        (band_ex (band_inf (band_mem (Or.inr (by omega)) (Or.inr (by omega)))
          (band_ex (band_isPair (Or.inr (by omega)) (Or.inr (by omega)) (Or.inr (by omega)))))))))
      (band_all (band_imp (band_mem (Or.inr (by omega)) (Or.inr (by omega)))
        (band_ex (band_inf (band_isOrdF (Or.inr (by omega)))
          (band_pairIn he (Or.inr (by omega)) (Or.inr (by omega))))))))
      (band_all (band_all (band_all (band_imp
        (band_inf (band_pairIn he (Or.inr (by omega)) (Or.inr (by omega)))
          (band_pairIn he (Or.inr (by omega)) (Or.inr (by omega))))
        (band_eq (Or.inr (by omega)) (Or.inr (by omega))))))))
      (band_all (band_all (band_imp
        (band_inf (band_isEmpty (Or.inr (by omega))) (band_isSucc (Or.inr (by omega)) hγ))
        (band_pairIn he (Or.inr (by omega)) (Or.inr (by omega)))))))
      (band_all (band_all (band_all (band_all (band_imp
        (band_inf (band_inf (band_inf (band_mem (Or.inr (by omega)) hθ)
          (band_isSucc (Or.inr (by omega)) (Or.inr (by omega))))
          (band_pairIn he (Or.inr (by omega)) (Or.inr (by omega))))
          (band_pairIn he (Or.inr (by omega)) (Or.inr (by omega))))
        (band_inf (band_inf (band_inf (band_isOrdF (Or.inr (by omega)))
          (band_mem (Or.inr (by omega)) (Or.inr (by omega))))
          (band_not (band_ex (band_ex (band_inf (band_inf
            (band_isGoodEmbF (Or.inr (by omega)) (Or.inr (by omega)) (Or.inr (by omega)))
            (band_pairIn (Or.inr (by omega)) hγ hγ))
            (band_ex (band_inf (band_pairIn (Or.inr (by omega)) (Or.inr (by omega)) (Or.inr (by omega)))
              (band_mem (Or.inr (by omega)) (Or.inr (by omega))))))))))
          (band_all (band_imp (band_inf (band_mem (Or.inr (by omega)) (Or.inr (by omega)))
            (band_mem (Or.inr (by omega)) (Or.inr (by omega))))
            (band_ex (band_ex (band_inf (band_inf
              (band_isGoodEmbF (Or.inr (by omega)) (Or.inr (by omega)) (Or.inr (by omega)))
              (band_pairIn (Or.inr (by omega)) hγ hγ))
              (band_ex (band_inf (band_pairIn (Or.inr (by omega)) (Or.inr (by omega)) (Or.inr (by omega)))
                (band_mem (Or.inr (by omega)) (Or.inr (by omega)))))))))))))))))
      (band_all (band_all (band_imp
        (band_inf (band_inf (band_mem (Or.inr (by omega)) (Or.inr (by omega)))
          (band_isLimOrdF (Or.inr (by omega))))
          (band_pairIn he (Or.inr (by omega)) (Or.inr (by omega))))
        (band_all (band_iff (band_mem (Or.inr (by omega)) (Or.inr (by omega)))
          (band_ex (band_ex (band_inf (band_inf (band_mem (Or.inr (by omega)) (Or.inr (by omega)))
            (band_pairIn he (Or.inr (by omega)) (Or.inr (by omega))))
            (band_mem (Or.inr (by omega)) (Or.inr (by omega)))))))))))))

end PureFormulas

/-! ### Part 2: Semantics, realization lemmas, `ZF(j)` axioms, and `V_α` hierarchy -/

section Semantics

variable {M : Type u} [setLangJ.Structure M]

local instance setLangReduct : setLang.Structure M := incl.reduct M

def IsLimOrdZ (η : M) : Prop :=
  IsOrdZ η ∧ (∃ z : M, MemZ z η) ∧ ∀ τ : M, MemZ τ η → ∃ s : M, IsSuccZ s τ ∧ MemZ s η

def IsPartSurjZ (q X β : M) : Prop :=
  (∀ x y₁ y₂ : M, MemZ x X → PairInZ q x y₁ → PairInZ q x y₂ → y₁ = y₂) ∧
  (∀ ξ : M, MemZ ξ β → ∃ x : M, MemZ x X ∧ PairInZ q x ξ)

def IsGoodCol (f A R : M) : Prop :=
  (∀ p : M, MemZ p f → ∃ x y : M, MemZ x A ∧ IsPairZ p x y) ∧
  (∀ x y₁ y₂ : M, PairInZ f x y₁ → PairInZ f x y₂ → y₁ = y₂) ∧
  (∀ x y : M, MemZ x A → MemZ y A → PairInZ R y x → (∃ v : M, PairInZ f x v) → ∃ u : M, PairInZ f y u) ∧
  (∀ x v : M, MemZ x A → PairInZ f x v →
    ∀ z : M, MemZ z v ↔ ∃ y : M, MemZ y A ∧ PairInZ R y x ∧ PairInZ f y z)

def IsRankFunZ (r E X α : M) : Prop :=
  IsOrdZ α ∧
  (∀ x : M, MemZ x X → PairInZ E x x → ∃ ξ : M, MemZ ξ α ∧ PairInZ r x ξ) ∧
  (∀ x ξ₁ ξ₂ : M, MemZ x X → PairInZ E x x → PairInZ r x ξ₁ → PairInZ r x ξ₂ → ξ₁ = ξ₂) ∧
  (∀ ξ : M, MemZ ξ α → ∃ x : M, MemZ x X ∧ PairInZ E x x ∧ PairInZ r x ξ) ∧
  (∀ x y ξ ζ : M, MemZ x X → PairInZ E x x → MemZ y X → PairInZ E y y →
    PairInZ r x ξ → PairInZ r y ζ → (PairInZ E x y ↔ (MemZ ξ ζ ∨ ξ = ζ)))

def GoodEmbBasic (h u u' : M) : Prop :=
  IsFunZ h u u' ∧
  (∀ x y hx hy : M, MemZ x u → MemZ y u → PairInZ h x hx → PairInZ h y hy →
    (MemZ x y ↔ MemZ hx hy)) ∧
  (∀ x y z : M, MemZ x u → MemZ y u → PairInZ h x z → PairInZ h y z → x = y) ∧
  (∀ x hx : M, MemZ x u → PairInZ h x hx → IsOrdZ x → IsOrdZ hx) ∧
  (∀ x y hx hy : M, MemZ x u → MemZ y u → PairInZ h x hx → PairInZ h y hy →
    SubZ x y → SubZ hx hy) ∧
  (∀ x hx : M, MemZ x u → PairInZ h x hx → IsEmpZ x → IsEmpZ hx) ∧
  (∀ x p hx hp : M, MemZ x u → MemZ p u → PairInZ h x hx → PairInZ h p hp →
    IsPowZ p x → IsPowZ hp hx)

def GoodEmbFilter (h u : M) : Prop :=
  (∀ a b c ha hb hc : M, MemZ a u → MemZ b u → MemZ c u →
    PairInZ h a ha → PairInZ h b hb → PairInZ h c hc →
    (∀ z : M, MemZ z c ↔ MemZ z a ∧ MemZ z b) →
    (∀ z : M, MemZ z hc ↔ MemZ z ha ∧ MemZ z hb)) ∧
  (∀ Y x A hY hx hA : M, MemZ Y u → MemZ x u → MemZ A u →
    PairInZ h Y hY → PairInZ h x hx → PairInZ h A hA →
    (∀ σ : M, MemZ σ A ↔ SubZ σ Y ∧ MemZ x σ) →
    (∀ σ : M, MemZ σ hA ↔ SubZ σ hY ∧ MemZ hx σ))

def GoodEmbSeq (h u : M) : Prop :=
  (∀ F a b hF ha hb : M, MemZ F u → MemZ a u → MemZ b u →
    PairInZ h F hF → PairInZ h a ha → PairInZ h b hb →
    PairInZ F a b → PairInZ hF ha hb) ∧
  (∀ F A B hF hA hB : M, MemZ F u → MemZ A u → MemZ B u →
    PairInZ h F hF → PairInZ h A hA → PairInZ h B hB →
    IsFunZ F A B → IsFunZ hF hA hB) ∧
  (∀ γ F hγ hF : M, MemZ γ u → MemZ F u → PairInZ h γ hγ → PairInZ h F hF → IsOrdZ γ →
    (∀ ξ₁ ξ₂ A₁ A₂ : M, MemZ ξ₁ γ → MemZ ξ₂ γ → MemZ ξ₁ ξ₂ →
      PairInZ F ξ₁ A₁ → PairInZ F ξ₂ A₂ → SubZ A₂ A₁) →
    (∀ ξ₁ ξ₂ A₁ A₂ : M, MemZ ξ₁ hγ → MemZ ξ₂ hγ → MemZ ξ₁ ξ₂ →
      PairInZ hF ξ₁ A₁ → PairInZ hF ξ₂ A₂ → SubZ A₂ A₁)) ∧
  (∀ γ F B I hγ hF hB hI : M, MemZ γ u → MemZ F u → MemZ B u → MemZ I u →
    PairInZ h γ hγ → PairInZ h F hF → PairInZ h B hB → PairInZ h I hI →
    (∀ z : M, MemZ z I ↔ MemZ z B ∧ ∀ ξ A : M, MemZ ξ γ → PairInZ F ξ A → MemZ z A) →
    (∀ z : M, MemZ z hI ↔ MemZ z hB ∧ ∀ ξ A : M, MemZ ξ hγ → PairInZ hF ξ A → MemZ z A))

def GoodEmbTheta (h u : M) : Prop :=
  ∀ P η S hP hη hS : M, MemZ P u → MemZ η u → MemZ S u →
    PairInZ h P hP → PairInZ h η hη → PairInZ h S hS →
    (∀ σ : M, MemZ σ S ↔ MemZ σ P ∧ ∃ β : M, MemZ β η ∧ ¬ ∃ q : M, IsPartSurjZ q σ β) →
    (∀ σ : M, MemZ σ hS ↔ MemZ σ hP ∧ ∃ β : M, MemZ β hη ∧ ¬ ∃ q : M, IsPartSurjZ q σ β)

def IsGoodEmb (h ν ν' : M) : Prop :=
  IsOrdZ ν ∧ IsOrdZ ν' ∧
  ∃ u u' : M, IsVAtZ u ν ∧ IsVAtZ u' ν' ∧
    GoodEmbBasic h u u' ∧ GoodEmbFilter h u ∧ GoodEmbSeq h u ∧ GoodEmbTheta h u

def IsGammaExt (γ η : M) : Prop :=
  IsOrdZ η ∧ MemZ γ η ∧
  ∀ ν : M, IsOrdZ ν → MemZ η ν →
    ∃ ν' h : M, IsGoodEmb h ν ν' ∧ PairInZ h γ γ ∧ ∃ η' : M, PairInZ h η η' ∧ MemZ ν η'

def IsExtSeq (e γ θ : M) : Prop :=
  IsOrdZ θ ∧
  ∃ a : M, IsSuccZ a θ ∧
    (∀ p : M, MemZ p e → ∃ ξ : M, MemZ ξ a ∧ ∃ v : M, IsPairZ p ξ v) ∧
    (∀ ξ : M, MemZ ξ a → ∃ v : M, IsOrdZ v ∧ PairInZ e ξ v) ∧
    (∀ ξ v₁ v₂ : M, PairInZ e ξ v₁ → PairInZ e ξ v₂ → v₁ = v₂) ∧
    (∀ z sγ : M, IsEmpZ z → IsSuccZ sγ γ → PairInZ e z sγ) ∧
    (∀ ξ ξ' v w : M, MemZ ξ θ → IsSuccZ ξ' ξ → PairInZ e ξ v → PairInZ e ξ' w →
      IsOrdZ w ∧ MemZ v w ∧
      (¬ ∃ ν' h : M, IsGoodEmb h w ν' ∧ PairInZ h γ γ ∧ ∃ η' : M, PairInZ h v η' ∧ MemZ w η') ∧
      ∀ ν : M, MemZ ν w → MemZ v ν →
        ∃ ν' h : M, IsGoodEmb h ν ν' ∧ PairInZ h γ γ ∧ ∃ η' : M, PairInZ h v η' ∧ MemZ ν η') ∧
    (∀ lam v : M, MemZ lam a → IsLimOrdZ lam → PairInZ e lam v →
      ∀ z : M, MemZ z v ↔ ∃ τ u : M, MemZ τ lam ∧ PairInZ e τ u ∧ MemZ z u)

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

/-! #### Realization lemmas `r_*` -/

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

private lemma r_isPowerset (v : ℕ → M) {p x : ℕ} (hp : p ≠ 1007) (hx : x ≠ 1007 ∧ x ≠ 1000) :
    Formula.Realize (isPowerset p x) v ↔ IsPowZ (v p) (v x) := by
  simp [isPowerset, IsPowZ, realize_all, realize_mem,
    r_subset (x := 1007) (y := x) _ (by omega) hx.2,
    Function.update_of_ne hp, Function.update_of_ne hx.1]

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
  simp only [isPair, IsPairZ, realize_all, Formula.realize_iff, realize_mem, Formula.realize_sup,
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

private lemma r_isPartSurjF (v : ℕ → M) {q X β : ℕ}
    (hq : q < 1000 ∨ 2018 ≤ q) (hX : X < 1000 ∨ 2018 ≤ X) (hβ : β < 1000 ∨ 2018 ≤ β) :
    Formula.Realize (isPartSurjF q X β) v ↔ IsPartSurjZ (v q) (v X) (v β) := by
  simp only [isPartSurjF, IsPartSurjZ, Formula.realize_inf, realize_all, realize_ex,
    Formula.realize_imp, realize_mem, realize_eq,
    r_pairIn (f := q) (a := 2013) (b := 2014) _ (by omega)
      ⟨by omega, by omega, by omega, by omega⟩ ⟨by omega, by omega, by omega⟩,
    r_pairIn (f := q) (a := 2013) (b := 2015) _ (by omega)
      ⟨by omega, by omega, by omega, by omega⟩ ⟨by omega, by omega, by omega⟩,
    r_pairIn (f := q) (a := 2017) (b := 2016) _ (by omega)
      ⟨by omega, by omega, by omega, by omega⟩ ⟨by omega, by omega, by omega⟩]
  simp only [Function.update_self,
    Function.update_of_ne (by omega : q ≠ 2013),
    Function.update_of_ne (by omega : q ≠ 2014),
    Function.update_of_ne (by omega : q ≠ 2015),
    Function.update_of_ne (by omega : q ≠ 2016),
    Function.update_of_ne (by omega : q ≠ 2017),
    Function.update_of_ne (by omega : X ≠ 2013),
    Function.update_of_ne (by omega : X ≠ 2014),
    Function.update_of_ne (by omega : X ≠ 2015),
    Function.update_of_ne (by omega : X ≠ 2016),
    Function.update_of_ne (by omega : X ≠ 2017),
    Function.update_of_ne (by omega : β ≠ 2016),
    Function.update_of_ne (by omega : (2013 : ℕ) ≠ 2014),
    Function.update_of_ne (by omega : (2013 : ℕ) ≠ 2015),
    Function.update_of_ne (by omega : (2014 : ℕ) ≠ 2015),
    Function.update_of_ne (by omega : (2016 : ℕ) ≠ 2017)]
  constructor
  · rintro ⟨h1, h2⟩; exact ⟨fun x y₁ y₂ hx p1 p2 => h1 x y₁ y₂ ⟨⟨hx, p1⟩, p2⟩, h2⟩
  · rintro ⟨h1, h2⟩; exact ⟨fun x y₁ y₂ ⟨⟨hx, p1⟩, p2⟩ => h1 x y₁ y₂ hx p1 p2, h2⟩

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
  simp [Function.update_of_ne (by omega : u ≠ 2028), Function.update_of_ne (by omega : α ≠ 2028)]

private lemma r_isGoodColF (v : ℕ → M) {f A R : ℕ}
    (hf : f < 1000) (hA : A < 1000) (hR : R < 1000) :
    Formula.Realize (isGoodColF f A R) v ↔ IsGoodCol (v f) (v A) (v R) := by
  simp only [isGoodColF, IsGoodCol, Formula.realize_inf, realize_all, realize_ex,
    Formula.realize_imp, Formula.realize_iff, realize_mem, realize_eq,
    r_isPair (z := 2110) (a := 2111) (b := 2112) _ (by omega)
      ⟨by omega, by omega, by omega⟩ ⟨by omega, by omega⟩,
    r_pairIn (f := f) (a := 2111) (b := 2112) _ (by omega)
      ⟨by omega, by omega, by omega, by omega⟩ ⟨by omega, by omega, by omega⟩,
    r_pairIn (f := f) (a := 2111) (b := 2113) _ (by omega)
      ⟨by omega, by omega, by omega, by omega⟩ ⟨by omega, by omega, by omega⟩,
    r_pairIn (f := R) (a := 2114) (b := 2111) _ (by omega)
      ⟨by omega, by omega, by omega, by omega⟩ ⟨by omega, by omega, by omega⟩,
    r_pairIn (f := f) (a := 2114) (b := 2115) _ (by omega)
      ⟨by omega, by omega, by omega, by omega⟩ ⟨by omega, by omega, by omega⟩,
    r_pairIn (f := f) (a := 2114) (b := 2116) _ (by omega)
      ⟨by omega, by omega, by omega, by omega⟩ ⟨by omega, by omega, by omega⟩]
  simp only [Function.update_self,
    Function.update_of_ne (by omega : f ≠ 2110), Function.update_of_ne (by omega : f ≠ 2111),
    Function.update_of_ne (by omega : f ≠ 2112), Function.update_of_ne (by omega : f ≠ 2113),
    Function.update_of_ne (by omega : f ≠ 2114), Function.update_of_ne (by omega : f ≠ 2115),
    Function.update_of_ne (by omega : f ≠ 2116),
    Function.update_of_ne (by omega : A ≠ 2110), Function.update_of_ne (by omega : A ≠ 2111),
    Function.update_of_ne (by omega : A ≠ 2112), Function.update_of_ne (by omega : A ≠ 2114),
    Function.update_of_ne (by omega : A ≠ 2116),
    Function.update_of_ne (by omega : R ≠ 2111), Function.update_of_ne (by omega : R ≠ 2112),
    Function.update_of_ne (by omega : R ≠ 2114), Function.update_of_ne (by omega : R ≠ 2116),
    Function.update_of_ne (by omega : (2110 : ℕ) ≠ 2111), Function.update_of_ne (by omega : (2110 : ℕ) ≠ 2112),
    Function.update_of_ne (by omega : (2111 : ℕ) ≠ 2112), Function.update_of_ne (by omega : (2111 : ℕ) ≠ 2113),
    Function.update_of_ne (by omega : (2111 : ℕ) ≠ 2114), Function.update_of_ne (by omega : (2111 : ℕ) ≠ 2116),
    Function.update_of_ne (by omega : (2112 : ℕ) ≠ 2113), Function.update_of_ne (by omega : (2112 : ℕ) ≠ 2116),
    Function.update_of_ne (by omega : (2114 : ℕ) ≠ 2115), Function.update_of_ne (by omega : (2116 : ℕ) ≠ 2114)]
  constructor
  · rintro ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩
    exact ⟨h1, fun x y₁ y₂ p1 p2 => h2 x y₁ y₂ ⟨p1, p2⟩,
      fun x y hx hy hr hv => h3 x y ⟨⟨⟨hx, hy⟩, hr⟩, hv⟩,
      fun x u hx hu z => by rw [h4 x u ⟨hx, hu⟩ z]; exact exists_congr fun y => and_assoc⟩
  · rintro ⟨h1, h2, h3, h4⟩
    exact ⟨⟨⟨h1, fun x y₁ y₂ ⟨p1, p2⟩ => h2 x y₁ y₂ p1 p2⟩,
      fun x y ⟨⟨⟨hx, hy⟩, hr⟩, hv⟩ => h3 x y hx hy hr hv⟩,
      fun x u ⟨hx, hu⟩ z => by rw [h4 x u hx hu z]; exact exists_congr fun y => and_assoc.symm⟩

private lemma r_isRankFunF (v : ℕ → M) {r E X α : ℕ}
    (hr : r < 1000) (hE : E < 1000) (hX : X < 1000) (hα : α < 1000) :
    Formula.Realize (isRankFunF r E X α) v ↔ IsRankFunZ (v r) (v E) (v X) (v α) := by
  simp only [isRankFunF, IsRankFunZ, Formula.realize_inf, realize_all, realize_ex,
    Formula.realize_imp, Formula.realize_iff, Formula.realize_sup, realize_mem, realize_eq,
    r_isOrdF (α := α) _ (Or.inl (by omega)),
    r_pairIn (f := E) (a := 2130) (b := 2130) _ (by omega)
      ⟨by omega, by omega, by omega, by omega⟩ ⟨by omega, by omega, by omega⟩,
    r_pairIn (f := E) (a := 2133) (b := 2133) _ (by omega)
      ⟨by omega, by omega, by omega, by omega⟩ ⟨by omega, by omega, by omega⟩,
    r_pairIn (f := E) (a := 2130) (b := 2133) _ (by omega)
      ⟨by omega, by omega, by omega, by omega⟩ ⟨by omega, by omega, by omega⟩,
    r_pairIn (f := r) (a := 2130) (b := 2131) _ (by omega)
      ⟨by omega, by omega, by omega, by omega⟩ ⟨by omega, by omega, by omega⟩,
    r_pairIn (f := r) (a := 2130) (b := 2132) _ (by omega)
      ⟨by omega, by omega, by omega, by omega⟩ ⟨by omega, by omega, by omega⟩,
    r_pairIn (f := r) (a := 2133) (b := 2132) _ (by omega)
      ⟨by omega, by omega, by omega, by omega⟩ ⟨by omega, by omega, by omega⟩]
  simp only [Function.update_self,
    Function.update_of_ne (by omega : r ≠ 2130), Function.update_of_ne (by omega : r ≠ 2131),
    Function.update_of_ne (by omega : r ≠ 2132), Function.update_of_ne (by omega : r ≠ 2133),
    Function.update_of_ne (by omega : E ≠ 2130), Function.update_of_ne (by omega : E ≠ 2131),
    Function.update_of_ne (by omega : E ≠ 2132), Function.update_of_ne (by omega : E ≠ 2133),
    Function.update_of_ne (by omega : X ≠ 2130), Function.update_of_ne (by omega : X ≠ 2131),
    Function.update_of_ne (by omega : X ≠ 2132), Function.update_of_ne (by omega : X ≠ 2133),
    Function.update_of_ne (by omega : α ≠ 2130), Function.update_of_ne (by omega : α ≠ 2131),
    Function.update_of_ne (by omega : (2130 : ℕ) ≠ 2131), Function.update_of_ne (by omega : (2130 : ℕ) ≠ 2132),
    Function.update_of_ne (by omega : (2130 : ℕ) ≠ 2133), Function.update_of_ne (by omega : (2131 : ℕ) ≠ 2132),
    Function.update_of_ne (by omega : (2133 : ℕ) ≠ 2131), Function.update_of_ne (by omega : (2133 : ℕ) ≠ 2132)]
  constructor
  · rintro ⟨⟨⟨⟨h0, h1⟩, h2⟩, h3⟩, h4⟩
    exact ⟨h0,
      fun x hx he => h1 x ⟨hx, he⟩,
      fun x ξ₁ ξ₂ hx he p1 p2 => h2 x ξ₁ ξ₂ ⟨⟨⟨hx, he⟩, p1⟩, p2⟩,
      fun ξ hξ => by simpa [and_assoc] using h3 ξ hξ,
      fun x y ξ ζ hx hxe hy hye px py => h4 x y ξ ζ ⟨⟨⟨⟨⟨hx, hxe⟩, hy⟩, hye⟩, px⟩, py⟩⟩
  · rintro ⟨h0, h1, h2, h3, h4⟩
    exact ⟨⟨⟨⟨h0, fun x ⟨hx, he⟩ => h1 x hx he⟩,
      fun x ξ₁ ξ₂ ⟨⟨⟨hx, he⟩, p1⟩, p2⟩ => h2 x ξ₁ ξ₂ hx he p1 p2⟩,
      fun ξ hξ => by simpa [and_assoc] using h3 ξ hξ⟩,
      fun x y ξ ζ ⟨⟨⟨⟨⟨hx, hxe⟩, hy⟩, hye⟩, px⟩, py⟩ => h4 x y ξ ζ hx hxe hy hye px py⟩

private lemma r_goodEmbBasicF (v : ℕ → M) {h u u' : ℕ}
    (hh : h < 1000 ∨ 2206 ≤ h) (hu : u < 1000 ∨ 2206 ≤ u) (hu' : u' < 1000 ∨ 2206 ≤ u') :
    Formula.Realize (goodEmbBasicF h u u') v ↔ GoodEmbBasic (v h) (v u) (v u') := by
  simp only [goodEmbBasicF, GoodEmbBasic, Formula.realize_inf, realize_all, Formula.realize_imp,
    Formula.realize_iff, realize_mem, realize_eq,
    r_isFunF (f := h) (A := u) (B := u') _ (by omega) (by omega) (by omega),
    r_pairIn (f := h) (a := 2200) (b := 2202) _ (by omega)
      ⟨by omega, by omega, by omega, by omega⟩ ⟨by omega, by omega, by omega⟩,
    r_pairIn (f := h) (a := 2201) (b := 2203) _ (by omega)
      ⟨by omega, by omega, by omega, by omega⟩ ⟨by omega, by omega, by omega⟩,
    r_pairIn (f := h) (a := 2201) (b := 2202) _ (by omega)
      ⟨by omega, by omega, by omega, by omega⟩ ⟨by omega, by omega, by omega⟩,
    r_isOrdF (α := 2200) _ (Or.inr (by omega)),
    r_isOrdF (α := 2202) _ (Or.inr (by omega)),
    r_subset (x := 2200) (y := 2201) _ (by omega) (by omega),
    r_subset (x := 2202) (y := 2203) _ (by omega) (by omega),
    r_isEmpty (x := 2200) _ (by omega),
    r_isEmpty (x := 2202) _ (by omega),
    r_isPowerset (p := 2201) (x := 2200) _ (by omega) ⟨by omega, by omega⟩,
    r_isPowerset (p := 2203) (x := 2202) _ (by omega) ⟨by omega, by omega⟩]
  simp only [Function.update_self,
    Function.update_of_ne (by omega : h ≠ 2200), Function.update_of_ne (by omega : h ≠ 2201),
    Function.update_of_ne (by omega : h ≠ 2202), Function.update_of_ne (by omega : h ≠ 2203),
    Function.update_of_ne (by omega : u ≠ 2200), Function.update_of_ne (by omega : u ≠ 2201),
    Function.update_of_ne (by omega : u ≠ 2202), Function.update_of_ne (by omega : u ≠ 2203),
    Function.update_of_ne (by omega : (2200 : ℕ) ≠ 2201), Function.update_of_ne (by omega : (2200 : ℕ) ≠ 2202),
    Function.update_of_ne (by omega : (2200 : ℕ) ≠ 2203), Function.update_of_ne (by omega : (2201 : ℕ) ≠ 2202),
    Function.update_of_ne (by omega : (2201 : ℕ) ≠ 2203), Function.update_of_ne (by omega : (2202 : ℕ) ≠ 2203)]
  constructor
  · rintro ⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩
    exact ⟨h1,
      fun x y hx hy a b c d => h2 x y hx hy ⟨⟨⟨a, b⟩, c⟩, d⟩,
      fun x y z a b c d => h3 x y z ⟨⟨⟨a, b⟩, c⟩, d⟩,
      fun x hx a b c => h4 x hx ⟨⟨a, b⟩, c⟩,
      fun x y hx hy a b c d e => h5 x y hx hy ⟨⟨⟨⟨a, b⟩, c⟩, d⟩, e⟩,
      fun x hx a b c => h6 x hx ⟨⟨a, b⟩, c⟩,
      fun x p hx hp a b c d e => h7 x p hx hp ⟨⟨⟨⟨a, b⟩, c⟩, d⟩, e⟩⟩
  · rintro ⟨h1, h2, h3, h4, h5, h6, h7⟩
    exact ⟨⟨⟨⟨⟨⟨h1,
      fun x y hx hy ⟨⟨⟨a, b⟩, c⟩, d⟩ => h2 x y hx hy a b c d⟩,
      fun x y z ⟨⟨⟨a, b⟩, c⟩, d⟩ => h3 x y z a b c d⟩,
      fun x hx ⟨⟨a, b⟩, c⟩ => h4 x hx a b c⟩,
      fun x y hx hy ⟨⟨⟨⟨a, b⟩, c⟩, d⟩, e⟩ => h5 x y hx hy a b c d e⟩,
      fun x hx ⟨⟨a, b⟩, c⟩ => h6 x hx a b c⟩,
      fun x p hx hp ⟨⟨⟨⟨a, b⟩, c⟩, d⟩, e⟩ => h7 x p hx hp a b c d e⟩

private lemma r_goodEmbFilterF (v : ℕ → M) {h u : ℕ}
    (hh : h < 1000 ∨ 2217 ≤ h) (hu : u < 1000 ∨ 2217 ≤ u) :
    Formula.Realize (goodEmbFilterF h u) v ↔ GoodEmbFilter (v h) (v u) := by
  simp only [goodEmbFilterF, GoodEmbFilter, Formula.realize_inf, realize_all, Formula.realize_imp,
    Formula.realize_iff, realize_mem,
    r_pairIn (f := h) (a := 2210) (b := 2213) _ (by omega)
      ⟨by omega, by omega, by omega, by omega⟩ ⟨by omega, by omega, by omega⟩,
    r_pairIn (f := h) (a := 2211) (b := 2214) _ (by omega)
      ⟨by omega, by omega, by omega, by omega⟩ ⟨by omega, by omega, by omega⟩,
    r_pairIn (f := h) (a := 2212) (b := 2215) _ (by omega)
      ⟨by omega, by omega, by omega, by omega⟩ ⟨by omega, by omega, by omega⟩,
    r_subset (x := 2216) (y := 2210) _ (by omega) (by omega),
    r_subset (x := 2216) (y := 2213) _ (by omega) (by omega)]
  simp only [Function.update_self,
    Function.update_of_ne (by omega : h ≠ 2210), Function.update_of_ne (by omega : h ≠ 2211),
    Function.update_of_ne (by omega : h ≠ 2212), Function.update_of_ne (by omega : h ≠ 2213),
    Function.update_of_ne (by omega : h ≠ 2214), Function.update_of_ne (by omega : h ≠ 2215),
    Function.update_of_ne (by omega : u ≠ 2210), Function.update_of_ne (by omega : u ≠ 2211),
    Function.update_of_ne (by omega : u ≠ 2212), Function.update_of_ne (by omega : u ≠ 2213),
    Function.update_of_ne (by omega : u ≠ 2214), Function.update_of_ne (by omega : u ≠ 2215),
    Function.update_of_ne (by omega : (2210 : ℕ) ≠ 2211), Function.update_of_ne (by omega : (2210 : ℕ) ≠ 2212),
    Function.update_of_ne (by omega : (2210 : ℕ) ≠ 2213), Function.update_of_ne (by omega : (2210 : ℕ) ≠ 2214),
    Function.update_of_ne (by omega : (2210 : ℕ) ≠ 2215), Function.update_of_ne (by omega : (2210 : ℕ) ≠ 2216),
    Function.update_of_ne (by omega : (2211 : ℕ) ≠ 2212), Function.update_of_ne (by omega : (2211 : ℕ) ≠ 2213),
    Function.update_of_ne (by omega : (2211 : ℕ) ≠ 2214), Function.update_of_ne (by omega : (2211 : ℕ) ≠ 2215),
    Function.update_of_ne (by omega : (2211 : ℕ) ≠ 2216), Function.update_of_ne (by omega : (2212 : ℕ) ≠ 2213),
    Function.update_of_ne (by omega : (2212 : ℕ) ≠ 2214), Function.update_of_ne (by omega : (2212 : ℕ) ≠ 2215),
    Function.update_of_ne (by omega : (2212 : ℕ) ≠ 2216), Function.update_of_ne (by omega : (2213 : ℕ) ≠ 2214),
    Function.update_of_ne (by omega : (2213 : ℕ) ≠ 2215), Function.update_of_ne (by omega : (2213 : ℕ) ≠ 2216),
    Function.update_of_ne (by omega : (2214 : ℕ) ≠ 2215), Function.update_of_ne (by omega : (2214 : ℕ) ≠ 2216),
    Function.update_of_ne (by omega : (2215 : ℕ) ≠ 2216)]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨fun a b c ha hb hc p1 p2 p3 p4 p5 p6 p7 => h1 a b c ha hb hc ⟨⟨⟨⟨⟨⟨p1, p2⟩, p3⟩, p4⟩, p5⟩, p6⟩, p7⟩,
      fun Y x A hY hx hA p1 p2 p3 p4 p5 p6 p7 => h2 Y x A hY hx hA ⟨⟨⟨⟨⟨⟨p1, p2⟩, p3⟩, p4⟩, p5⟩, p6⟩, p7⟩⟩
  · rintro ⟨h1, h2⟩
    exact ⟨fun a b c ha hb hc ⟨⟨⟨⟨⟨⟨p1, p2⟩, p3⟩, p4⟩, p5⟩, p6⟩, p7⟩ => h1 a b c ha hb hc p1 p2 p3 p4 p5 p6 p7,
      fun Y x A hY hx hA ⟨⟨⟨⟨⟨⟨p1, p2⟩, p3⟩, p4⟩, p5⟩, p6⟩, p7⟩ => h2 Y x A hY hx hA p1 p2 p3 p4 p5 p6 p7⟩

private lemma r_goodEmbSeqF (v : ℕ → M) {h u : ℕ}
    (hh : h < 1000 ∨ 2243 ≤ h) (hu : u < 1000 ∨ 2243 ≤ u) :
    Formula.Realize (goodEmbSeqF h u) v ↔ GoodEmbSeq (v h) (v u) := by
  simp only [goodEmbSeqF, GoodEmbSeq, Formula.realize_inf, realize_all, Formula.realize_imp,
    Formula.realize_iff, realize_mem,
    r_pairIn (f := h) (a := 2230) (b := 2233) _ (by omega)
      ⟨by omega, by omega, by omega, by omega⟩ ⟨by omega, by omega, by omega⟩,
    r_pairIn (f := h) (a := 2231) (b := 2234) _ (by omega)
      ⟨by omega, by omega, by omega, by omega⟩ ⟨by omega, by omega, by omega⟩,
    r_pairIn (f := h) (a := 2232) (b := 2235) _ (by omega)
      ⟨by omega, by omega, by omega, by omega⟩ ⟨by omega, by omega, by omega⟩,
    r_pairIn (f := h) (a := 2240) (b := 2241) _ (by omega)
      ⟨by omega, by omega, by omega, by omega⟩ ⟨by omega, by omega, by omega⟩,
    r_pairIn (f := 2230) (a := 2231) (b := 2232) _ (by omega)
      ⟨by omega, by omega, by omega, by omega⟩ ⟨by omega, by omega, by omega⟩,
    r_pairIn (f := 2233) (a := 2234) (b := 2235) _ (by omega)
      ⟨by omega, by omega, by omega, by omega⟩ ⟨by omega, by omega, by omega⟩,
    r_isFunF (f := 2230) (A := 2231) (B := 2232) _ (Or.inr (by omega)) (Or.inr (by omega)) (Or.inr (by omega)),
    r_isFunF (f := 2233) (A := 2234) (B := 2235) _ (Or.inr (by omega)) (Or.inr (by omega)) (Or.inr (by omega)),
    r_isOrdF (α := 2230) _ (Or.inr (by omega)),
    r_pairIn (f := 2231) (a := 2236) (b := 2238) _ (by omega)
      ⟨by omega, by omega, by omega, by omega⟩ ⟨by omega, by omega, by omega⟩,
    r_pairIn (f := 2231) (a := 2237) (b := 2239) _ (by omega)
      ⟨by omega, by omega, by omega, by omega⟩ ⟨by omega, by omega, by omega⟩,
    r_pairIn (f := 2234) (a := 2236) (b := 2238) _ (by omega)
      ⟨by omega, by omega, by omega, by omega⟩ ⟨by omega, by omega, by omega⟩,
    r_pairIn (f := 2234) (a := 2237) (b := 2239) _ (by omega)
      ⟨by omega, by omega, by omega, by omega⟩ ⟨by omega, by omega, by omega⟩,
    r_subset (x := 2239) (y := 2238) _ (by omega) (by omega)]
  simp only [Function.update_self,
    Function.update_of_ne (by omega : h ≠ 2230), Function.update_of_ne (by omega : h ≠ 2231),
    Function.update_of_ne (by omega : h ≠ 2232), Function.update_of_ne (by omega : h ≠ 2233),
    Function.update_of_ne (by omega : h ≠ 2234), Function.update_of_ne (by omega : h ≠ 2235),
    Function.update_of_ne (by omega : h ≠ 2240), Function.update_of_ne (by omega : h ≠ 2241),
    Function.update_of_ne (by omega : u ≠ 2230), Function.update_of_ne (by omega : u ≠ 2231),
    Function.update_of_ne (by omega : u ≠ 2232), Function.update_of_ne (by omega : u ≠ 2233),
    Function.update_of_ne (by omega : u ≠ 2234), Function.update_of_ne (by omega : u ≠ 2235),
    Function.update_of_ne (by omega : u ≠ 2240), Function.update_of_ne (by omega : u ≠ 2241),
    Function.update_of_ne (by omega : (2230 : ℕ) ≠ 2231), Function.update_of_ne (by omega : (2230 : ℕ) ≠ 2232),
    Function.update_of_ne (by omega : (2230 : ℕ) ≠ 2233), Function.update_of_ne (by omega : (2230 : ℕ) ≠ 2234),
    Function.update_of_ne (by omega : (2230 : ℕ) ≠ 2235), Function.update_of_ne (by omega : (2230 : ℕ) ≠ 2236),
    Function.update_of_ne (by omega : (2230 : ℕ) ≠ 2237), Function.update_of_ne (by omega : (2230 : ℕ) ≠ 2238),
    Function.update_of_ne (by omega : (2230 : ℕ) ≠ 2239), Function.update_of_ne (by omega : (2230 : ℕ) ≠ 2240),
    Function.update_of_ne (by omega : (2230 : ℕ) ≠ 2241), Function.update_of_ne (by omega : (2230 : ℕ) ≠ 2242),
    Function.update_of_ne (by omega : (2231 : ℕ) ≠ 2232), Function.update_of_ne (by omega : (2231 : ℕ) ≠ 2233),
    Function.update_of_ne (by omega : (2231 : ℕ) ≠ 2234), Function.update_of_ne (by omega : (2231 : ℕ) ≠ 2235),
    Function.update_of_ne (by omega : (2231 : ℕ) ≠ 2236), Function.update_of_ne (by omega : (2231 : ℕ) ≠ 2237),
    Function.update_of_ne (by omega : (2231 : ℕ) ≠ 2238), Function.update_of_ne (by omega : (2231 : ℕ) ≠ 2239),
    Function.update_of_ne (by omega : (2231 : ℕ) ≠ 2240), Function.update_of_ne (by omega : (2231 : ℕ) ≠ 2241),
    Function.update_of_ne (by omega : (2231 : ℕ) ≠ 2242), Function.update_of_ne (by omega : (2232 : ℕ) ≠ 2233),
    Function.update_of_ne (by omega : (2232 : ℕ) ≠ 2234), Function.update_of_ne (by omega : (2232 : ℕ) ≠ 2235),
    Function.update_of_ne (by omega : (2232 : ℕ) ≠ 2240), Function.update_of_ne (by omega : (2232 : ℕ) ≠ 2241),
    Function.update_of_ne (by omega : (2232 : ℕ) ≠ 2242), Function.update_of_ne (by omega : (2233 : ℕ) ≠ 2234),
    Function.update_of_ne (by omega : (2233 : ℕ) ≠ 2235), Function.update_of_ne (by omega : (2233 : ℕ) ≠ 2236),
    Function.update_of_ne (by omega : (2233 : ℕ) ≠ 2237), Function.update_of_ne (by omega : (2233 : ℕ) ≠ 2238),
    Function.update_of_ne (by omega : (2233 : ℕ) ≠ 2239), Function.update_of_ne (by omega : (2240 : ℕ) ≠ 2233),
    Function.update_of_ne (by omega : (2233 : ℕ) ≠ 2241), Function.update_of_ne (by omega : (2233 : ℕ) ≠ 2242),
    Function.update_of_ne (by omega : (2234 : ℕ) ≠ 2235), Function.update_of_ne (by omega : (2234 : ℕ) ≠ 2236),
    Function.update_of_ne (by omega : (2234 : ℕ) ≠ 2237), Function.update_of_ne (by omega : (2234 : ℕ) ≠ 2238),
    Function.update_of_ne (by omega : (2234 : ℕ) ≠ 2239), Function.update_of_ne (by omega : (2240 : ℕ) ≠ 2234),
    Function.update_of_ne (by omega : (2234 : ℕ) ≠ 2241), Function.update_of_ne (by omega : (2234 : ℕ) ≠ 2242),
    Function.update_of_ne (by omega : (2240 : ℕ) ≠ 2235), Function.update_of_ne (by omega : (2235 : ℕ) ≠ 2241),
    Function.update_of_ne (by omega : (2235 : ℕ) ≠ 2242), Function.update_of_ne (by omega : (2236 : ℕ) ≠ 2237),
    Function.update_of_ne (by omega : (2236 : ℕ) ≠ 2238), Function.update_of_ne (by omega : (2236 : ℕ) ≠ 2239),
    Function.update_of_ne (by omega : (2237 : ℕ) ≠ 2238), Function.update_of_ne (by omega : (2237 : ℕ) ≠ 2239),
    Function.update_of_ne (by omega : (2238 : ℕ) ≠ 2239), Function.update_of_ne (by omega : (2240 : ℕ) ≠ 2241),
    Function.update_of_ne (by omega : (2240 : ℕ) ≠ 2242), Function.update_of_ne (by omega : (2241 : ℕ) ≠ 2242),
    Function.update_of_ne (by omega : (2242 : ℕ) ≠ 2236), Function.update_of_ne (by omega : (2242 : ℕ) ≠ 2238)]
  constructor
  · rintro ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩
    refine ⟨fun F a b hF ha hb p1 p2 p3 p4 p5 p6 p7 => h1 F a b hF ha hb ⟨⟨⟨⟨⟨⟨p1, p2⟩, p3⟩, p4⟩, p5⟩, p6⟩, p7⟩,
      fun F A B hF hA hB p1 p2 p3 p4 p5 p6 p7 => h2 F A B hF hA hB ⟨⟨⟨⟨⟨⟨p1, p2⟩, p3⟩, p4⟩, p5⟩, p6⟩, p7⟩,
      fun γ F hγ hF p1 p2 p3 p4 p5 p6 ξ₁ ξ₂ A₁ A₂ a1 a2 a3 a4 a5 =>
        h3 γ F hγ hF ⟨⟨⟨⟨⟨p1, p2⟩, p3⟩, p4⟩, p5⟩, fun x1 x2 y1 y2 ⟨⟨⟨⟨b1, b2⟩, b3⟩, b4⟩, b5⟩ => p6 x1 x2 y1 y2 b1 b2 b3 b4 b5⟩
          ξ₁ ξ₂ A₁ A₂ ⟨⟨⟨⟨a1, a2⟩, a3⟩, a4⟩, a5⟩,
      fun γ F B I hγ hF hB hI p1 p2 p3 p4 p5 p6 p7 p8 p9 z => ?_⟩
    have h4' := h4 γ F B I hγ hF hB hI ⟨⟨⟨⟨⟨⟨⟨⟨p1, p2⟩, p3⟩, p4⟩, p5⟩, p6⟩, p7⟩, p8⟩, fun w => by
      rw [p9 w]; exact and_congr_right fun _ => forall_congr' fun ξ => forall_congr' fun A =>
        ⟨fun h ⟨a1, a2⟩ => h a1 a2, fun h a1 a2 => h ⟨a1, a2⟩⟩⟩ z
    rw [h4']
    exact and_congr_right fun _ => forall_congr' fun ξ => forall_congr' fun A =>
      ⟨fun h a1 a2 => h ⟨a1, a2⟩, fun h ⟨a1, a2⟩ => h a1 a2⟩
  · rintro ⟨h1, h2, h3, h4⟩
    refine ⟨⟨⟨fun F a b hF ha hb ⟨⟨⟨⟨⟨⟨p1, p2⟩, p3⟩, p4⟩, p5⟩, p6⟩, p7⟩ => h1 F a b hF ha hb p1 p2 p3 p4 p5 p6 p7,
      fun F A B hF hA hB ⟨⟨⟨⟨⟨⟨p1, p2⟩, p3⟩, p4⟩, p5⟩, p6⟩, p7⟩ => h2 F A B hF hA hB p1 p2 p3 p4 p5 p6 p7⟩,
      fun γ F hγ hF ⟨⟨⟨⟨⟨p1, p2⟩, p3⟩, p4⟩, p5⟩, p6⟩ ξ₁ ξ₂ A₁ A₂ ⟨⟨⟨⟨a1, a2⟩, a3⟩, a4⟩, a5⟩ =>
        h3 γ F hγ hF p1 p2 p3 p4 p5 (fun x1 x2 y1 y2 b1 b2 b3 b4 b5 => p6 x1 x2 y1 y2 ⟨⟨⟨⟨b1, b2⟩, b3⟩, b4⟩, b5⟩)
          ξ₁ ξ₂ A₁ A₂ a1 a2 a3 a4 a5⟩,
      fun γ F B I hγ hF hB hI ⟨⟨⟨⟨⟨⟨⟨⟨p1, p2⟩, p3⟩, p4⟩, p5⟩, p6⟩, p7⟩, p8⟩, p9⟩ z => ?_⟩
    have h4' := h4 γ F B I hγ hF hB hI p1 p2 p3 p4 p5 p6 p7 p8 (fun w => by
      rw [p9 w]; exact and_congr_right fun _ => forall_congr' fun ξ => forall_congr' fun A =>
        ⟨fun h a1 a2 => h ⟨a1, a2⟩, fun h ⟨a1, a2⟩ => h a1 a2⟩) z
    rw [h4']
    exact and_congr_right fun _ => forall_congr' fun ξ => forall_congr' fun A =>
      ⟨fun h ⟨a1, a2⟩ => h a1 a2, fun h a1 a2 => h ⟨a1, a2⟩⟩

private lemma r_goodEmbThetaF (v : ℕ → M) {h u : ℕ}
    (hh : h < 1000 ∨ 2259 ≤ h) (hu : u < 1000 ∨ 2259 ≤ u) :
    Formula.Realize (goodEmbThetaF h u) v ↔ GoodEmbTheta (v h) (v u) := by
  simp only [goodEmbThetaF, GoodEmbTheta, Formula.realize_inf, realize_all, realize_ex,
    Formula.realize_imp, Formula.realize_iff, Formula.realize_not, realize_mem,
    r_pairIn (f := h) (a := 2250) (b := 2253) _ (by omega)
      ⟨by omega, by omega, by omega, by omega⟩ ⟨by omega, by omega, by omega⟩,
    r_pairIn (f := h) (a := 2251) (b := 2254) _ (by omega)
      ⟨by omega, by omega, by omega, by omega⟩ ⟨by omega, by omega, by omega⟩,
    r_pairIn (f := h) (a := 2252) (b := 2255) _ (by omega)
      ⟨by omega, by omega, by omega, by omega⟩ ⟨by omega, by omega, by omega⟩,
    r_isPartSurjF (q := 2258) (X := 2256) (β := 2257) _ (Or.inr (by omega)) (Or.inr (by omega)) (Or.inr (by omega))]
  simp only [Function.update_self,
    Function.update_of_ne (by omega : h ≠ 2250), Function.update_of_ne (by omega : h ≠ 2251),
    Function.update_of_ne (by omega : h ≠ 2252), Function.update_of_ne (by omega : h ≠ 2253),
    Function.update_of_ne (by omega : h ≠ 2254), Function.update_of_ne (by omega : h ≠ 2255),
    Function.update_of_ne (by omega : u ≠ 2250), Function.update_of_ne (by omega : u ≠ 2251),
    Function.update_of_ne (by omega : u ≠ 2252), Function.update_of_ne (by omega : u ≠ 2253),
    Function.update_of_ne (by omega : u ≠ 2254), Function.update_of_ne (by omega : u ≠ 2255),
    Function.update_of_ne (by omega : (2250 : ℕ) ≠ 2251), Function.update_of_ne (by omega : (2250 : ℕ) ≠ 2252),
    Function.update_of_ne (by omega : (2250 : ℕ) ≠ 2253), Function.update_of_ne (by omega : (2250 : ℕ) ≠ 2254),
    Function.update_of_ne (by omega : (2250 : ℕ) ≠ 2255), Function.update_of_ne (by omega : (2250 : ℕ) ≠ 2256),
    Function.update_of_ne (by omega : (2251 : ℕ) ≠ 2252), Function.update_of_ne (by omega : (2251 : ℕ) ≠ 2253),
    Function.update_of_ne (by omega : (2251 : ℕ) ≠ 2254), Function.update_of_ne (by omega : (2251 : ℕ) ≠ 2255),
    Function.update_of_ne (by omega : (2251 : ℕ) ≠ 2256), Function.update_of_ne (by omega : (2251 : ℕ) ≠ 2257),
    Function.update_of_ne (by omega : (2252 : ℕ) ≠ 2253), Function.update_of_ne (by omega : (2252 : ℕ) ≠ 2254),
    Function.update_of_ne (by omega : (2252 : ℕ) ≠ 2255), Function.update_of_ne (by omega : (2252 : ℕ) ≠ 2256),
    Function.update_of_ne (by omega : (2253 : ℕ) ≠ 2254), Function.update_of_ne (by omega : (2253 : ℕ) ≠ 2255),
    Function.update_of_ne (by omega : (2253 : ℕ) ≠ 2256), Function.update_of_ne (by omega : (2254 : ℕ) ≠ 2255),
    Function.update_of_ne (by omega : (2254 : ℕ) ≠ 2256), Function.update_of_ne (by omega : (2254 : ℕ) ≠ 2257),
    Function.update_of_ne (by omega : (2255 : ℕ) ≠ 2256), Function.update_of_ne (by omega : (2256 : ℕ) ≠ 2257),
    Function.update_of_ne (by omega : (2256 : ℕ) ≠ 2258), Function.update_of_ne (by omega : (2257 : ℕ) ≠ 2258)]
  constructor
  · intro H P η S hP hη hS p1 p2 p3 p4 p5 p6 p7
    exact H P η S hP hη hS ⟨⟨⟨⟨⟨⟨p1, p2⟩, p3⟩, p4⟩, p5⟩, p6⟩, p7⟩
  · intro H P η S hP hη hS ⟨⟨⟨⟨⟨⟨p1, p2⟩, p3⟩, p4⟩, p5⟩, p6⟩, p7⟩
    exact H P η S hP hη hS p1 p2 p3 p4 p5 p6 p7

private lemma r_isGoodEmbF (v : ℕ → M) {h ν ν' : ℕ}
    (hh : h < 1000 ∨ 2272 ≤ h) (hν : ν < 1000 ∨ 2272 ≤ ν) (hν' : ν' < 1000 ∨ 2272 ≤ ν') :
    Formula.Realize (isGoodEmbF h ν ν') v ↔ IsGoodEmb (v h) (v ν) (v ν') := by
  simp only [isGoodEmbF, IsGoodEmb, Formula.realize_inf, realize_ex,
    r_isOrdF (α := ν) _ (by omega), r_isOrdF (α := ν') _ (by omega),
    r_isVAtF (u := 2270) (α := ν) _ (Or.inr (by omega)) (by omega),
    r_isVAtF (u := 2271) (α := ν') _ (Or.inr (by omega)) (by omega),
    r_goodEmbBasicF (h := h) (u := 2270) (u' := 2271) _ (by omega) (Or.inr (by omega)) (Or.inr (by omega)),
    r_goodEmbFilterF (h := h) (u := 2270) _ (by omega) (Or.inr (by omega)),
    r_goodEmbSeqF (h := h) (u := 2270) _ (by omega) (Or.inr (by omega)),
    r_goodEmbThetaF (h := h) (u := 2270) _ (by omega) (Or.inr (by omega))]
  simp only [Function.update_self,
    Function.update_of_ne (by omega : h ≠ 2270), Function.update_of_ne (by omega : h ≠ 2271),
    Function.update_of_ne (by omega : ν ≠ 2270), Function.update_of_ne (by omega : ν ≠ 2271),
    Function.update_of_ne (by omega : ν' ≠ 2270), Function.update_of_ne (by omega : ν' ≠ 2271),
    Function.update_of_ne (by omega : (2270 : ℕ) ≠ 2271), and_assoc]

private lemma r_isGammaExtF (v : ℕ → M) {γ η : ℕ}
    (hγ : γ < 1000 ∨ 2279 ≤ γ) (hη : η < 1000 ∨ 2279 ≤ η) :
    Formula.Realize (isGammaExtF γ η) v ↔ IsGammaExt (v γ) (v η) := by
  simp only [isGammaExtF, IsGammaExt, Formula.realize_inf, realize_all, realize_ex,
    Formula.realize_imp, realize_mem,
    r_isOrdF (α := η) _ (by omega), r_isOrdF (α := 2275) _ (Or.inr (by omega)),
    r_isGoodEmbF (h := 2277) (ν := 2275) (ν' := 2276) _ (Or.inr (by omega)) (Or.inr (by omega)) (Or.inr (by omega)),
    r_pairIn (f := 2277) (a := γ) (b := γ) _ (by omega)
      ⟨by omega, by omega, by omega, by omega⟩ ⟨by omega, by omega, by omega⟩,
    r_pairIn (f := 2277) (a := η) (b := 2278) _ (by omega)
      ⟨by omega, by omega, by omega, by omega⟩ ⟨by omega, by omega, by omega⟩]
  simp only [Function.update_self,
    Function.update_of_ne (by omega : γ ≠ 2275), Function.update_of_ne (by omega : γ ≠ 2276),
    Function.update_of_ne (by omega : γ ≠ 2277),
    Function.update_of_ne (by omega : η ≠ 2275), Function.update_of_ne (by omega : η ≠ 2276),
    Function.update_of_ne (by omega : η ≠ 2277), Function.update_of_ne (by omega : η ≠ 2278),
    Function.update_of_ne (by omega : (2275 : ℕ) ≠ 2276), Function.update_of_ne (by omega : (2275 : ℕ) ≠ 2277),
    Function.update_of_ne (by omega : (2275 : ℕ) ≠ 2278), Function.update_of_ne (by omega : (2276 : ℕ) ≠ 2277),
    Function.update_of_ne (by omega : (2277 : ℕ) ≠ 2278), and_assoc]
  refine and_congr_right fun _ => and_congr_right fun _ => forall_congr' fun ν => ?_
  exact ⟨fun h a b => h ⟨a, b⟩, fun h ⟨a, b⟩ => h a b⟩

private lemma r_isExtSeqF (v : ℕ → M) {e γ θ : ℕ}
    (he : e < 1000) (hγ : γ < 1000) (hθ : θ < 1000) :
    Formula.Realize (isExtSeqF e γ θ) v ↔ IsExtSeq (v e) (v γ) (v θ) := by
  simp only [isExtSeqF, IsExtSeq, Formula.realize_inf, realize_ex, realize_all,
    Formula.realize_imp, Formula.realize_iff, Formula.realize_not, realize_mem, realize_eq,
    r_isOrdF (α := θ) _ (Or.inl (by omega)),
    r_isSucc (s := 2280) (z := θ) _ (by omega) (by omega),
    r_isPair (z := 2281) (a := 2282) (b := 2283) _ (by omega)
      ⟨by omega, by omega, by omega⟩ ⟨by omega, by omega⟩,
    r_isOrdF (α := 2283) _ (Or.inr (by omega)),
    r_isOrdF (α := 2284) _ (Or.inr (by omega)),
    r_pairIn (f := e) (a := 2282) (b := 2283) _ (by omega)
      ⟨by omega, by omega, by omega, by omega⟩ ⟨by omega, by omega, by omega⟩,
    r_pairIn (f := e) (a := 2282) (b := 2284) _ (by omega)
      ⟨by omega, by omega, by omega, by omega⟩ ⟨by omega, by omega, by omega⟩,
    r_isEmpty (x := 2285) _ (by omega),
    r_isSucc (s := 2283) (z := γ) _ (by omega) (by omega),
    r_pairIn (f := e) (a := 2285) (b := 2283) _ (by omega)
      ⟨by omega, by omega, by omega, by omega⟩ ⟨by omega, by omega, by omega⟩,
    r_isSucc (s := 2286) (z := 2282) _ (by omega) (by omega),
    r_pairIn (f := e) (a := 2286) (b := 2284) _ (by omega)
      ⟨by omega, by omega, by omega, by omega⟩ ⟨by omega, by omega, by omega⟩,
    r_isGoodEmbF (h := 2277) (ν := 2284) (ν' := 2276) _ (Or.inr (by omega)) (Or.inr (by omega)) (Or.inr (by omega)),
    r_isGoodEmbF (h := 2277) (ν := 2287) (ν' := 2276) _ (Or.inr (by omega)) (Or.inr (by omega)) (Or.inr (by omega)),
    r_pairIn (f := 2277) (a := γ) (b := γ) _ (by omega)
      ⟨by omega, by omega, by omega, by omega⟩ ⟨by omega, by omega, by omega⟩,
    r_pairIn (f := 2277) (a := 2283) (b := 2278) _ (by omega)
      ⟨by omega, by omega, by omega, by omega⟩ ⟨by omega, by omega, by omega⟩,
    r_isLimOrdF (η := 2288) _ (Or.inr (by omega)),
    r_pairIn (f := e) (a := 2288) (b := 2283) _ (by omega)
      ⟨by omega, by omega, by omega, by omega⟩ ⟨by omega, by omega, by omega⟩,
    r_pairIn (f := e) (a := 2290) (b := 2291) _ (by omega)
      ⟨by omega, by omega, by omega, by omega⟩ ⟨by omega, by omega, by omega⟩]
  simp only [Function.update_self,
    Function.update_of_ne (by omega : e ≠ 2280), Function.update_of_ne (by omega : e ≠ 2281),
    Function.update_of_ne (by omega : e ≠ 2282), Function.update_of_ne (by omega : e ≠ 2283),
    Function.update_of_ne (by omega : e ≠ 2284), Function.update_of_ne (by omega : e ≠ 2285),
    Function.update_of_ne (by omega : e ≠ 2286), Function.update_of_ne (by omega : e ≠ 2288),
    Function.update_of_ne (by omega : e ≠ 2289), Function.update_of_ne (by omega : e ≠ 2290),
    Function.update_of_ne (by omega : e ≠ 2291),
    Function.update_of_ne (by omega : γ ≠ 2276), Function.update_of_ne (by omega : γ ≠ 2277),
    Function.update_of_ne (by omega : γ ≠ 2280), Function.update_of_ne (by omega : γ ≠ 2282),
    Function.update_of_ne (by omega : γ ≠ 2283), Function.update_of_ne (by omega : γ ≠ 2284),
    Function.update_of_ne (by omega : γ ≠ 2285), Function.update_of_ne (by omega : γ ≠ 2286),
    Function.update_of_ne (by omega : γ ≠ 2287),
    Function.update_of_ne (by omega : θ ≠ 2280), Function.update_of_ne (by omega : θ ≠ 2282),
    Function.update_of_ne (by omega : θ ≠ 2283), Function.update_of_ne (by omega : θ ≠ 2284),
    Function.update_of_ne (by omega : θ ≠ 2286),
    Function.update_of_ne (by omega : (2280 : ℕ) ≠ 2281), Function.update_of_ne (by omega : (2280 : ℕ) ≠ 2282),
    Function.update_of_ne (by omega : (2280 : ℕ) ≠ 2283), Function.update_of_ne (by omega : (2280 : ℕ) ≠ 2288),
    Function.update_of_ne (by omega : (2281 : ℕ) ≠ 2282), Function.update_of_ne (by omega : (2281 : ℕ) ≠ 2283),
    Function.update_of_ne (by omega : (2282 : ℕ) ≠ 2283), Function.update_of_ne (by omega : (2282 : ℕ) ≠ 2284),
    Function.update_of_ne (by omega : (2282 : ℕ) ≠ 2286), Function.update_of_ne (by omega : (2283 : ℕ) ≠ 2284),
    Function.update_of_ne (by omega : (2283 : ℕ) ≠ 2287), Function.update_of_ne (by omega : (2283 : ℕ) ≠ 2276),
    Function.update_of_ne (by omega : (2283 : ℕ) ≠ 2277), Function.update_of_ne (by omega : (2283 : ℕ) ≠ 2278),
    Function.update_of_ne (by omega : (2284 : ℕ) ≠ 2287),
    Function.update_of_ne (by omega : (2284 : ℕ) ≠ 2276), Function.update_of_ne (by omega : (2284 : ℕ) ≠ 2277),
    Function.update_of_ne (by omega : (2284 : ℕ) ≠ 2278), Function.update_of_ne (by omega : (2285 : ℕ) ≠ 2283),
    Function.update_of_ne (by omega : (2286 : ℕ) ≠ 2283), Function.update_of_ne (by omega : (2286 : ℕ) ≠ 2284),
    Function.update_of_ne (by omega : (2287 : ℕ) ≠ 2276), Function.update_of_ne (by omega : (2287 : ℕ) ≠ 2277),
    Function.update_of_ne (by omega : (2287 : ℕ) ≠ 2278), Function.update_of_ne (by omega : (2276 : ℕ) ≠ 2277),
    Function.update_of_ne (by omega : (2277 : ℕ) ≠ 2278), Function.update_of_ne (by omega : (2288 : ℕ) ≠ 2283),
    Function.update_of_ne (by omega : (2288 : ℕ) ≠ 2289), Function.update_of_ne (by omega : (2288 : ℕ) ≠ 2290),
    Function.update_of_ne (by omega : (2288 : ℕ) ≠ 2291), Function.update_of_ne (by omega : (2289 : ℕ) ≠ 2290),
    Function.update_of_ne (by omega : (2289 : ℕ) ≠ 2291), Function.update_of_ne (by omega : (2290 : ℕ) ≠ 2291),
    Function.update_of_ne (by omega : (2283 : ℕ) ≠ 2289)]
  refine and_congr_right fun _ => exists_congr fun a => ?_
  constructor
  · rintro ⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩
    refine ⟨h1, h2, h3, fun ξ v₁ v₂ p1 p2 => h4 ξ v₁ v₂ ⟨p1, p2⟩,
      fun z sγ p1 p2 => h5 z sγ ⟨p1, p2⟩,
      fun ξ ξ' u w a1 a2 a3 a4 => ?_,
      fun lam u a1 a2 a3 z => by simpa [and_assoc] using h7 lam u ⟨⟨a1, a2⟩, a3⟩ z⟩
    obtain ⟨⟨⟨hwO, huv⟩, hno⟩, hmin⟩ := h6 ξ ξ' u w ⟨⟨⟨a1, a2⟩, a3⟩, a4⟩
    exact ⟨hwO, huv, by simpa [and_assoc] using hno,
      fun ν h1' h2' => by simpa [and_assoc] using hmin ν ⟨h1', h2'⟩⟩
  · rintro ⟨h1, h2, h3, h4, h5, h6, h7⟩
    refine ⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, fun ξ v₁ v₂ ⟨p1, p2⟩ => h4 ξ v₁ v₂ p1 p2⟩,
      fun z sγ ⟨p1, p2⟩ => h5 z sγ p1 p2⟩,
      fun ξ ξ' u w ⟨⟨⟨a1, a2⟩, a3⟩, a4⟩ => ?_⟩,
      fun lam u ⟨⟨a1, a2⟩, a3⟩ z => by simpa [and_assoc] using h7 lam u a1 a2 a3 z⟩
    obtain ⟨hwO, huv, hno, hmin⟩ := h6 ξ ξ' u w a1 a2 a3 a4
    exact ⟨⟨⟨hwO, huv⟩, by simpa [and_assoc] using hno⟩,
      fun ν ⟨h1', h2'⟩ => by simpa [and_assoc] using hmin ν h1' h2'⟩

/-! #### Basic `ZF(j)` axioms and set/ordinal utilities -/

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

/-- Exact replacement image `{w | ∃ u ∈ A, φ(u, w)}` for a `StepSafeJ` formula (`0` = input, `1` = output). -/
private lemma ax_repl_exactJ (φ : SFormulaJ) (hStep : StepSafeJ φ) (A : M) (v : ℕ → M)
    (hfun : ∀ u : M, MemZ u A →
      ∃ w : M, Formula.Realize φ (Function.update (Function.update v 0 u) 1 w) ∧
        ∀ w' : M, Formula.Realize φ (Function.update (Function.update v 0 u) 1 w') → w' = w) :
    ∃ B : M, ∀ w : M, MemZ w B ↔
      ∃ u : M, MemZ u A ∧ Formula.Realize φ (Function.update (Function.update v 0 u) 1 w) := by
  obtain ⟨B₀, hB₀⟩ := ax_collJ hM φ 0 1 (by omega) (by omega) (by omega)
    (bandJ_mono (by omega) hStep) A v (fun u hu => let ⟨w, hw, _⟩ := hfun u hu; ⟨w, hw⟩)
  let imgF : SFormulaJ := exJ 0 (memJ 0 100 ⊓ φ)
  have hSafeImg : SafeJ imgF :=
    bandJ_exJ (bandJ_inf (bandJ_memJ (Or.inl (by omega)) (Or.inl (by omega)))
      (bandJ_mono (by omega) hStep))
  let vA : ℕ → M := Function.update v 100 A
  obtain ⟨B, hB⟩ := ax_sepJ hM imgF 1 (by omega) hSafeImg B₀ vA
  have himg_r : ∀ w : M, Formula.Realize imgF (Function.update vA 1 w) ↔
      ∃ u : M, MemZ u A ∧ Formula.Realize φ (Function.update (Function.update v 0 u) 1 w) := fun w => by
    simp only [imgF, realize_exJ, Formula.realize_inf, realize_memJ]
    refine exists_congr fun u => ?_
    have h100 : Function.update (Function.update vA 1 w) 0 u 100 = A := by simp [vA]
    rw [Function.update_self, h100]
    refine and_congr_right fun _ => realize_congr_freeVar fun r hr => ?_
    have hbr := hStep r hr
    by_cases h1 : r = 1
    · subst h1; simp
    · by_cases h0 : r = 0
      · subst h0; simp [h1]
      · have hne100 : r ≠ 100 := by rcases hbr with h | h <;> omega
        simp [vA, h1, h0, hne100]
  refine ⟨B, fun w => ?_⟩
  rw [hB w, himg_r w]
  refine ⟨fun h => h.2, fun ⟨u, huA, hφ⟩ => ⟨?_, u, huA, hφ⟩⟩
  obtain ⟨w₀, hw₀B₀, hw₀φ⟩ := hB₀ u huA
  obtain ⟨w₁, _, huniq⟩ := hfun u huA
  have heq : w = w₀ := (huniq w hφ).trans (huniq w₀ hw₀φ).symm
  exact heq ▸ hw₀B₀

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

private lemma kpair_uniq {p₁ p₂ a b : M} (h1 : IsPairZ p₁ a b) (h2 : IsPairZ p₂ a b) : p₁ = p₂ :=
  ax_ext hM p₁ p₂ fun w => (h1 w).trans (h2 w).symm

/-- Graph set `{⟨u, w⟩ | u ∈ A ∧ φ(u, w)}` for a functional `StepSafeJ` formula (`0` = input, `1` = output). -/
private lemma ax_graphJ (φ : SFormulaJ) (hStep : StepSafeJ φ) (A : M) (v : ℕ → M)
    (hfun : ∀ u : M, MemZ u A →
      ∃ w : M, Formula.Realize φ (Function.update (Function.update v 0 u) 1 w) ∧
        ∀ w' : M, Formula.Realize φ (Function.update (Function.update v 0 u) 1 w') → w' = w) :
    ∃ G : M,
      (∀ p : M, MemZ p G ↔ ∃ u w : M, MemZ u A ∧ IsPairZ p u w ∧
        Formula.Realize φ (Function.update (Function.update v 0 u) 1 w)) ∧
      (∀ u w : M, PairInZ G u w ↔ MemZ u A ∧
        Formula.Realize φ (Function.update (Function.update v 0 u) 1 w)) := by
  let pairφ : SFormulaJ := exJ 1 (φ ⊓ incl.onBoundedFormula (isPair 101 0 1))
  have hSafeP : SafeJ pairφ :=
    bandJ_exJ (bandJ_inf (bandJ_mono (by omega) hStep)
      (bandJ_of_band (band_isPair (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega)))))
  have hpair_r : ∀ u p : M, Formula.Realize pairφ (Function.update (Function.update v 0 u) 101 p) ↔
      ∃ w : M, Formula.Realize φ (Function.update (Function.update v 0 u) 1 w) ∧ IsPairZ p u w := fun u p => by
    simp only [pairφ, realize_exJ, Formula.realize_inf, realize_onBoundedFormula_formula,
      r_isPair (z := 101) (a := 0) (b := 1) _ (by omega) ⟨by omega, by omega, by omega⟩ ⟨by omega, by omega⟩]
    refine exists_congr fun w => ?_
    simp only [Function.update_self, Function.update_of_ne (by omega : (101 : ℕ) ≠ 1),
      Function.update_of_ne (by omega : (0 : ℕ) ≠ 1), Function.update_of_ne (by omega : (0 : ℕ) ≠ 101)]
    refine and_congr_left fun _ => realize_congr_freeVar fun r hr => ?_
    have hbr := hStep r hr
    by_cases h1 : r = 1
    · subst h1; simp
    · by_cases h0 : r = 0
      · subst h0; simp [h1]
      · have hne101 : r ≠ 101 := by rcases hbr with h | h <;> omega
        simp [h1, h0, hne101]
  obtain ⟨G₀, hG₀⟩ := ax_collJ hM pairφ 0 101 (by omega) (by omega) (by omega) hSafeP A v (fun u hu => by
    obtain ⟨w, hw, _⟩ := hfun u hu
    obtain ⟨p, hp⟩ := exists_kpair hM u w
    exact ⟨p, (hpair_r u p).mpr ⟨w, hw, hp⟩⟩)
  let keepF : SFormulaJ := exJ 0 (memJ 0 100 ⊓ pairφ)
  have hSafeK : SafeJ keepF :=
    bandJ_exJ (bandJ_inf (bandJ_memJ (Or.inl (by omega)) (Or.inl (by omega))) hSafeP)
  let vA : ℕ → M := Function.update v 100 A
  obtain ⟨G, hG⟩ := ax_sepJ hM keepF 101 (by omega) hSafeK G₀ vA
  have hkeep_r : ∀ p : M, Formula.Realize keepF (Function.update vA 101 p) ↔
      ∃ u w : M, MemZ u A ∧ IsPairZ p u w ∧
        Formula.Realize φ (Function.update (Function.update v 0 u) 1 w) := fun p => by
    simp only [keepF, realize_exJ, Formula.realize_inf, realize_memJ]
    refine exists_congr fun u => ?_
    have h100 : Function.update (Function.update vA 101 p) 0 u 100 = A := by simp [vA]
    rw [Function.update_self, h100]
    have hcomm : Function.update (Function.update vA 101 p) 0 u =
        Function.update (Function.update vA 0 u) 101 p := Function.update_comm (by omega) _ _ _
    rw [hcomm]
    have hcongr : Formula.Realize pairφ (Function.update (Function.update vA 0 u) 101 p) ↔
        Formula.Realize pairφ (Function.update (Function.update v 0 u) 101 p) := by
      refine realize_congr_freeVar fun r hr => ?_
      have hne100 : r ≠ 100 := by
        obtain ⟨hr', hne1⟩ := mem_freeVarFinset_exJ hr
        rcases mem_freeVarFinset_inf hr' with h1 | h2
        · rcases hStep r h1 with h | h <;> omega
        · have h2' := mem_freeVarFinset_onBoundedFormula incl _ h2
          rcases band_isPair (B := 102) (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega)) r h2' with h | h
          · by_contra h100; subst h100
            have h100' : (100 : ℕ) ∈ (isPair 101 0 1).freeVarFinset := h2'
            have : False := by
              -- 100 is not among 101, 0, 1
              rcases mem_freeVarFinset_all h100' with ⟨ha, _⟩
              rcases mem_freeVarFinset_iff ha with hb | hc
              · rcases mem_freeVarFinset_mem hb with h | h <;> omega
              · rcases mem_freeVarFinset_sup hc with hd | he
                · rcases mem_freeVarFinset_all hd with ⟨hf, _⟩
                  rcases mem_freeVarFinset_iff hf with hg | hh
                  · rcases mem_freeVarFinset_mem hg with h | h <;> omega
                  · rcases mem_freeVarFinset_eq hh with h | h <;> omega
                · rcases mem_freeVarFinset_all he with ⟨hf, _⟩
                  rcases mem_freeVarFinset_iff hf with hg | hh
                  · rcases mem_freeVarFinset_mem hg with h | h <;> omega
                  · rcases mem_freeVarFinset_sup hh with hi | hj
                    · rcases mem_freeVarFinset_eq hi with h | h <;> omega
                    · rcases mem_freeVarFinset_eq hj with h | h <;> omega
            exact this
          · omega
      by_cases h101 : r = 101
      · subst h101; simp
      · by_cases h0 : r = 0
        · subst h0; simp [h101]
        · simp [vA, h101, h0, hne100]
    rw [hcongr, hpair_r u p]
    constructor
    · rintro ⟨huA, w, hφ, hp⟩; exact ⟨w, huA, hp, hφ⟩
    · rintro ⟨w, huA, hp, hφ⟩; exact ⟨huA, w, hφ, hp⟩
  have hG_mem : ∀ p : M, MemZ p G ↔ ∃ u w : M, MemZ u A ∧ IsPairZ p u w ∧
      Formula.Realize φ (Function.update (Function.update v 0 u) 1 w) := fun p => by
    rw [hG p, hkeep_r p]
    refine ⟨fun h => h.2, fun ⟨u, w, huA, hp, hφ⟩ => ⟨?_, u, w, huA, hp, hφ⟩⟩
    obtain ⟨p₀, hp₀G₀, hp₀r⟩ := hG₀ u huA
    obtain ⟨w₀, hw₀φ, hp₀⟩ := (hpair_r u p₀).mp hp₀r
    obtain ⟨w₁, _, huniq⟩ := hfun u huA
    have hweq : w = w₀ := (huniq w hφ).trans (huniq w₀ hw₀φ).symm
    have hpeq : p = p₀ := kpair_uniq hM (hweq ▸ hp) hp₀
    exact hpeq ▸ hp₀G₀
  refine ⟨G, hG_mem, fun u w => ?_⟩
  constructor
  · rintro ⟨p, hp, hpG⟩
    obtain ⟨u', w', hu'A, hp', hφ⟩ := (hG_mem p).mp hpG
    obtain ⟨rfl, rfl⟩ := kpair_inj hM hp hp'
    exact ⟨hu'A, hφ⟩
  · rintro ⟨huA, hφ⟩
    obtain ⟨p, hp⟩ := exists_kpair hM u w
    exact ⟨p, hp, (hG_mem p).mpr ⟨u, w, huA, hp, hφ⟩⟩

/-- Cartesian product `A × B` in pure `ZF`. -/
private lemma exists_cart (A B : M) :
    ∃ P : M, ∀ p : M, MemZ p P ↔ ∃ a b : M, MemZ a A ∧ MemZ b B ∧ IsPairZ p a b := by
  obtain ⟨U, hU⟩ := exists_bunion hM A B
  obtain ⟨P1, hP1⟩ := ax_pow hM U
  obtain ⟨P2, hP2⟩ := ax_pow hM P1
  let prodF : SFormulaJ := exJ 20 (exJ 21 (memJ 20 1 ⊓ memJ 21 2 ⊓ incl.onBoundedFormula (isPair 0 20 21)))
  have hSafe : SafeJ prodF :=
    bandJ_exJ (bandJ_exJ (bandJ_inf (bandJ_inf
      (bandJ_memJ (Or.inl (by omega)) (Or.inl (by omega)))
      (bandJ_memJ (Or.inl (by omega)) (Or.inl (by omega))))
      (bandJ_of_band (band_isPair (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega))))))
  let env : ℕ → M := Function.update (Function.update (fun _ => A) 1 A) 2 B
  obtain ⟨P, hP⟩ := ax_sepJ hM prodF 0 (by omega) hSafe P2 env
  refine ⟨P, fun p => ?_⟩
  rw [hP p]
  have hpr : Formula.Realize prodF (Function.update env 0 p) ↔
      ∃ a b : M, MemZ a A ∧ MemZ b B ∧ IsPairZ p a b := by
    simp only [prodF, realize_exJ, Formula.realize_inf, realize_memJ, realize_onBoundedFormula_formula,
      r_isPair (z := 0) (a := 20) (b := 21) _ (by omega) ⟨by omega, by omega, by omega⟩ ⟨by omega, by omega⟩, env]
    simp [and_assoc]
  rw [hpr]
  refine ⟨fun h => h.2, fun ⟨a, b, haA, hbB, hp⟩ => ⟨?_, a, b, haA, hbB, hp⟩⟩
  refine (hP2 p).mpr fun w hwp => (hP1 w).mpr fun z hzw => ?_
  rcases (hp w).mp hwp with hs | hd
  · rw [(hs z).mp hzw]; exact (hU a).mpr (Or.inl haA)
  · rcases (hd z).mp hzw with hza | hzb
    · rw [hza]; exact (hU a).mpr (Or.inl haA)
    · rw [hzb]; exact (hU b).mpr (Or.inr hbB)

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

private lemma ord_bunion {α β : M} (hα : IsOrdZ α) (hβ : IsOrdZ β) :
    ∃ γ : M, IsOrdZ γ ∧ (MemZ α γ ∨ α = γ) ∧ (MemZ β γ ∨ β = γ) := by
  rcases ord_trichotomy hM hα hβ with hlt | rfl | hgt
  · exact ⟨β, hβ, Or.inl hlt, Or.inr rfl⟩
  · exact ⟨α, hα, Or.inr rfl, Or.inr rfl⟩
  · exact ⟨α, hα, Or.inr rfl, Or.inl hgt⟩

private lemma omega_indJ {w : M} (hw : IsOmegaZ w) (φ : SFormulaJ) (x : ℕ) (hx : x < 500)
    (hSafe : SafeJ φ) (v : ℕ → M)
    (h0 : ∀ e : M, IsEmpZ e → Formula.Realize φ (Function.update v x e))
    (hstep : ∀ n s : M, MemZ n w → IsSuccZ s n →
      Formula.Realize φ (Function.update v x n) → Formula.Realize φ (Function.update v x s)) :
    ∀ n : M, MemZ n w → Formula.Realize φ (Function.update v x n) := by
  obtain ⟨B, hB⟩ := ax_sepJ hM φ x hx hSafe w v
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
    have h := omega_indJ hM hw (incl.onBoundedFormula (isOrdF 0)) 0 (by omega) hSafe (fun _ => w)
      (fun e he => by simpa [realize_onBoundedFormula_formula, r_isOrdF (α := 0) _ (Or.inl (by omega))] using ord_emp he)
      (fun n s _ hs ih => by
        have ihn : IsOrdZ n := by simpa [realize_onBoundedFormula_formula, r_isOrdF (α := 0) _ (Or.inl (by omega))] using ih
        simpa [realize_onBoundedFormula_formula, r_isOrdF (α := 0) _ (Or.inl (by omega))] using ord_succ ihn hs)
    intro n hnw
    simpa [realize_onBoundedFormula_formula, r_isOrdF (α := 0) _ (Or.inl (by omega))] using h n hnw
  have hsub : ∀ n : M, MemZ n w → SubZ n w := by
    have hSafe := bandJ_of_band (band_subset (B := 500) (x := 0) (y := 1) (Or.inl (by omega)) (Or.inl (by omega)))
    let vw : ℕ → M := Function.update (fun _ => w) 1 w
    have h := omega_indJ hM hw (incl.onBoundedFormula (subset 0 1)) 0 (by omega) hSafe vw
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

private lemma j_mem (x y : M) : MemZ x y ↔ MemZ (jApp x) (jApp y) := by
  have h := ax_elem hM (mem 0 1) (Function.update (fun _ => y) 0 x)
  simpa [realize_mem, Function.comp] using h

private lemma j_sub (x y : M) : SubZ x y ↔ SubZ (jApp x) (jApp y) := by
  have h := ax_elem hM (subset 0 1) (Function.update (fun _ => y) 0 x)
  simpa [r_subset (x := 0) (y := 1) _ (by omega) (by omega), Function.comp] using h

private lemma j_emp {e : M} (he : IsEmpZ e) : IsEmpZ (jApp e) := by
  have h := (ax_elem hM (isEmpty 0) (fun _ => e)).mp
  simpa [r_isEmpty (x := 0) _ (by omega), Function.comp] using
    h (by simpa [r_isEmpty (x := 0) _ (by omega)] using he)

private lemma j_succ {s a : M} (hs : IsSuccZ s a) : IsSuccZ (jApp s) (jApp a) := by
  have h := (ax_elem hM (isSucc 0 1) (Function.update (fun _ => a) 0 s)).mp
  simpa [r_isSucc (s := 0) (z := 1) _ (by omega) (by omega), Function.comp] using
    h (by simpa [r_isSucc (s := 0) (z := 1) _ (by omega) (by omega)] using hs)

private lemma j_pow {p x : M} (hp : IsPowZ p x) : IsPowZ (jApp p) (jApp x) := by
  have h := (ax_elem hM (isPowerset 0 1) (Function.update (fun _ => x) 0 p)).mp
  simpa [r_isPowerset (p := 0) (x := 1) _ (by omega) ⟨by omega, by omega⟩, Function.comp] using
    h (by simpa [r_isPowerset (p := 0) (x := 1) _ (by omega) ⟨by omega, by omega⟩] using hp)

private lemma j_ord (α : M) : IsOrdZ α ↔ IsOrdZ (jApp α) := by
  have h := ax_elem hM (isOrdF 0) (fun _ => α)
  simpa [r_isOrdF (α := 0) _ (Or.inl (by omega)), Function.comp] using h

private lemma j_pairIn (f a b : M) : PairInZ f a b ↔ PairInZ (jApp f) (jApp a) (jApp b) := by
  let v : ℕ → M := Function.update (Function.update (fun _ => b) 0 f) 1 a
  have h := ax_elem hM (pairIn 0 1 2) v
  simpa [v, r_pairIn (f := 0) (a := 1) (b := 2) _ (by omega)
    ⟨by omega, by omega, by omega, by omega⟩ ⟨by omega, by omega, by omega⟩, Function.comp] using h

private lemma j_fun (f A B : M) : IsFunZ f A B ↔ IsFunZ (jApp f) (jApp A) (jApp B) := by
  let v : ℕ → M := Function.update (Function.update (fun _ => B) 0 f) 1 A
  have h := ax_elem hM (isFunF 0 1 2) v
  have h1 := r_isFunF (M := M) v (f := 0) (A := 1) (B := 2) (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega))
  have h2 := r_isFunF (M := M) (jApp ∘ v) (f := 0) (A := 1) (B := 2) (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega))
  rw [h1, h2] at h
  simpa [v, Function.comp] using h

private lemma j_vat (u α : M) : IsVAtZ u α ↔ IsVAtZ (jApp u) (jApp α) := by
  let v : ℕ → M := Function.update (fun _ => α) 0 u
  have h := ax_elem hM (isVAtF 0 1) v
  have h1 := r_isVAtF (M := M) v (u := 0) (α := 1) (Or.inl (by omega)) (Or.inl (by omega))
  have h2 := r_isVAtF (M := M) (jApp ∘ v) (u := 0) (α := 1) (Or.inl (by omega)) (Or.inl (by omega))
  rw [h1, h2] at h
  simpa [v, Function.comp] using h

private lemma j_inj {x y : M} (h : jApp x = jApp y) : x = y := by
  have he := ax_elem hM (eq 0 1) (Function.update (fun _ => y) 0 x)
  exact he.mpr (by simpa [realize_eq, Function.comp] using h)

private lemma crit_limOrd {w κ : M} (hw : IsOmegaZ w) (hκ : IsCritPointJ κ) : IsLimOrdZ κ := by
  have hwκ : MemZ w κ := by
    have hfixes : ∀ n : M, MemZ n w → jApp n = n := by
      let fixF : SFormulaJ := Term.equal (jTerm 0) (Term.var 0)
      have hSafe : SafeJ fixF := bandJ_jEq (Or.inl (by omega)) (Or.inl (by omega))
      have h := omega_indJ hM hw fixF 0 (by omega) hSafe (fun _ => w)
        (fun e he => by simpa [fixF, Formula.realize_equal, realize_jTerm] using emp_uniq hM (j_emp hM he) he)
        (fun n s _ hs ih => by
          have hjn : jApp n = n := by simpa [fixF, Formula.realize_equal, realize_jTerm] using ih
          have hjeq : jApp s = s := succ_uniq hM (hjn ▸ j_succ hM hs) hs
          simpa [fixF, Formula.realize_equal, realize_jTerm] using hjeq)
      intro n hnw; simpa [fixF, Formula.realize_equal, realize_jTerm] using h n hnw
    rcases ord_trichotomy hM (omega_ord hM hw) hκ.1 with hlt | rfl | hgt
    · exact hlt
    · exfalso
      apply hκ.2.1
      have h0 : jApp w = w := by
        apply ax_ext hM (jApp w) w
        intro z
        have hjind : IsIndZ (jApp w) := by
          obtain ⟨e, he, hew⟩ := hw.1.1
          refine ⟨⟨jApp e, j_emp hM he, (j_mem hM e w).mp hew⟩, fun a ha => ?_⟩
          let hstepF : SFormula := all 20 (mem 20 0 ⟹ ex 21 (isSucc 21 20 ⊓ mem 21 0))
          have hreal : Formula.Realize hstepF (fun _ => w) := by
            simp only [hstepF, realize_all, realize_ex, Formula.realize_imp, Formula.realize_inf,
              realize_mem, r_isSucc (s := 21) (z := 20) _ (by omega) (by omega)]
            simpa using hw.1.2
          have hreal' := (ax_elem hM hstepF (fun _ => w)).mp hreal
          simp only [hstepF, realize_all, realize_ex, Formula.realize_imp, Formula.realize_inf,
            realize_mem, r_isSucc (s := 21) (z := 20) _ (by omega) (by omega)] at hreal'
          simpa using hreal' a ha
        have hsub1 : SubZ w (jApp w) := hw.2 (jApp w) hjind
        have hsub2 : SubZ (jApp w) w := by
          intro z hzw
          let hminF : SFormula := all 20 (isInductive 20 ⟹ subset 0 20)
          have hminW : Formula.Realize hminF (fun _ => w) := by
            simp only [hminF, realize_all, Formula.realize_imp,
              r_subset (x := 0) (y := 20) _ (by omega) (by omega)]
            intro u hu
            have huI : IsIndZ u := by
              simp only [isInductive, Formula.realize_inf, realize_ex, realize_all,
                Formula.realize_imp, realize_mem,
                r_isEmpty (x := 1003) _ (by omega),
                r_isSucc (s := 1005) (z := 1004) _ (by omega) (by omega)] at hu
              simpa [IsIndZ, Function.update_of_ne (by omega : (20 : ℕ) ≠ 1003),
                Function.update_of_ne (by omega : (20 : ℕ) ≠ 1004),
                Function.update_of_ne (by omega : (20 : ℕ) ≠ 1005),
                Function.update_of_ne (by omega : (1004 : ℕ) ≠ 1005)] using hu
            exact hw.2 u huI
          have hminJ := (ax_elem hM hminF (fun _ => w)).mp hminW
          simp only [hminF, realize_all, Formula.realize_imp,
            r_subset (x := 0) (y := 20) _ (by omega) (by omega)] at hminJ
          have hwI : Formula.Realize (isInductive 20) (Function.update (fun _ => jApp w) 20 w) := by
            simp only [isInductive, Formula.realize_inf, realize_ex, realize_all,
              Formula.realize_imp, realize_mem,
              r_isEmpty (x := 1003) _ (by omega),
              r_isSucc (s := 1005) (z := 1004) _ (by omega) (by omega)]
            simpa [IsIndZ, Function.update_of_ne (by omega : (20 : ℕ) ≠ 1003),
              Function.update_of_ne (by omega : (20 : ℕ) ≠ 1004),
              Function.update_of_ne (by omega : (20 : ℕ) ≠ 1005),
              Function.update_of_ne (by omega : (1004 : ℕ) ≠ 1005)] using hw.1
          exact hminJ w hwI z hzw
        exact ⟨hsub2 z, hsub1 z⟩
      exact h0
    · exact absurd (hfixes κ hgt) hκ.2.1
  refine ⟨hκ.1, ⟨w, hwκ⟩, fun τ hτκ => ?_⟩
  obtain ⟨s, hs⟩ := exists_succ hM τ
  rcases ord_succ_le_of_lt hM (ord_mem hκ.1 hτκ) hκ.1 hs hτκ with hlt | rfl
  · exact ⟨s, hs, hlt⟩
  · exact absurd (succ_uniq hM (hκ.2.2 τ hτκ ▸ j_succ hM hs) hs) hκ.2.1

/-! #### Von Neumann hierarchy `V_α` and rank-closure lemmas -/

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
        exact hmin δ ⟨hδγ, (hD_mem δ).mpr ⟨haOrd.1 γ hγa δ hδγ, u₁, u₂, hu₁, hu₂, hune⟩⟩
      exact ⟨δ, hδγ, u₂, hu₂, hueq ▸ hzu⟩
    · rintro ⟨δ, hδγ, u₂, hu₂, hzu⟩
      obtain ⟨u₁, hu₁⟩ := h1_d δ (haOrd.1 γ hγa δ hδγ)
      have hueq : u₁ = u₂ := by
        by_contra hune
        exact hmin δ ⟨hδγ, (hD_mem δ).mpr ⟨haOrd.1 γ hγa δ hδγ, u₁, u₂, hu₁, hu₂, hune⟩⟩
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
    exact hmin δ ⟨hδγ₀, (hB_mem δ).mpr ⟨haOrd.1 γ₀ hγ₀a δ hδγ₀, hδno⟩⟩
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

private lemma vat_ex {α : M} (hα : IsOrdZ α) : ∃ v : M, IsVAtZ v α := by
  obtain ⟨s, hs⟩ := vseq_ex hM hα
  have ⟨_, a, ha, _, hs_d, _, _⟩ := hs
  obtain ⟨v, hv⟩ := hs_d α ((ha α).mpr (Or.inr rfl))
  exact ⟨v, hα, s, hs, hv⟩

private lemma vat_uniq {v₁ v₂ α : M} (h1 : IsVAtZ v₁ α) (h2 : IsVAtZ v₂ α) : v₁ = v₂ := by
  obtain ⟨_, s₁, hs₁, hp₁⟩ := h1
  obtain ⟨_, s₂, hs₂, hp₂⟩ := h2
  exact vseq_agree hM hs₁ hs₂ hp₁ hp₂

private lemma vat_mem_iff {v α z : M} (hv : IsVAtZ v α) :
    MemZ z v ↔ ∃ δ : M, MemZ δ α ∧ ∃ u : M, IsVAtZ u δ ∧ SubZ z u := by
  obtain ⟨hαOrd, s, hs, hps⟩ := hv
  have ⟨_, a, ha, _, hs_d, _, hs_r⟩ := hs
  rw [hs_r α v ((ha α).mpr (Or.inr rfl)) hps z]
  constructor
  · rintro ⟨δ, hδα, u, hδu, hzu⟩
    obtain ⟨r, hr, hr_p⟩ := vseq_restrict hM hs ha ((ha δ).mpr (Or.inl hδα))
    obtain ⟨b, hb⟩ := exists_succ hM δ
    exact ⟨δ, hδα, u, ⟨ord_mem hαOrd hδα, r, hr, (hr_p δ u).mpr ⟨b, hb, (hb δ).mpr (Or.inr rfl), hδu⟩⟩, hzu⟩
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

private lemma vat_sub_mem_succ {α s u v z : M} (_hα : IsOrdZ α) (hs : IsSuccZ s α)
    (hu : IsVAtZ u α) (hv : IsVAtZ v s) (hzu : SubZ z u) : MemZ z v :=
  (vat_mem_iff hM hv).mpr ⟨α, (hs α).mpr (Or.inr rfl), u, hu, hzu⟩

private lemma vat_trans {α u : M} (hu : IsVAtZ u α) : IsTransZ u := by
  intro x hxu z hzx
  obtain ⟨δ, hδα, w, hw, hxw⟩ := (vat_mem_iff hM hu).mp hxu
  have hzw : MemZ z w := hxw z hzx
  obtain ⟨δ', hδ'δ, w', hw', hzw'⟩ := (vat_mem_iff hM hw).mp hzw
  exact (vat_mem_iff hM hu).mpr ⟨δ', hu.1.1 δ hδα δ' hδ'δ, w', hw', hzw'⟩

private lemma ord_sub_vat {α u : M} (hu : IsVAtZ u α) : SubZ α u := by
  obtain ⟨sα, hsα⟩ := exists_succ hM α
  have hsαOrd : IsOrdZ sα := ord_succ hu.1 hsα
  let badF : SFormulaJ := exJ 20 (incl.onBoundedFormula (isVAtF 20 0) ⊓ ∼(incl.onBoundedFormula (subset 0 20)))
  have hSafe : SafeJ badF :=
    bandJ_exJ (bandJ_inf (bandJ_of_band (band_isVAtF (Or.inl (by omega)) (Or.inl (by omega))))
      (bandJ_not (bandJ_of_band (band_subset (Or.inl (by omega)) (Or.inl (by omega))))))
  obtain ⟨B, hB⟩ := ax_sepJ hM badF 0 (by omega) hSafe sα (fun _ => sα)
  have hB_mem : ∀ β : M, MemZ β B ↔ MemZ β sα ∧ ∃ v : M, IsVAtZ v β ∧ ¬ SubZ β v := fun β => by
    rw [hB β]
    refine and_congr_right fun _ => ?_
    simp [badF, realize_exJ, Formula.realize_inf, Formula.realize_not, realize_onBoundedFormula_formula,
      r_isVAtF (u := 20) (α := 0) _ (Or.inl (by omega)) (Or.inl (by omega)),
      r_subset (x := 0) (y := 20) _ (by omega) (by omega)]
  by_contra hno
  obtain ⟨γ, hγB, hmin⟩ := ax_found hM B ⟨α, (hB_mem α).mpr ⟨(hsα α).mpr (Or.inr rfl), u, hu, hno⟩⟩
  obtain ⟨hγsα, v, hv, hvno⟩ := (hB_mem γ).mp hγB
  apply hvno
  intro δ hδγ
  have hδOrd : IsOrdZ δ := ord_mem hv.1 hδγ
  obtain ⟨w, hw⟩ := vat_ex hM hδOrd
  have hδw : SubZ δ w := by
    by_contra hδno
    exact hmin δ ⟨hδγ, (hB_mem δ).mpr ⟨hsαOrd.1 γ hγsα δ hδγ, w, hw, hδno⟩⟩
  exact (vat_mem_iff hM hv).mpr ⟨δ, hδγ, w, hw, hδw⟩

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

private lemma vat_bunion_mem {α s u v x y : M} (hα : IsOrdZ α) (hs : IsSuccZ s α)
    (hu : IsVAtZ u α) (hv : IsVAtZ v s) (hx : MemZ x u) (hy : MemZ y u) {d : M} (hd : IsDblZ d x y) :
    MemZ d v :=
  (vat_step hM hα hs hu hv d).mpr fun z hzd => by rcases (hd z).mp hzd with rfl | rfl <;> assumption

private lemma vat_sing_mem {α s u v x : M} (hα : IsOrdZ α) (hs : IsSuccZ s α)
    (hu : IsVAtZ u α) (hv : IsVAtZ v s) (hx : MemZ x u) {sg : M} (hsg : IsSingZ sg x) :
    MemZ sg v :=
  (vat_step hM hα hs hu hv sg).mpr fun z hzs => (hsg z).mp hzs ▸ hx

private lemma vat_kpair_mem {α s1 s2 u v1 v2 x y : M} (hα : IsOrdZ α) (hs1 : IsSuccZ s1 α)
    (hs2 : IsSuccZ s2 s1) (hu : IsVAtZ u α) (hv1 : IsVAtZ v1 s1) (hv2 : IsVAtZ v2 s2)
    (hx : MemZ x u) (hy : MemZ y u) {p : M} (hp : IsPairZ p x y) : MemZ p v2 := by
  refine (vat_step hM (ord_succ hα hs1) hs2 hv1 hv2 p).mpr fun w hwp => ?_
  rcases (hp w).mp hwp with hsg | hdbl
  · exact vat_sing_mem hM hα hs1 hu hv1 hx hsg
  · exact vat_bunion_mem hM hα hs1 hu hv1 hx hy hdbl

/-! ### Part 3: Prewellorder rank collapse, Lindenbaum number `θ(X)`, cofinality, and `η ⇀ η × η` -/

def IsStrictWF (A R : M) : Prop :=
  (∀ x : M, MemZ x A → ¬ PairInZ R x x) ∧
  (∀ x y z : M, MemZ x A → MemZ y A → MemZ z A → PairInZ R x y → PairInZ R y z → PairInZ R x z) ∧
  (∀ X : M, SubZ X A → (∃ x : M, MemZ x X) → ∃ m : M, MemZ m X ∧ ∀ y : M, MemZ y X → ¬ PairInZ R y m)

def IsPWO (A E : M) : Prop :=
  (∀ x y : M, MemZ x A → MemZ y A → PairInZ E x y ∨ PairInZ E y x) ∧
  (∀ x y z : M, MemZ x A → MemZ y A → MemZ z A → PairInZ E x y → PairInZ E y z → PairInZ E x z) ∧
  (∀ X : M, SubZ X A → (∃ x : M, MemZ x X) →
    ∃ m : M, MemZ m X ∧ ∀ y : M, MemZ y X → ¬ (PairInZ E y m ∧ ¬ PairInZ E m y))

private lemma goodCol_agree {A R f₁ f₂ : M} (hwf : IsStrictWF A R)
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
  obtain ⟨m, hmX, hmin⟩ := hwf.2.2 X (fun z hz => ((hXspec z).mp hz).1)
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

/-- Generic rank collapse for any strict transitive well-founded relation `(A, R)` in pure `ZF`. -/
private lemma strictWF_collapse {A R : M} (hwf : IsStrictWF A R) :
    ∃ f : M,
      (∀ x : M, MemZ x A → ∃ v : M, PairInZ f x v) ∧
      (∀ x v₁ v₂ : M, MemZ x A → PairInZ f x v₁ → PairInZ f x v₂ → v₁ = v₂) ∧
      (∀ x v : M, MemZ x A → PairInZ f x v →
        ∀ z : M, MemZ z v ↔ ∃ y : M, MemZ y A ∧ PairInZ R y x ∧ PairInZ f y z) := by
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
      r_isGoodColF (f := 20) (A := 2) (R := 3) _ (by omega) (by omega) (by omega),
      r_pairIn (f := 20) (a := 0) (b := 1) _ (by omega)
        ⟨by omega, by omega, by omega, by omega⟩ ⟨by omega, by omega, by omega⟩, vAR]
    simp
  have htot : ∀ x : M, MemZ x A → ∃ u : M, ∃ f : M, IsGoodCol f A R ∧ PairInZ f x u := by
    let badF : SFormulaJ := ∼(exJ 1 colValF)
    have hSafeBad : SafeJ badF := bandJ_not (bandJ_exJ (bandJ_mono (by omega) hStepCol))
    obtain ⟨X, hX⟩ := ax_sepJ hM badF 0 (by omega) hSafeBad A vAR
    have hXspec : ∀ x : M, MemZ x X ↔ MemZ x A ∧ ¬ ∃ u f : M, IsGoodCol f A R ∧ PairInZ f x u := fun x => by
      rw [hX x]
      refine and_congr_right fun _ => ?_
      simp only [badF, Formula.realize_not, realize_exJ]
      exact not_congr (exists_congr fun u => hcolVal x u)
    intro x hxA
    by_contra hno
    obtain ⟨m, hmX, hmin⟩ := hwf.2.2 X (fun z hz => ((hXspec z).mp hz).1)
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
      exact goodCol_agree hM hwf hf' hf y u' u hyA hf'yu' hfyu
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
    have hm_not_pred : ¬ MemZ m Pred := fun hmP => hwf.1 m hmA ((hPredSpec m).mp hmP).2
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
            exact (hPredSpec y).mpr ⟨hyA, hwf.2.1 y x' m hyA hx'A hmA hryx' ((hPredSpec x').mp hx'P).2⟩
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
              ⟨hyA, hwf.2.1 y x' m hyA hx'A hmA hryx' ((hPredSpec x').mp hx'P).2⟩
            exact ⟨y, hyA, hryx', (hg'_pair y z).mpr (Or.inl ((hg_pair y z).mpr ⟨hyP, (hcolVal y z).mpr ⟨f, hf, hfyz⟩⟩))⟩
          · rintro ⟨y, hyA, hryx', hgy⟩
            have hyP : MemZ y Pred := (hPredSpec y).mpr
              ⟨hyA, hwf.2.1 y x' m hyA hx'A hmA hryx' ((hPredSpec x').mp hx'P).2⟩
            have hgyg : PairInZ g y z := by
              rcases (hg'_pair y z).mp hgy with h | ⟨hym, _⟩
              · exact h
              · exact absurd (hym ▸ hyP) hm_not_pred
            obtain ⟨_, hyz⟩ := (hg_pair y z).mp hgyg
            obtain ⟨f', hf', hf'yz⟩ := (hcolVal y z).mp hyz
            obtain ⟨u, hfyu⟩ := hf.2.2.1 x' y hx'A hyA hryx' ⟨v, hfx'v⟩
            exact ⟨y, hyA, hryx', goodCol_agree hM hwf hf' hf y z u hyA hf'yz hfyu ▸ hfyu⟩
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
    exact goodCol_agree hM hwf hf' hf x u' u hxA hf'xu' hfxu
  obtain ⟨G, _, hG_pair⟩ := ax_graphJ hM colValF hStepCol A vAR hAUniq
  refine ⟨G, ?_, ?_, ?_⟩
  · intro x hxA
    obtain ⟨u, hu, _⟩ := hAUniq x hxA
    exact ⟨u, (hG_pair x u).mpr ⟨hxA, hu⟩⟩
  · intro x v₁ v₂ hxA h1 h2
    obtain ⟨_, _, huniq⟩ := hAUniq x hxA
    exact (huniq v₁ ((hG_pair x v₁).mp h1).2).trans (huniq v₂ ((hG_pair x v₂).mp h2).2).symm
  · intro x v hxA hxv z
    obtain ⟨f, hf, hfxv⟩ := (hcolVal x v).mp ((hG_pair x v).mp hxv).2
    rw [hf.2.2.2 x v hxA hfxv z]
    constructor
    · rintro ⟨y, hyA, hryx, hfyz⟩
      exact ⟨y, hyA, hryx, (hG_pair y z).mpr ⟨hyA, (hcolVal y z).mpr ⟨f, hf, hfyz⟩⟩⟩
    · rintro ⟨y, hyA, hryx, hgyz⟩
      obtain ⟨f', hf', hf'yz⟩ := (hcolVal y z).mp ((hG_pair y z).mp hgyz).2
      obtain ⟨u, hfyu⟩ := hf.2.2.1 x y hxA hyA hryx ⟨v, hfxv⟩
      exact ⟨y, hyA, hryx, goodCol_agree hM hwf hf' hf y z u hyA hf'yz hfyu ▸ hfyu⟩

/-- Every prewellordering `(A, E)` collapses onto a unique rank ordinal `α` via a unique rank surjection `r`. -/
private lemma pwo_rank_collapse {A E : M} (hpwo : IsPWO A E) :
    ∃ α r : M, IsOrdZ α ∧ IsFunZ r A α ∧
      (∀ ξ : M, MemZ ξ α → ∃ x : M, MemZ x A ∧ PairInZ r x ξ) ∧
      (∀ x y ξ ζ : M, MemZ x A → MemZ y A → PairInZ r x ξ → PairInZ r y ζ →
        (PairInZ E x y ↔ (MemZ ξ ζ ∨ ξ = ζ))) ∧
      (∀ x y ξ ζ : M, MemZ x A → MemZ y A → PairInZ r x ξ → PairInZ r y ζ →
        ((PairInZ E x y ∧ ¬ PairInZ E y x) ↔ MemZ ξ ζ)) := by
  obtain ⟨AA, hAA⟩ := exists_cart hM A A
  let strictF : SFormulaJ := exJ 20 (exJ 21
    (incl.onBoundedFormula (isPair 0 20 21) ⊓ incl.onBoundedFormula (pairIn 1 20 21) ⊓
      ∼(incl.onBoundedFormula (pairIn 1 21 20))))
  have hSafeS : SafeJ strictF :=
    bandJ_exJ (bandJ_exJ (bandJ_inf (bandJ_inf
      (bandJ_of_band (band_isPair (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega))))
      (bandJ_of_band (band_pairIn (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega)))))
      (bandJ_not (bandJ_of_band (band_pairIn (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega)))))))
  obtain ⟨R, hR⟩ := ax_sepJ hM strictF 0 (by omega) hSafeS AA (Function.update (fun _ => E) 1 E)
  have hR_pair : ∀ x y : M, MemZ x A → MemZ y A →
      (PairInZ R x y ↔ PairInZ E x y ∧ ¬ PairInZ E y x) := fun x y hxA hyA => by
    constructor
    · rintro ⟨p, hp, hpR⟩
      have hp' := ((hR p).mp hpR).2
      simp only [strictF, realize_exJ, Formula.realize_inf, Formula.realize_not,
        realize_onBoundedFormula_formula,
        r_isPair (z := 0) (a := 20) (b := 21) _ (by omega) ⟨by omega, by omega, by omega⟩ ⟨by omega, by omega⟩,
        r_pairIn (f := 1) (a := 20) (b := 21) _ (by omega)
          ⟨by omega, by omega, by omega, by omega⟩ ⟨by omega, by omega, by omega⟩,
        r_pairIn (f := 1) (a := 21) (b := 20) _ (by omega)
          ⟨by omega, by omega, by omega, by omega⟩ ⟨by omega, by omega, by omega⟩] at hp'
      obtain ⟨a, b, ⟨hpa, h1⟩, h2⟩ := hp'
      simp only [Function.update_self, Function.update_of_ne (by omega : (1 : ℕ) ≠ 0),
        Function.update_of_ne (by omega : (1 : ℕ) ≠ 20), Function.update_of_ne (by omega : (1 : ℕ) ≠ 21),
        Function.update_of_ne (by omega : (0 : ℕ) ≠ 20), Function.update_of_ne (by omega : (0 : ℕ) ≠ 21),
        Function.update_of_ne (by omega : (20 : ℕ) ≠ 21)] at hpa h1 h2
      obtain ⟨rfl, rfl⟩ := kpair_inj hM hp hpa
      exact ⟨h1, h2⟩
    · rintro ⟨h1, h2⟩
      obtain ⟨p, hp⟩ := exists_kpair hM x y
      refine ⟨p, hp, (hR p).mpr ⟨(hAA p).mpr ⟨x, y, hxA, hyA, hp⟩, ?_⟩⟩
      simp only [strictF, realize_exJ, Formula.realize_inf, Formula.realize_not,
        realize_onBoundedFormula_formula,
        r_isPair (z := 0) (a := 20) (b := 21) _ (by omega) ⟨by omega, by omega, by omega⟩ ⟨by omega, by omega⟩,
        r_pairIn (f := 1) (a := 20) (b := 21) _ (by omega)
          ⟨by omega, by omega, by omega, by omega⟩ ⟨by omega, by omega, by omega⟩,
        r_pairIn (f := 1) (a := 21) (b := 20) _ (by omega)
          ⟨by omega, by omega, by omega, by omega⟩ ⟨by omega, by omega, by omega⟩]
      exact ⟨x, y, ⟨by simpa using hp, by simpa using h1⟩, by simpa using h2⟩
  have hwf : IsStrictWF A R := by
    refine ⟨fun x hxA hxx => ((hR_pair x x hxA hxA).mp hxx).2 ((hR_pair x x hxA hxA).mp hxx).1,
      fun x y z hxA hyA hzA hxy hyz => ?_, fun X hsub hne => ?_⟩
    · obtain ⟨h1, h1'⟩ := (hR_pair x y hxA hyA).mp hxy
      obtain ⟨h2, h2'⟩ := (hR_pair y z hyA hzA).mp hyz
      refine (hR_pair x z hxA hzA).mpr ⟨hpwo.2.1 x y z hxA hyA hzA h1 h2, fun hzx => ?_⟩
      exact h2' (hpwo.2.1 z x y hzA hxA hyA hzx h1)
    · obtain ⟨m, hmX, hmin⟩ := hpwo.2.2 X hsub hne
      exact ⟨m, hmX, fun y hyX hry => hmin y hyX ((hR_pair y m (hsub y hyX) (hsub m hmX)).mp hry)⟩
  obtain ⟨r, hr_tot, hr_fun, hr_char⟩ := strictWF_collapse hM hwf
  -- Collect range `α := {r(x) | x ∈ A}`.
  let rValF : SFormulaJ := incl.onBoundedFormula (pairIn 2 0 1)
  have hStepR : StepSafeJ rValF :=
    bandJ_of_band (band_pairIn (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega)))
  let vR : ℕ → M := Function.update (fun _ => r) 2 r
  obtain ⟨α, hα⟩ := ax_repl_exactJ hM rValF hStepR A vR (fun x hxA => by
    obtain ⟨v, hv⟩ := hr_tot x hxA
    refine ⟨v, ?_, fun v' hv' => hr_fun x v' v hxA ?_ hv⟩
    · simpa [rValF, realize_onBoundedFormula_formula, vR,
        r_pairIn (f := 2) (a := 0) (b := 1) _ (by omega)
          ⟨by omega, by omega, by omega, by omega⟩ ⟨by omega, by omega, by omega⟩] using hv
    · simpa [rValF, realize_onBoundedFormula_formula, vR,
        r_pairIn (f := 2) (a := 0) (b := 1) _ (by omega)
          ⟨by omega, by omega, by omega, by omega⟩ ⟨by omega, by omega, by omega⟩] using hv')
  have hα_mem : ∀ ξ : M, MemZ ξ α ↔ ∃ x : M, MemZ x A ∧ PairInZ r x ξ := fun ξ => by
    rw [hα ξ]
    refine exists_congr fun x => and_congr_right fun _ => ?_
    simp [rValF, realize_onBoundedFormula_formula, vR,
      r_pairIn (f := 2) (a := 0) (b := 1) _ (by omega)
        ⟨by omega, by omega, by omega, by omega⟩ ⟨by omega, by omega, by omega⟩]
  have hval_trans : ∀ x v : M, MemZ x A → PairInZ r x v → IsTransZ v := by
    intro x v hxA hxv z hzv w hwz
    obtain ⟨y, hyA, hryx, hfyz⟩ := (hr_char x v hxA hxv z).mp hzv
    obtain ⟨u, huA, hruy, hfuw⟩ := (hr_char y z hyA hfyz w).mp hwz
    exact (hr_char x v hxA hxv w).mpr ⟨u, huA, hwf.2.1 u y x huA hyA hxA hruy hryx, hfuw⟩
  have hαOrd : IsOrdZ α := by
    refine ⟨fun ξ hξα z hzξ => ?_, fun ξ hξα => ?_⟩
    · obtain ⟨x, hxA, hrx⟩ := (hα_mem ξ).mp hξα
      obtain ⟨y, hyA, _, hfyz⟩ := (hr_char x ξ hxA hrx z).mp hzξ
      exact (hα_mem z).mpr ⟨y, hyA, hfyz⟩
    · obtain ⟨x, hxA, hrx⟩ := (hα_mem ξ).mp hξα
      exact hval_trans x ξ hxA hrx
  have heq_equiv : ∀ x y ξ ζ : M, MemZ x A → MemZ y A → PairInZ r x ξ → PairInZ r y ζ →
      PairInZ E x y → PairInZ E y x → ξ = ζ := by
    intro x y ξ ζ hxA hyA hrx hry hxy hyx
    apply ax_ext hM ξ ζ
    intro z
    rw [hr_char x ξ hxA hrx z, hr_char y ζ hyA hry z]
    refine exists_congr fun u => and_congr_right fun huA => and_congr_left fun _ => ?_
    rw [hR_pair u x huA hxA, hR_pair u y huA hyA]
    exact ⟨fun ⟨hux, hnxu⟩ => ⟨hpwo.2.1 u x y huA hxA hyA hux hxy, fun hyu => hnxu (hpwo.2.1 x y u hxA hyA huA hxy hyu)⟩,
      fun ⟨huy, hnyu⟩ => ⟨hpwo.2.1 u y x huA hyA hxA huy hyx, fun hxu => hnyu (hpwo.2.1 y x u hyA hxA huA hyx hxu)⟩⟩
  have hstrict : ∀ x y ξ ζ : M, MemZ x A → MemZ y A → PairInZ r x ξ → PairInZ r y ζ →
      ((PairInZ E x y ∧ ¬ PairInZ E y x) ↔ MemZ ξ ζ) := by
    intro x y ξ ζ hxA hyA hrx hry
    constructor
    · intro hlt
      exact (hr_char y ζ hyA hry ξ).mpr ⟨x, hxA, (hR_pair x y hxA hyA).mpr hlt, hrx⟩
    · intro hξζ
      rcases hpwo.1 x y hxA hyA with hxy | hyx
      · refine ⟨hxy, fun hyx => ?_⟩
        exact mem_irrefl hM ξ ((heq_equiv x y ξ ζ hxA hyA hrx hry hxy hyx) ▸ hξζ)
      · exfalso
        by_cases hxy : PairInZ E x y
        · exact mem_irrefl hM ξ ((heq_equiv x y ξ ζ hxA hyA hrx hry hxy hyx) ▸ hξζ)
        · have hζξ : MemZ ζ ξ := (hr_char x ξ hxA hrx ζ).mpr ⟨y, hyA, (hR_pair y x hyA hxA).mpr ⟨hyx, hxy⟩, hry⟩
          exact mem_asymm hM hξζ hζξ
  refine ⟨α, r, hαOrd, ⟨fun x hxA => let ⟨v, hv⟩ := hr_tot x hxA; ⟨v, (hα_mem v).mpr ⟨x, hxA, hv⟩, hv⟩, hr_fun⟩,
    fun ξ hξ => (hα_mem ξ).mp hξ, ?_, hstrict⟩
  intro x y ξ ζ hxA hyA hrx hry
  constructor
  · intro hxy
    by_cases hyx : PairInZ E y x
    · exact Or.inr (heq_equiv x y ξ ζ hxA hyA hrx hry hxy hyx)
    · exact Or.inl ((hstrict x y ξ ζ hxA hyA hrx hry).mp ⟨hxy, hyx⟩)
  · rintro (hξζ | rfl)
    · exact ((hstrict x y ξ ζ hxA hyA hrx hry).mpr hξζ).1
    · rcases hpwo.1 x y hxA hyA with hxy | hyx
      · exact hxy
      · by_contra hno
        exact mem_irrefl hM ξ ((hstrict y x ξ ξ hyA hxA hry hrx).mp ⟨hyx, hno⟩)

/-- Uniqueness of `(α, r)` in `IsRankFunZ r E X α`. -/
private lemma rankFun_uniq {r₁ r₂ E X α₁ α₂ : M}
    (h1 : IsRankFunZ r₁ E X α₁) (h2 : IsRankFunZ r₂ E X α₂) :
    α₁ = α₂ ∧ ∀ x ξ₁ ξ₂ : M, MemZ x X → PairInZ E x x → PairInZ r₁ x ξ₁ → PairInZ r₂ x ξ₂ → ξ₁ = ξ₂ := by
  have hagree : ∀ ξ : M, MemZ ξ α₁ → ∀ x ζ : M, MemZ x X → PairInZ E x x →
      PairInZ r₁ x ξ → PairInZ r₂ x ζ → ξ = ζ := by
    let badF : SFormulaJ := exJ 20 (exJ 21
      (memJ 20 1 ⊓ incl.onBoundedFormula (pairIn 2 20 20) ⊓
        incl.onBoundedFormula (pairIn 3 20 0) ⊓ incl.onBoundedFormula (pairIn 4 20 21) ⊓ ∼(eqJ 0 21)))
    have hSafe : SafeJ badF :=
      bandJ_exJ (bandJ_exJ (bandJ_inf (bandJ_inf (bandJ_inf (bandJ_inf
        (bandJ_memJ (Or.inl (by omega)) (Or.inl (by omega)))
        (bandJ_of_band (band_pairIn (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega)))))
        (bandJ_of_band (band_pairIn (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega)))))
        (bandJ_of_band (band_pairIn (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega)))))
        (bandJ_not (bandJ_eqJ (Or.inl (by omega)) (Or.inl (by omega))))))
    let env : ℕ → M := Function.update (Function.update (Function.update (Function.update (fun _ => X) 1 X) 2 E) 3 r₁) 4 r₂
    obtain ⟨B, hB⟩ := ax_sepJ hM badF 0 (by omega) hSafe α₁ env
    have hB_mem : ∀ ξ : M, MemZ ξ B ↔ MemZ ξ α₁ ∧
        ∃ x ζ : M, MemZ x X ∧ PairInZ E x x ∧ PairInZ r₁ x ξ ∧ PairInZ r₂ x ζ ∧ ξ ≠ ζ := fun ξ => by
      rw [hB ξ]
      refine and_congr_right fun _ => ?_
      simp only [badF, realize_exJ, Formula.realize_inf, Formula.realize_not, realize_memJ, realize_eqJ,
        realize_onBoundedFormula_formula,
        r_pairIn (f := 2) (a := 20) (b := 20) _ (by omega)
          ⟨by omega, by omega, by omega, by omega⟩ ⟨by omega, by omega, by omega⟩,
        r_pairIn (f := 3) (a := 20) (b := 0) _ (by omega)
          ⟨by omega, by omega, by omega, by omega⟩ ⟨by omega, by omega, by omega⟩,
        r_pairIn (f := 4) (a := 20) (b := 21) _ (by omega)
          ⟨by omega, by omega, by omega, by omega⟩ ⟨by omega, by omega, by omega⟩, env]
      simp [and_assoc]
    intro ξ₀ hξ₀ x₀ ζ₀ hx₀ hxe₀ hr1₀ hr2₀
    by_contra hne₀
    obtain ⟨ξ, hξB, hmin⟩ := ax_found hM B ⟨ξ₀, (hB_mem ξ₀).mpr ⟨hξ₀, x₀, ζ₀, hx₀, hxe₀, hr1₀, hr2₀, hne₀⟩⟩
    obtain ⟨hξα₁, x, ζ, hxX, hxe, hr1x, hr2x, hne⟩ := (hB_mem ξ).mp hξB
    apply hne
    apply ax_ext hM ξ ζ
    intro τ
    constructor
    · intro hτξ
      have hτα₁ : MemZ τ α₁ := h1.1.1 ξ hξα₁ τ hτξ
      obtain ⟨y, hyX, hye, hr1y⟩ := h1.2.2.2.1 τ hτα₁
      obtain ⟨τ', _, hr2y⟩ := h2.2.1 y hyX hye
      have hτeq : τ = τ' := by
        by_contra hne'
        exact hmin τ ⟨hτξ, (hB_mem τ).mpr ⟨hτα₁, y, τ', hyX, hye, hr1y, hr2y, hne'⟩⟩
      have hExy : PairInZ E y x := (h1.2.2.2.2 y x τ ξ hyX hye hxX hxe hr1y hr1x).mpr (Or.inl hτξ)
      have hnExy : ¬ PairInZ E x y := fun h => by
        rcases (h1.2.2.2.2 x y ξ τ hxX hxe hyX hye hr1x hr1y).mp h with h1' | rfl
        · exact mem_asymm hM hτξ h1'
        · exact mem_irrefl hM ξ hτξ
      rcases (h2.2.2.2.2 y x τ' ζ hyX hye hxX hxe hr2y hr2x).mp hExy with hlt | heq
      · exact hτeq ▸ hlt
      · exact absurd ((h2.2.2.2.2 x y ζ τ' hxX hxe hyX hye hr2x hr2y).mpr (Or.inr heq.symm)) hnExy
    · intro hτζ
      obtain ⟨ζ', hζ'α₂, hr2x'⟩ := h2.2.1 x hxX hxe
      have hζα₂ : MemZ ζ α₂ := h2.2.2.1 x ζ ζ' hxX hxe hr2x hr2x' ▸ hζ'α₂
      have hτα₂ : MemZ τ α₂ := h2.1.1 ζ hζα₂ τ hτζ
      obtain ⟨y, hyX, hye, hr2y⟩ := h2.2.2.2.1 τ hτα₂
      obtain ⟨τ', hτ'α₁, hr1y⟩ := h1.2.1 y hyX hye
      have hEyx : PairInZ E y x := (h2.2.2.2.2 y x τ ζ hyX hye hxX hxe hr2y hr2x).mpr (Or.inl hτζ)
      have hnExy : ¬ PairInZ E x y := fun h => by
        rcases (h2.2.2.2.2 x y ζ τ hxX hxe hyX hye hr2x hr2y).mp h with h1' | rfl
        · exact mem_asymm hM hτζ h1'
        · exact mem_irrefl hM ζ hτζ
      have hτ'ξ : MemZ τ' ξ := by
        rcases (h1.2.2.2.2 y x τ' ξ hyX hye hxX hxe hr1y hr1x).mp hEyx with hlt | heq
        · exact hlt
        · exact absurd ((h1.2.2.2.2 x y ξ τ' hxX hxe hyX hye hr1x hr1y).mpr (Or.inr heq.symm)) hnExy
      have hτ'eq : τ' = τ := by
        by_contra hne'
        exact hmin τ' ⟨hτ'ξ, (hB_mem τ').mpr ⟨hτ'α₁, y, τ, hyX, hye, hr1y, hr2y, hne'⟩⟩
      exact hτ'eq ▸ hτ'ξ
  refine ⟨ax_ext hM α₁ α₂ fun ξ => ?_, fun x ξ₁ ξ₂ hx hxe hr1 hr2 => ?_⟩
  · constructor
    · intro hξα₁
      obtain ⟨x, hxX, hxe, hr1x⟩ := h1.2.2.2.1 ξ hξα₁
      obtain ⟨ζ, hζα₂, hr2x⟩ := h2.2.1 x hxX hxe
      exact (hagree ξ hξα₁ x ζ hxX hxe hr1x hr2x) ▸ hζα₂
    · intro hξα₂
      obtain ⟨x, hxX, hxe, hr2x⟩ := h2.2.2.2.1 ξ hξα₂
      obtain ⟨ζ, hζα₁, hr1x⟩ := h1.2.1 x hxX hxe
      exact (hagree ζ hζα₁ x ξ hxX hxe hr1x hr2x).symm ▸ hζα₁
  · obtain ⟨ξ₁', hξ₁'α₁, hr1'⟩ := h1.2.1 x hx hxe
    have hξ₁α₁ : MemZ ξ₁ α₁ := h1.2.2.1 x ξ₁ ξ₁' hx hxe hr1 hr1' ▸ hξ₁'α₁
    exact hagree ξ₁ hξ₁α₁ x ξ₂ hx hxe hr1 hr2

/-- Lindenbaum number `θ(X)`: the least ordinal admitting no partial surjection from `X`. -/
def IsThetaZ (t X : M) : Prop :=
  IsOrdZ t ∧ (¬ ∃ q : M, IsPartSurjZ q X t) ∧ ∀ β : M, MemZ β t → ∃ q : M, IsPartSurjZ q X β

private lemma exists_theta (X : M) : ∃ t : M, IsThetaZ t X := by
  obtain ⟨XX, hXX⟩ := exists_cart hM X X
  obtain ⟨Γ, hΓ⟩ := ax_pow hM XX
  -- Separate `PWO_X = {E ∈ Γ | ∃ r α, IsRankFunZ r E X α}` and collect their unique `α`.
  let hasRkF : SFormulaJ := exJ 20 (exJ 21 (incl.onBoundedFormula (isRankFunF 20 0 1 21)))
  have hSafeRk : SafeJ hasRkF :=
    bandJ_exJ (bandJ_exJ (bandJ_of_band (band_isRankFunF (Or.inl (by omega)) (Or.inl (by omega))
      (Or.inl (by omega)) (Or.inl (by omega)))))
  obtain ⟨S, hS⟩ := ax_sepJ hM hasRkF 0 (by omega) hSafeRk Γ (Function.update (fun _ => X) 1 X)
  have hS_mem : ∀ E : M, MemZ E S ↔ MemZ E Γ ∧ ∃ r α : M, IsRankFunZ r E X α := fun E => by
    rw [hS E]
    refine and_congr_right fun _ => ?_
    simp [hasRkF, realize_exJ, realize_onBoundedFormula_formula,
      r_isRankFunF (r := 20) (E := 0) (X := 1) (α := 21) _ (by omega) (by omega) (by omega) (by omega)]
  let rkValF : SFormulaJ := exJ 20 (incl.onBoundedFormula (isRankFunF 20 0 2 1))
  have hStepRk : StepSafeJ rkValF :=
    bandJ_exJ (bandJ_of_band (band_isRankFunF (Or.inl (by omega)) (Or.inl (by omega))
      (Or.inl (by omega)) (Or.inl (by omega))))
  let vX : ℕ → M := Function.update (fun _ => X) 2 X
  have hrkVal : ∀ E α : M, Formula.Realize rkValF (Function.update (Function.update vX 0 E) 1 α) ↔
      ∃ r : M, IsRankFunZ r E X α := fun E α => by
    simp [rkValF, realize_exJ, realize_onBoundedFormula_formula, vX,
      r_isRankFunF (r := 20) (E := 0) (X := 2) (α := 1) _ (by omega) (by omega) (by omega) (by omega)]
  obtain ⟨t, ht⟩ := ax_repl_exactJ hM rkValF hStepRk S vX (fun E hES => by
    obtain ⟨_, r, α, hr⟩ := (hS_mem E).mp hES
    refine ⟨α, (hrkVal E α).mpr ⟨r, hr⟩, fun α' hα' => ?_⟩
    obtain ⟨r', hr'⟩ := (hrkVal E α').mp hα'
    exact (rankFun_uniq hM hr' hr).1)
  have ht_iff : ∀ α : M, MemZ α t ↔ IsOrdZ α ∧ ∃ q : M, IsPartSurjZ q X α := fun α => by
    rw [ht α]
    constructor
    · rintro ⟨E, _, hE⟩
      obtain ⟨r, hr⟩ := (hrkVal E α).mp hE
      -- Restrict `r` to `fld(E) = {x ∈ X | PairInZ E x x}` so it is a partial surjection `X ⇀ α`.
      let fldF : SFormulaJ := incl.onBoundedFormula (pairIn 1 0 0)
      have hSafeF : SafeJ fldF :=
        bandJ_of_band (band_pairIn (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega)))
      obtain ⟨Fld, hFld⟩ := ax_sepJ hM fldF 0 (by omega) hSafeF X (Function.update (fun _ => E) 1 E)
      have hFld_m : ∀ x : M, MemZ x Fld ↔ MemZ x X ∧ PairInZ E x x := fun x => by
        rw [hFld x]
        simp [fldF, realize_onBoundedFormula_formula,
          r_pairIn (f := 1) (a := 0) (b := 0) _ (by omega)
            ⟨by omega, by omega, by omega, by omega⟩ ⟨by omega, by omega, by omega⟩]
      let rF : SFormulaJ := incl.onBoundedFormula (pairIn 2 0 1)
      have hStepR : StepSafeJ rF :=
        bandJ_of_band (band_pairIn (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega)))
      obtain ⟨q, _, hq_p⟩ := ax_graphJ hM rF hStepR Fld (Function.update (fun _ => r) 2 r) (fun x hxF => by
        obtain ⟨hxX, hxe⟩ := (hFld_m x).mp hxF
        obtain ⟨ξ, _, hrx⟩ := hr.2.1 x hxX hxe
        refine ⟨ξ, ?_, fun ξ' hξ' => hr.2.2.1 x ξ' ξ hxX hxe ?_ hrx⟩
        · simpa [rF, realize_onBoundedFormula_formula,
            r_pairIn (f := 2) (a := 0) (b := 1) _ (by omega)
              ⟨by omega, by omega, by omega, by omega⟩ ⟨by omega, by omega, by omega⟩] using hrx
        · simpa [rF, realize_onBoundedFormula_formula,
            r_pairIn (f := 2) (a := 0) (b := 1) _ (by omega)
              ⟨by omega, by omega, by omega, by omega⟩ ⟨by omega, by omega, by omega⟩] using hξ')
      have hq_iff : ∀ x ξ : M, PairInZ q x ξ ↔ MemZ x X ∧ PairInZ E x x ∧ PairInZ r x ξ := fun x ξ => by
        rw [hq_p x ξ, hFld_m x]
        simp [rF, realize_onBoundedFormula_formula,
          r_pairIn (f := 2) (a := 0) (b := 1) _ (by omega)
            ⟨by omega, by omega, by omega, by omega⟩ ⟨by omega, by omega, by omega⟩, and_assoc]
      refine ⟨hr.1, q, fun x y₁ y₂ _ h1 h2 => ?_, fun ξ hξα => ?_⟩
      · obtain ⟨hxX, hxe, hr1⟩ := (hq_iff x y₁).mp h1
        obtain ⟨_, _, hr2⟩ := (hq_iff x y₂).mp h2
        exact hr.2.2.1 x y₁ y₂ hxX hxe hr1 hr2
      · obtain ⟨x, hxX, hxe, hrx⟩ := hr.2.2.2.1 ξ hξα
        exact ⟨x, hxX, (hq_iff x ξ).mpr ⟨hxX, hxe, hrx⟩⟩
    · rintro ⟨hαOrd, q, hq⟩
      -- Build the prewellorder `E = {⟨x, y⟩ ∈ X × X | ∃ ξ ζ ∈ α, q(x) = ξ ∧ q(y) = ζ ∧ ξ ≤ ζ}`.
      let eF : SFormulaJ := exJ 20 (exJ 21 (exJ 22 (exJ 23
        (incl.onBoundedFormula (isPair 0 20 21) ⊓
          memJ 22 1 ⊓ memJ 23 1 ⊓
          incl.onBoundedFormula (pairIn 2 20 22) ⊓
          incl.onBoundedFormula (pairIn 2 21 23) ⊓
          (memJ 22 23 ⊔ eqJ 22 23)))))
      have hSafeE : SafeJ eF :=
        bandJ_exJ (bandJ_exJ (bandJ_exJ (bandJ_exJ (bandJ_inf (bandJ_inf (bandJ_inf (bandJ_inf (bandJ_inf
          (bandJ_of_band (band_isPair (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega))))
          (bandJ_memJ (Or.inl (by omega)) (Or.inl (by omega))))
          (bandJ_memJ (Or.inl (by omega)) (Or.inl (by omega))))
          (bandJ_of_band (band_pairIn (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega)))))
          (bandJ_of_band (band_pairIn (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega)))))
          (bandJ_sup (bandJ_memJ (Or.inl (by omega)) (Or.inl (by omega)))
            (bandJ_eqJ (Or.inl (by omega)) (Or.inl (by omega))))))))
      let vE : ℕ → M := Function.update (Function.update (fun _ => α) 1 α) 2 q
      obtain ⟨E, hE⟩ := ax_sepJ hM eF 0 (by omega) hSafeE XX vE
      have hE_pair : ∀ x y : M, MemZ x X → MemZ y X →
          (PairInZ E x y ↔ ∃ ξ ζ : M, MemZ ξ α ∧ MemZ ζ α ∧ PairInZ q x ξ ∧ PairInZ q y ζ ∧ (MemZ ξ ζ ∨ ξ = ζ)) :=
        fun x y hxX hyX => by
        constructor
        · rintro ⟨p, hp, hpE⟩
          have hp' := ((hE p).mp hpE).2
          simp only [eF, realize_exJ, Formula.realize_inf, Formula.realize_sup, realize_memJ, realize_eqJ,
            realize_onBoundedFormula_formula,
            r_isPair (z := 0) (a := 20) (b := 21) _ (by omega) ⟨by omega, by omega, by omega⟩ ⟨by omega, by omega⟩,
            r_pairIn (f := 2) (a := 20) (b := 22) _ (by omega)
              ⟨by omega, by omega, by omega, by omega⟩ ⟨by omega, by omega, by omega⟩,
            r_pairIn (f := 2) (a := 21) (b := 23) _ (by omega)
              ⟨by omega, by omega, by omega, by omega⟩ ⟨by omega, by omega, by omega⟩, vE] at hp'
          obtain ⟨a, b, ξ, ζ, ⟨⟨⟨⟨⟨hpa, h1⟩, h2⟩, h3⟩, h4⟩, h5⟩⟩ := hp'
          simp only [Function.update_self,
            Function.update_of_ne (by omega : (0 : ℕ) ≠ 20), Function.update_of_ne (by omega : (0 : ℕ) ≠ 21),
            Function.update_of_ne (by omega : (0 : ℕ) ≠ 22), Function.update_of_ne (by omega : (0 : ℕ) ≠ 23),
            Function.update_of_ne (by omega : (1 : ℕ) ≠ 0), Function.update_of_ne (by omega : (1 : ℕ) ≠ 20),
            Function.update_of_ne (by omega : (1 : ℕ) ≠ 21), Function.update_of_ne (by omega : (1 : ℕ) ≠ 22),
            Function.update_of_ne (by omega : (1 : ℕ) ≠ 23), Function.update_of_ne (by omega : (2 : ℕ) ≠ 0),
            Function.update_of_ne (by omega : (2 : ℕ) ≠ 20),
            Function.update_of_ne (by omega : (2 : ℕ) ≠ 21), Function.update_of_ne (by omega : (2 : ℕ) ≠ 22),
            Function.update_of_ne (by omega : (2 : ℕ) ≠ 23), Function.update_of_ne (by omega : (20 : ℕ) ≠ 21),
            Function.update_of_ne (by omega : (20 : ℕ) ≠ 22), Function.update_of_ne (by omega : (20 : ℕ) ≠ 23),
            Function.update_of_ne (by omega : (21 : ℕ) ≠ 22), Function.update_of_ne (by omega : (21 : ℕ) ≠ 23),
            Function.update_of_ne (by omega : (22 : ℕ) ≠ 23)] at hpa h1 h2 h3 h4 h5
          obtain ⟨rfl, rfl⟩ := kpair_inj hM hp hpa
          exact ⟨ξ, ζ, h1, h2, h3, h4, h5⟩
        · rintro ⟨ξ, ζ, hξ, hζ, hqx, hqy, hle⟩
          obtain ⟨p, hp⟩ := exists_kpair hM x y
          refine ⟨p, hp, (hE p).mpr ⟨(hXX p).mpr ⟨x, y, hxX, hyX, hp⟩, ?_⟩⟩
          simp only [eF, realize_exJ, Formula.realize_inf, Formula.realize_sup, realize_memJ, realize_eqJ,
            realize_onBoundedFormula_formula,
            r_isPair (z := 0) (a := 20) (b := 21) _ (by omega) ⟨by omega, by omega, by omega⟩ ⟨by omega, by omega⟩,
            r_pairIn (f := 2) (a := 20) (b := 22) _ (by omega)
              ⟨by omega, by omega, by omega, by omega⟩ ⟨by omega, by omega, by omega⟩,
            r_pairIn (f := 2) (a := 21) (b := 23) _ (by omega)
              ⟨by omega, by omega, by omega, by omega⟩ ⟨by omega, by omega, by omega⟩, vE]
          exact ⟨x, y, ξ, ζ, ⟨⟨⟨⟨⟨by simpa using hp, by simpa using hξ⟩, by simpa using hζ⟩,
            by simpa using hqx⟩, by simpa using hqy⟩, by simpa using hle⟩⟩
      have hE_rk : IsRankFunZ q E X α := by
        refine ⟨hαOrd, fun x hxX hxe => ?_, fun x ξ₁ ξ₂ hxX _ p1 p2 => hq.1 x ξ₁ ξ₂ hxX p1 p2,
          fun ξ hξα => ?_, fun x y ξ ζ hxX hxe hyX hye hqx hqy => ?_⟩
        · obtain ⟨ξ, _, hξα, _, hqx, _, _⟩ := (hE_pair x x hxX hxX).mp hxe
          exact ⟨ξ, hξα, hqx⟩
        · obtain ⟨x, hxX, hqx⟩ := hq.2 ξ hξα
          exact ⟨x, hxX, (hE_pair x x hxX hxX).mpr ⟨ξ, ξ, hξα, hξα, hqx, hqx, Or.inr rfl⟩, hqx⟩
        · rw [hE_pair x y hxX hyX]
          constructor
          · rintro ⟨ξ', ζ', _, _, hqx', hqy', hle⟩
            rw [hq.1 x ξ' ξ hxX hqx' hqx, hq.1 y ζ' ζ hyX hqy' hqy] at hle
            exact hle
          · intro hle
            obtain ⟨ξ', _, hξ'α, _, hqx', _, _⟩ := (hE_pair x x hxX hxX).mp hxe
            obtain ⟨ζ', _, hζ'α, _, hqy', _, _⟩ := (hE_pair y y hyX hyX).mp hye
            exact ⟨ξ, ζ, hq.1 x ξ ξ' hxX hqx hqx' ▸ hξ'α, hq.1 y ζ ζ' hyX hqy hqy' ▸ hζ'α, hqx, hqy, hle⟩
      have hEΓ : MemZ E Γ := (hΓ E).mpr fun p hpE => ((hE p).mp hpE).1
      exact ⟨E, (hS_mem E).mpr ⟨hEΓ, q, α, hE_rk⟩, (hrkVal E α).mpr ⟨q, hE_rk⟩⟩
  have htOrd : IsOrdZ t := by
    refine ⟨fun α hαt β hβα => ?_, fun α hαt => ((ht_iff α).mp hαt).1.1⟩
    obtain ⟨hαOrd, q, hq⟩ := (ht_iff α).mp hαt
    exact (ht_iff β).mpr ⟨ord_mem hαOrd hβα, q, hq.1, fun ξ hξβ => hq.2 ξ (hαOrd.1 β hβα ξ hξβ)⟩
  refine ⟨t, htOrd, fun ⟨q, hq⟩ => ?_, fun β hβt => ((ht_iff β).mp hβt).2⟩
  exact mem_irrefl hM t ((ht_iff t).mpr ⟨htOrd, q, hq⟩)

private lemma theta_limOrd {w X t : M} (hw : IsOmegaZ w) (ht : IsThetaZ t X)
    (hinf : ∃ q : M, IsPartSurjZ q X w) : IsLimOrdZ t := by
  have hw_lt : MemZ w t := by
    rcases ord_trichotomy hM (omega_ord hM hw) ht.1 with hlt | rfl | hgt
    · exact hlt
    · exact absurd hinf ht.2.1
    · obtain ⟨q, hq⟩ := hinf
      exact absurd ⟨q, hq.1, fun ξ hξt => hq.2 ξ ((omega_ord hM hw).1 t hgt ξ hξt)⟩ ht.2.1
  refine ⟨ht.1, ⟨w, hw_lt⟩, fun β hβt => ?_⟩
  obtain ⟨sβ, hsβ⟩ := exists_succ hM β
  rcases ord_succ_le_of_lt hM (ord_mem ht.1 hβt) ht.1 hsβ hβt with hlt | hEq
  · exact ⟨sβ, hsβ, hlt⟩
  · exfalso
    -- Since `w ∈ t = succ β`, we have `w ≤ β`, so `β` is infinite; shift `β` to get a partial surjection `X ⇀ sβ`!
    obtain ⟨q, hq⟩ := ht.2.2 β hβt
    obtain ⟨e, he, hew⟩ := hw.1.1
    have hβOrd : IsOrdZ β := ord_mem ht.1 hβt
    have hw_le_β : SubZ w β := by
      rcases (hsβ w).mp (hEq ▸ hw_lt) with hlt | rfl
      · exact hβOrd.1 w hlt
      · exact fun _ h => h
    -- Shift map `sh : β → sβ`: `0 ↦ β`, `n + 1 ↦ n` for `n ∈ w`, `ξ ↦ ξ` for `ξ ∈ β \ w`.
    -- Wait: simpler! Map `sβ → β` injectively (`β ↦ 0`, `n ↦ n + 1` for `n ∈ w`, `ξ ↦ ξ` for `ξ ∉ w`), then compose `q` with its inverse!
    -- That is: `q'(x) = β` if `q(x) = 0`, `q'(x) = n` if `q(x) = succ n` (`n ∈ w`), `q'(x) = ξ` if `q(x) = ξ` (`ξ ∈ β \ w`).
    let shF : SFormulaJ :=
      (incl.onBoundedFormula (pairIn 2 0 3) ⊓ eqJ 1 4) ⊔
      exJ 20 (memJ 20 5 ⊓ incl.onBoundedFormula (isSucc 20 1) ⊓ memJ 1 5 ⊓
        incl.onBoundedFormula (pairIn 2 0 20)) ⊔
      (memJ 1 4 ⊓ ∼(memJ 1 5) ⊓ incl.onBoundedFormula (pairIn 2 0 1))
    have hStepSh : StepSafeJ shF :=
      bandJ_sup (bandJ_sup
        (bandJ_inf (bandJ_of_band (band_pairIn (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega))))
          (bandJ_eqJ (Or.inl (by omega)) (Or.inl (by omega))))
        (bandJ_exJ (bandJ_inf (bandJ_inf (bandJ_inf
          (bandJ_memJ (Or.inl (by omega)) (Or.inl (by omega)))
          (bandJ_of_band (band_isSucc (Or.inl (by omega)) (Or.inl (by omega)))))
          (bandJ_memJ (Or.inl (by omega)) (Or.inl (by omega))))
          (bandJ_of_band (band_pairIn (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega)))))))
        (bandJ_inf (bandJ_inf (bandJ_memJ (Or.inl (by omega)) (Or.inl (by omega)))
          (bandJ_not (bandJ_memJ (Or.inl (by omega)) (Or.inl (by omega)))))
          (bandJ_of_band (band_pairIn (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega)))))
    let vSh : ℕ → M := Function.update (Function.update (Function.update (Function.update (fun _ => q) 2 q) 3 e) 4 β) 5 w
    have hsh_r : ∀ x y : M, Formula.Realize shF (Function.update (Function.update vSh 0 x) 1 y) ↔
        (PairInZ q x e ∧ y = β) ∨
        (∃ s : M, MemZ s w ∧ IsSuccZ s y ∧ MemZ y w ∧ PairInZ q x s) ∨
        (MemZ y β ∧ ¬ MemZ y w ∧ PairInZ q x y) := fun x y => by
      simp only [shF, realize_exJ, Formula.realize_sup, Formula.realize_inf, Formula.realize_not,
        realize_memJ, realize_eqJ, realize_onBoundedFormula_formula,
        r_pairIn (f := 2) (a := 0) (b := 3) _ (by omega)
          ⟨by omega, by omega, by omega, by omega⟩ ⟨by omega, by omega, by omega⟩,
        r_isSucc (s := 20) (z := 1) _ (by omega) (by omega),
        r_pairIn (f := 2) (a := 0) (b := 20) _ (by omega)
          ⟨by omega, by omega, by omega, by omega⟩ ⟨by omega, by omega, by omega⟩,
        r_pairIn (f := 2) (a := 0) (b := 1) _ (by omega)
          ⟨by omega, by omega, by omega, by omega⟩ ⟨by omega, by omega, by omega⟩, vSh]
      simp [and_assoc, or_assoc]
    -- Domain of `q'` inside `X`: `Dom = {x ∈ X | ∃ y, shF(x, y)}`.
    let domF : SFormulaJ := exJ 1 shF
    have hSafeDom : SafeJ domF := bandJ_exJ (bandJ_mono (by omega) hStepSh)
    obtain ⟨Dom, hDom⟩ := ax_sepJ hM domF 0 (by omega) hSafeDom X vSh
    have hDom_m : ∀ x : M, MemZ x Dom ↔ MemZ x X ∧ ∃ y : M, Formula.Realize shF (Function.update (Function.update vSh 0 x) 1 y) := fun x => by
      rw [hDom x]; simp [domF, realize_exJ]
    have hsh_uniq : ∀ x y₁ y₂ : M, MemZ x X →
        Formula.Realize shF (Function.update (Function.update vSh 0 x) 1 y₁) →
        Formula.Realize shF (Function.update (Function.update vSh 0 x) 1 y₂) → y₁ = y₂ := by
      intro x y₁ y₂ hxX h1 h2
      rw [hsh_r] at h1 h2
      rcases h1 with ⟨hq1, rfl⟩ | ⟨s₁, hs₁w, hs₁, _, hq1⟩ | ⟨_, hy₁nw, hq1⟩
      · rcases h2 with ⟨_, rfl⟩ | ⟨s₂, _, hs₂, _, hq2⟩ | ⟨_, hy₂nw, hq2⟩
        · rfl
        · have heq := hq.1 x e s₂ hxX hq1 hq2
          exact absurd ((hs₂ y₂).mpr (Or.inr rfl)) (heq ▸ he y₂)
        · exact absurd (hq.1 x e y₂ hxX hq1 hq2 ▸ hew) hy₂nw
      · rcases h2 with ⟨hq2, rfl⟩ | ⟨s₂, _, hs₂, _, hq2⟩ | ⟨_, hy₂nw, hq2⟩
        · have heq := hq.1 x s₁ e hxX hq1 hq2
          exact absurd ((hs₁ y₁).mpr (Or.inr rfl)) (heq ▸ he y₁)
        · have hseq : s₁ = s₂ := hq.1 x s₁ s₂ hxX hq1 hq2
          subst hseq
          have h1o : IsOrdZ y₁ := ord_mem (omega_ord hM hw) (by assumption)
          have h2o : IsOrdZ y₂ := ord_mem (omega_ord hM hw) (by assumption)
          rcases ord_trichotomy hM h1o h2o with hlt | heq | hgt
          · have h2m : MemZ y₂ s₁ := (hs₂ y₂).mpr (Or.inr rfl)
            rcases (hs₁ y₂).mp h2m with hgt' | rfl
            · exact absurd hgt' (fun h => mem_asymm hM hlt h)
            · exact absurd hlt (mem_irrefl hM y₂)
          · exact heq
          · have h1m : MemZ y₁ s₁ := (hs₁ y₁).mpr (Or.inr rfl)
            rcases (hs₂ y₁).mp h1m with hlt' | rfl
            · exact absurd hlt' (fun h => mem_asymm hM hgt h)
            · exact absurd hgt (mem_irrefl hM y₁)
        · exact absurd (hq.1 x s₁ y₂ hxX hq1 hq2 ▸ hs₁w) hy₂nw
      · rcases h2 with ⟨hq2, rfl⟩ | ⟨s₂, hs₂w, _, _, hq2⟩ | ⟨_, _, hq2⟩
        · exact absurd (hq.1 x y₁ e hxX hq1 hq2 ▸ hew) hy₁nw
        · exact absurd (hq.1 x y₁ s₂ hxX hq1 hq2 ▸ hs₂w) hy₁nw
        · exact hq.1 x y₁ y₂ hxX hq1 hq2
    obtain ⟨q', _, hq'_p⟩ := ax_graphJ hM shF hStepSh Dom vSh (fun x hxD => by
      obtain ⟨hxX, y, hy⟩ := (hDom_m x).mp hxD
      exact ⟨y, hy, fun y' hy' => hsh_uniq x y' y hxX hy' hy⟩)
    apply ht.2.1
    refine ⟨q', fun x y₁ y₂ hxX h1 h2 => ?_, fun ξ hξt => ?_⟩
    · exact hsh_uniq x y₁ y₂ hxX ((hq'_p x y₁).mp h1).2 ((hq'_p x y₂).mp h2).2
    · rw [← hEq] at hξt
      rcases (hsβ ξ).mp hξt with hξβ | hξeq
      · by_cases hξw : MemZ ξ w
        · obtain ⟨sξ, hsξ, hsξw⟩ := hw.1.2 ξ hξw
          obtain ⟨x, hxX, hqx⟩ := hq.2 sξ (hw_le_β sξ hsξw)
          have hsh : Formula.Realize shF (Function.update (Function.update vSh 0 x) 1 ξ) :=
            (hsh_r x ξ).mpr (Or.inr (Or.inl ⟨sξ, hsξw, hsξ, hξw, hqx⟩))
          exact ⟨x, hxX, (hq'_p x ξ).mpr ⟨(hDom_m x).mpr ⟨hxX, ξ, hsh⟩, hsh⟩⟩
        · obtain ⟨x, hxX, hqx⟩ := hq.2 ξ hξβ
          have hsh : Formula.Realize shF (Function.update (Function.update vSh 0 x) 1 ξ) :=
            (hsh_r x ξ).mpr (Or.inr (Or.inr ⟨hξβ, hξw, hqx⟩))
          exact ⟨x, hxX, (hq'_p x ξ).mpr ⟨(hDom_m x).mpr ⟨hxX, ξ, hsh⟩, hsh⟩⟩
      · rw [hξeq]
        obtain ⟨x, hxX, hqx⟩ := hq.2 e (hw_le_β e hew)
        have hsh : Formula.Realize shF (Function.update (Function.update vSh 0 x) 1 β) :=
          (hsh_r x β).mpr (Or.inl ⟨hqx, rfl⟩)
        exact ⟨x, hxX, (hq'_p x β).mpr ⟨(hDom_m x).mpr ⟨hxX, β, hsh⟩, hsh⟩⟩

/-- Every limit ordinal `μ` has a cofinality `γ` which is an infinite regular cardinal (`IsRegularCardZ γ`),
witnessed by a nondecreasing unbounded function `f : γ → μ`. -/
private lemma exists_cf_reg {w μ : M} (hw : IsOmegaZ w) (hμ : IsLimOrdZ μ) :
    ∃ γ f : M, IsRegularCardZ γ ∧ IsFunZ f γ μ ∧
      (∀ ξ₁ ξ₂ y₁ y₂ : M, MemZ ξ₁ γ → MemZ ξ₂ γ → MemZ ξ₁ ξ₂ →
        PairInZ f ξ₁ y₁ → PairInZ f ξ₂ y₂ → MemZ y₁ y₂ ∨ y₁ = y₂) ∧
      (∀ β : M, MemZ β μ → ∃ ξ y : M, MemZ ξ γ ∧ PairInZ f ξ y ∧ MemZ β y) := by
  obtain ⟨sμ, hsμ⟩ := exists_succ hM μ
  have hsμOrd : IsOrdZ sμ := ord_succ hμ.1 hsμ
  -- Separate `U = {γ ∈ sμ | ∃ f, IsFunZ f γ μ ∧ f unbounded in μ}`.
  let unbF : SFormulaJ := exJ 20 (incl.onBoundedFormula (isFunF 20 0 1) ⊓
    allJ 21 (memJ 21 1 ⟹ exJ 22 (exJ 23 (memJ 22 0 ⊓ incl.onBoundedFormula (pairIn 20 22 23) ⊓ memJ 21 23))))
  have hSafeU : SafeJ unbF :=
    bandJ_exJ (bandJ_inf
      (bandJ_of_band (band_isFunF (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega))))
      (bandJ_allJ (bandJ_imp (bandJ_memJ (Or.inl (by omega)) (Or.inl (by omega)))
        (bandJ_exJ (bandJ_exJ (bandJ_inf (bandJ_inf (bandJ_memJ (Or.inl (by omega)) (Or.inl (by omega)))
          (bandJ_of_band (band_pairIn (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega)))))
          (bandJ_memJ (Or.inl (by omega)) (Or.inl (by omega)))))))))
  obtain ⟨U, hU⟩ := ax_sepJ hM unbF 0 (by omega) hSafeU sμ (Function.update (fun _ => μ) 1 μ)
  have hU_mem : ∀ γ : M, MemZ γ U ↔ MemZ γ sμ ∧
      ∃ f : M, IsFunZ f γ μ ∧ ∀ β : M, MemZ β μ → ∃ ξ y : M, MemZ ξ γ ∧ PairInZ f ξ y ∧ MemZ β y := fun γ => by
    rw [hU γ]
    refine and_congr_right fun _ => ?_
    simp only [unbF, realize_exJ, realize_allJ, Formula.realize_inf, Formula.realize_imp, realize_memJ,
      realize_onBoundedFormula_formula,
      r_isFunF (f := 20) (A := 0) (B := 1) _ (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega)),
      r_pairIn (f := 20) (a := 22) (b := 23) _ (by omega)
        ⟨by omega, by omega, by omega, by omega⟩ ⟨by omega, by omega, by omega⟩]
    simp [and_assoc]
  -- `μ ∈ U` via `id_μ`.
  have hμU : MemZ μ U := by
    let idF : SFormulaJ := eqJ 1 0
    have hStepId : StepSafeJ idF := bandJ_eqJ (Or.inl (by omega)) (Or.inl (by omega))
    obtain ⟨idμ, _, hid_p⟩ := ax_graphJ hM idF hStepId μ (fun _ => μ) (fun x _ =>
      ⟨x, by simp [idF, realize_eqJ], fun y hy => by simpa [idF, realize_eqJ] using hy⟩)
    refine (hU_mem μ).mpr ⟨(hsμ μ).mpr (Or.inr rfl), idμ, ⟨fun x hx => ⟨x, hx, (hid_p x x).mpr ⟨hx, by simp [idF, realize_eqJ]⟩⟩,
      fun x y₁ y₂ _ h1 h2 => by
        have e1 : y₁ = x := by simpa [idF, realize_eqJ] using ((hid_p x y₁).mp h1).2
        have e2 : y₂ = x := by simpa [idF, realize_eqJ] using ((hid_p x y₂).mp h2).2
        exact e1.trans e2.symm⟩, fun β hβμ => ?_⟩
    obtain ⟨sβ, hsβ, hsβμ⟩ := hμ.2.2 β hβμ
    exact ⟨sβ, sβ, hsβμ, (hid_p sβ sβ).mpr ⟨hsβμ, by simp [idF, realize_eqJ]⟩, (hsβ β).mpr (Or.inr rfl)⟩
  obtain ⟨γ, hγU, hmin⟩ := ax_found hM U ⟨μ, hμU⟩
  obtain ⟨hγsμ, f₀, hf₀_fun, hf₀_unb⟩ := (hU_mem γ).mp hγU
  have hγOrd : IsOrdZ γ := ord_mem hsμOrd hγsμ
  have hbd_below : ∀ α : M, MemZ α γ → ∀ g : M, IsFunZ g α μ →
      ∃ δ : M, MemZ δ μ ∧ ∀ ξ y : M, MemZ ξ α → PairInZ g ξ y → MemZ y δ := by
    intro α hαγ g hg_fun
    by_contra hno
    push Not at hno
    have hgunb : ∀ β : M, MemZ β μ → ∃ ξ y : M, MemZ ξ α ∧ PairInZ g ξ y ∧ MemZ β y := by
      intro β hβμ
      obtain ⟨sβ, hsβ, hsβμ⟩ := hμ.2.2 β hβμ
      obtain ⟨ξ, y, hξα, hgy, hnlt⟩ := hno sβ hsβμ
      obtain ⟨y', hy'μ, hgy'⟩ := hg_fun.1 ξ hξα
      have hyμ : MemZ y μ := hg_fun.2 ξ y y' hξα hgy hgy' ▸ hy'μ
      have hβy : MemZ β y := by
        rcases ord_trichotomy hM (ord_mem hμ.1 hyμ) (ord_mem hμ.1 hsβμ) with hlt | rfl | hgt
        · exact absurd hlt hnlt
        · exact (hsβ β).mpr (Or.inr rfl)
        · exact (ord_mem hμ.1 hyμ).1 sβ hgt β ((hsβ β).mpr (Or.inr rfl))
      exact ⟨ξ, y, hξα, hgy, hβy⟩
    exact hmin α ⟨hαγ, (hU_mem α).mpr ⟨hsμOrd.1 γ hγsμ α hαγ, g, hg_fun, hgunb⟩⟩
  -- Show `γ` is a limit ordinal (and infinite: `w ⊆ γ`).
  have hγLim : IsLimOrdZ γ := by
    rcases ord_zero_or_succ_or_lim hM hγOrd with hemp | ⟨τ, hτ⟩ | hlim
    · obtain ⟨β, hβμ⟩ := hμ.2.1
      obtain ⟨ξ, _, hξγ, _, _⟩ := hf₀_unb β hβμ
      exact absurd hξγ (hemp ξ)
    · have hτγ : MemZ τ γ := (hτ τ).mpr (Or.inr rfl)
      have hf_rest : IsFunZ f₀ τ μ :=
        ⟨fun x hx => hf₀_fun.1 x ((hτ x).mpr (Or.inl hx)), fun x y₁ y₂ hx => hf₀_fun.2 x y₁ y₂ ((hτ x).mpr (Or.inl hx))⟩
      obtain ⟨δ₁, hδ₁μ, hbd₁⟩ := hbd_below τ hτγ f₀ hf_rest
      obtain ⟨yτ, hyτμ, hyτ⟩ := hf₀_fun.1 τ hτγ
      have hmax : ∃ m : M, MemZ m μ ∧ (MemZ δ₁ m ∨ δ₁ = m) ∧ (MemZ yτ m ∨ yτ = m) := by
        rcases ord_trichotomy hM (ord_mem hμ.1 hδ₁μ) (ord_mem hμ.1 hyτμ) with hlt | rfl | hgt
        · exact ⟨yτ, hyτμ, Or.inl hlt, Or.inr rfl⟩
        · exact ⟨δ₁, hδ₁μ, Or.inr rfl, Or.inr rfl⟩
        · exact ⟨δ₁, hδ₁μ, Or.inr rfl, Or.inl hgt⟩
      obtain ⟨m0, hm0μ, h10, h20⟩ := hmax
      obtain ⟨sm0, hsm0, hsm0μ⟩ := hμ.2.2 m0 hm0μ
      obtain ⟨ξ, y, hξγ, hfy, hlt⟩ := hf₀_unb sm0 hsm0μ
      rcases (hτ ξ).mp hξγ with hξτ | hξeq
      · have hyδ : MemZ y δ₁ := hbd₁ ξ y hξτ hfy
        have hym : MemZ y m0 := by
          rcases h10 with h | rfl
          · exact (ord_mem hμ.1 hm0μ).1 δ₁ h y hyδ
          · exact hyδ
        exact absurd (ord_mem hμ.1 hsm0μ |>.1 m0 ((hsm0 m0).mpr (Or.inr rfl)) y hym) (fun h => mem_asymm hM hlt h)
      · rw [hξeq] at hfy
        rw [hf₀_fun.2 τ y yτ hτγ hfy hyτ] at hlt
        have hyτ_lt : MemZ yτ sm0 := by
          rcases h20 with h | rfl
          · exact (ord_mem hμ.1 hsm0μ).1 m0 ((hsm0 m0).mpr (Or.inr rfl)) yτ h
          · exact (hsm0 yτ).mpr (Or.inr rfl)
        exact absurd hyτ_lt (fun h => mem_asymm hM hlt h)
    · exact hlim
  have hw_sub_γ : SubZ w γ := by
    have hγInd : IsIndZ γ := by
      refine ⟨?_, hγLim.2.2⟩
      obtain ⟨e, he, _⟩ := hw.1.1
      obtain ⟨z, hzγ⟩ := hγLim.2.1
      rcases ord_trichotomy hM (ord_emp he) hγOrd with hlt | rfl | hgt
      · exact ⟨e, he, hlt⟩
      · exact absurd hzγ (he z)
      · exact absurd hgt (he γ)
    exact hw.2 γ hγInd
  -- Build nondecreasing `f(ξ) = ⋃_{τ ≤ ξ} f₀(τ) ∈ μ`!
  let supF : SFormulaJ := allJ 20 (memJ 20 1 ⇔
    exJ 21 (exJ 22 ((memJ 21 0 ⊔ eqJ 21 0) ⊓ incl.onBoundedFormula (pairIn 2 21 22) ⊓ memJ 20 22)))
  have hStepSup : StepSafeJ supF :=
    bandJ_allJ (bandJ_iff (bandJ_memJ (Or.inl (by omega)) (Or.inl (by omega)))
      (bandJ_exJ (bandJ_exJ (bandJ_inf (bandJ_inf
        (bandJ_sup (bandJ_memJ (Or.inl (by omega)) (Or.inl (by omega)))
          (bandJ_eqJ (Or.inl (by omega)) (Or.inl (by omega))))
        (bandJ_of_band (band_pairIn (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega)))))
        (bandJ_memJ (Or.inl (by omega)) (Or.inl (by omega)))))))
  let vSup : ℕ → M := Function.update (fun _ => f₀) 2 f₀
  have hsup_r : ∀ ξ v : M, Formula.Realize supF (Function.update (Function.update vSup 0 ξ) 1 v) ↔
      ∀ z : M, MemZ z v ↔ ∃ τ u : M, (MemZ τ ξ ∨ τ = ξ) ∧ PairInZ f₀ τ u ∧ MemZ z u := fun ξ v => by
    simp only [supF, realize_allJ, realize_exJ, Formula.realize_iff, Formula.realize_inf,
      Formula.realize_sup, realize_memJ, realize_eqJ, realize_onBoundedFormula_formula,
      r_pairIn (f := 2) (a := 21) (b := 22) _ (by omega)
        ⟨by omega, by omega, by omega, by omega⟩ ⟨by omega, by omega, by omega⟩, vSup]
    simp [and_assoc]
  have hsup_tot : ∀ ξ : M, MemZ ξ γ →
      ∃ v : M, MemZ v μ ∧ ∀ z : M, MemZ z v ↔ ∃ τ u : M, (MemZ τ ξ ∨ τ = ξ) ∧ PairInZ f₀ τ u ∧ MemZ z u := by
    intro ξ hξγ
    obtain ⟨sξ, hsξ, hsξγ⟩ := hγLim.2.2 ξ hξγ
    have hf_rest : IsFunZ f₀ sξ μ :=
      ⟨fun x hx => hf₀_fun.1 x (hγOrd.1 sξ hsξγ x hx), fun x y₁ y₂ hx => hf₀_fun.2 x y₁ y₂ (hγOrd.1 sξ hsξγ x hx)⟩
    obtain ⟨δ, hδμ, hbd⟩ := hbd_below sξ hsξγ f₀ hf_rest
    have hδOrd : IsOrdZ δ := ord_mem hμ.1 hδμ
    let vF : SFormulaJ := exJ 21 (exJ 22
      ((memJ 21 1 ⊔ eqJ 21 1) ⊓ incl.onBoundedFormula (pairIn 2 21 22) ⊓ memJ 0 22))
    have hSafeV : SafeJ vF :=
      bandJ_exJ (bandJ_exJ (bandJ_inf (bandJ_inf
        (bandJ_sup (bandJ_memJ (Or.inl (by omega)) (Or.inl (by omega)))
          (bandJ_eqJ (Or.inl (by omega)) (Or.inl (by omega))))
        (bandJ_of_band (band_pairIn (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega)))))
        (bandJ_memJ (Or.inl (by omega)) (Or.inl (by omega)))))
    let vEnv : ℕ → M := Function.update (Function.update (fun _ => ξ) 1 ξ) 2 f₀
    obtain ⟨v, hv⟩ := ax_sepJ hM vF 0 (by omega) hSafeV δ vEnv
    have hv_spec : ∀ z : M, MemZ z v ↔ ∃ τ u : M, (MemZ τ ξ ∨ τ = ξ) ∧ PairInZ f₀ τ u ∧ MemZ z u := fun z => by
      rw [hv z]
      have hvr : Formula.Realize vF (Function.update vEnv 0 z) ↔
          ∃ τ u : M, (MemZ τ ξ ∨ τ = ξ) ∧ PairInZ f₀ τ u ∧ MemZ z u := by
        simp only [vF, realize_exJ, Formula.realize_inf, Formula.realize_sup, realize_memJ, realize_eqJ,
          realize_onBoundedFormula_formula,
          r_pairIn (f := 2) (a := 21) (b := 22) _ (by omega)
            ⟨by omega, by omega, by omega, by omega⟩ ⟨by omega, by omega, by omega⟩, vEnv]
        simp [and_assoc]
      rw [hvr]
      refine ⟨fun h => h.2, fun ⟨τ, u, hτ, hτu, hzu⟩ => ⟨?_, τ, u, hτ, hτu, hzu⟩⟩
      exact hδOrd.1 u (hbd τ u ((hsξ τ).mpr hτ) hτu) z hzu
    have hvOrd : IsOrdZ v := by
      refine ⟨fun z hz x hxz => ?_, fun z hz => ?_⟩
      · obtain ⟨τ, u, hτ, hτu, hzu⟩ := (hv_spec z).mp hz
        have huOrd : IsOrdZ u := ord_mem hμ.1 (hμ.1.1 δ hδμ u (hbd τ u ((hsξ τ).mpr hτ) hτu))
        exact (hv_spec x).mpr ⟨τ, u, hτ, hτu, huOrd.1 z hzu x hxz⟩
      · obtain ⟨τ, u, hτ, hτu, hzu⟩ := (hv_spec z).mp hz
        have huOrd : IsOrdZ u := ord_mem hμ.1 (hμ.1.1 δ hδμ u (hbd τ u ((hsξ τ).mpr hτ) hτu))
        exact huOrd.2 z hzu
    have hvμ : MemZ v μ := by
      rcases ord_le_of_sub hM hvOrd hδOrd (fun z hz => ((hv z).mp hz).1) with hlt | rfl
      · exact hμ.1.1 δ hδμ v hlt
      · exact hδμ
    exact ⟨v, hvμ, hv_spec⟩
  obtain ⟨f, _, hf_p⟩ := ax_graphJ hM supF hStepSup γ vSup (fun ξ hξγ => by
    obtain ⟨v, _, hv⟩ := hsup_tot ξ hξγ
    exact ⟨v, (hsup_r ξ v).mpr hv, fun v' hv' => ax_ext hM v' v fun z => ((hsup_r ξ v').mp hv' z).trans (hv z).symm⟩)
  have hf_spec : ∀ ξ v : M, PairInZ f ξ v ↔ MemZ ξ γ ∧
      ∀ z : M, MemZ z v ↔ ∃ τ u : M, (MemZ τ ξ ∨ τ = ξ) ∧ PairInZ f₀ τ u ∧ MemZ z u := fun ξ v => by
    rw [hf_p ξ v, hsup_r ξ v]
  have hf_fun : IsFunZ f γ μ := by
    refine ⟨fun ξ hξγ => ?_, fun ξ v₁ v₂ _ h1 h2 => ?_⟩
    · obtain ⟨v, hvμ, hv⟩ := hsup_tot ξ hξγ
      exact ⟨v, hvμ, (hf_spec ξ v).mpr ⟨hξγ, hv⟩⟩
    · exact ax_ext hM v₁ v₂ fun z => (((hf_spec ξ v₁).mp h1).2 z).trans (((hf_spec ξ v₂).mp h2).2 z).symm
  have hf_mono : ∀ ξ₁ ξ₂ y₁ y₂ : M, MemZ ξ₁ γ → MemZ ξ₂ γ → MemZ ξ₁ ξ₂ →
      PairInZ f ξ₁ y₁ → PairInZ f ξ₂ y₂ → MemZ y₁ y₂ ∨ y₁ = y₂ := by
    intro ξ₁ ξ₂ y₁ y₂ hξ₁ hξ₂ hlt hy₁ hy₂
    obtain ⟨y₁', hy₁'μ, hy₁'⟩ := hf_fun.1 ξ₁ hξ₁
    obtain ⟨y₂', hy₂'μ, hy₂'⟩ := hf_fun.1 ξ₂ hξ₂
    have hy₁Ord : IsOrdZ y₁ := ord_mem hμ.1 (hf_fun.2 ξ₁ y₁ y₁' hξ₁ hy₁ hy₁' ▸ hy₁'μ)
    have hy₂Ord : IsOrdZ y₂ := ord_mem hμ.1 (hf_fun.2 ξ₂ y₂ y₂' hξ₂ hy₂ hy₂' ▸ hy₂'μ)
    refine ord_le_of_sub hM hy₁Ord hy₂Ord fun z hzy₁ => ?_
    obtain ⟨τ, u, hτ, hτu, hzu⟩ := ((hf_spec ξ₁ y₁).mp hy₁).2 z |>.mp hzy₁
    refine ((hf_spec ξ₂ y₂).mp hy₂).2 z |>.mpr ⟨τ, u, ?_, hτu, hzu⟩
    rcases hτ with h1 | rfl
    · exact Or.inl ((ord_mem hγOrd hξ₂).1 ξ₁ hlt τ h1)
    · exact Or.inl hlt
  have hf_unb : ∀ β : M, MemZ β μ → ∃ ξ y : M, MemZ ξ γ ∧ PairInZ f ξ y ∧ MemZ β y := by
    intro β hβμ
    obtain ⟨ξ, u, hξγ, hfu, hβu⟩ := hf₀_unb β hβμ
    obtain ⟨y, _, hfy⟩ := hf_fun.1 ξ hξγ
    exact ⟨ξ, y, hξγ, hfy, ((hf_spec ξ y).mp hfy).2 β |>.mpr ⟨ξ, u, Or.inr rfl, hfu, hβu⟩⟩
  -- Prove `IsCardZ γ` and `∀ α ∈ γ, HasCfGtZ γ α`.
  have hγCard : IsCardZ γ := by
    refine ⟨hγOrd, fun α hαγ ⟨i, hi_fun, hi_inj⟩ => ?_⟩
    -- Build `g : α → μ` by `g(ζ) = f₀(ξ)` if `i(ξ) = ζ`, else `0`.
    obtain ⟨e0, he0, _⟩ := hw.1.1
    have he0μ : MemZ e0 μ := by
      obtain ⟨z, hzμ⟩ := hμ.2.1
      rcases ord_trichotomy hM (ord_emp he0) hμ.1 with hlt | rfl | hgt
      · exact hlt
      · exact absurd hzμ (he0 z)
      · exact absurd hgt (he0 μ)
    let gF : SFormulaJ :=
      exJ 20 (memJ 20 2 ⊓ incl.onBoundedFormula (pairIn 3 20 0) ⊓ incl.onBoundedFormula (pairIn 4 20 1)) ⊔
      (∼(exJ 20 (memJ 20 2 ⊓ incl.onBoundedFormula (pairIn 3 20 0))) ⊓ eqJ 1 5)
    have hStepG : StepSafeJ gF :=
      bandJ_sup
        (bandJ_exJ (bandJ_inf (bandJ_inf (bandJ_memJ (Or.inl (by omega)) (Or.inl (by omega)))
          (bandJ_of_band (band_pairIn (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega)))))
          (bandJ_of_band (band_pairIn (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega))))))
        (bandJ_inf (bandJ_not (bandJ_exJ (bandJ_inf (bandJ_memJ (Or.inl (by omega)) (Or.inl (by omega)))
          (bandJ_of_band (band_pairIn (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega)))))))
          (bandJ_eqJ (Or.inl (by omega)) (Or.inl (by omega))))
    let vG : ℕ → M := Function.update (Function.update (Function.update (Function.update (fun _ => γ) 2 γ) 3 i) 4 f₀) 5 e0
    have hg_r : ∀ ζ y : M, Formula.Realize gF (Function.update (Function.update vG 0 ζ) 1 y) ↔
        (∃ ξ : M, MemZ ξ γ ∧ PairInZ i ξ ζ ∧ PairInZ f₀ ξ y) ∨
        ((¬ ∃ ξ : M, MemZ ξ γ ∧ PairInZ i ξ ζ) ∧ y = e0) := fun ζ y => by
      simp only [gF, realize_exJ, Formula.realize_sup, Formula.realize_inf, Formula.realize_not,
        realize_memJ, realize_eqJ, realize_onBoundedFormula_formula,
        r_pairIn (f := 3) (a := 20) (b := 0) _ (by omega)
          ⟨by omega, by omega, by omega, by omega⟩ ⟨by omega, by omega, by omega⟩,
        r_pairIn (f := 4) (a := 20) (b := 1) _ (by omega)
          ⟨by omega, by omega, by omega, by omega⟩ ⟨by omega, by omega, by omega⟩, vG]
      simp [and_assoc]
    obtain ⟨g, _, hg_p⟩ := ax_graphJ hM gF hStepG α vG (fun ζ _ => by
      by_cases hex : ∃ ξ : M, MemZ ξ γ ∧ PairInZ i ξ ζ
      · obtain ⟨ξ, hξγ, hiξ⟩ := hex
        obtain ⟨y, _, hfy⟩ := hf₀_fun.1 ξ hξγ
        refine ⟨y, (hg_r ζ y).mpr (Or.inl ⟨ξ, hξγ, hiξ, hfy⟩), fun y' hy' => ?_⟩
        rcases (hg_r ζ y').mp hy' with ⟨ξ', hξ'γ, hiξ', hfy'⟩ | ⟨hno, _⟩
        · have hξeq : ξ' = ξ := hi_inj ξ' ξ ζ hξ'γ hξγ hiξ' hiξ
          exact hf₀_fun.2 ξ y' y hξγ (hξeq ▸ hfy') hfy
        · exact absurd ⟨ξ, hξγ, hiξ⟩ hno
      · refine ⟨e0, (hg_r ζ e0).mpr (Or.inr ⟨hex, rfl⟩), fun y' hy' => ?_⟩
        rcases (hg_r ζ y').mp hy' with ⟨ξ', hξ'γ, hiξ', _⟩ | ⟨_, rfl⟩
        · exact absurd ⟨ξ', hξ'γ, hiξ'⟩ hex
        · rfl)
    have hg_fun : IsFunZ g α μ := by
      refine ⟨fun ζ hζα => ?_, fun ζ y₁ y₂ hζα h1 h2 => ?_⟩
      · by_cases hex : ∃ ξ : M, MemZ ξ γ ∧ PairInZ i ξ ζ
        · obtain ⟨ξ, hξγ, hiξ⟩ := hex
          obtain ⟨y, hyμ, hfy⟩ := hf₀_fun.1 ξ hξγ
          exact ⟨y, hyμ, (hg_p ζ y).mpr ⟨hζα, (hg_r ζ y).mpr (Or.inl ⟨ξ, hξγ, hiξ, hfy⟩)⟩⟩
        · exact ⟨e0, he0μ, (hg_p ζ e0).mpr ⟨hζα, (hg_r ζ e0).mpr (Or.inr ⟨hex, rfl⟩)⟩⟩
      · rcases (hg_r ζ y₁).mp ((hg_p ζ y₁).mp h1).2 with ⟨ξ₁, hξ₁, hi₁, hf₁⟩ | ⟨hno₁, rfl⟩
        · rcases (hg_r ζ y₂).mp ((hg_p ζ y₂).mp h2).2 with ⟨ξ₂, hξ₂, hi₂, hf₂⟩ | ⟨hno₂, _⟩
          · exact hf₀_fun.2 ξ₁ y₁ y₂ hξ₁ hf₁ (hi_inj ξ₂ ξ₁ ζ hξ₂ hξ₁ hi₂ hi₁ ▸ hf₂)
          · exact absurd ⟨ξ₁, hξ₁, hi₁⟩ hno₂
        · rcases (hg_r ζ y₂).mp ((hg_p ζ y₂).mp h2).2 with ⟨ξ₂, hξ₂, hi₂, _⟩ | ⟨_, rfl⟩
          · exact absurd ⟨ξ₂, hξ₂, hi₂⟩ hno₁
          · rfl
    obtain ⟨δ, hδμ, hbd⟩ := hbd_below α hαγ g hg_fun
    obtain ⟨ξ, y, hξγ, hfy, hδy⟩ := hf₀_unb δ hδμ
    obtain ⟨ζ, hζα, hiξ⟩ := hi_fun.1 ξ hξγ
    have hgy : PairInZ g ζ y := (hg_p ζ y).mpr ⟨hζα, (hg_r ζ y).mpr (Or.inl ⟨ξ, hξγ, hiξ, hfy⟩)⟩
    exact mem_asymm hM hδy (hbd ζ y hζα hgy)
  have hγReg : ∀ α : M, MemZ α γ → HasCfGtZ γ α := by
    intro α hαγ h hh_fun
    -- Compose `f ∘ h : α → μ`, bounded by `δ ∈ μ` via `hbd_below`.
    let compF : SFormulaJ := exJ 20 (memJ 20 2 ⊓ incl.onBoundedFormula (pairIn 3 0 20) ⊓ incl.onBoundedFormula (pairIn 4 20 1))
    have hStepC : StepSafeJ compF :=
      bandJ_exJ (bandJ_inf (bandJ_inf (bandJ_memJ (Or.inl (by omega)) (Or.inl (by omega)))
        (bandJ_of_band (band_pairIn (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega)))))
        (bandJ_of_band (band_pairIn (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega)))))
    let vC : ℕ → M := Function.update (Function.update (Function.update (fun _ => γ) 2 γ) 3 h) 4 f
    have hcomp_r : ∀ ξ y : M, Formula.Realize compF (Function.update (Function.update vC 0 ξ) 1 y) ↔
        ∃ τ : M, MemZ τ γ ∧ PairInZ h ξ τ ∧ PairInZ f τ y := fun ξ y => by
      simp only [compF, realize_exJ, Formula.realize_inf, realize_memJ, realize_onBoundedFormula_formula,
        r_pairIn (f := 3) (a := 0) (b := 20) _ (by omega)
          ⟨by omega, by omega, by omega, by omega⟩ ⟨by omega, by omega, by omega⟩,
        r_pairIn (f := 4) (a := 20) (b := 1) _ (by omega)
          ⟨by omega, by omega, by omega, by omega⟩ ⟨by omega, by omega, by omega⟩, vC]
      simp [and_assoc]
    obtain ⟨g, _, hg_p⟩ := ax_graphJ hM compF hStepC α vC (fun ξ hξα => by
      obtain ⟨τ, hτγ, hhξ⟩ := hh_fun.1 ξ hξα
      obtain ⟨y, _, hfτ⟩ := hf_fun.1 τ hτγ
      refine ⟨y, (hcomp_r ξ y).mpr ⟨τ, hτγ, hhξ, hfτ⟩, fun y' hy' => ?_⟩
      obtain ⟨τ', _, hhξ', hfτ'⟩ := (hcomp_r ξ y').mp hy'
      exact hf_fun.2 τ y' y hτγ (hh_fun.2 ξ τ' τ hξα hhξ' hhξ ▸ hfτ') hfτ)
    have hg_fun : IsFunZ g α μ := by
      refine ⟨fun ξ hξα => ?_, fun ξ y₁ y₂ hξα h1 h2 => ?_⟩
      · obtain ⟨τ, hτγ, hhξ⟩ := hh_fun.1 ξ hξα
        obtain ⟨y, hyμ, hfτ⟩ := hf_fun.1 τ hτγ
        exact ⟨y, hyμ, (hg_p ξ y).mpr ⟨hξα, (hcomp_r ξ y).mpr ⟨τ, hτγ, hhξ, hfτ⟩⟩⟩
      · obtain ⟨τ₁, hτ₁, hh₁, hf₁⟩ := (hcomp_r ξ y₁).mp ((hg_p ξ y₁).mp h1).2
        obtain ⟨τ₂, _, hh₂, hf₂⟩ := (hcomp_r ξ y₂).mp ((hg_p ξ y₂).mp h2).2
        exact hf_fun.2 τ₁ y₁ y₂ hτ₁ hf₁ (hh_fun.2 ξ τ₂ τ₁ hξα hh₂ hh₁ ▸ hf₂)
    obtain ⟨δ, hδμ, hbd⟩ := hbd_below α hαγ g hg_fun
    obtain ⟨ζ, yζ, hζγ, hfζ, hδyζ⟩ := hf_unb δ hδμ
    refine ⟨ζ, hζγ, fun ξ τ hξα hhξ => ?_⟩
    obtain ⟨τ', hτ'γ, hhξ'⟩ := hh_fun.1 ξ hξα
    have hτγ : MemZ τ γ := hh_fun.2 ξ τ τ' hξα hhξ hhξ' ▸ hτ'γ
    rcases ord_trichotomy hM (ord_mem hγOrd hτγ) (ord_mem hγOrd hζγ) with hlt | rfl | hgt
    · exact hlt
    · exfalso
      have hgy : PairInZ g ξ yζ := (hg_p ξ yζ).mpr ⟨hξα, (hcomp_r ξ yζ).mpr ⟨τ, hτγ, hhξ, hfζ⟩⟩
      exact mem_asymm hM hδyζ (hbd ξ yζ hξα hgy)
    · exfalso
      obtain ⟨yτ, hyτμ, hfτ⟩ := hf_fun.1 τ hτγ
      have hgy : PairInZ g ξ yτ := (hg_p ξ yτ).mpr ⟨hξα, (hcomp_r ξ yτ).mpr ⟨τ, hτγ, hhξ, hfτ⟩⟩
      have hyτδ : MemZ yτ δ := hbd ξ yτ hξα hgy
      rcases hf_mono ζ τ yζ yτ hζγ hτγ hgt hfζ hfτ with hlt' | heq'
      · exact mem_asymm hM hδyζ ((ord_mem hμ.1 hδμ).1 yτ hyτδ yζ hlt')
      · exact mem_asymm hM hδyζ (heq' ▸ hyτδ)
  exact ⟨γ, f, ⟨hγCard, ⟨w, hw, hw_sub_γ⟩, hγReg⟩, hf_fun, hf_mono, hf_unb⟩

/-- Canonical single-step pair collapse `(β ↦ (β', g))` with `β ∈ β'` and `g : (β' \ β) ≃ β × β`,
built deterministically via the unique rank collapse of `({e0} × β) ∪ ({one} × (β × β))`. -/
def CanonStep (e0 one β β' g : M) : Prop :=
  IsOrdZ β' ∧ MemZ β β' ∧
  ∃ A E r : M,
    (∀ t : M, MemZ t A ↔ (∃ ξ : M, MemZ ξ β ∧ IsPairZ t e0 ξ) ∨
      (∃ a b q : M, MemZ a β ∧ MemZ b β ∧ IsPairZ q a b ∧ IsPairZ t one q)) ∧
    (∀ p : M, MemZ p E ↔ ∃ t₁ t₂ : M, MemZ t₁ A ∧ MemZ t₂ A ∧ IsPairZ p t₁ t₂ ∧
      ((∃ ξ₁ ξ₂ : M, MemZ ξ₁ β ∧ MemZ ξ₂ β ∧ IsPairZ t₁ e0 ξ₁ ∧ IsPairZ t₂ e0 ξ₂ ∧ (MemZ ξ₁ ξ₂ ∨ ξ₁ = ξ₂)) ∨
       (∃ ξ₁ q₂ : M, MemZ ξ₁ β ∧ IsPairZ t₁ e0 ξ₁ ∧ IsPairZ t₂ one q₂) ∨
       (∃ a₁ b₁ a₂ b₂ q₁ q₂ : M, MemZ a₁ β ∧ MemZ b₁ β ∧ MemZ a₂ β ∧ MemZ b₂ β ∧
         IsPairZ q₁ a₁ b₁ ∧ IsPairZ q₂ a₂ b₂ ∧ IsPairZ t₁ one q₁ ∧ IsPairZ t₂ one q₂ ∧
         (MemZ a₁ a₂ ∨ (a₁ = a₂ ∧ (MemZ b₁ b₂ ∨ b₁ = b₂)))))) ∧
    IsRankFunZ r E A β' ∧
    (∀ p : M, MemZ p g ↔ ∃ ζ q : M, MemZ ζ β' ∧ ¬ MemZ ζ β ∧ IsPairZ p ζ q ∧
      ∃ t : M, MemZ t A ∧ IsPairZ t one q ∧ PairInZ r t ζ)

private lemma canonStep_ex {e0 one β : M} (he0_ne_one : e0 ≠ one) (hβOrd : IsOrdZ β)
    (hβne : ∃ z : M, MemZ z β) :
    ∃ β' g : M, CanonStep e0 one β β' g ∧
      (∀ ξ q₁ q₂ : M, PairInZ g ξ q₁ → PairInZ g ξ q₂ → q₁ = q₂) ∧
      (∀ ξ q : M, PairInZ g ξ q → MemZ ξ β' ∧ ¬ MemZ ξ β) ∧
      (∀ a b : M, MemZ a β → MemZ b β → ∃ ξ q : M, MemZ ξ β' ∧ ¬ MemZ ξ β ∧ IsPairZ q a b ∧ PairInZ g ξ q) := by
  obtain ⟨z₀, hz₀β⟩ := hβne
  obtain ⟨s0, hs0⟩ := exists_sing hM e0
  obtain ⟨s1, hs1⟩ := exists_sing hM one
  obtain ⟨L, hL⟩ := exists_cart hM s0 β
  obtain ⟨BB, hBB⟩ := exists_cart hM β β
  obtain ⟨R0, hR0⟩ := exists_cart hM s1 BB
  obtain ⟨A, hA⟩ := exists_bunion hM L R0
  have hA_mem : ∀ t : M, MemZ t A ↔
      (∃ ξ : M, MemZ ξ β ∧ IsPairZ t e0 ξ) ∨
      (∃ a b q : M, MemZ a β ∧ MemZ b β ∧ IsPairZ q a b ∧ IsPairZ t one q) := fun t => by
    rw [hA t, hL t, hR0 t]
    constructor
    · rintro (⟨c, ξ, hc, hξ, ht⟩ | ⟨c, q, hc, hq, ht⟩)
      · exact Or.inl ⟨ξ, hξ, (hs0 c).mp hc ▸ ht⟩
      · obtain ⟨a, b, ha, hb, hqab⟩ := (hBB q).mp hq
        exact Or.inr ⟨a, b, q, ha, hb, hqab, (hs1 c).mp hc ▸ ht⟩
    · rintro (⟨ξ, hξ, ht⟩ | ⟨a, b, q, ha, hb, hqab, ht⟩)
      · exact Or.inl ⟨e0, ξ, (hs0 e0).mpr rfl, hξ, ht⟩
      · exact Or.inr ⟨one, q, (hs1 one).mpr rfl, (hBB q).mpr ⟨a, b, ha, hb, hqab⟩, ht⟩
  obtain ⟨AA, hAA⟩ := exists_cart hM A A
  let ordEF : SFormulaJ := exJ 20 (exJ 21 (incl.onBoundedFormula (isPair 0 20 21) ⊓
    (exJ 22 (exJ 23 (memJ 22 3 ⊓ memJ 23 3 ⊓ incl.onBoundedFormula (isPair 20 1 22) ⊓
      incl.onBoundedFormula (isPair 21 1 23) ⊓ (memJ 22 23 ⊔ eqJ 22 23))) ⊔
     exJ 22 (exJ 23 (memJ 22 3 ⊓ incl.onBoundedFormula (isPair 20 1 22) ⊓
      incl.onBoundedFormula (isPair 21 2 23))) ⊔
     exJ 22 (exJ 23 (exJ 24 (exJ 25 (exJ 26 (exJ 27
      (memJ 22 3 ⊓ memJ 23 3 ⊓ memJ 24 3 ⊓ memJ 25 3 ⊓
       incl.onBoundedFormula (isPair 26 22 23) ⊓ incl.onBoundedFormula (isPair 27 24 25) ⊓
       incl.onBoundedFormula (isPair 20 2 26) ⊓ incl.onBoundedFormula (isPair 21 2 27) ⊓
       (memJ 22 24 ⊔ (eqJ 22 24 ⊓ (memJ 23 25 ⊔ eqJ 23 25))))))))))))
  have hSafeO : SafeJ ordEF :=
    bandJ_exJ (bandJ_exJ (bandJ_inf
      (bandJ_of_band (band_isPair (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega))))
      (bandJ_sup (bandJ_sup
        (bandJ_exJ (bandJ_exJ (bandJ_inf (bandJ_inf (bandJ_inf (bandJ_inf
          (bandJ_memJ (Or.inl (by omega)) (Or.inl (by omega)))
          (bandJ_memJ (Or.inl (by omega)) (Or.inl (by omega))))
          (bandJ_of_band (band_isPair (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega)))))
          (bandJ_of_band (band_isPair (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega)))))
          (bandJ_sup (bandJ_memJ (Or.inl (by omega)) (Or.inl (by omega)))
            (bandJ_eqJ (Or.inl (by omega)) (Or.inl (by omega)))))))
        (bandJ_exJ (bandJ_exJ (bandJ_inf (bandJ_inf
          (bandJ_memJ (Or.inl (by omega)) (Or.inl (by omega)))
          (bandJ_of_band (band_isPair (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega)))))
          (bandJ_of_band (band_isPair (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega))))))))
        (bandJ_exJ (bandJ_exJ (bandJ_exJ (bandJ_exJ (bandJ_exJ (bandJ_exJ
          (bandJ_inf (bandJ_inf (bandJ_inf (bandJ_inf (bandJ_inf (bandJ_inf (bandJ_inf (bandJ_inf
            (bandJ_memJ (Or.inl (by omega)) (Or.inl (by omega)))
            (bandJ_memJ (Or.inl (by omega)) (Or.inl (by omega))))
            (bandJ_memJ (Or.inl (by omega)) (Or.inl (by omega))))
            (bandJ_memJ (Or.inl (by omega)) (Or.inl (by omega))))
            (bandJ_of_band (band_isPair (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega)))))
            (bandJ_of_band (band_isPair (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega)))))
            (bandJ_of_band (band_isPair (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega)))))
            (bandJ_of_band (band_isPair (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega)))))
            (bandJ_sup (bandJ_memJ (Or.inl (by omega)) (Or.inl (by omega)))
              (bandJ_inf (bandJ_eqJ (Or.inl (by omega)) (Or.inl (by omega)))
                (bandJ_sup (bandJ_memJ (Or.inl (by omega)) (Or.inl (by omega)))
                  (bandJ_eqJ (Or.inl (by omega)) (Or.inl (by omega))))))))))))))))
  let vO : ℕ → M := Function.update (Function.update (Function.update (fun _ => β) 1 e0) 2 one) 3 β
  obtain ⟨E, hE⟩ := ax_sepJ hM ordEF 0 (by omega) hSafeO AA vO
  have hE_pair : ∀ t₁ t₂ : M, MemZ t₁ A → MemZ t₂ A →
      (PairInZ E t₁ t₂ ↔
        (∃ ξ₁ ξ₂ : M, MemZ ξ₁ β ∧ MemZ ξ₂ β ∧ IsPairZ t₁ e0 ξ₁ ∧ IsPairZ t₂ e0 ξ₂ ∧ (MemZ ξ₁ ξ₂ ∨ ξ₁ = ξ₂)) ∨
        (∃ ξ₁ q₂ : M, MemZ ξ₁ β ∧ IsPairZ t₁ e0 ξ₁ ∧ IsPairZ t₂ one q₂) ∨
        (∃ a₁ b₁ a₂ b₂ q₁ q₂ : M, MemZ a₁ β ∧ MemZ b₁ β ∧ MemZ a₂ β ∧ MemZ b₂ β ∧
          IsPairZ q₁ a₁ b₁ ∧ IsPairZ q₂ a₂ b₂ ∧ IsPairZ t₁ one q₁ ∧ IsPairZ t₂ one q₂ ∧
          (MemZ a₁ a₂ ∨ (a₁ = a₂ ∧ (MemZ b₁ b₂ ∨ b₁ = b₂))))) := fun t₁ t₂ ht₁ ht₂ => by
    constructor
    · rintro ⟨p, hp, hpE⟩
      have hp' := ((hE p).mp hpE).2
      simp only [ordEF, realize_exJ, Formula.realize_inf, Formula.realize_sup, realize_memJ, realize_eqJ,
        realize_onBoundedFormula_formula,
        r_isPair (z := 0) (a := 20) (b := 21) _ (by omega) ⟨by omega, by omega, by omega⟩ ⟨by omega, by omega⟩,
        r_isPair (z := 20) (a := 1) (b := 22) _ (by omega) ⟨by omega, by omega, by omega⟩ ⟨by omega, by omega⟩,
        r_isPair (z := 21) (a := 1) (b := 23) _ (by omega) ⟨by omega, by omega, by omega⟩ ⟨by omega, by omega⟩,
        r_isPair (z := 21) (a := 2) (b := 23) _ (by omega) ⟨by omega, by omega, by omega⟩ ⟨by omega, by omega⟩,
        r_isPair (z := 26) (a := 22) (b := 23) _ (by omega) ⟨by omega, by omega, by omega⟩ ⟨by omega, by omega⟩,
        r_isPair (z := 27) (a := 24) (b := 25) _ (by omega) ⟨by omega, by omega, by omega⟩ ⟨by omega, by omega⟩,
        r_isPair (z := 20) (a := 2) (b := 26) _ (by omega) ⟨by omega, by omega, by omega⟩ ⟨by omega, by omega⟩,
        r_isPair (z := 21) (a := 2) (b := 27) _ (by omega) ⟨by omega, by omega, by omega⟩ ⟨by omega, by omega⟩, vO] at hp'
      obtain ⟨u₁, u₂, hpu, hdisj⟩ := hp'
      simp only [Function.update_self,
        Function.update_of_ne (by omega : (0 : ℕ) ≠ 20), Function.update_of_ne (by omega : (0 : ℕ) ≠ 21),
        Function.update_of_ne (by omega : (20 : ℕ) ≠ 21)] at hpu
      obtain ⟨rfl, rfl⟩ := kpair_inj hM hp hpu
      rcases hdisj with (⟨ξ₁, ξ₂, h⟩ | ⟨ξ₁, q₂, h⟩) | ⟨a₁, b₁, a₂, b₂, q₁, q₂, h⟩
      · simp only [Function.update_self,
          Function.update_of_ne (by omega : (1 : ℕ) ≠ 0), Function.update_of_ne (by omega : (1 : ℕ) ≠ 20),
          Function.update_of_ne (by omega : (1 : ℕ) ≠ 21), Function.update_of_ne (by omega : (1 : ℕ) ≠ 22),
          Function.update_of_ne (by omega : (1 : ℕ) ≠ 23), Function.update_of_ne (by omega : (1 : ℕ) ≠ 2),
          Function.update_of_ne (by omega : (1 : ℕ) ≠ 3), Function.update_of_ne (by omega : (3 : ℕ) ≠ 0),
          Function.update_of_ne (by omega : (3 : ℕ) ≠ 20), Function.update_of_ne (by omega : (3 : ℕ) ≠ 21),
          Function.update_of_ne (by omega : (3 : ℕ) ≠ 22), Function.update_of_ne (by omega : (3 : ℕ) ≠ 23),
          Function.update_of_ne (by omega : (20 : ℕ) ≠ 21), Function.update_of_ne (by omega : (20 : ℕ) ≠ 22),
          Function.update_of_ne (by omega : (20 : ℕ) ≠ 23), Function.update_of_ne (by omega : (21 : ℕ) ≠ 22),
          Function.update_of_ne (by omega : (21 : ℕ) ≠ 23), Function.update_of_ne (by omega : (22 : ℕ) ≠ 23)] at h
        exact Or.inl ⟨ξ₁, ξ₂, h.1.1.1.1, h.1.1.1.2, h.1.1.2, h.1.2, h.2⟩
      · simp only [Function.update_self,
          Function.update_of_ne (by omega : (1 : ℕ) ≠ 0), Function.update_of_ne (by omega : (1 : ℕ) ≠ 20),
          Function.update_of_ne (by omega : (1 : ℕ) ≠ 21), Function.update_of_ne (by omega : (1 : ℕ) ≠ 22),
          Function.update_of_ne (by omega : (1 : ℕ) ≠ 23), Function.update_of_ne (by omega : (1 : ℕ) ≠ 2),
          Function.update_of_ne (by omega : (1 : ℕ) ≠ 3), Function.update_of_ne (by omega : (2 : ℕ) ≠ 0),
          Function.update_of_ne (by omega : (2 : ℕ) ≠ 3), Function.update_of_ne (by omega : (2 : ℕ) ≠ 20),
          Function.update_of_ne (by omega : (2 : ℕ) ≠ 21), Function.update_of_ne (by omega : (2 : ℕ) ≠ 22),
          Function.update_of_ne (by omega : (2 : ℕ) ≠ 23), Function.update_of_ne (by omega : (3 : ℕ) ≠ 0),
          Function.update_of_ne (by omega : (3 : ℕ) ≠ 20), Function.update_of_ne (by omega : (3 : ℕ) ≠ 21),
          Function.update_of_ne (by omega : (3 : ℕ) ≠ 22), Function.update_of_ne (by omega : (3 : ℕ) ≠ 23),
          Function.update_of_ne (by omega : (20 : ℕ) ≠ 21), Function.update_of_ne (by omega : (20 : ℕ) ≠ 22),
          Function.update_of_ne (by omega : (20 : ℕ) ≠ 23), Function.update_of_ne (by omega : (21 : ℕ) ≠ 22),
          Function.update_of_ne (by omega : (21 : ℕ) ≠ 23), Function.update_of_ne (by omega : (22 : ℕ) ≠ 23)] at h
        exact Or.inr (Or.inl ⟨ξ₁, q₂, h.1.1, h.1.2, h.2⟩)
      · simp only [Function.update_self,
          Function.update_of_ne (by omega : (2 : ℕ) ≠ 0), Function.update_of_ne (by omega : (2 : ℕ) ≠ 3),
          Function.update_of_ne (by omega : (2 : ℕ) ≠ 20), Function.update_of_ne (by omega : (2 : ℕ) ≠ 21),
          Function.update_of_ne (by omega : (2 : ℕ) ≠ 22), Function.update_of_ne (by omega : (2 : ℕ) ≠ 23),
          Function.update_of_ne (by omega : (2 : ℕ) ≠ 24), Function.update_of_ne (by omega : (2 : ℕ) ≠ 25),
          Function.update_of_ne (by omega : (2 : ℕ) ≠ 26), Function.update_of_ne (by omega : (2 : ℕ) ≠ 27),
          Function.update_of_ne (by omega : (3 : ℕ) ≠ 0), Function.update_of_ne (by omega : (3 : ℕ) ≠ 20),
          Function.update_of_ne (by omega : (3 : ℕ) ≠ 21), Function.update_of_ne (by omega : (3 : ℕ) ≠ 22),
          Function.update_of_ne (by omega : (3 : ℕ) ≠ 23), Function.update_of_ne (by omega : (3 : ℕ) ≠ 24),
          Function.update_of_ne (by omega : (3 : ℕ) ≠ 25), Function.update_of_ne (by omega : (3 : ℕ) ≠ 26),
          Function.update_of_ne (by omega : (3 : ℕ) ≠ 27), Function.update_of_ne (by omega : (20 : ℕ) ≠ 21),
          Function.update_of_ne (by omega : (20 : ℕ) ≠ 22), Function.update_of_ne (by omega : (20 : ℕ) ≠ 23),
          Function.update_of_ne (by omega : (20 : ℕ) ≠ 24), Function.update_of_ne (by omega : (20 : ℕ) ≠ 25),
          Function.update_of_ne (by omega : (20 : ℕ) ≠ 26), Function.update_of_ne (by omega : (20 : ℕ) ≠ 27),
          Function.update_of_ne (by omega : (21 : ℕ) ≠ 22), Function.update_of_ne (by omega : (21 : ℕ) ≠ 23),
          Function.update_of_ne (by omega : (21 : ℕ) ≠ 24), Function.update_of_ne (by omega : (21 : ℕ) ≠ 25),
          Function.update_of_ne (by omega : (21 : ℕ) ≠ 26), Function.update_of_ne (by omega : (21 : ℕ) ≠ 27),
          Function.update_of_ne (by omega : (22 : ℕ) ≠ 23), Function.update_of_ne (by omega : (22 : ℕ) ≠ 24),
          Function.update_of_ne (by omega : (22 : ℕ) ≠ 25), Function.update_of_ne (by omega : (22 : ℕ) ≠ 26),
          Function.update_of_ne (by omega : (22 : ℕ) ≠ 27), Function.update_of_ne (by omega : (23 : ℕ) ≠ 24),
          Function.update_of_ne (by omega : (23 : ℕ) ≠ 25), Function.update_of_ne (by omega : (23 : ℕ) ≠ 26),
          Function.update_of_ne (by omega : (23 : ℕ) ≠ 27), Function.update_of_ne (by omega : (24 : ℕ) ≠ 25),
          Function.update_of_ne (by omega : (24 : ℕ) ≠ 26), Function.update_of_ne (by omega : (24 : ℕ) ≠ 27),
          Function.update_of_ne (by omega : (25 : ℕ) ≠ 26), Function.update_of_ne (by omega : (25 : ℕ) ≠ 27),
          Function.update_of_ne (by omega : (26 : ℕ) ≠ 27)] at h
        exact Or.inr (Or.inr ⟨a₁, b₁, a₂, b₂, q₁, q₂, h.1.1.1.1.1.1.1.1, h.1.1.1.1.1.1.1.2,
          h.1.1.1.1.1.1.2, h.1.1.1.1.1.2, h.1.1.1.1.2, h.1.1.1.2, h.1.1.2, h.1.2, h.2⟩)
    · intro hdisj
      obtain ⟨p, hp⟩ := exists_kpair hM t₁ t₂
      refine ⟨p, hp, (hE p).mpr ⟨(hAA p).mpr ⟨t₁, t₂, ht₁, ht₂, hp⟩, ?_⟩⟩
      simp only [ordEF, realize_exJ, Formula.realize_inf, Formula.realize_sup, realize_memJ, realize_eqJ,
        realize_onBoundedFormula_formula,
        r_isPair (z := 0) (a := 20) (b := 21) _ (by omega) ⟨by omega, by omega, by omega⟩ ⟨by omega, by omega⟩,
        r_isPair (z := 20) (a := 1) (b := 22) _ (by omega) ⟨by omega, by omega, by omega⟩ ⟨by omega, by omega⟩,
        r_isPair (z := 21) (a := 1) (b := 23) _ (by omega) ⟨by omega, by omega, by omega⟩ ⟨by omega, by omega⟩,
        r_isPair (z := 21) (a := 2) (b := 23) _ (by omega) ⟨by omega, by omega, by omega⟩ ⟨by omega, by omega⟩,
        r_isPair (z := 26) (a := 22) (b := 23) _ (by omega) ⟨by omega, by omega, by omega⟩ ⟨by omega, by omega⟩,
        r_isPair (z := 27) (a := 24) (b := 25) _ (by omega) ⟨by omega, by omega, by omega⟩ ⟨by omega, by omega⟩,
        r_isPair (z := 20) (a := 2) (b := 26) _ (by omega) ⟨by omega, by omega, by omega⟩ ⟨by omega, by omega⟩,
        r_isPair (z := 21) (a := 2) (b := 27) _ (by omega) ⟨by omega, by omega, by omega⟩ ⟨by omega, by omega⟩, vO]
      refine ⟨t₁, t₂, by simpa using hp, ?_⟩
      rcases hdisj with ⟨ξ₁, ξ₂, h1, h2, h3, h4, h5⟩ | ⟨ξ₁, q₂, h1, h2, h3⟩ | ⟨a₁, b₁, a₂, b₂, q₁, q₂, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩
      · exact Or.inl (Or.inl ⟨ξ₁, ξ₂, by simpa using And.intro (And.intro (And.intro (And.intro h1 h2) h3) h4) h5⟩)
      · exact Or.inl (Or.inr ⟨ξ₁, q₂, by simpa using And.intro (And.intro h1 h2) h3⟩)
      · exact Or.inr ⟨a₁, b₁, a₂, b₂, q₁, q₂, by
          simpa using And.intro (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro h1 h2) h3) h4) h5) h6) h7) h8) h9⟩
  -- Prove `IsPWO A E` and antisymmetry of `E` on `A`!
  have hE_antisym : ∀ t₁ t₂ : M, MemZ t₁ A → MemZ t₂ A → PairInZ E t₁ t₂ → PairInZ E t₂ t₁ → t₁ = t₂ := by
    intro t₁ t₂ ht₁ ht₂ h12 h21
    rcases (hE_pair t₁ t₂ ht₁ ht₂).mp h12 with ⟨ξ₁, ξ₂, hξ₁, hξ₂, hp1, hp2, hle1⟩ | ⟨ξ₁, q₂, _, hp1, hp2⟩ | ⟨a₁, b₁, a₂, b₂, q₁, q₂, ha₁, hb₁, ha₂, hb₂, hq1, hq2, hp1, hp2, hle1⟩
    · rcases (hE_pair t₂ t₁ ht₂ ht₁).mp h21 with ⟨ζ₂, ζ₁, _, _, hp2', hp1', hle2⟩ | ⟨_, _, _, _, hp1'⟩ | ⟨_, _, _, _, _, _, _, _, _, _, _, _, hp2', _, _⟩
      · have e1 := (kpair_inj hM hp1 hp1').2; have e2 := (kpair_inj hM hp2 hp2').2
        rw [← e1, ← e2] at hle2
        have hξeq : ξ₁ = ξ₂ := by
          rcases hle1 with hlt1 | hEq1
          · rcases hle2 with hlt2 | hEq2
            · exact absurd hlt2 (fun h => mem_asymm hM hlt1 h)
            · exact absurd (hEq2 ▸ hlt1) (mem_irrefl hM ξ₂)
          · exact hEq1
        exact kpair_uniq hM hp1 (hξeq ▸ hp2)
      · exact absurd (kpair_inj hM hp1 hp1').1 he0_ne_one
      · exact absurd (kpair_inj hM hp2 hp2').1 he0_ne_one
    · rcases (hE_pair t₂ t₁ ht₂ ht₁).mp h21 with ⟨_, _, _, _, hp2', _, _⟩ | ⟨_, _, _, hp2', _⟩ | ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, hp1', _⟩
      · exact absurd (kpair_inj hM hp2 hp2').1.symm he0_ne_one
      · exact absurd (kpair_inj hM hp2 hp2').1.symm he0_ne_one
      · exact absurd (kpair_inj hM hp1 hp1').1 he0_ne_one
    · rcases (hE_pair t₂ t₁ ht₂ ht₁).mp h21 with ⟨_, _, _, _, hp2', _, _⟩ | ⟨_, _, _, hp2', _⟩ | ⟨a₂', b₂', a₁', b₁', q₂', q₁', _, _, _, _, hq2', hq1', hp2', hp1', hle2⟩
      · exact absurd (kpair_inj hM hp2 hp2').1.symm he0_ne_one
      · exact absurd (kpair_inj hM hp2 hp2').1.symm he0_ne_one
      · have eq1 := (kpair_inj hM hp1 hp1').2; have eq2 := (kpair_inj hM hp2 hp2').2
        obtain ⟨ea1, eb1⟩ := kpair_inj hM hq1 (eq1 ▸ hq1')
        obtain ⟨ea2, eb2⟩ := kpair_inj hM hq2 (eq2 ▸ hq2')
        rw [← ea1, ← eb1, ← ea2, ← eb2] at hle2
        have haeq : a₁ = a₂ := by
          rcases hle1 with hlt1 | ⟨hEq1, _⟩
          · rcases hle2 with hlt2 | ⟨hEq2, _⟩
            · exact absurd hlt2 (fun h => mem_asymm hM hlt1 h)
            · exact absurd (hEq2 ▸ hlt1) (mem_irrefl hM a₂)
          · exact hEq1
        subst haeq
        have hbeq : b₁ = b₂ := by
          rcases hle1 with h | ⟨_, h1b⟩
          · exact absurd h (mem_irrefl hM a₁)
          · rcases hle2 with h | ⟨_, h2b⟩
            · exact absurd h (mem_irrefl hM a₁)
            · rcases h1b with h1' | hEq1
              · rcases h2b with h2' | hEq2
                · exact absurd h2' (fun h => mem_asymm hM h1' h)
                · exact absurd (hEq2 ▸ h1') (mem_irrefl hM b₂)
              · exact hEq1
        subst hbeq
        exact kpair_uniq hM hp1 ((kpair_uniq hM hq1 hq2) ▸ hp2)
  have hpwo : IsPWO A E := by
    refine ⟨?_, ?_, ?_⟩
    · intro t₁ t₂ ht₁ ht₂
      rcases (hA_mem t₁).mp ht₁ with ⟨ξ₁, hξ₁, hp1⟩ | ⟨a₁, b₁, q₁, ha₁, hb₁, hq1, hp1⟩
      · rcases (hA_mem t₂).mp ht₂ with ⟨ξ₂, hξ₂, hp2⟩ | ⟨a₂, b₂, q₂, ha₂, hb₂, hq2, hp2⟩
        · rcases ord_trichotomy hM (ord_mem hβOrd hξ₁) (ord_mem hβOrd hξ₂) with hlt | rfl | hgt
          · exact Or.inl ((hE_pair t₁ t₂ ht₁ ht₂).mpr (Or.inl ⟨ξ₁, ξ₂, hξ₁, hξ₂, hp1, hp2, Or.inl hlt⟩))
          · exact Or.inl ((hE_pair t₁ t₂ ht₁ ht₂).mpr (Or.inl ⟨ξ₁, ξ₁, hξ₁, hξ₁, hp1, hp2, Or.inr rfl⟩))
          · exact Or.inr ((hE_pair t₂ t₁ ht₂ ht₁).mpr (Or.inl ⟨ξ₂, ξ₁, hξ₂, hξ₁, hp2, hp1, Or.inl hgt⟩))
        · exact Or.inl ((hE_pair t₁ t₂ ht₁ ht₂).mpr (Or.inr (Or.inl ⟨ξ₁, q₂, hξ₁, hp1, hp2⟩)))
      · rcases (hA_mem t₂).mp ht₂ with ⟨ξ₂, hξ₂, hp2⟩ | ⟨a₂, b₂, q₂, ha₂, hb₂, hq2, hp2⟩
        · exact Or.inr ((hE_pair t₂ t₁ ht₂ ht₁).mpr (Or.inr (Or.inl ⟨ξ₂, q₁, hξ₂, hp2, hp1⟩)))
        · rcases ord_trichotomy hM (ord_mem hβOrd ha₁) (ord_mem hβOrd ha₂) with hlt | rfl | hgt
          · exact Or.inl ((hE_pair t₁ t₂ ht₁ ht₂).mpr (Or.inr (Or.inr ⟨a₁, b₁, a₂, b₂, q₁, q₂, ha₁, hb₁, ha₂, hb₂, hq1, hq2, hp1, hp2, Or.inl hlt⟩)))
          · rcases ord_trichotomy hM (ord_mem hβOrd hb₁) (ord_mem hβOrd hb₂) with hlt | rfl | hgt
            · exact Or.inl ((hE_pair t₁ t₂ ht₁ ht₂).mpr (Or.inr (Or.inr ⟨a₁, b₁, a₁, b₂, q₁, q₂, ha₁, hb₁, ha₁, hb₂, hq1, hq2, hp1, hp2, Or.inr ⟨rfl, Or.inl hlt⟩⟩)))
            · exact Or.inl ((hE_pair t₁ t₂ ht₁ ht₂).mpr (Or.inr (Or.inr ⟨a₁, b₁, a₁, b₁, q₁, q₂, ha₁, hb₁, ha₁, hb₁, hq1, hq2, hp1, hp2, Or.inr ⟨rfl, Or.inr rfl⟩⟩)))
            · exact Or.inr ((hE_pair t₂ t₁ ht₂ ht₁).mpr (Or.inr (Or.inr ⟨a₁, b₂, a₁, b₁, q₂, q₁, ha₁, hb₂, ha₁, hb₁, hq2, hq1, hp2, hp1, Or.inr ⟨rfl, Or.inl hgt⟩⟩)))
          · exact Or.inr ((hE_pair t₂ t₁ ht₂ ht₁).mpr (Or.inr (Or.inr ⟨a₂, b₂, a₁, b₁, q₂, q₁, ha₂, hb₂, ha₁, hb₁, hq2, hq1, hp2, hp1, Or.inl hgt⟩)))
    · intro t₁ t₂ t₃ ht₁ ht₂ ht₃ h12 h23
      rcases (hE_pair t₁ t₂ ht₁ ht₂).mp h12 with ⟨ξ₁, ξ₂, hξ₁, hξ₂, hp1, hp2, hle1⟩ | ⟨ξ₁, q₂, hξ₁, hp1, hp2⟩ | ⟨a₁, b₁, a₂, b₂, q₁, q₂, ha₁, hb₁, ha₂, hb₂, hq1, hq2, hp1, hp2, hle1⟩
      · rcases (hE_pair t₂ t₃ ht₂ ht₃).mp h23 with ⟨ζ₂, ζ₃, _, hζ₃, hp2', hp3, hle2⟩ | ⟨_, q₃, _, hp2', hp3⟩ | ⟨_, _, _, _, _, _, _, _, _, _, _, _, hp2', _, _⟩
        · rw [← (kpair_inj hM hp2 hp2').2] at hle2
          refine (hE_pair t₁ t₃ ht₁ ht₃).mpr (Or.inl ⟨ξ₁, ζ₃, hξ₁, hζ₃, hp1, hp3, ?_⟩)
          rcases hle1 with h1 | rfl
          · rcases hle2 with h2 | rfl
            · exact Or.inl ((ord_mem hβOrd hζ₃).1 ξ₂ h2 ξ₁ h1)
            · exact Or.inl h1
          · exact hle2
        · exact (hE_pair t₁ t₃ ht₁ ht₃).mpr (Or.inr (Or.inl ⟨ξ₁, q₃, hξ₁, hp1, hp3⟩))
        · exact absurd (kpair_inj hM hp2 hp2').1 he0_ne_one
      · rcases (hE_pair t₂ t₃ ht₂ ht₃).mp h23 with ⟨_, _, _, _, hp2', _, _⟩ | ⟨_, _, _, hp2', _⟩ | ⟨_, _, _, _, _, q₃, _, _, _, _, _, _, hp2', hp3, _⟩
        · exact absurd (kpair_inj hM hp2 hp2').1.symm he0_ne_one
        · exact absurd (kpair_inj hM hp2 hp2').1.symm he0_ne_one
        · exact (hE_pair t₁ t₃ ht₁ ht₃).mpr (Or.inr (Or.inl ⟨ξ₁, q₃, hξ₁, hp1, hp3⟩))
      · rcases (hE_pair t₂ t₃ ht₂ ht₃).mp h23 with ⟨_, _, _, _, hp2', _, _⟩ | ⟨_, _, _, hp2', _⟩ | ⟨a₂', b₂', a₃, b₃, q₂', q₃, _, _, ha₃, hb₃, hq2', hq3, hp2', hp3, hle2⟩
        · exact absurd (kpair_inj hM hp2 hp2').1.symm he0_ne_one
        · exact absurd (kpair_inj hM hp2 hp2').1.symm he0_ne_one
        · have eq2 := (kpair_inj hM hp2 hp2').2
          obtain ⟨ea2, eb2⟩ := kpair_inj hM hq2 (eq2 ▸ hq2')
          rw [← ea2, ← eb2] at hle2
          refine (hE_pair t₁ t₃ ht₁ ht₃).mpr (Or.inr (Or.inr ⟨a₁, b₁, a₃, b₃, q₁, q₃, ha₁, hb₁, ha₃, hb₃, hq1, hq3, hp1, hp3, ?_⟩))
          rcases hle1 with h1a | ⟨rfl, h1b⟩
          · rcases hle2 with h2a | ⟨rfl, _⟩
            · exact Or.inl ((ord_mem hβOrd ha₃).1 a₂ h2a a₁ h1a)
            · exact Or.inl h1a
          · rcases hle2 with h2a | ⟨rfl, h2b⟩
            · exact Or.inl h2a
            · refine Or.inr ⟨rfl, ?_⟩
              rcases h1b with h1' | rfl
              · rcases h2b with h2' | rfl
                · exact Or.inl ((ord_mem hβOrd hb₃).1 b₂ h2' b₁ h1')
                · exact Or.inl h1'
              · exact h2b
    · -- Well-foundedness of `E` on `A` directly from `ax_found` on `β`!
      intro X hsub ⟨x₀, hx₀X⟩
      -- Check if `X` hits the `0`-side (`{ξ ∈ β | ⟨0, ξ⟩ ∈ X}`).
      let f0F : SFormulaJ := exJ 20 (incl.onBoundedFormula (isPair 20 1 0) ⊓ memJ 20 2)
      have hSafe0 : SafeJ f0F :=
        bandJ_exJ (bandJ_inf (bandJ_of_band (band_isPair (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega))))
          (bandJ_memJ (Or.inl (by omega)) (Or.inl (by omega))))
      let v0 : ℕ → M := Function.update (Function.update (fun _ => e0) 1 e0) 2 X
      obtain ⟨B0, hB0⟩ := ax_sepJ hM f0F 0 (by omega) hSafe0 β v0
      have hB0_m : ∀ ξ : M, MemZ ξ B0 ↔ MemZ ξ β ∧ ∃ t : M, IsPairZ t e0 ξ ∧ MemZ t X := fun ξ => by
        rw [hB0 ξ]
        refine and_congr_right fun _ => ?_
        simp only [f0F, realize_exJ, Formula.realize_inf, realize_memJ, realize_onBoundedFormula_formula,
          r_isPair (z := 20) (a := 1) (b := 0) _ (by omega) ⟨by omega, by omega, by omega⟩ ⟨by omega, by omega⟩, v0]
        simp
      by_cases h0ne : ∃ ξ : M, MemZ ξ B0
      · obtain ⟨ξ, hξB0, hmin0⟩ := ax_found hM B0 h0ne
        obtain ⟨hξβ, t, ht0, htX⟩ := (hB0_m ξ).mp hξB0
        refine ⟨t, htX, fun y hyX ⟨hyE, hnEt⟩ => ?_⟩
        rcases (hE_pair y t (hsub y hyX) (hsub t htX)).mp hyE with ⟨ζ, ξ', hζβ, _, hy0, ht0', hle⟩ | ⟨_, _, _, _, ht1⟩ | ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, ht1, _⟩
        · rw [← (kpair_inj hM ht0 ht0').2] at hle
          rcases hle with hlt | hEq
          · exact hmin0 ζ ⟨hlt, (hB0_m ζ).mpr ⟨hζβ, y, hy0, hyX⟩⟩
          · exact hnEt ((hE_pair t y (hsub t htX) (hsub y hyX)).mpr (Or.inl ⟨ξ, ζ, hξβ, hζβ, ht0, hy0, Or.inr hEq.symm⟩))
        · exact he0_ne_one (kpair_inj hM ht0 ht1).1
        · exact he0_ne_one (kpair_inj hM ht0 ht1).1
      · -- `X` lies entirely in the `1`-side: take minimal `a ∈ β`, then minimal `b ∈ β`!
        let f1F : SFormulaJ := exJ 20 (exJ 21 (exJ 22
          (memJ 20 3 ⊓ incl.onBoundedFormula (isPair 21 0 20) ⊓
            incl.onBoundedFormula (isPair 22 1 21) ⊓ memJ 22 2)))
        have hSafe1 : SafeJ f1F :=
          bandJ_exJ (bandJ_exJ (bandJ_exJ (bandJ_inf (bandJ_inf (bandJ_inf
            (bandJ_memJ (Or.inl (by omega)) (Or.inl (by omega)))
            (bandJ_of_band (band_isPair (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega)))))
            (bandJ_of_band (band_isPair (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega)))))
            (bandJ_memJ (Or.inl (by omega)) (Or.inl (by omega))))))
        let v1 : ℕ → M := Function.update (Function.update (Function.update (fun _ => one) 1 one) 2 X) 3 β
        obtain ⟨B1, hB1⟩ := ax_sepJ hM f1F 0 (by omega) hSafe1 β v1
        have hB1_m : ∀ a : M, MemZ a B1 ↔
            MemZ a β ∧ ∃ b q t : M, MemZ b β ∧ IsPairZ q a b ∧ IsPairZ t one q ∧ MemZ t X := fun a => by
          rw [hB1 a]
          refine and_congr_right fun _ => ?_
          simp only [f1F, realize_exJ, Formula.realize_inf, realize_memJ, realize_onBoundedFormula_formula,
            r_isPair (z := 21) (a := 0) (b := 20) _ (by omega) ⟨by omega, by omega, by omega⟩ ⟨by omega, by omega⟩,
            r_isPair (z := 22) (a := 1) (b := 21) _ (by omega) ⟨by omega, by omega, by omega⟩ ⟨by omega, by omega⟩, v1]
          simp [and_assoc]
        have h1ne : ∃ a : M, MemZ a B1 := by
          rcases (hA_mem x₀).mp (hsub x₀ hx₀X) with ⟨ξ, hξβ, hx0⟩ | ⟨a, b, q, ha, hb, hq, hx1⟩
          · exact absurd ⟨ξ, (hB0_m ξ).mpr ⟨hξβ, x₀, hx0, hx₀X⟩⟩ h0ne
          · exact ⟨a, (hB1_m a).mpr ⟨ha, b, q, x₀, hb, hq, hx1, hx₀X⟩⟩
        obtain ⟨a, haB1, hmin1⟩ := ax_found hM B1 h1ne
        obtain ⟨haβ, b₀, q₀, t₀, hb₀β, hq₀, ht₀, ht₀X⟩ := (hB1_m a).mp haB1
        let f2F : SFormulaJ := exJ 21 (exJ 22
          (incl.onBoundedFormula (isPair 21 4 0) ⊓ incl.onBoundedFormula (isPair 22 1 21) ⊓ memJ 22 2))
        have hSafe2 : SafeJ f2F :=
          bandJ_exJ (bandJ_exJ (bandJ_inf (bandJ_inf
            (bandJ_of_band (band_isPair (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega))))
            (bandJ_of_band (band_isPair (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega)))))
            (bandJ_memJ (Or.inl (by omega)) (Or.inl (by omega)))))
        let v2 : ℕ → M := Function.update v1 4 a
        obtain ⟨B2, hB2⟩ := ax_sepJ hM f2F 0 (by omega) hSafe2 β v2
        have hB2_m : ∀ b : M, MemZ b B2 ↔ MemZ b β ∧ ∃ q t : M, IsPairZ q a b ∧ IsPairZ t one q ∧ MemZ t X := fun b => by
          rw [hB2 b]
          refine and_congr_right fun _ => ?_
          simp only [f2F, realize_exJ, Formula.realize_inf, realize_memJ, realize_onBoundedFormula_formula,
            r_isPair (z := 21) (a := 4) (b := 0) _ (by omega) ⟨by omega, by omega, by omega⟩ ⟨by omega, by omega⟩,
            r_isPair (z := 22) (a := 1) (b := 21) _ (by omega) ⟨by omega, by omega, by omega⟩ ⟨by omega, by omega⟩, v2, v1]
          simp [and_assoc]
        obtain ⟨b, hbB2, hmin2⟩ := ax_found hM B2 ⟨b₀, (hB2_m b₀).mpr ⟨hb₀β, q₀, t₀, hq₀, ht₀, ht₀X⟩⟩
        obtain ⟨hbβ, q, t, hq, ht1, htX⟩ := (hB2_m b).mp hbB2
        refine ⟨t, htX, fun y hyX ⟨hyE, hnEt⟩ => ?_⟩
        rcases (hE_pair y t (hsub y hyX) (hsub t htX)).mp hyE with ⟨_, _, _, _, _, ht0, _⟩ | ⟨ξ, _, hξβ, hy0, _⟩ | ⟨a', b', a₂, b₂, q', q₂, ha', hb', _, _, hq', hq2, hy1, ht1', hle⟩
        · exact he0_ne_one (kpair_inj hM ht0 ht1).1
        · exact h0ne ⟨ξ, (hB0_m ξ).mpr ⟨hξβ, y, hy0, hyX⟩⟩
        · have eq2 := (kpair_inj hM ht1 ht1').2
          obtain ⟨ea2, eb2⟩ := kpair_inj hM hq (eq2 ▸ hq2)
          rw [← ea2, ← eb2] at hle
          rcases hle with hlt | ⟨hEqa, hleB⟩
          · exact hmin1 a' ⟨hlt, (hB1_m a').mpr ⟨ha', b', q', y, hb', hq', hy1, hyX⟩⟩
          · rcases hleB with hltB | hEqb
            · exact hmin2 b' ⟨hltB, (hB2_m b').mpr ⟨hb', q', y, hEqa ▸ hq', hy1, hyX⟩⟩
            · exact hnEt ((hE_pair t y (hsub t htX) (hsub y hyX)).mpr
                (Or.inr (Or.inr ⟨a, b, a', b', q, q', haβ, hbβ, ha', hb', hq, hq', ht1, hy1, Or.inr ⟨hEqa.symm, Or.inr hEqb.symm⟩⟩)))
  obtain ⟨β', r, hβ'Ord, hr_fun, hr_surj, hr_le, hr_lt⟩ := pwo_rank_collapse hM hpwo
  -- Show `r(0, ξ) = ξ` for all `ξ ∈ β` by Foundation on `β`.
  have hr_left : ∀ ξ t : M, MemZ ξ β → IsPairZ t e0 ξ → PairInZ r t ξ := by
    let badF : SFormulaJ := exJ 20 (incl.onBoundedFormula (isPair 20 1 0) ⊓ ∼(incl.onBoundedFormula (pairIn 2 20 0)))
    have hSafeB : SafeJ badF :=
      bandJ_exJ (bandJ_inf (bandJ_of_band (band_isPair (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega))))
        (bandJ_not (bandJ_of_band (band_pairIn (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega))))))
    let vB : ℕ → M := Function.update (Function.update (fun _ => e0) 1 e0) 2 r
    obtain ⟨B, hB⟩ := ax_sepJ hM badF 0 (by omega) hSafeB β vB
    have hB_m : ∀ ξ : M, MemZ ξ B ↔ MemZ ξ β ∧ ∃ t : M, IsPairZ t e0 ξ ∧ ¬ PairInZ r t ξ := fun ξ => by
      rw [hB ξ]
      refine and_congr_right fun _ => ?_
      simp only [badF, realize_exJ, Formula.realize_inf, Formula.realize_not, realize_onBoundedFormula_formula,
        r_isPair (z := 20) (a := 1) (b := 0) _ (by omega) ⟨by omega, by omega, by omega⟩ ⟨by omega, by omega⟩,
        r_pairIn (f := 2) (a := 20) (b := 0) _ (by omega)
          ⟨by omega, by omega, by omega, by omega⟩ ⟨by omega, by omega, by omega⟩, vB]
      simp
    intro ξ₀ t₀ hξ₀ ht₀
    by_contra hno
    obtain ⟨ξ, hξB, hmin⟩ := ax_found hM B ⟨ξ₀, (hB_m ξ₀).mpr ⟨hξ₀, t₀, ht₀, hno⟩⟩
    obtain ⟨hξβ, t, ht0, htno⟩ := (hB_m ξ).mp hξB
    have htA : MemZ t A := (hA_mem t).mpr (Or.inl ⟨ξ, hξβ, ht0⟩)
    obtain ⟨ζ, hζβ', hrtζ⟩ := hr_fun.1 t htA
    have hζeq : ζ = ξ := by
      apply ax_ext hM ζ ξ
      intro τ
      constructor
      · intro hτζ
        obtain ⟨u, huA, hruτ⟩ := hr_surj τ (hβ'Ord.1 ζ hζβ' τ hτζ)
        have hu_lt_t := (hr_lt u t τ ζ huA htA hruτ hrtζ).mpr hτζ
        rcases (hE_pair u t huA htA).mp hu_lt_t.1 with ⟨α, ξ', hαβ, _, hu0, ht0', hle⟩ | ⟨_, _, _, _, ht1⟩ | ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, ht1, _⟩
        · rw [← (kpair_inj hM ht0 ht0').2] at hle
          rcases hle with hlt | hEq
          · have hruα : PairInZ r u α := by
              by_contra hna; exact hmin α ⟨hlt, (hB_m α).mpr ⟨hαβ, u, hu0, hna⟩⟩
            exact (hr_fun.2 u τ α huA hruτ hruα) ▸ hlt
          · exact absurd ((hE_pair t u htA huA).mpr (Or.inl ⟨ξ, α, hξβ, hαβ, ht0, hu0, Or.inr hEq.symm⟩)) hu_lt_t.2
        · exact absurd (kpair_inj hM ht0 ht1).1 he0_ne_one
        · exact absurd (kpair_inj hM ht0 ht1).1 he0_ne_one
      · intro hτξ
        have hτβ : MemZ τ β := hβOrd.1 ξ hξβ τ hτξ
        obtain ⟨u, hu0⟩ := exists_kpair hM e0 τ
        have huA : MemZ u A := (hA_mem u).mpr (Or.inl ⟨τ, hτβ, hu0⟩)
        have hruτ : PairInZ r u τ := by
          by_contra hna; exact hmin τ ⟨hτξ, (hB_m τ).mpr ⟨hτβ, u, hu0, hna⟩⟩
        have hu_lt : PairInZ E u t ∧ ¬ PairInZ E t u := by
          refine ⟨(hE_pair u t huA htA).mpr (Or.inl ⟨τ, ξ, hτβ, hξβ, hu0, ht0, Or.inl hτξ⟩), fun htu => ?_⟩
          rcases (hE_pair t u htA huA).mp htu with ⟨ξ', τ', _, _, ht0', hu0', hle⟩ | ⟨_, _, _, _, hu1⟩ | ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, hu1, _⟩
          · rw [← (kpair_inj hM ht0 ht0').2, ← (kpair_inj hM hu0 hu0').2] at hle
            rcases hle with hlt' | rfl
            · exact mem_asymm hM hτξ hlt'
            · exact mem_irrefl hM ξ hτξ
          · exact he0_ne_one (kpair_inj hM hu0 hu1).1
          · exact he0_ne_one (kpair_inj hM hu0 hu1).1
        exact (hr_lt u t τ ζ huA htA hruτ hrtζ).mp hu_lt
    exact htno (hζeq ▸ hrtζ)
  -- Show `β ∈ β'` (since `⟨1, ⟨z₀, z₀⟩⟩ ∈ A` has rank `≥ β`).
  have hβ_lt_β' : MemZ β β' := by
    obtain ⟨q0, hq0⟩ := exists_kpair hM z₀ z₀
    obtain ⟨t1, ht1⟩ := exists_kpair hM one q0
    have ht1A : MemZ t1 A := (hA_mem t1).mpr (Or.inr ⟨z₀, z₀, q0, hz₀β, hz₀β, hq0, ht1⟩)
    obtain ⟨ζ, hζβ', hrt1⟩ := hr_fun.1 t1 ht1A
    have hβsubζ : SubZ β ζ := fun ξ hξβ => by
      obtain ⟨u, hu0⟩ := exists_kpair hM e0 ξ
      have huA : MemZ u A := (hA_mem u).mpr (Or.inl ⟨ξ, hξβ, hu0⟩)
      have hru := hr_left ξ u hξβ hu0
      have hu_lt : PairInZ E u t1 ∧ ¬ PairInZ E t1 u := by
        refine ⟨(hE_pair u t1 huA ht1A).mpr (Or.inr (Or.inl ⟨ξ, q0, hξβ, hu0, ht1⟩)), fun ht1u => ?_⟩
        rcases (hE_pair t1 u ht1A huA).mp ht1u with ⟨_, _, _, _, ht1', _, _⟩ | ⟨_, _, _, ht1', _⟩ | ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, hu1, _⟩
        · exact he0_ne_one (kpair_inj hM ht1 ht1').1.symm
        · exact he0_ne_one (kpair_inj hM ht1 ht1').1.symm
        · exact he0_ne_one (kpair_inj hM hu0 hu1).1
      exact (hr_lt u t1 ξ ζ huA ht1A hru hrt1).mp hu_lt
    rcases ord_le_of_sub hM hβOrd (ord_mem hβ'Ord hζβ') hβsubζ with hlt | rfl
    · exact hβ'Ord.1 ζ hζβ' β hlt
    · exact hζβ'
  -- Define the inverse map `g : (β' \ β) → β × β` by `g(ζ) = q ↔ ∃ t ∈ A, IsPairZ t one q ∧ PairInZ r t ζ`!
  let diffB_F : SFormulaJ := ∼(memJ 0 1)
  have hSafeD : SafeJ diffB_F := bandJ_not (bandJ_memJ (Or.inl (by omega)) (Or.inl (by omega)))
  obtain ⟨Dom, hDom⟩ := ax_sepJ hM diffB_F 0 (by omega) hSafeD β' (Function.update (fun _ => β) 1 β)
  have hDom_m : ∀ ζ : M, MemZ ζ Dom ↔ MemZ ζ β' ∧ ¬ MemZ ζ β := fun ζ => by
    rw [hDom ζ]; simp [diffB_F, realize_memJ]
  let gStepF : SFormulaJ := exJ 20 (memJ 20 4 ⊓ incl.onBoundedFormula (isPair 20 2 1) ⊓ incl.onBoundedFormula (pairIn 3 20 0))
  have hStepG : StepSafeJ gStepF :=
    bandJ_exJ (bandJ_inf (bandJ_inf (bandJ_memJ (Or.inl (by omega)) (Or.inl (by omega)))
      (bandJ_of_band (band_isPair (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega)))))
      (bandJ_of_band (band_pairIn (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega)))))
  let vG : ℕ → M := Function.update (Function.update (Function.update (fun _ => one) 2 one) 3 r) 4 A
  have hg_r : ∀ ζ q : M, Formula.Realize gStepF (Function.update (Function.update vG 0 ζ) 1 q) ↔
      ∃ t : M, MemZ t A ∧ IsPairZ t one q ∧ PairInZ r t ζ := fun ζ q => by
    simp only [gStepF, realize_exJ, Formula.realize_inf, realize_memJ, realize_onBoundedFormula_formula,
      r_isPair (z := 20) (a := 2) (b := 1) _ (by omega) ⟨by omega, by omega, by omega⟩ ⟨by omega, by omega⟩,
      r_pairIn (f := 3) (a := 20) (b := 0) _ (by omega)
        ⟨by omega, by omega, by omega, by omega⟩ ⟨by omega, by omega, by omega⟩, vG]
    simp [and_assoc]
  have hr_inj : ∀ t₁ t₂ ζ : M, MemZ t₁ A → MemZ t₂ A → PairInZ r t₁ ζ → PairInZ r t₂ ζ → t₁ = t₂ := by
    intro t₁ t₂ ζ ht₁ ht₂ h1 h2
    exact hE_antisym t₁ t₂ ht₁ ht₂
      ((hr_le t₁ t₂ ζ ζ ht₁ ht₂ h1 h2).mpr (Or.inr rfl))
      ((hr_le t₂ t₁ ζ ζ ht₂ ht₁ h2 h1).mpr (Or.inr rfl))
  obtain ⟨g, hg_mem, hg_p⟩ := ax_graphJ hM gStepF hStepG Dom vG (fun ζ hζD => by
    obtain ⟨hζβ', hζnβ⟩ := (hDom_m ζ).mp hζD
    obtain ⟨t, htA, hrtζ⟩ := hr_surj ζ hζβ'
    rcases (hA_mem t).mp htA with ⟨ξ, hξβ, ht0⟩ | ⟨a, b, q, ha, hb, hq, ht1⟩
    · exact absurd (hr_fun.2 t ζ ξ htA hrtζ (hr_left ξ t hξβ ht0) ▸ hξβ) hζnβ
    · refine ⟨q, (hg_r ζ q).mpr ⟨t, htA, ht1, hrtζ⟩, fun q' hq' => ?_⟩
      obtain ⟨t', ht'A, ht1', hrt'ζ⟩ := (hg_r ζ q').mp hq'
      have hteq : t' = t := hr_inj t' t ζ ht'A htA hrt'ζ hrtζ
      exact (kpair_inj hM (hteq ▸ ht1') ht1).2)
  have hE_refl : ∀ t : M, MemZ t A → PairInZ E t t := fun t htA => by
    rcases hpwo.1 t t htA htA with h | h <;> exact h
  have hr_rk : IsRankFunZ r E A β' :=
    ⟨hβ'Ord, fun t htA _ => hr_fun.1 t htA, fun t ξ₁ ξ₂ htA _ => hr_fun.2 t ξ₁ ξ₂ htA,
      fun ξ hξ => let ⟨t, htA, hrt⟩ := hr_surj ξ hξ; ⟨t, htA, hE_refl t htA, hrt⟩,
      fun x y ξ ζ hx _ hy _ => hr_le x y ξ ζ hx hy⟩
  exact ⟨β', g, ⟨hβ'Ord, hβ_lt_β', A, E, r, hA_mem,
    fun p => by
      constructor
      · intro hpE
        obtain ⟨t₁, t₂, ht₁, ht₂, hp⟩ := (hAA p).mp ((hE p).mp hpE).1
        exact ⟨t₁, t₂, ht₁, ht₂, hp, (hE_pair t₁ t₂ ht₁ ht₂).mp ⟨p, hp, hpE⟩⟩
      · rintro ⟨t₁, t₂, ht₁, ht₂, hp, hdisj⟩
        obtain ⟨p', hp', hp'E⟩ := (hE_pair t₁ t₂ ht₁ ht₂).mpr hdisj
        exact kpair_uniq hM hp hp' ▸ hp'E,
    hr_rk,
    fun p => by
      rw [hg_mem p]
      refine exists_congr fun ζ => exists_congr fun q => ?_
      rw [hDom_m ζ, hg_r ζ q]
      tauto⟩,
    fun ξ q₁ q₂ h1 h2 => by
      obtain ⟨hξD, hq1⟩ := (hg_p ξ q₁).mp h1
      obtain ⟨_, hq2⟩ := (hg_p ξ q₂).mp h2
      obtain ⟨t₁, ht₁A, ht1, hrt1⟩ := (hg_r ξ q₁).mp hq1
      obtain ⟨t₂, ht₂A, ht2, hrt2⟩ := (hg_r ξ q₂).mp hq2
      exact (kpair_inj hM (hr_inj t₁ t₂ ξ ht₁A ht₂A hrt1 hrt2 ▸ ht1) ht2).2,
    fun ξ q h1 => (hDom_m ξ).mp ((hg_p ξ q).mp h1).1,
    fun a b ha hb => by
      obtain ⟨q, hq⟩ := exists_kpair hM a b
      obtain ⟨t, ht1⟩ := exists_kpair hM one q
      have htA : MemZ t A := (hA_mem t).mpr (Or.inr ⟨a, b, q, ha, hb, hq, ht1⟩)
      obtain ⟨ζ, hζβ', hrtζ⟩ := hr_fun.1 t htA
      have hζnβ : ¬ MemZ ζ β := by
        intro hζβ
        obtain ⟨u, hu0⟩ := exists_kpair hM e0 ζ
        have huA : MemZ u A := (hA_mem u).mpr (Or.inl ⟨ζ, hζβ, hu0⟩)
        have htu : t = u := hr_inj t u ζ htA huA hrtζ (hr_left ζ u hζβ hu0)
        exact he0_ne_one (kpair_inj hM (htu ▸ ht1) hu0).1.symm
      exact ⟨ζ, q, hζβ', hζnβ, hq, (hg_p ζ q).mpr ⟨(hDom_m ζ).mpr ⟨hζβ', hζnβ⟩, (hg_r ζ q).mpr ⟨t, htA, ht1, hrtζ⟩⟩⟩⟩

private noncomputable def isASpecF (aVar bVar : ℕ) : SFormulaJ :=
  allJ 30 (memJ 30 aVar ⇔
    (exJ 31 (memJ 31 bVar ⊓ incl.onBoundedFormula (isPair 30 3 31)) ⊔
     exJ 31 (exJ 32 (exJ 33 (memJ 31 bVar ⊓ memJ 32 bVar ⊓
       incl.onBoundedFormula (isPair 33 31 32) ⊓ incl.onBoundedFormula (isPair 30 4 33))))))

private noncomputable def isESpecF (eVar aVar bVar : ℕ) : SFormulaJ :=
  allJ 30 (memJ 30 eVar ⇔ exJ 31 (exJ 32 (memJ 31 aVar ⊓ memJ 32 aVar ⊓ incl.onBoundedFormula (isPair 30 31 32) ⊓
    (exJ 33 (exJ 34 (memJ 33 bVar ⊓ memJ 34 bVar ⊓ incl.onBoundedFormula (isPair 31 3 33) ⊓
      incl.onBoundedFormula (isPair 32 3 34) ⊓ (memJ 33 34 ⊔ eqJ 33 34))) ⊔
     exJ 33 (exJ 34 (memJ 33 bVar ⊓ incl.onBoundedFormula (isPair 31 3 33) ⊓
      incl.onBoundedFormula (isPair 32 4 34))) ⊔
     exJ 33 (exJ 34 (exJ 35 (exJ 36 (exJ 37 (exJ 38
      (memJ 33 bVar ⊓ memJ 34 bVar ⊓ memJ 35 bVar ⊓ memJ 36 bVar ⊓
       incl.onBoundedFormula (isPair 37 33 34) ⊓ incl.onBoundedFormula (isPair 38 35 36) ⊓
       incl.onBoundedFormula (isPair 31 4 37) ⊓ incl.onBoundedFormula (isPair 32 4 38) ⊓
       (memJ 33 35 ⊔ (eqJ 33 35 ⊓ (memJ 34 36 ⊔ eqJ 34 36)))))))))))))

private noncomputable def canonStepF : SFormulaJ :=
  incl.onBoundedFormula (isOrdF 1) ⊓ memJ 0 1 ⊓
  exJ 20 (exJ 21 (exJ 22
    (isASpecF 20 0 ⊓ isESpecF 21 20 0 ⊓
     incl.onBoundedFormula (isRankFunF 22 21 20 1) ⊓
     allJ 30 (memJ 30 2 ⇔ exJ 31 (exJ 32
       (memJ 31 1 ⊓ ∼(memJ 31 0) ⊓ incl.onBoundedFormula (isPair 30 31 32) ⊓
        exJ 33 (memJ 33 20 ⊓ incl.onBoundedFormula (isPair 33 4 32) ⊓
          incl.onBoundedFormula (pairIn 22 33 31))))))))

omit hM in
private lemma stepSafe_canonStepF : StepSafeJ canonStepF :=
  bandJ_inf (bandJ_inf (bandJ_of_band (band_isOrdF (Or.inl (by omega))))
    (bandJ_memJ (Or.inl (by omega)) (Or.inl (by omega))))
    (bandJ_exJ (bandJ_exJ (bandJ_exJ (bandJ_inf (bandJ_inf (bandJ_inf
      (bandJ_allJ (bandJ_iff (bandJ_memJ (Or.inl (by omega)) (Or.inl (by omega)))
        (bandJ_sup
          (bandJ_exJ (bandJ_inf (bandJ_memJ (Or.inl (by omega)) (Or.inl (by omega)))
            (bandJ_of_band (band_isPair (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega))))))
          (bandJ_exJ (bandJ_exJ (bandJ_exJ (bandJ_inf (bandJ_inf (bandJ_inf
            (bandJ_memJ (Or.inl (by omega)) (Or.inl (by omega)))
            (bandJ_memJ (Or.inl (by omega)) (Or.inl (by omega))))
            (bandJ_of_band (band_isPair (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega)))))
            (bandJ_of_band (band_isPair (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega)))))))))))
      (bandJ_allJ (bandJ_iff (bandJ_memJ (Or.inl (by omega)) (Or.inl (by omega)))
        (bandJ_exJ (bandJ_exJ (bandJ_inf (bandJ_inf (bandJ_inf
          (bandJ_memJ (Or.inl (by omega)) (Or.inl (by omega)))
          (bandJ_memJ (Or.inl (by omega)) (Or.inl (by omega))))
          (bandJ_of_band (band_isPair (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega)))))
          (bandJ_sup (bandJ_sup
            (bandJ_exJ (bandJ_exJ (bandJ_inf (bandJ_inf (bandJ_inf (bandJ_inf
              (bandJ_memJ (Or.inl (by omega)) (Or.inl (by omega)))
              (bandJ_memJ (Or.inl (by omega)) (Or.inl (by omega))))
              (bandJ_of_band (band_isPair (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega)))))
              (bandJ_of_band (band_isPair (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega)))))
              (bandJ_sup (bandJ_memJ (Or.inl (by omega)) (Or.inl (by omega)))
                (bandJ_eqJ (Or.inl (by omega)) (Or.inl (by omega)))))))
            (bandJ_exJ (bandJ_exJ (bandJ_inf (bandJ_inf
              (bandJ_memJ (Or.inl (by omega)) (Or.inl (by omega)))
              (bandJ_of_band (band_isPair (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega)))))
              (bandJ_of_band (band_isPair (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega))))))))
            (bandJ_exJ (bandJ_exJ (bandJ_exJ (bandJ_exJ (bandJ_exJ (bandJ_exJ
              (bandJ_inf (bandJ_inf (bandJ_inf (bandJ_inf (bandJ_inf (bandJ_inf (bandJ_inf (bandJ_inf
                (bandJ_memJ (Or.inl (by omega)) (Or.inl (by omega)))
                (bandJ_memJ (Or.inl (by omega)) (Or.inl (by omega))))
                (bandJ_memJ (Or.inl (by omega)) (Or.inl (by omega))))
                (bandJ_memJ (Or.inl (by omega)) (Or.inl (by omega))))
                (bandJ_of_band (band_isPair (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega)))))
                (bandJ_of_band (band_isPair (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega)))))
                (bandJ_of_band (band_isPair (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega)))))
                (bandJ_of_band (band_isPair (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega)))))
                (bandJ_sup (bandJ_memJ (Or.inl (by omega)) (Or.inl (by omega)))
                  (bandJ_inf (bandJ_eqJ (Or.inl (by omega)) (Or.inl (by omega)))
                    (bandJ_sup (bandJ_memJ (Or.inl (by omega)) (Or.inl (by omega)))
                      (bandJ_eqJ (Or.inl (by omega)) (Or.inl (by omega))))))))))))))))))))
      (bandJ_of_band (band_isRankFunF (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega)))))
      (bandJ_allJ (bandJ_iff (bandJ_memJ (Or.inl (by omega)) (Or.inl (by omega)))
        (bandJ_exJ (bandJ_exJ (bandJ_inf (bandJ_inf (bandJ_inf
          (bandJ_memJ (Or.inl (by omega)) (Or.inl (by omega)))
          (bandJ_not (bandJ_memJ (Or.inl (by omega)) (Or.inl (by omega)))))
          (bandJ_of_band (band_isPair (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega)))))
          (bandJ_exJ (bandJ_inf (bandJ_inf
            (bandJ_memJ (Or.inl (by omega)) (Or.inl (by omega)))
            (bandJ_of_band (band_isPair (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega)))))
            (bandJ_of_band (band_pairIn (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega)))))))))))))))

omit hM in
private lemma r_canonStepF {e0 one : M} (v : ℕ → M) (hv3 : v 3 = e0) (hv4 : v 4 = one) :
    Formula.Realize canonStepF v ↔ CanonStep e0 one (v 0) (v 1) (v 2) := by
  have hisA_r : ∀ (w : ℕ → M), w 3 = e0 → w 4 = one →
      (Formula.Realize (isASpecF 20 0) w ↔
        ∀ t : M, MemZ t (w 20) ↔ (∃ ξ : M, MemZ ξ (w 0) ∧ IsPairZ t e0 ξ) ∨
          (∃ a b q : M, MemZ a (w 0) ∧ MemZ b (w 0) ∧ IsPairZ q a b ∧ IsPairZ t one q)) := by
    intro w hw3 hw4
    simp only [isASpecF, realize_allJ, realize_exJ, Formula.realize_iff, Formula.realize_sup,
      Formula.realize_inf, realize_memJ, realize_onBoundedFormula_formula,
      r_isPair (z := 30) (a := 3) (b := 31) _ (by omega) ⟨by omega, by omega, by omega⟩ ⟨by omega, by omega⟩,
      r_isPair (z := 33) (a := 31) (b := 32) _ (by omega) ⟨by omega, by omega, by omega⟩ ⟨by omega, by omega⟩,
      r_isPair (z := 30) (a := 4) (b := 33) _ (by omega) ⟨by omega, by omega, by omega⟩ ⟨by omega, by omega⟩]
    simp only [Function.update_self,
      Function.update_of_ne (by omega : (20 : ℕ) ≠ 30),
      Function.update_of_ne (by omega : (0 : ℕ) ≠ 30), Function.update_of_ne (by omega : (0 : ℕ) ≠ 31),
      Function.update_of_ne (by omega : (0 : ℕ) ≠ 32), Function.update_of_ne (by omega : (0 : ℕ) ≠ 33),
      Function.update_of_ne (by omega : (3 : ℕ) ≠ 30), Function.update_of_ne (by omega : (3 : ℕ) ≠ 31),
      Function.update_of_ne (by omega : (4 : ℕ) ≠ 30), Function.update_of_ne (by omega : (4 : ℕ) ≠ 31),
      Function.update_of_ne (by omega : (4 : ℕ) ≠ 32), Function.update_of_ne (by omega : (4 : ℕ) ≠ 33),
      Function.update_of_ne (by omega : (30 : ℕ) ≠ 31), Function.update_of_ne (by omega : (30 : ℕ) ≠ 32),
      Function.update_of_ne (by omega : (30 : ℕ) ≠ 33), Function.update_of_ne (by omega : (31 : ℕ) ≠ 32),
      Function.update_of_ne (by omega : (31 : ℕ) ≠ 33), Function.update_of_ne (by omega : (32 : ℕ) ≠ 33),
      hw3, hw4, and_assoc]
  have hisE_r : ∀ (w : ℕ → M), w 3 = e0 → w 4 = one →
      (Formula.Realize (isESpecF 21 20 0) w ↔
        ∀ p : M, MemZ p (w 21) ↔ ∃ t₁ t₂ : M, MemZ t₁ (w 20) ∧ MemZ t₂ (w 20) ∧ IsPairZ p t₁ t₂ ∧
          ((∃ ξ₁ ξ₂ : M, MemZ ξ₁ (w 0) ∧ MemZ ξ₂ (w 0) ∧ IsPairZ t₁ e0 ξ₁ ∧ IsPairZ t₂ e0 ξ₂ ∧ (MemZ ξ₁ ξ₂ ∨ ξ₁ = ξ₂)) ∨
           (∃ ξ₁ q₂ : M, MemZ ξ₁ (w 0) ∧ IsPairZ t₁ e0 ξ₁ ∧ IsPairZ t₂ one q₂) ∨
           (∃ a₁ b₁ a₂ b₂ q₁ q₂ : M, MemZ a₁ (w 0) ∧ MemZ b₁ (w 0) ∧ MemZ a₂ (w 0) ∧ MemZ b₂ (w 0) ∧
             IsPairZ q₁ a₁ b₁ ∧ IsPairZ q₂ a₂ b₂ ∧ IsPairZ t₁ one q₁ ∧ IsPairZ t₂ one q₂ ∧
             (MemZ a₁ a₂ ∨ (a₁ = a₂ ∧ (MemZ b₁ b₂ ∨ b₁ = b₂)))))) := by
    intro w hw3 hw4
    simp only [isESpecF, realize_allJ, realize_exJ, Formula.realize_iff, Formula.realize_sup,
      Formula.realize_inf, realize_memJ, realize_eqJ, realize_onBoundedFormula_formula,
      r_isPair (z := 30) (a := 31) (b := 32) _ (by omega) ⟨by omega, by omega, by omega⟩ ⟨by omega, by omega⟩,
      r_isPair (z := 31) (a := 3) (b := 33) _ (by omega) ⟨by omega, by omega, by omega⟩ ⟨by omega, by omega⟩,
      r_isPair (z := 32) (a := 3) (b := 34) _ (by omega) ⟨by omega, by omega, by omega⟩ ⟨by omega, by omega⟩,
      r_isPair (z := 32) (a := 4) (b := 34) _ (by omega) ⟨by omega, by omega, by omega⟩ ⟨by omega, by omega⟩,
      r_isPair (z := 37) (a := 33) (b := 34) _ (by omega) ⟨by omega, by omega, by omega⟩ ⟨by omega, by omega⟩,
      r_isPair (z := 38) (a := 35) (b := 36) _ (by omega) ⟨by omega, by omega, by omega⟩ ⟨by omega, by omega⟩,
      r_isPair (z := 31) (a := 4) (b := 37) _ (by omega) ⟨by omega, by omega, by omega⟩ ⟨by omega, by omega⟩,
      r_isPair (z := 32) (a := 4) (b := 38) _ (by omega) ⟨by omega, by omega, by omega⟩ ⟨by omega, by omega⟩]
    simp only [Function.update_self,
      Function.update_of_ne (by omega : (21 : ℕ) ≠ 30),
      Function.update_of_ne (by omega : (20 : ℕ) ≠ 30), Function.update_of_ne (by omega : (20 : ℕ) ≠ 31),
      Function.update_of_ne (by omega : (20 : ℕ) ≠ 32),
      Function.update_of_ne (by omega : (0 : ℕ) ≠ 30), Function.update_of_ne (by omega : (0 : ℕ) ≠ 31),
      Function.update_of_ne (by omega : (0 : ℕ) ≠ 32), Function.update_of_ne (by omega : (0 : ℕ) ≠ 33),
      Function.update_of_ne (by omega : (0 : ℕ) ≠ 34), Function.update_of_ne (by omega : (0 : ℕ) ≠ 35),
      Function.update_of_ne (by omega : (0 : ℕ) ≠ 36), Function.update_of_ne (by omega : (0 : ℕ) ≠ 37),
      Function.update_of_ne (by omega : (0 : ℕ) ≠ 38),
      Function.update_of_ne (by omega : (3 : ℕ) ≠ 30), Function.update_of_ne (by omega : (3 : ℕ) ≠ 31),
      Function.update_of_ne (by omega : (3 : ℕ) ≠ 32), Function.update_of_ne (by omega : (3 : ℕ) ≠ 33),
      Function.update_of_ne (by omega : (3 : ℕ) ≠ 34),
      Function.update_of_ne (by omega : (4 : ℕ) ≠ 30), Function.update_of_ne (by omega : (4 : ℕ) ≠ 31),
      Function.update_of_ne (by omega : (4 : ℕ) ≠ 32), Function.update_of_ne (by omega : (4 : ℕ) ≠ 33),
      Function.update_of_ne (by omega : (4 : ℕ) ≠ 34), Function.update_of_ne (by omega : (4 : ℕ) ≠ 35),
      Function.update_of_ne (by omega : (4 : ℕ) ≠ 36), Function.update_of_ne (by omega : (4 : ℕ) ≠ 37),
      Function.update_of_ne (by omega : (4 : ℕ) ≠ 38),
      Function.update_of_ne (by omega : (30 : ℕ) ≠ 31), Function.update_of_ne (by omega : (30 : ℕ) ≠ 32),
      Function.update_of_ne (by omega : (31 : ℕ) ≠ 32), Function.update_of_ne (by omega : (31 : ℕ) ≠ 33),
      Function.update_of_ne (by omega : (31 : ℕ) ≠ 34), Function.update_of_ne (by omega : (31 : ℕ) ≠ 35),
      Function.update_of_ne (by omega : (31 : ℕ) ≠ 36), Function.update_of_ne (by omega : (31 : ℕ) ≠ 37),
      Function.update_of_ne (by omega : (31 : ℕ) ≠ 38),
      Function.update_of_ne (by omega : (32 : ℕ) ≠ 33), Function.update_of_ne (by omega : (32 : ℕ) ≠ 34),
      Function.update_of_ne (by omega : (32 : ℕ) ≠ 35), Function.update_of_ne (by omega : (32 : ℕ) ≠ 36),
      Function.update_of_ne (by omega : (32 : ℕ) ≠ 37), Function.update_of_ne (by omega : (32 : ℕ) ≠ 38),
      Function.update_of_ne (by omega : (33 : ℕ) ≠ 34), Function.update_of_ne (by omega : (33 : ℕ) ≠ 35),
      Function.update_of_ne (by omega : (33 : ℕ) ≠ 36), Function.update_of_ne (by omega : (33 : ℕ) ≠ 37),
      Function.update_of_ne (by omega : (33 : ℕ) ≠ 38),
      Function.update_of_ne (by omega : (34 : ℕ) ≠ 35), Function.update_of_ne (by omega : (34 : ℕ) ≠ 36),
      Function.update_of_ne (by omega : (34 : ℕ) ≠ 37), Function.update_of_ne (by omega : (34 : ℕ) ≠ 38),
      Function.update_of_ne (by omega : (35 : ℕ) ≠ 36), Function.update_of_ne (by omega : (35 : ℕ) ≠ 37),
      Function.update_of_ne (by omega : (35 : ℕ) ≠ 38),
      Function.update_of_ne (by omega : (36 : ℕ) ≠ 37), Function.update_of_ne (by omega : (36 : ℕ) ≠ 38),
      Function.update_of_ne (by omega : (37 : ℕ) ≠ 38),
      hw3, hw4, and_assoc, or_assoc]
  simp only [canonStepF, CanonStep, realize_exJ, realize_allJ, Formula.realize_inf,
    Formula.realize_iff, Formula.realize_not, realize_memJ, realize_onBoundedFormula_formula,
    r_isOrdF (α := 1) _ (Or.inl (by omega)),
    r_isRankFunF (r := 22) (E := 21) (X := 20) (α := 1) _ (by omega) (by omega) (by omega) (by omega),
    r_isPair (z := 30) (a := 31) (b := 32) _ (by omega) ⟨by omega, by omega, by omega⟩ ⟨by omega, by omega⟩,
    r_isPair (z := 33) (a := 4) (b := 32) _ (by omega) ⟨by omega, by omega, by omega⟩ ⟨by omega, by omega⟩,
    r_pairIn (f := 22) (a := 33) (b := 31) _ (by omega)
      ⟨by omega, by omega, by omega, by omega⟩ ⟨by omega, by omega, by omega⟩]
  rw [and_assoc]
  refine and_congr Iff.rfl (and_congr Iff.rfl (exists_congr fun A => exists_congr fun E => exists_congr fun r => ?_))
  rw [hisA_r _ (by simp [hv3]) (by simp [hv4]), hisE_r _ (by simp [hv3]) (by simp [hv4])]
  simp only [Function.update_self,
    Function.update_of_ne (by omega : (0 : ℕ) ≠ 20), Function.update_of_ne (by omega : (0 : ℕ) ≠ 21),
    Function.update_of_ne (by omega : (0 : ℕ) ≠ 22), Function.update_of_ne (by omega : (0 : ℕ) ≠ 30),
    Function.update_of_ne (by omega : (0 : ℕ) ≠ 31), Function.update_of_ne (by omega : (0 : ℕ) ≠ 32),
    Function.update_of_ne (by omega : (1 : ℕ) ≠ 20), Function.update_of_ne (by omega : (1 : ℕ) ≠ 21),
    Function.update_of_ne (by omega : (1 : ℕ) ≠ 22), Function.update_of_ne (by omega : (1 : ℕ) ≠ 30),
    Function.update_of_ne (by omega : (1 : ℕ) ≠ 31), Function.update_of_ne (by omega : (1 : ℕ) ≠ 32),
    Function.update_of_ne (by omega : (2 : ℕ) ≠ 20), Function.update_of_ne (by omega : (2 : ℕ) ≠ 21),
    Function.update_of_ne (by omega : (2 : ℕ) ≠ 22), Function.update_of_ne (by omega : (2 : ℕ) ≠ 30),
    Function.update_of_ne (by omega : (4 : ℕ) ≠ 20), Function.update_of_ne (by omega : (4 : ℕ) ≠ 21),
    Function.update_of_ne (by omega : (4 : ℕ) ≠ 22), Function.update_of_ne (by omega : (4 : ℕ) ≠ 30),
    Function.update_of_ne (by omega : (4 : ℕ) ≠ 31), Function.update_of_ne (by omega : (4 : ℕ) ≠ 32),
    Function.update_of_ne (by omega : (4 : ℕ) ≠ 33),
    Function.update_of_ne (by omega : (20 : ℕ) ≠ 21), Function.update_of_ne (by omega : (20 : ℕ) ≠ 22),
    Function.update_of_ne (by omega : (20 : ℕ) ≠ 30), Function.update_of_ne (by omega : (20 : ℕ) ≠ 31),
    Function.update_of_ne (by omega : (20 : ℕ) ≠ 32), Function.update_of_ne (by omega : (20 : ℕ) ≠ 33),
    Function.update_of_ne (by omega : (21 : ℕ) ≠ 22),
    Function.update_of_ne (by omega : (22 : ℕ) ≠ 30), Function.update_of_ne (by omega : (22 : ℕ) ≠ 31),
    Function.update_of_ne (by omega : (22 : ℕ) ≠ 32), Function.update_of_ne (by omega : (22 : ℕ) ≠ 33),
    Function.update_of_ne (by omega : (30 : ℕ) ≠ 31), Function.update_of_ne (by omega : (30 : ℕ) ≠ 32),
    Function.update_of_ne (by omega : (31 : ℕ) ≠ 32), Function.update_of_ne (by omega : (31 : ℕ) ≠ 33),
    Function.update_of_ne (by omega : (32 : ℕ) ≠ 33), hv4, and_assoc]

private lemma canonStep_uniq {e0 one β β₁ g₁ β₂ g₂ : M}
    (h1 : CanonStep e0 one β β₁ g₁) (h2 : CanonStep e0 one β β₂ g₂) : β₁ = β₂ ∧ g₁ = g₂ := by
  obtain ⟨_, _, A₁, E₁, r₁, hA₁, hE₁, hr₁, hg₁⟩ := h1
  obtain ⟨_, _, A₂, E₂, r₂, hA₂, hE₂, hr₂, hg₂⟩ := h2
  have hAeq : A₁ = A₂ := ax_ext hM A₁ A₂ fun t => (hA₁ t).trans (hA₂ t).symm
  subst hAeq
  have hEeq : E₁ = E₂ := ax_ext hM E₁ E₂ fun p => (hE₁ p).trans (hE₂ p).symm
  subst hEeq
  obtain ⟨hβeq, hreq⟩ := rankFun_uniq hM hr₁ hr₂
  subst hβeq
  have hErefl : ∀ t : M, MemZ t A₁ → PairInZ E₁ t t := fun t htA => by
    obtain ⟨p, hp⟩ := exists_kpair hM t t
    refine ⟨p, hp, (hE₁ p).mpr ⟨t, t, htA, htA, hp, ?_⟩⟩
    rcases (hA₁ t).mp htA with ⟨ξ, hξ, ht0⟩ | ⟨a, b, q, ha, hb, hq, ht1⟩
    · exact Or.inl ⟨ξ, ξ, hξ, hξ, ht0, ht0, Or.inr rfl⟩
    · exact Or.inr (Or.inr ⟨a, b, a, b, q, q, ha, hb, ha, hb, hq, hq, ht1, ht1, Or.inr ⟨rfl, Or.inr rfl⟩⟩)
  refine ⟨rfl, ax_ext hM g₁ g₂ fun p => ?_⟩
  rw [hg₁ p, hg₂ p]
  refine exists_congr fun ζ => exists_congr fun q => and_congr_right fun _ =>
    and_congr_right fun _ => and_congr_right fun _ => exists_congr fun t =>
    and_congr_right fun htA => and_congr_right fun _ => ?_
  constructor
  · intro hr1t
    obtain ⟨ζ', _, hr2t⟩ := hr₂.2.1 t htA (hErefl t htA)
    exact (hreq t ζ ζ' htA (hErefl t htA) hr1t hr2t) ▸ hr2t
  · intro hr2t
    obtain ⟨ζ', _, hr1t⟩ := hr₁.2.1 t htA (hErefl t htA)
    exact (hreq t ζ' ζ htA (hErefl t htA) hr1t hr2t).symm ▸ hr1t

/-- Hessenberg-free construction in pure `ZF`: above any infinite ordinal `β₀`, there exists an ordinal `η > β₀`
and a partial surjection `p : η ⇀ η × η`. -/
private lemma exists_ord_with_pair_surj {w β₀ : M} (hw : IsOmegaZ w) (hβ₀ : IsOrdZ β₀)
    (hβ₀_inf : SubZ w β₀) :
    ∃ η p : M, IsOrdZ η ∧ MemZ β₀ η ∧
      (∀ x y₁ y₂ : M, MemZ x η → PairInZ p x y₁ → PairInZ p x y₂ → y₁ = y₂) ∧
      (∀ a b : M, MemZ a η → MemZ b η → ∃ ξ q : M, MemZ ξ η ∧ IsPairZ q a b ∧ PairInZ p ξ q) := by
  obtain ⟨e0, he0, he0w⟩ := hw.1.1
  obtain ⟨one, hone, honew⟩ := hw.1.2 e0 he0w
  have he0_ne_one : e0 ≠ one := fun h => mem_irrefl hM e0 (h ▸ (hone e0).mpr (Or.inr rfl))
  let vC : ℕ → M := Function.update (Function.update (fun _ => e0) 3 e0) 4 one
  have hStepCanon : StepSafeJ canonStepF := stepSafe_canonStepF
  have hcanon_r : ∀ β β' g : M,
      Formula.Realize canonStepF (Function.update (Function.update (Function.update vC 0 β) 1 β') 2 g) ↔
        CanonStep e0 one β β' g := fun β β' g => by
    simpa [vC] using r_canonStepF (e0 := e0) (one := one)
      (Function.update (Function.update (Function.update vC 0 β) 1 β') 2 g) (by simp [vC]) (by simp [vC])
  -- Build the `ω`-sequence `n ↦ β_n` with `β_0 = β₀` and `∃ g, CanonStep e0 one β_n β_{n+1} g` via `omega_indJ`!
  let nextBF : SFormulaJ := exJ 2 canonStepF
  have hStepNextB : StepSafeJ nextBF := bandJ_exJ hStepCanon
  let isBSeqF : SFormulaJ :=
    exJ 200 (incl.onBoundedFormula (isSucc 200 100) ⊓
      allJ 201 (memJ 201 101 ⟹ exJ 202 (memJ 202 200 ⊓ exJ 203 (incl.onBoundedFormula (isPair 201 202 203)))) ⊓
      allJ 202 (memJ 202 200 ⟹ exJ 203 (incl.onBoundedFormula (isOrdF 203) ⊓ incl.onBoundedFormula (pairIn 101 202 203))) ⊓
      allJ 202 (allJ 203 (allJ 204 ((incl.onBoundedFormula (pairIn 101 202 203) ⊓ incl.onBoundedFormula (pairIn 101 202 204)) ⟹ eqJ 203 204))) ⊓
      allJ 205 (incl.onBoundedFormula (isEmpty 205) ⟹ incl.onBoundedFormula (pairIn 101 205 102)) ⊓
      allJ 202 (allJ 206 (allJ 0 (allJ 1
        ((memJ 202 100 ⊓ incl.onBoundedFormula (isSucc 206 202) ⊓
          incl.onBoundedFormula (pairIn 101 202 0) ⊓ incl.onBoundedFormula (pairIn 101 206 1)) ⟹ nextBF)))))
  have hBandBSeq : BandJ 207 isBSeqF :=
    bandJ_exJ (bandJ_inf (bandJ_inf (bandJ_inf (bandJ_inf (bandJ_inf
      (bandJ_of_band (band_isSucc (B := 207) (Or.inl (by omega)) (Or.inl (by omega))))
      (bandJ_allJ (bandJ_imp (bandJ_memJ (B := 207) (Or.inl (by omega)) (Or.inl (by omega)))
        (bandJ_exJ (bandJ_inf (bandJ_memJ (B := 207) (Or.inl (by omega)) (Or.inl (by omega)))
          (bandJ_exJ (bandJ_of_band (band_isPair (B := 207) (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega))))))))))
      (bandJ_allJ (bandJ_imp (bandJ_memJ (B := 207) (Or.inl (by omega)) (Or.inl (by omega)))
        (bandJ_exJ (bandJ_inf (bandJ_of_band (band_isOrdF (B := 207) (Or.inl (by omega))))
          (bandJ_of_band (band_pairIn (B := 207) (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega)))))))))
      (bandJ_allJ (bandJ_allJ (bandJ_allJ (bandJ_imp
        (bandJ_inf (bandJ_of_band (band_pairIn (B := 207) (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega))))
          (bandJ_of_band (band_pairIn (B := 207) (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega)))))
        (bandJ_eqJ (B := 207) (Or.inl (by omega)) (Or.inl (by omega))))))))
      (bandJ_allJ (bandJ_imp (bandJ_of_band (band_isEmpty (B := 207) (Or.inl (by omega))))
        (bandJ_of_band (band_pairIn (B := 207) (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega)))))))
      (bandJ_allJ (bandJ_allJ (bandJ_allJ (bandJ_allJ (bandJ_imp
        (bandJ_inf (bandJ_inf (bandJ_inf (bandJ_memJ (B := 207) (Or.inl (by omega)) (Or.inl (by omega)))
          (bandJ_of_band (band_isSucc (B := 207) (Or.inl (by omega)) (Or.inl (by omega)))))
          (bandJ_of_band (band_pairIn (B := 207) (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega)))))
          (bandJ_of_band (band_pairIn (B := 207) (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega)))))
        (bandJ_mono (by omega) hStepNextB)))))))
  have hSafeBSeq : SafeJ isBSeqF := bandJ_mono (by omega) hBandBSeq
  let IsBSeq (n s : M) : Prop :=
    ∃ a : M, IsSuccZ a n ∧
      (∀ p : M, MemZ p s → ∃ k : M, MemZ k a ∧ ∃ v : M, IsPairZ p k v) ∧
      (∀ k : M, MemZ k a → ∃ v : M, IsOrdZ v ∧ PairInZ s k v) ∧
      (∀ k v₁ v₂ : M, PairInZ s k v₁ → PairInZ s k v₂ → v₁ = v₂) ∧
      (∀ e : M, IsEmpZ e → PairInZ s e β₀) ∧
      (∀ k k' v₁ v₂ : M, MemZ k n → IsSuccZ k' k → PairInZ s k v₁ → PairInZ s k' v₂ →
        ∃ g : M, CanonStep e0 one v₁ v₂ g)
  let vBSeq : ℕ → M := Function.update vC 102 β₀
  have hbseq_r : ∀ n s : M,
      Formula.Realize isBSeqF (Function.update (Function.update vBSeq 100 n) 101 s) ↔ IsBSeq n s := fun n s => by
    have hnext_c : ∀ a k k' v₁ v₂ : M,
        Formula.Realize nextBF
          (Function.update (Function.update (Function.update (Function.update (Function.update
            (Function.update (Function.update vBSeq 100 n) 101 s) 200 a) 202 k) 206 k') 0 v₁) 1 v₂) ↔
        ∃ g : M, CanonStep e0 one v₁ v₂ g := by
      intro a k k' v₁ v₂
      simp only [nextBF, realize_exJ]
      refine exists_congr fun g => ?_
      rw [← hcanon_r v₁ v₂ g]
      refine realize_congr_freeVar fun r hr => ?_
      have hbr := hStepCanon r hr
      by_cases h2 : r = 2
      · subst h2; simp
      · by_cases h1 : r = 1
        · subst h1; simp [h2]
        · by_cases h0 : r = 0
          · subst h0; simp [h1, h2]
          · have h100 : r ≠ 100 := by rcases hbr with h | h <;> omega
            have h101 : r ≠ 101 := by rcases hbr with h | h <;> omega
            have h102 : r ≠ 102 := by rcases hbr with h | h <;> omega
            have h200 : r ≠ 200 := by rcases hbr with h | h <;> omega
            have h202 : r ≠ 202 := by rcases hbr with h | h <;> omega
            have h206 : r ≠ 206 := by rcases hbr with h | h <;> omega
            simp [vBSeq, h0, h1, h2, h100, h101, h102, h200, h202, h206]
    simp only [isBSeqF, IsBSeq, realize_exJ, realize_allJ, Formula.realize_inf, Formula.realize_imp,
      realize_memJ, realize_eqJ, realize_onBoundedFormula_formula,
      r_isSucc (s := 200) (z := 100) _ (by omega) (by omega),
      r_isPair (z := 201) (a := 202) (b := 203) _ (by omega) ⟨by omega, by omega, by omega⟩ ⟨by omega, by omega⟩,
      r_isOrdF (α := 203) _ (Or.inl (by omega)),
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
      hnext_c]
    simp only [Function.update_self, vBSeq,
      Function.update_of_ne (by omega : (100 : ℕ) ≠ 101), Function.update_of_ne (by omega : (100 : ℕ) ≠ 200),
      Function.update_of_ne (by omega : (100 : ℕ) ≠ 202), Function.update_of_ne (by omega : (100 : ℕ) ≠ 206),
      Function.update_of_ne (by omega : (100 : ℕ) ≠ 0), Function.update_of_ne (by omega : (100 : ℕ) ≠ 1),
      Function.update_of_ne (by omega : (101 : ℕ) ≠ 200), Function.update_of_ne (by omega : (101 : ℕ) ≠ 201),
      Function.update_of_ne (by omega : (101 : ℕ) ≠ 202), Function.update_of_ne (by omega : (101 : ℕ) ≠ 203),
      Function.update_of_ne (by omega : (101 : ℕ) ≠ 204), Function.update_of_ne (by omega : (101 : ℕ) ≠ 205),
      Function.update_of_ne (by omega : (101 : ℕ) ≠ 206), Function.update_of_ne (by omega : (101 : ℕ) ≠ 0),
      Function.update_of_ne (by omega : (101 : ℕ) ≠ 1),
      Function.update_of_ne (by omega : (102 : ℕ) ≠ 100), Function.update_of_ne (by omega : (102 : ℕ) ≠ 101),
      Function.update_of_ne (by omega : (102 : ℕ) ≠ 200), Function.update_of_ne (by omega : (102 : ℕ) ≠ 205),
      Function.update_of_ne (by omega : (200 : ℕ) ≠ 201), Function.update_of_ne (by omega : (200 : ℕ) ≠ 202),
      Function.update_of_ne (by omega : (202 : ℕ) ≠ 203),
      Function.update_of_ne (by omega : (202 : ℕ) ≠ 204), Function.update_of_ne (by omega : (202 : ℕ) ≠ 206),
      Function.update_of_ne (by omega : (202 : ℕ) ≠ 0), Function.update_of_ne (by omega : (202 : ℕ) ≠ 1),
      Function.update_of_ne (by omega : (203 : ℕ) ≠ 204), Function.update_of_ne (by omega : (206 : ℕ) ≠ 0),
      Function.update_of_ne (by omega : (206 : ℕ) ≠ 1), Function.update_of_ne (by omega : (0 : ℕ) ≠ 1)]
    refine exists_congr fun a => ?_
    constructor
    · rintro ⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩
      exact ⟨h1, h2, h3, fun k v1 v2 p1 p2 => h4 k v1 v2 ⟨p1, p2⟩, h5,
        fun k k' v1 v2 a1 a2 a3 a4 => h6 k k' v1 v2 ⟨⟨⟨a1, a2⟩, a3⟩, a4⟩⟩
    · rintro ⟨h1, h2, h3, h4, h5, h6⟩
      exact ⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, fun k v1 v2 ⟨p1, p2⟩ => h4 k v1 v2 p1 p2⟩, h5⟩,
        fun k k' v1 v2 ⟨⟨⟨a1, a2⟩, a3⟩, a4⟩ => h6 k k' v1 v2 a1 a2 a3 a4⟩
  -- Uniqueness & agreement of `IsBSeq` on `w`, and existence for all `n ∈ w` by `omega_indJ`!
  have hbseq_agree : ∀ n₁ n₂ s₁ s₂ : M, MemZ n₁ w → MemZ n₂ w → IsBSeq n₁ s₁ → IsBSeq n₂ s₂ →
      ∀ k v₁ v₂ : M, PairInZ s₁ k v₁ → PairInZ s₂ k v₂ → v₁ = v₂ := by
    intro n₁ n₂ s₁ s₂ hn₁w hn₂w h1 h2
    obtain ⟨a₁, ha₁, h1_p, h1_d, h1_f, h1_0, h1_st⟩ := h1
    obtain ⟨a₂, ha₂, h2_p, h2_d, h2_f, h2_0, h2_st⟩ := h2
    let eqAtF : SFormulaJ := allJ 20 (allJ 21
      ((incl.onBoundedFormula (pairIn 1 0 20) ⊓ incl.onBoundedFormula (pairIn 2 0 21)) ⟹ eqJ 20 21))
    have hSafeEq : SafeJ eqAtF :=
      bandJ_allJ (bandJ_allJ (bandJ_imp
        (bandJ_inf (bandJ_of_band (band_pairIn (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega))))
          (bandJ_of_band (band_pairIn (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega)))))
        (bandJ_eqJ (Or.inl (by omega)) (Or.inl (by omega)))))
    let env : ℕ → M := Function.update (Function.update (fun _ => s₁) 1 s₁) 2 s₂
    have heq_r : ∀ k : M, Formula.Realize eqAtF (Function.update env 0 k) ↔
        ∀ v₁ v₂ : M, PairInZ s₁ k v₁ → PairInZ s₂ k v₂ → v₁ = v₂ := fun k => by
      simp only [eqAtF, realize_allJ, Formula.realize_imp, Formula.realize_inf, realize_eqJ,
        realize_onBoundedFormula_formula,
        r_pairIn (f := 1) (a := 0) (b := 20) _ (by omega)
          ⟨by omega, by omega, by omega, by omega⟩ ⟨by omega, by omega, by omega⟩,
        r_pairIn (f := 2) (a := 0) (b := 21) _ (by omega)
          ⟨by omega, by omega, by omega, by omega⟩ ⟨by omega, by omega, by omega⟩, env]
      simp [and_imp]
    have h_all : ∀ k : M, MemZ k w → ∀ v₁ v₂ : M, PairInZ s₁ k v₁ → PairInZ s₂ k v₂ → v₁ = v₂ := by
      have hind := omega_indJ hM hw eqAtF 0 (by omega) hSafeEq env
        (fun e he => (heq_r e).mpr fun v₁ v₂ p1 p2 => (h1_f e v₁ β₀ p1 (h1_0 e he)).trans (h2_f e v₂ β₀ p2 (h2_0 e he)).symm)
        (fun k k' hkw hk' ih => (heq_r k').mpr fun v₁ v₂ p1 p2 => by
          have hk'a1 : MemZ k' a₁ := by
            obtain ⟨p, hp, hps⟩ := p1; obtain ⟨m, hm, _, hp'⟩ := h1_p p hps; rwa [(kpair_inj hM hp hp').1]
          have hk'a2 : MemZ k' a₂ := by
            obtain ⟨p, hp, hps⟩ := p2; obtain ⟨m, hm, _, hp'⟩ := h2_p p hps; rwa [(kpair_inj hM hp hp').1]
          have hkn1 : MemZ k n₁ := by
            rcases (ha₁ k').mp hk'a1 with hlt | heq
            · exact (ord_mem (omega_ord hM hw) hn₁w).1 k' hlt k ((hk' k).mpr (Or.inr rfl))
            · rw [heq] at hk'; exact (hk' k).mpr (Or.inr rfl)
          have hkn2 : MemZ k n₂ := by
            rcases (ha₂ k').mp hk'a2 with hlt | heq
            · exact (ord_mem (omega_ord hM hw) hn₂w).1 k' hlt k ((hk' k).mpr (Or.inr rfl))
            · rw [heq] at hk'; exact (hk' k).mpr (Or.inr rfl)
          obtain ⟨u₁, _, hu₁⟩ := h1_d k ((ha₁ k).mpr (Or.inl hkn1))
          obtain ⟨u₂, _, hu₂⟩ := h2_d k ((ha₂ k).mpr (Or.inl hkn2))
          have hueq : u₁ = u₂ := (heq_r k).mp ih u₁ u₂ hu₁ hu₂
          obtain ⟨g₁, hg₁⟩ := h1_st k k' u₁ v₁ hkn1 hk' hu₁ p1
          obtain ⟨g₂, hg₂⟩ := h2_st k k' u₂ v₂ hkn2 hk' hu₂ p2
          exact (canonStep_uniq hM hg₁ (hueq ▸ hg₂)).1)
      intro k hkw; exact (heq_r k).mp (hind k hkw)
    intro k v₁ v₂ p1 p2
    have hka1 : MemZ k a₁ := by
      obtain ⟨p, hp, hps⟩ := p1; obtain ⟨m, hm, _, hp'⟩ := h1_p p hps; rwa [(kpair_inj hM hp hp').1]
    have hkw : MemZ k w := by
      rcases (ha₁ k).mp hka1 with hlt | rfl
      · exact (omega_ord hM hw).1 n₁ hn₁w k hlt
      · exact hn₁w
    exact h_all k hkw v₁ v₂ p1 p2
  have hbseq_ex : ∀ n : M, MemZ n w → ∃ s : M, IsBSeq n s := by
    let exF : SFormulaJ := exJ 101 isBSeqF
    have hSafeEx : SafeJ exF := bandJ_exJ hSafeBSeq
    have hex_r : ∀ n : M, Formula.Realize exF (Function.update vBSeq 100 n) ↔ ∃ s : M, IsBSeq n s := fun n => by
      simp only [exF, realize_exJ]
      exact exists_congr fun s => hbseq_r n s
    have hind := omega_indJ hM hw exF 100 (by omega) hSafeEx vBSeq
      (fun e he => (hex_r e).mpr (by
        obtain ⟨a, ha⟩ := exists_succ hM e
        obtain ⟨p0, hp0⟩ := exists_kpair hM e β₀
        obtain ⟨s, hs⟩ := exists_sing hM p0
        have hsp : ∀ k v : M, PairInZ s k v ↔ k = e ∧ v = β₀ := fun k v => by
          constructor
          · rintro ⟨p, hp, hps⟩; rw [(hs p).mp hps] at hp; exact kpair_inj hM hp hp0
          · rintro ⟨rfl, rfl⟩; exact ⟨p0, hp0, (hs p0).mpr rfl⟩
        refine ⟨s, a, ha, ?_, ?_, ?_, ?_, ?_⟩
        · intro p hps; rw [(hs p).mp hps]; exact ⟨e, (ha e).mpr (Or.inr rfl), β₀, hp0⟩
        · intro k hka
          rcases (ha k).mp hka with hke | hkeq
          · exact absurd hke (he k)
          · exact ⟨β₀, hβ₀, (hsp k β₀).mpr ⟨hkeq, rfl⟩⟩
        · intro k v₁ v₂ h1 h2; rw [((hsp k v₁).mp h1).2, ((hsp k v₂).mp h2).2]
        · intro e' he'; exact (hsp e' β₀).mpr ⟨emp_uniq hM he' he, rfl⟩
        · intro k _ _ _ hke; exact absurd hke (he k)))
      (fun n n' hnw hn' ih => (hex_r n').mpr (by
        obtain ⟨sn, a, ha, h_p, h_d, h_f, h_0, h_st⟩ := (hex_r n).mp ih
        rw [succ_uniq hM ha hn'] at h_p h_d
        obtain ⟨vn, hvnOrd, hvn⟩ := h_d n ((hn' n).mpr (Or.inr rfl))
        -- Show `vn` is nonempty (`e0 ∈ β₀ ≤ vn`)!
        have hvn_ne : ∃ z : M, MemZ z vn := by
          have hge : MemZ β₀ vn ∨ β₀ = vn := by
            let geF : SFormulaJ := exJ 20 (incl.onBoundedFormula (pairIn 1 0 20) ⊓ (memJ 2 20 ⊔ eqJ 2 20))
            have hSafeG : SafeJ geF :=
              bandJ_exJ (bandJ_inf (bandJ_of_band (band_pairIn (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega))))
                (bandJ_sup (bandJ_memJ (Or.inl (by omega)) (Or.inl (by omega))) (bandJ_eqJ (Or.inl (by omega)) (Or.inl (by omega)))))
            let vg : ℕ → M := Function.update (Function.update (fun _ => sn) 1 sn) 2 β₀
            have hge_r : ∀ k : M, Formula.Realize geF (Function.update vg 0 k) ↔
                ∃ v : M, PairInZ sn k v ∧ (MemZ β₀ v ∨ β₀ = v) := fun k => by
              simp only [geF, realize_exJ, Formula.realize_inf, Formula.realize_sup, realize_memJ,
                realize_eqJ, realize_onBoundedFormula_formula,
                r_pairIn (f := 1) (a := 0) (b := 20) _ (by omega)
                  ⟨by omega, by omega, by omega, by omega⟩ ⟨by omega, by omega, by omega⟩, vg]
              simp
            have hg_all : ∀ k : M, MemZ k n' → ∃ v : M, PairInZ sn k v ∧ (MemZ β₀ v ∨ β₀ = v) := by
              -- Direct Foundation on `n'`!
              let badG : SFormulaJ := ∼geF
              have hSafeBG : SafeJ badG := bandJ_not hSafeG
              obtain ⟨BG, hBG⟩ := ax_sepJ hM badG 0 (by omega) hSafeBG n' vg
              have hBG_m : ∀ k : M, MemZ k BG ↔ MemZ k n' ∧ ¬ ∃ v : M, PairInZ sn k v ∧ (MemZ β₀ v ∨ β₀ = v) := fun k => by
                rw [hBG k]; exact and_congr_right fun _ => by simp only [badG, Formula.realize_not, hge_r]
              intro k₀ hk₀
              by_contra hno
              obtain ⟨k, hkBG, hminG⟩ := ax_found hM BG ⟨k₀, (hBG_m k₀).mpr ⟨hk₀, hno⟩⟩
              obtain ⟨hkn', hkno⟩ := (hBG_m k).mp hkBG
              have hkOrd : IsOrdZ k := ord_mem (ord_succ (ord_mem (omega_ord hM hw) hnw) hn') hkn'
              rcases ord_zero_or_succ_or_lim hM hkOrd with he | ⟨m, hm⟩ | hlim
              · exact hkno ⟨β₀, h_0 k he, Or.inr rfl⟩
              · have hmk : MemZ m k := (hm m).mpr (Or.inr rfl)
                have hmn' : MemZ m n' := (ord_succ (ord_mem (omega_ord hM hw) hnw) hn').1 k hkn' m hmk
                have hmn : MemZ m n := by
                  rcases (hn' k).mp hkn' with hlt | hEq
                  · exact (ord_mem (omega_ord hM hw) hnw).1 k hlt m hmk
                  · rw [hEq] at hmk; exact hmk
                have hm_ok : ∃ v : M, PairInZ sn m v ∧ (MemZ β₀ v ∨ β₀ = v) := by
                  by_contra hmn0; exact hminG m ⟨hmk, (hBG_m m).mpr ⟨hmn', hmn0⟩⟩
                obtain ⟨vm, hvm, hβm⟩ := hm_ok
                obtain ⟨vk, hvkOrd, hvk⟩ := h_d k hkn'
                obtain ⟨_, _, hlt, _⟩ := h_st m k vm vk hmn hm hvm hvk
                apply hkno
                refine ⟨vk, hvk, Or.inl ?_⟩
                rcases hβm with h1 | rfl
                · exact hvkOrd.1 vm hlt β₀ h1
                · exact hlt
              · exfalso
                -- `k ∈ n' ∈ w` cannot be a limit ordinal!
                have hkw : MemZ k w := by
                  rcases (hn' k).mp hkn' with hlt | rfl
                  · exact (omega_ord hM hw).1 n hnw k hlt
                  · exact hnw
                -- Every element of `w` is zero or a successor (`omega_indJ`)!
                let zsF : SFormulaJ := incl.onBoundedFormula (isEmpty 0) ⊔ exJ 20 (incl.onBoundedFormula (isSucc 0 20))
                have hSafeZS : SafeJ zsF :=
                  bandJ_sup (bandJ_of_band (band_isEmpty (Or.inl (by omega))))
                    (bandJ_exJ (bandJ_of_band (band_isSucc (Or.inl (by omega)) (Or.inl (by omega)))))
                have hzs := omega_indJ hM hw zsF 0 (by omega) hSafeZS (fun _ => w)
                  (fun e he => by
                    simp only [zsF, Formula.realize_sup, realize_exJ, realize_onBoundedFormula_formula,
                      r_isEmpty (x := 0) _ (by omega)]
                    exact Or.inl (by simpa using he))
                  (fun a s _ hs _ => by
                    simp only [zsF, Formula.realize_sup, realize_exJ, realize_onBoundedFormula_formula,
                      r_isSucc (s := 0) (z := 20) _ (by omega) (by omega)]
                    exact Or.inr ⟨a, by simpa using hs⟩) k hkw
                simp only [zsF, Formula.realize_sup, realize_exJ, realize_onBoundedFormula_formula,
                  r_isEmpty (x := 0) _ (by omega), r_isSucc (s := 0) (z := 20) _ (by omega) (by omega),
                  Function.update_self, Function.update_of_ne (by omega : (0 : ℕ) ≠ 20)] at hzs
                rcases hzs with he | ⟨a, ha⟩
                · obtain ⟨z, hz⟩ := hlim.2.1; exact he z hz
                · obtain ⟨s', hs', hs'k⟩ := hlim.2.2 a ((ha a).mpr (Or.inr rfl))
                  exact mem_irrefl hM k (succ_uniq hM hs' ha ▸ hs'k)
            obtain ⟨v', hv', hle'⟩ := hg_all n ((hn' n).mpr (Or.inr rfl))
            exact (h_f n vn v' hvn hv').symm ▸ hle'
          rcases hge with hlt | rfl
          · exact ⟨e0, hvnOrd.1 β₀ hlt e0 (hβ₀_inf e0 he0w)⟩
          · exact ⟨e0, hβ₀_inf e0 he0w⟩
        obtain ⟨vn', gn, hcanon_n, _, _, _⟩ := canonStep_ex hM he0_ne_one hvnOrd hvn_ne
        have hvn'Ord : IsOrdZ vn' := hcanon_n.1
        obtain ⟨an', han'⟩ := exists_succ hM n'
        obtain ⟨pn', hpn'⟩ := exists_kpair hM n' vn'
        obtain ⟨spn', hspn'⟩ := exists_sing hM pn'
        obtain ⟨sn', hsn'⟩ := exists_bunion hM sn spn'
        have hpair' : ∀ k v : M, PairInZ sn' k v ↔ PairInZ sn k v ∨ (k = n' ∧ v = vn') := fun k v => by
          constructor
          · rintro ⟨p, hp, hps⟩
            rcases (hsn' p).mp hps with hp1 | hp2
            · exact Or.inl ⟨p, hp, hp1⟩
            · rw [(hspn' p).mp hp2] at hp; exact Or.inr (kpair_inj hM hp hpn')
          · rintro (⟨p, hp, hp1⟩ | ⟨rfl, rfl⟩)
            · exact ⟨p, hp, (hsn' p).mpr (Or.inl hp1)⟩
            · exact ⟨pn', hpn', (hsn' pn').mpr (Or.inr ((hspn' pn').mpr rfl))⟩
        have hdom_sn : ∀ k v : M, PairInZ sn k v → MemZ k n' := by
          rintro k v ⟨p, hp, hps⟩
          obtain ⟨k', hk', _, hp'⟩ := h_p p hps
          rwa [(kpair_inj hM hp hp').1]
        have hpair_lt : ∀ k v : M, MemZ k n' → (PairInZ sn' k v ↔ PairInZ sn k v) := fun k v hkn' => by
          rw [hpair']
          constructor
          · rintro (h | ⟨heq, _⟩)
            · exact h
            · rw [heq] at hkn'; exact absurd hkn' (mem_irrefl hM n')
          · exact Or.inl
        refine ⟨sn', an', han', ?_, ?_, ?_, ?_, ?_⟩
        · intro p hps
          rcases (hsn' p).mp hps with hp1 | hp2
          · obtain ⟨k, hkn', v, hpv⟩ := h_p p hp1
            exact ⟨k, (han' k).mpr (Or.inl hkn'), v, hpv⟩
          · rw [(hspn' p).mp hp2]
            exact ⟨n', (han' n').mpr (Or.inr rfl), vn', hpn'⟩
        · intro k hka
          rcases (han' k).mp hka with hkn' | hkeq
          · obtain ⟨v, hvOrd, hv⟩ := h_d k hkn'
            exact ⟨v, hvOrd, (hpair' k v).mpr (Or.inl hv)⟩
          · exact ⟨vn', hvn'Ord, (hpair' k vn').mpr (Or.inr ⟨hkeq, rfl⟩)⟩
        · intro k v₁ v₂ h1 h2
          rcases (hpair' k v₁).mp h1 with h1' | ⟨hkeq, hv1⟩
          · rcases (hpair' k v₂).mp h2 with h2' | ⟨hkeq2, _⟩
            · exact h_f k v₁ v₂ h1' h2'
            · rw [hkeq2] at h1'; exact absurd (hdom_sn n' v₁ h1') (mem_irrefl hM n')
          · rw [hkeq] at h2
            rcases (hpair' n' v₂).mp h2 with h2' | ⟨_, hv2⟩
            · exact absurd (hdom_sn n' v₂ h2') (mem_irrefl hM n')
            · exact hv1.trans hv2.symm
        · intro e he; exact (hpair' e β₀).mpr (Or.inl (h_0 e he))
        · intro k k' v₁ v₂ hkn' hk' h1 h2
          rcases (hn' k).mp hkn' with hkn | hkeq
          · have hk'n' : MemZ k' n' := by
              rcases ord_succ_le_of_lt hM (ord_mem (omega_ord hM hw) ( (omega_ord hM hw).1 n hnw k hkn )) (ord_mem (omega_ord hM hw) hnw) hk' hkn with hlt | hEq
              · exact (hn' k').mpr (Or.inl hlt)
              · exact (hn' k').mpr (Or.inr hEq)
            exact h_st k k' v₁ v₂ hkn hk' ((hpair_lt k v₁ hkn').mp h1) ((hpair_lt k' v₂ hk'n').mp h2)
          · rw [hkeq] at hk' h1 hkn'
            rw [succ_uniq hM hk' hn'] at h2
            have hv1 : v₁ = vn := h_f n v₁ vn ((hpair_lt n v₁ hkn').mp h1) hvn
            have hv2 : v₂ = vn' := by
              rcases (hpair' n' v₂).mp h2 with h2' | ⟨_, rfl⟩
              · exact absurd (hdom_sn n' v₂ h2') (mem_irrefl hM n')
              · rfl
            exact ⟨gn, hv1 ▸ hv2 ▸ hcanon_n⟩))
    intro n hnw; exact (hex_r n).mp (hind n hnw)
  -- Glue all `β_n` (`n ∈ w`) into `Bseq : w → Ord`, set `η = ⋃_{n ∈ w} β_n`, and collect canonical `g_n`!
  obtain ⟨C, hC⟩ := ax_collJ hM isBSeqF 100 101 (by omega) (by omega) (by omega) hSafeBSeq w vBSeq (fun n hnw => by
    obtain ⟨s, hs⟩ := hbseq_ex n hnw
    exact ⟨s, (hbseq_r n s).mpr hs⟩)
  let keepBF : SFormulaJ := exJ 100 (memJ 100 250 ⊓ isBSeqF)
  have hSafeKB : SafeJ keepBF :=
    bandJ_exJ (bandJ_inf (bandJ_memJ (Or.inl (by omega)) (Or.inl (by omega))) hSafeBSeq)
  have h250_notB : (250 : ℕ) ∉ isBSeqF.freeVarFinset :=
    bandJ_not_mem hBandBSeq (by omega) (by omega)
  obtain ⟨C', hC'⟩ := ax_sepJ hM keepBF 101 (by omega) hSafeKB C (Function.update vBSeq 250 w)
  have hC'_m : ∀ s : M, MemZ s C' ↔ MemZ s C ∧ ∃ n : M, MemZ n w ∧ IsBSeq n s := fun s => by
    rw [hC' s]
    refine and_congr_right fun _ => ?_
    simp only [keepBF, realize_exJ, Formula.realize_inf, realize_memJ]
    refine exists_congr fun n => ?_
    have h250 : Function.update (Function.update (Function.update vBSeq 250 w) 101 s) 100 n 250 = w := by simp
    rw [Function.update_self, h250]
    refine and_congr_right fun _ => ?_
    rw [Function.update_comm (by omega : (101 : ℕ) ≠ 100)]
    have heq : Formula.Realize isBSeqF (Function.update (Function.update (Function.update vBSeq 250 w) 100 n) 101 s) ↔
        Formula.Realize isBSeqF (Function.update (Function.update vBSeq 100 n) 101 s) := by
      refine realize_congr_freeVar fun r hr => ?_
      have hne250 : r ≠ 250 := fun h => h250_notB (h ▸ hr)
      by_cases h101 : r = 101
      · subst h101; simp
      · by_cases h100 : r = 100
        · subst h100; simp [h101]
        · simp [h101, h100, hne250]
    rw [heq, hbseq_r n s]
  obtain ⟨Bseq, hBseq⟩ := ax_union hM C'
  have hBseq_p : ∀ k v : M, PairInZ Bseq k v ↔ ∃ s : M, MemZ s C' ∧ PairInZ s k v := fun k v => by
    constructor
    · rintro ⟨p, hp, hpb⟩; obtain ⟨s, hsC', hps⟩ := (hBseq p).mp hpb; exact ⟨s, hsC', p, hp, hps⟩
    · rintro ⟨s, hsC', p, hp, hps⟩; exact ⟨p, hp, (hBseq p).mpr ⟨s, hsC', hps⟩⟩
  have hBseq_tot : ∀ n : M, MemZ n w → ∃ v : M, IsOrdZ v ∧ PairInZ Bseq n v := by
    intro n hnw
    obtain ⟨s, hsC, hs⟩ := hC n hnw
    have hsB : IsBSeq n s := (hbseq_r n s).mp hs
    have hsC' : MemZ s C' := (hC'_m s).mpr ⟨hsC, n, hnw, hsB⟩
    obtain ⟨a, ha, _, h_d, _, _, _⟩ := hsB
    obtain ⟨v, hvOrd, hv⟩ := h_d n ((ha n).mpr (Or.inr rfl))
    exact ⟨v, hvOrd, (hBseq_p n v).mpr ⟨s, hsC', hv⟩⟩
  have hBseq_fun : ∀ n v₁ v₂ : M, PairInZ Bseq n v₁ → PairInZ Bseq n v₂ → v₁ = v₂ := by
    intro n v₁ v₂ h1 h2
    obtain ⟨s₁, hs₁, hp₁⟩ := (hBseq_p n v₁).mp h1
    obtain ⟨s₂, hs₂, hp₂⟩ := (hBseq_p n v₂).mp h2
    obtain ⟨_, n₁, hn₁, hb₁⟩ := (hC'_m s₁).mp hs₁
    obtain ⟨_, n₂, hn₂, hb₂⟩ := (hC'_m s₂).mp hs₂
    exact hbseq_agree n₁ n₂ s₁ s₂ hn₁ hn₂ hb₁ hb₂ n v₁ v₂ hp₁ hp₂
  have hBseq_step : ∀ n n' v₁ v₂ : M, MemZ n w → IsSuccZ n' n →
      PairInZ Bseq n v₁ → PairInZ Bseq n' v₂ → ∃ g : M, CanonStep e0 one v₁ v₂ g := by
    intro n n' v₁ v₂ hnw hn' h1 h2
    have hn'w : MemZ n' w := let ⟨s, hs, hsw⟩ := hw.1.2 n hnw; succ_uniq hM hn' hs ▸ hsw
    obtain ⟨s, hsC, hs⟩ := hC n' hn'w
    have hsB : IsBSeq n' s := (hbseq_r n' s).mp hs
    have hsC' : MemZ s C' := (hC'_m s).mpr ⟨hsC, n', hn'w, hsB⟩
    obtain ⟨a, ha, _, h_d, _, _, h_st⟩ := hsB
    obtain ⟨u₁, _, hu₁⟩ := h_d n ((ha n).mpr (Or.inl ((hn' n).mpr (Or.inr rfl))))
    obtain ⟨u₂, _, hu₂⟩ := h_d n' ((ha n').mpr (Or.inr rfl))
    have e1 : v₁ = u₁ := hBseq_fun n v₁ u₁ h1 ((hBseq_p n u₁).mpr ⟨s, hsC', hu₁⟩)
    have e2 : v₂ = u₂ := hBseq_fun n' v₂ u₂ h2 ((hBseq_p n' u₂).mpr ⟨s, hsC', hu₂⟩)
    exact e1 ▸ e2 ▸ h_st n n' u₁ u₂ ((hn' n).mpr (Or.inr rfl)) hn' hu₁ hu₂
  -- Build `η = ⋃_{n ∈ w} Bseq(n)` via `ax_repl_exactJ` + `ax_union`!
  let bvF : SFormulaJ := incl.onBoundedFormula (pairIn 2 0 1)
  have hStepBV : StepSafeJ bvF :=
    bandJ_of_band (band_pairIn (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega)))
  obtain ⟨Bvals, hBvals⟩ := ax_repl_exactJ hM bvF hStepBV w (Function.update (fun _ => Bseq) 2 Bseq) (fun n hnw => by
    obtain ⟨v, _, hv⟩ := hBseq_tot n hnw
    refine ⟨v, ?_, fun v' hv' => hBseq_fun n v' v ?_ hv⟩
    · simpa [bvF, realize_onBoundedFormula_formula,
        r_pairIn (f := 2) (a := 0) (b := 1) _ (by omega)
          ⟨by omega, by omega, by omega, by omega⟩ ⟨by omega, by omega, by omega⟩] using hv
    · simpa [bvF, realize_onBoundedFormula_formula,
        r_pairIn (f := 2) (a := 0) (b := 1) _ (by omega)
          ⟨by omega, by omega, by omega, by omega⟩ ⟨by omega, by omega, by omega⟩] using hv')
  have hBvals_m : ∀ v : M, MemZ v Bvals ↔ ∃ n : M, MemZ n w ∧ PairInZ Bseq n v := fun v => by
    rw [hBvals v]
    refine exists_congr fun n => and_congr_right fun _ => ?_
    simp [bvF, realize_onBoundedFormula_formula,
      r_pairIn (f := 2) (a := 0) (b := 1) _ (by omega)
        ⟨by omega, by omega, by omega, by omega⟩ ⟨by omega, by omega, by omega⟩]
  obtain ⟨η, hη⟩ := ax_union hM Bvals
  have hη_mem : ∀ z : M, MemZ z η ↔ ∃ n v : M, MemZ n w ∧ PairInZ Bseq n v ∧ MemZ z v := fun z => by
    rw [hη z]
    constructor
    · rintro ⟨v, hvB, hzv⟩; obtain ⟨n, hnw, hnv⟩ := (hBvals_m v).mp hvB; exact ⟨n, v, hnw, hnv, hzv⟩
    · rintro ⟨n, v, hnw, hnv, hzv⟩; exact ⟨v, (hBvals_m v).mpr ⟨n, hnw, hnv⟩, hzv⟩
  have hηOrd : IsOrdZ η := ord_union (fun v hvB => by
    obtain ⟨n, hnw, hnv⟩ := (hBvals_m v).mp hvB
    obtain ⟨v', hv'Ord, hnv'⟩ := hBseq_tot n hnw
    exact hBseq_fun n v v' hnv hnv' ▸ hv'Ord) hη
  have hBseq_0 : PairInZ Bseq e0 β₀ := by
    obtain ⟨s, hsC, hs⟩ := hC e0 he0w
    have hsB : IsBSeq e0 s := (hbseq_r e0 s).mp hs
    exact (hBseq_p e0 β₀).mpr ⟨s, (hC'_m s).mpr ⟨hsC, e0, he0w, hsB⟩, hsB.choose_spec.2.2.2.2.1 e0 he0⟩
  have hβ₀_lt_η : MemZ β₀ η := by
    obtain ⟨v1, _, hv1⟩ := hBseq_tot one honew
    obtain ⟨_, _, hlt, _⟩ := hBseq_step e0 one β₀ v1 he0w hone hBseq_0 hv1
    exact (hη_mem β₀).mpr ⟨one, v1, honew, hv1, hlt⟩
  -- Monotonicity of `Bseq`: `m ∈ n → Bseq(m) ∈ Bseq(n)` (by `omega_indJ` on `n`).
  have hBseq_mono : ∀ m n u v : M, MemZ m w → MemZ n w → MemZ m n →
      PairInZ Bseq m u → PairInZ Bseq n v → MemZ u v := by
    let monoF : SFormulaJ := allJ 20 (allJ 21 (allJ 22
      ((memJ 20 0 ⊓ incl.onBoundedFormula (pairIn 1 20 21) ⊓ incl.onBoundedFormula (pairIn 1 0 22)) ⟹ memJ 21 22)))
    have hSafeM : SafeJ monoF :=
      bandJ_allJ (bandJ_allJ (bandJ_allJ (bandJ_imp
        (bandJ_inf (bandJ_inf (bandJ_memJ (Or.inl (by omega)) (Or.inl (by omega)))
          (bandJ_of_band (band_pairIn (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega)))))
          (bandJ_of_band (band_pairIn (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega)))))
        (bandJ_memJ (Or.inl (by omega)) (Or.inl (by omega))))))
    have hm_r : ∀ n : M, Formula.Realize monoF (Function.update (Function.update (fun _ => Bseq) 1 Bseq) 0 n) ↔
        ∀ m u v : M, MemZ m n → PairInZ Bseq m u → PairInZ Bseq n v → MemZ u v := fun n => by
      simp only [monoF, realize_allJ, Formula.realize_imp, Formula.realize_inf, realize_memJ,
        realize_onBoundedFormula_formula,
        r_pairIn (f := 1) (a := 20) (b := 21) _ (by omega)
          ⟨by omega, by omega, by omega, by omega⟩ ⟨by omega, by omega, by omega⟩,
        r_pairIn (f := 1) (a := 0) (b := 22) _ (by omega)
          ⟨by omega, by omega, by omega, by omega⟩ ⟨by omega, by omega, by omega⟩]
      simp [and_imp]
    have hind := omega_indJ hM hw monoF 0 (by omega) hSafeM (Function.update (fun _ => Bseq) 1 Bseq)
      (fun e he => (hm_r e).mpr fun m _ _ hme => absurd hme (he m))
      (fun k k' hkw hk' ih => (hm_r k').mpr fun m u v hmk' hmu hk'v => by
        obtain ⟨vk, hvkOrd, hvk⟩ := hBseq_tot k hkw
        obtain ⟨_, hvk'Ord, hlt_kk', _⟩ := hBseq_step k k' vk v hkw hk' hvk hk'v
        rcases (hk' m).mp hmk' with hmk | rfl
        · exact hvk'Ord.1 vk hlt_kk' u ((hm_r k).mp ih m u vk hmk hmu hvk)
        · exact (hBseq_fun m u vk hmu hvk).symm ▸ hlt_kk')
    intro m n u v _ hnw hmn hmu hnv
    exact (hm_r n).mp (hind n hnw) m u v hmn hmu hnv
  -- Collect the canonical `g_n` for each `n ∈ w` via `ax_collJ` and take `p = ⋃ Gset`!
  let gOfNF : SFormulaJ := exJ 200 (exJ 0 (exJ 1 (exJ 2
    (incl.onBoundedFormula (isSucc 200 100) ⊓
     incl.onBoundedFormula (pairIn 104 100 0) ⊓
     incl.onBoundedFormula (pairIn 104 200 1) ⊓
     eqJ 2 101 ⊓ canonStepF))))
  have hSafeGN : SafeJ gOfNF :=
    bandJ_exJ (bandJ_exJ (bandJ_exJ (bandJ_exJ (bandJ_inf (bandJ_inf (bandJ_inf (bandJ_inf
      (bandJ_of_band (band_isSucc (Or.inl (by omega)) (Or.inl (by omega))))
      (bandJ_of_band (band_pairIn (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega)))))
      (bandJ_of_band (band_pairIn (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega)))))
      (bandJ_eqJ (Or.inl (by omega)) (Or.inl (by omega))))
      (bandJ_mono (by omega) hStepCanon)))))
  let vGN : ℕ → M := Function.update vC 104 Bseq
  have hgn_r : ∀ n g : M, Formula.Realize gOfNF (Function.update (Function.update vGN 100 n) 101 g) ↔
      ∃ n' v₁ v₂ : M, IsSuccZ n' n ∧ PairInZ Bseq n v₁ ∧ PairInZ Bseq n' v₂ ∧ CanonStep e0 one v₁ v₂ g := fun n g => by
    have hcc : ∀ n' v₁ v₂ g' : M,
        Formula.Realize canonStepF
          (Function.update (Function.update (Function.update (Function.update (Function.update
            (Function.update (Function.update vGN 100 n) 101 g) 200 n') 0 v₁) 1 v₂) 2 g') 2 g') ↔
        CanonStep e0 one v₁ v₂ g' := by
      intro n' v₁ v₂ g'
      rw [← hcanon_r v₁ v₂ g']
      refine realize_congr_freeVar fun r hr => ?_
      have hbr := hStepCanon r hr
      by_cases h2 : r = 2
      · subst h2; simp
      · by_cases h1 : r = 1
        · subst h1; simp [h2]
        · by_cases h0 : r = 0
          · subst h0; simp [h1, h2]
          · have h100 : r ≠ 100 := by rcases hbr with h | h <;> omega
            have h101 : r ≠ 101 := by rcases hbr with h | h <;> omega
            have h104 : r ≠ 104 := by rcases hbr with h | h <;> omega
            have h200 : r ≠ 200 := by rcases hbr with h | h <;> omega
            simp [vGN, h0, h1, h2, h100, h101, h104, h200]
    simp only [gOfNF, realize_exJ, Formula.realize_inf, realize_eqJ, realize_onBoundedFormula_formula,
      r_isSucc (s := 200) (z := 100) _ (by omega) (by omega),
      r_pairIn (f := 104) (a := 100) (b := 0) _ (by omega)
        ⟨by omega, by omega, by omega, by omega⟩ ⟨by omega, by omega, by omega⟩,
      r_pairIn (f := 104) (a := 200) (b := 1) _ (by omega)
        ⟨by omega, by omega, by omega, by omega⟩ ⟨by omega, by omega, by omega⟩]
    refine exists_congr fun n' => exists_congr fun v₁ => exists_congr fun v₂ => ?_
    have hc2 : ∀ g' : M, Formula.Realize canonStepF
        (Function.update (Function.update (Function.update (Function.update (Function.update
          (Function.update vGN 100 n) 101 g) 200 n') 0 v₁) 1 v₂) 2 g') ↔ CanonStep e0 one v₁ v₂ g' := fun g' => by
      simpa using hcc n' v₁ v₂ g'
    simp only [hc2, Function.update_self, vGN,
      Function.update_of_ne (by omega : (100 : ℕ) ≠ 101), Function.update_of_ne (by omega : (100 : ℕ) ≠ 200),
      Function.update_of_ne (by omega : (100 : ℕ) ≠ 0), Function.update_of_ne (by omega : (100 : ℕ) ≠ 1),
      Function.update_of_ne (by omega : (100 : ℕ) ≠ 2), Function.update_of_ne (by omega : (101 : ℕ) ≠ 200),
      Function.update_of_ne (by omega : (101 : ℕ) ≠ 0), Function.update_of_ne (by omega : (101 : ℕ) ≠ 1),
      Function.update_of_ne (by omega : (101 : ℕ) ≠ 2), Function.update_of_ne (by omega : (104 : ℕ) ≠ 100),
      Function.update_of_ne (by omega : (104 : ℕ) ≠ 101), Function.update_of_ne (by omega : (104 : ℕ) ≠ 200),
      Function.update_of_ne (by omega : (104 : ℕ) ≠ 0), Function.update_of_ne (by omega : (104 : ℕ) ≠ 1),
      Function.update_of_ne (by omega : (104 : ℕ) ≠ 2), Function.update_of_ne (by omega : (200 : ℕ) ≠ 0),
      Function.update_of_ne (by omega : (200 : ℕ) ≠ 1), Function.update_of_ne (by omega : (200 : ℕ) ≠ 2),
      Function.update_of_ne (by omega : (0 : ℕ) ≠ 1), Function.update_of_ne (by omega : (0 : ℕ) ≠ 2),
      Function.update_of_ne (by omega : (1 : ℕ) ≠ 2)]
    constructor
    · rintro ⟨g', ⟨⟨⟨h1, h2⟩, h3⟩, rfl⟩, h4⟩; exact ⟨h1, h2, h3, h4⟩
    · rintro ⟨h1, h2, h3, h4⟩; exact ⟨g, ⟨⟨⟨h1, h2⟩, h3⟩, rfl⟩, h4⟩
  obtain ⟨G0, hG0⟩ := ax_collJ hM gOfNF 100 101 (by omega) (by omega) (by omega) hSafeGN w vGN (fun n hnw => by
    obtain ⟨n', hn', hn'w⟩ := hw.1.2 n hnw
    obtain ⟨v₁, _, hv₁⟩ := hBseq_tot n hnw
    obtain ⟨v₂, _, hv₂⟩ := hBseq_tot n' hn'w
    obtain ⟨g, hg⟩ := hBseq_step n n' v₁ v₂ hnw hn' hv₁ hv₂
    exact ⟨g, (hgn_r n g).mpr ⟨n', v₁, v₂, hn', hv₁, hv₂, hg⟩⟩)
  let keepGF' : SFormulaJ := exJ 100 (memJ 100 250 ⊓ gOfNF)
  have hSafeKG' : SafeJ keepGF' :=
    bandJ_exJ (bandJ_inf (bandJ_memJ (Or.inl (by omega)) (Or.inl (by omega))) hSafeGN)
  have h250_not : (250 : ℕ) ∉ gOfNF.freeVarFinset :=
    bandJ_not_mem (bandJ_exJ (bandJ_exJ (bandJ_exJ (bandJ_exJ (bandJ_inf (bandJ_inf (bandJ_inf (bandJ_inf
      (bandJ_of_band (band_isSucc (B := 201) (Or.inl (by omega)) (Or.inl (by omega))))
      (bandJ_of_band (band_pairIn (B := 201) (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega)))))
      (bandJ_of_band (band_pairIn (B := 201) (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega)))))
      (bandJ_eqJ (B := 201) (Or.inl (by omega)) (Or.inl (by omega))))
      (bandJ_mono (by omega) hStepCanon)))))) (by omega) (by omega)
  obtain ⟨Gset, hGset⟩ := ax_sepJ hM keepGF' 101 (by omega) hSafeKG' G0 (Function.update vGN 250 w)
  have hGset_m : ∀ g : M, MemZ g Gset ↔ MemZ g G0 ∧
      ∃ n n' v₁ v₂ : M, MemZ n w ∧ IsSuccZ n' n ∧ PairInZ Bseq n v₁ ∧ PairInZ Bseq n' v₂ ∧ CanonStep e0 one v₁ v₂ g := fun g => by
    rw [hGset g]
    refine and_congr_right fun _ => ?_
    simp only [keepGF', realize_exJ, Formula.realize_inf, realize_memJ]
    refine exists_congr fun n => ?_
    have h250 : Function.update (Function.update (Function.update vGN 250 w) 101 g) 100 n 250 = w := by simp
    rw [Function.update_self, h250]
    have hcon : Formula.Realize gOfNF (Function.update (Function.update (Function.update vGN 250 w) 101 g) 100 n) ↔
        Formula.Realize gOfNF (Function.update (Function.update vGN 100 n) 101 g) := by
      refine realize_congr_freeVar fun r hr => ?_
      have hne250 : r ≠ 250 := fun h => h250_not (h ▸ hr)
      by_cases h100 : r = 100
      · subst h100; simp
      · by_cases h101 : r = 101
        · subst h101; simp [h100]
        · simp [h100, h101, hne250]
    rw [hcon, hgn_r n g]
    simp only [exists_and_left]
  obtain ⟨p, hp⟩ := ax_union hM Gset
  have hp_pair : ∀ ξ q : M, PairInZ p ξ q ↔ ∃ g : M, MemZ g Gset ∧ PairInZ g ξ q := fun ξ q => by
    constructor
    · rintro ⟨pr, hpr, hprp⟩; obtain ⟨g, hgG, hprg⟩ := (hp pr).mp hprp; exact ⟨g, hgG, pr, hpr, hprg⟩
    · rintro ⟨g, hgG, pr, hpr, hprg⟩; exact ⟨pr, hpr, (hp pr).mpr ⟨g, hgG, hprg⟩⟩
  refine ⟨η, p, hηOrd, hβ₀_lt_η, ?_, ?_⟩
  · -- Single-valuedness of `p`: pairwise disjoint intervals `[Bseq(n), Bseq(n+1))`!
    intro ξ q₁ q₂ _ h1 h2
    obtain ⟨g₁, hg₁G, hq₁⟩ := (hp_pair ξ q₁).mp h1
    obtain ⟨g₂, hg₂G, hq₂⟩ := (hp_pair ξ q₂).mp h2
    obtain ⟨_, n₁, n₁', u₁, v₁, hn₁w, hn₁', hu₁, hv₁, hc₁⟩ := (hGset_m g₁).mp hg₁G
    obtain ⟨_, n₂, n₂', u₂, v₂, hn₂w, hn₂', hu₂, hv₂, hc₂⟩ := (hGset_m g₂).mp hg₂G
    have hξ1 : MemZ ξ v₁ ∧ ¬ MemZ ξ u₁ := by
      obtain ⟨_, _, _, _, _, _, _, _, hgm⟩ := hc₁
      obtain ⟨pr, hpr, hprg⟩ := hq₁
      obtain ⟨ζ, q, hζv, hζnu, hpr', _⟩ := (hgm pr).mp hprg
      rw [(kpair_inj hM hpr hpr').1]; exact ⟨hζv, hζnu⟩
    have hξ2 : MemZ ξ v₂ ∧ ¬ MemZ ξ u₂ := by
      obtain ⟨_, _, _, _, _, _, _, _, hgm⟩ := hc₂
      obtain ⟨pr, hpr, hprg⟩ := hq₂
      obtain ⟨ζ, q, hζv, hζnu, hpr', _⟩ := (hgm pr).mp hprg
      rw [(kpair_inj hM hpr hpr').1]; exact ⟨hζv, hζnu⟩
    have hn1_eq_n2 : n₁ = n₂ := by
      rcases ord_trichotomy hM (ord_mem (omega_ord hM hw) hn₁w) (ord_mem (omega_ord hM hw) hn₂w) with hlt | heq | hgt
      · exfalso
        have hn1'w : MemZ n₁' w := let ⟨s, hs, hsw⟩ := hw.1.2 n₁ hn₁w; succ_uniq hM hn₁' hs ▸ hsw
        rcases ord_succ_le_of_lt hM (ord_mem (omega_ord hM hw) hn₁w) (ord_mem (omega_ord hM hw) hn₂w) hn₁' hlt with hlt' | hEq'
        · have hv1_lt_u2 : MemZ v₁ u₂ := hBseq_mono n₁' n₂ v₁ u₂ hn1'w hn₂w hlt' hv₁ hu₂
          obtain ⟨u₂', hu₂'Ord, hu₂'⟩ := hBseq_tot n₂ hn₂w
          exact hξ2.2 ((hBseq_fun n₂ u₂ u₂' hu₂ hu₂' ▸ hu₂'Ord).1 v₁ hv1_lt_u2 ξ hξ1.1)
        · rw [hEq'] at hv₁; exact hξ2.2 (hBseq_fun n₂ v₁ u₂ hv₁ hu₂ ▸ hξ1.1)
      · exact heq
      · exfalso
        have hn2'w : MemZ n₂' w := let ⟨s, hs, hsw⟩ := hw.1.2 n₂ hn₂w; succ_uniq hM hn₂' hs ▸ hsw
        rcases ord_succ_le_of_lt hM (ord_mem (omega_ord hM hw) hn₂w) (ord_mem (omega_ord hM hw) hn₁w) hn₂' hgt with hlt' | hEq'
        · have hv2_lt_u1 : MemZ v₂ u₁ := hBseq_mono n₂' n₁ v₂ u₁ hn2'w hn₁w hlt' hv₂ hu₁
          obtain ⟨u₁', hu₁'Ord, hu₁'⟩ := hBseq_tot n₁ hn₁w
          exact hξ1.2 ((hBseq_fun n₁ u₁ u₁' hu₁ hu₁' ▸ hu₁'Ord).1 v₂ hv2_lt_u1 ξ hξ2.1)
        · rw [hEq'] at hv₂; exact hξ1.2 (hBseq_fun n₁ v₂ u₁ hv₂ hu₁ ▸ hξ2.1)
    subst hn1_eq_n2
    have hu_eq : u₁ = u₂ := hBseq_fun n₁ u₁ u₂ hu₁ hu₂
    have hn'_eq : n₁' = n₂' := succ_uniq hM hn₁' hn₂'
    have hv_eq : v₁ = v₂ := hBseq_fun n₁' v₁ v₂ hv₁ (hn'_eq ▸ hv₂)
    have hg_eq : g₁ = g₂ := (canonStep_uniq hM hc₁ (hu_eq ▸ hc₂)).2
    subst hg_eq
    -- `g₁` is single-valued (re-derived from `canonStep_ex` via uniqueness of `CanonStep`)!
    obtain ⟨u₁', hu₁'Ord, hu₁'⟩ := hBseq_tot n₁ hn₁w
    have hu1Ord : IsOrdZ u₁ := hBseq_fun n₁ u₁ u₁' hu₁ hu₁' ▸ hu₁'Ord
    have hu1_ne : ∃ z : M, MemZ z u₁ := by
      rcases ord_zero_or_succ_or_lim hM (ord_mem (omega_ord hM hw) hn₁w) with he | ⟨m, hm⟩ | hlim
      · rw [emp_uniq hM he he0] at hu₁
        exact ⟨e0, hBseq_fun e0 u₁ β₀ hu₁ hBseq_0 ▸ hβ₀_inf e0 he0w⟩
      · have he0_lt : MemZ e0 n₁ := by
          rcases ord_trichotomy hM (ord_emp he0) (ord_mem (omega_ord hM hw) hn₁w) with h | h | h
          · exact h
          · exact absurd ((hm m).mpr (Or.inr rfl)) (h ▸ he0 m)
          · exact absurd h (he0 n₁)
        have hβ0_lt : MemZ β₀ u₁ := hBseq_mono e0 n₁ β₀ u₁ he0w hn₁w he0_lt hBseq_0 hu₁
        exact ⟨e0, hu1Ord.1 β₀ hβ0_lt e0 (hβ₀_inf e0 he0w)⟩
      · obtain ⟨z, hz⟩ := hlim.2.1; exact ⟨e0, by
          have he0_lt : MemZ e0 n₁ := by
            rcases ord_trichotomy hM (ord_emp he0) hlim.1 with h | rfl | h
            · exact h
            · exact absurd hz (he0 z)
            · exact absurd h (he0 n₁)
          exact hu1Ord.1 β₀ (hBseq_mono e0 n₁ β₀ u₁ he0w hn₁w he0_lt hBseq_0 hu₁) e0 (hβ₀_inf e0 he0w)⟩
    obtain ⟨β', g', hc', hg_fun', _, _⟩ := canonStep_ex hM he0_ne_one hu1Ord hu1_ne
    have hgeq' : g₁ = g' := (canonStep_uniq hM hc₁ hc').2
    exact hg_fun' ξ q₁ q₂ (hgeq' ▸ hq₁) (hgeq' ▸ hq₂)
  · -- Surjectivity onto `η × η`!
    intro a b haη hbη
    obtain ⟨m, um, hmw, hum, haum⟩ := (hη_mem a).mp haη
    obtain ⟨n, vn, hnw, hvn, hbvn⟩ := (hη_mem b).mp hbη
    have hk : ∃ k uk : M, MemZ k w ∧ PairInZ Bseq k uk ∧ MemZ a uk ∧ MemZ b uk := by
      rcases ord_trichotomy hM (ord_mem (omega_ord hM hw) hmw) (ord_mem (omega_ord hM hw) hnw) with hlt | rfl | hgt
      · obtain ⟨vn', hvn'Ord, hvn'⟩ := hBseq_tot n hnw
        have hvnOrd : IsOrdZ vn := hBseq_fun n vn vn' hvn hvn' ▸ hvn'Ord
        exact ⟨n, vn, hnw, hvn, hvnOrd.1 um (hBseq_mono m n um vn hmw hnw hlt hum hvn) a haum, hbvn⟩
      · exact ⟨m, um, hmw, hum, haum, hBseq_fun m vn um hvn hum ▸ hbvn⟩
      · obtain ⟨um', hum'Ord, hum'⟩ := hBseq_tot m hmw
        have humOrd : IsOrdZ um := hBseq_fun m um um' hum hum' ▸ hum'Ord
        exact ⟨m, um, hmw, hum, haum, humOrd.1 vn (hBseq_mono n m vn um hnw hmw hgt hvn hum) b hbvn⟩
    obtain ⟨k, uk, hkw, huk, hauk, hbuk⟩ := hk
    obtain ⟨uk', huk'Ord, huk'⟩ := hBseq_tot k hkw
    have hukOrd : IsOrdZ uk := hBseq_fun k uk uk' huk huk' ▸ huk'Ord
    obtain ⟨k', hk', hk'w⟩ := hw.1.2 k hkw
    obtain ⟨vk', hvk'Ord, hvk'⟩ := hBseq_tot k' hk'w
    obtain ⟨g, hgG0, hgn⟩ := hG0 k hkw
    obtain ⟨k'', u'', v'', hk'', hu'', hv'', hcanon⟩ := (hgn_r k g).mp hgn
    have hk''eq : k'' = k' := succ_uniq hM hk'' hk'
    have hu''eq : u'' = uk := hBseq_fun k u'' uk hu'' huk
    have hv''eq : v'' = vk' := hBseq_fun k' v'' vk' (hk''eq ▸ hv'') hvk'
    have hcanon' : CanonStep e0 one uk vk' g := hu''eq ▸ hv''eq ▸ hcanon
    have hgGset : MemZ g Gset := (hGset_m g).mpr ⟨hgG0, k, k', uk, vk', hkw, hk', huk, hvk', hcanon'⟩
    obtain ⟨β', g', hc', _, _, hg_surj'⟩ := canonStep_ex hM he0_ne_one hukOrd ⟨a, hauk⟩
    obtain ⟨hβeq, hgeq⟩ := canonStep_uniq hM hcanon' hc'
    obtain ⟨ξ, q, hξβ', _, hqab, hgq⟩ := hg_surj' a b hauk hbuk
    exact ⟨ξ, q, (hη_mem ξ).mpr ⟨k', vk', hk'w, hvk', hβeq ▸ hξβ'⟩, hqab, (hp_pair ξ q).mpr ⟨g, hgGset, hgeq ▸ hgq⟩⟩

/-! ### Part 4: `IsGoodEmb` for `j ↾ V_ν`, `IsExtSeq` transfinite recursion, and Lemma 2.4 -/

private lemma exists_emp (a : M) : ∃ e : M, IsEmpZ e := by
  let falseF : SFormulaJ := ∼(eqJ 0 0)
  have hSafe : SafeJ falseF := bandJ_not (bandJ_eqJ (Or.inl (by omega)) (Or.inl (by omega)))
  obtain ⟨e, he⟩ := ax_sepJ hM falseF 0 (by omega) hSafe a (fun _ => a)
  exact ⟨e, fun z hz => by simpa [falseF, realize_eqJ] using ((he z).mp hz).2⟩

private lemma j_limOrd (η : M) : IsLimOrdZ η ↔ IsLimOrdZ (jApp η) := by
  have h := ax_elem hM (isLimOrdF 0) (fun _ => η)
  have h1 := r_isLimOrdF (M := M) (fun _ => η) (η := 0) (Or.inl (by omega))
  have h2 := r_isLimOrdF (M := M) (jApp ∘ fun _ => η) (η := 0) (Or.inl (by omega))
  rw [h1, h2] at h
  simpa [Function.comp] using h

/-- Restricting the Reinhardt embedding `j` to `V_ν` yields a set-sized `IsGoodEmb h ν (j(ν))`. -/
private lemma j_restrict_goodEmb {ν u : M} (hu : IsVAtZ u ν) :
    ∃ h : M, IsGoodEmb h ν (jApp ν) ∧ ∀ x y : M, PairInZ h x y ↔ MemZ x u ∧ y = jApp x := by
  let jgF : SFormulaJ := Term.equal (jTerm 0) (Term.var 1)
  have hStepJ : StepSafeJ jgF := bandJ_jEq (Or.inl (by omega)) (Or.inl (by omega))
  obtain ⟨h, _, hh_p⟩ := ax_graphJ hM jgF hStepJ u (fun _ => u) (fun x _ =>
    ⟨jApp x, by simp [jgF, Formula.realize_equal, realize_jTerm],
      fun y hy => (by simpa [jgF, Formula.realize_equal, realize_jTerm] using hy : jApp x = y).symm⟩)
  have hpair : ∀ x y : M, PairInZ h x y ↔ MemZ x u ∧ y = jApp x := fun x y => by
    rw [hh_p x y]
    refine and_congr_right fun _ => ?_
    simp [jgF, Formula.realize_equal, realize_jTerm, eq_comm]
  have hu' : IsVAtZ (jApp u) (jApp ν) := (j_vat hM u ν).mp hu
  have hν' : IsOrdZ (jApp ν) := (j_ord hM ν).mp hu.1
  have hBasic : GoodEmbBasic h u (jApp u) := by
    refine ⟨⟨fun x hx => ⟨jApp x, (j_mem hM x u).mp hx, (hpair x (jApp x)).mpr ⟨hx, rfl⟩⟩,
        fun x y₁ y₂ _ h1 h2 => ((hpair x y₁).mp h1).2.trans ((hpair x y₂).mp h2).2.symm⟩,
      fun x y hx hy _ _ h1 h2 => by
        rw [((hpair x hx).mp h1).2, ((hpair y hy).mp h2).2]; exact j_mem hM x y,
      fun x y z _ _ h1 h2 => j_inj hM (((hpair x z).mp h1).2.symm.trans ((hpair y z).mp h2).2),
      fun x hx _ h1 hxO => ((hpair x hx).mp h1).2 ▸ (j_ord hM x).mp hxO,
      fun x y hx hy _ _ h1 h2 hsub => by
        rw [((hpair x hx).mp h1).2, ((hpair y hy).mp h2).2]; exact (j_sub hM x y).mp hsub,
      fun x hx _ h1 hxe => ((hpair x hx).mp h1).2 ▸ j_emp hM hxe,
      fun x p hx hp _ _ h1 h2 hpow => by
        rw [((hpair x hx).mp h1).2, ((hpair p hp).mp h2).2]; exact j_pow hM hpow⟩
  have hFilter : GoodEmbFilter h u := by
    refine ⟨fun a b c ha hb hc _ _ _ h1 h2 h3 hinter => ?_,
      fun Y x A hY hx hA _ _ _ h1 h2 h3 hfine => ?_⟩
    · rw [((hpair a ha).mp h1).2, ((hpair b hb).mp h2).2, ((hpair c hc).mp h3).2]
      let interF : SFormula := all 20 (mem 20 2 ⇔ (mem 20 0 ⊓ mem 20 1))
      let env : ℕ → M := Function.update (Function.update (Function.update (fun _ => a) 0 a) 1 b) 2 c
      have hr : Formula.Realize interF env := by
        simp only [interF, realize_all, Formula.realize_iff, Formula.realize_inf, realize_mem, env]
        simpa using hinter
      have hr' := (ax_elem hM interF env).mp hr
      simp only [interF, realize_all, Formula.realize_iff, Formula.realize_inf, realize_mem] at hr'
      simpa [env, Function.comp_apply] using hr'
    · rw [((hpair Y hY).mp h1).2, ((hpair x hx).mp h2).2, ((hpair A hA).mp h3).2]
      let fineF : SFormula := all 20 (mem 20 2 ⇔ (subset 20 0 ⊓ mem 1 20))
      let env : ℕ → M := Function.update (Function.update (Function.update (fun _ => Y) 0 Y) 1 x) 2 A
      have hr : Formula.Realize fineF env := by
        simp only [fineF, realize_all, Formula.realize_iff, Formula.realize_inf, realize_mem,
          r_subset (x := 20) (y := 0) _ (by omega) (by omega), env]
        simpa using hfine
      have hr' := (ax_elem hM fineF env).mp hr
      simp only [fineF, realize_all, Formula.realize_iff, Formula.realize_inf, realize_mem,
        r_subset (x := 20) (y := 0) _ (by omega) (by omega)] at hr'
      simpa [env, Function.comp_apply] using hr'
  have hSeq : GoodEmbSeq h u := by
    refine ⟨fun F a b hF ha hb _ _ _ h1 h2 h3 hp => ?_,
      fun F A B hF hA hB _ _ _ h1 h2 h3 hf => ?_,
      fun γ F hγ hF _ _ h1 h2 _ hdec => ?_,
      fun γ F B I hγ hF hB hI _ _ _ _ h1 h2 h3 h4 hbig => ?_⟩
    · rw [((hpair F hF).mp h1).2, ((hpair a ha).mp h2).2, ((hpair b hb).mp h3).2]
      exact (j_pairIn hM F a b).mp hp
    · rw [((hpair F hF).mp h1).2, ((hpair A hA).mp h2).2, ((hpair B hB).mp h3).2]
      exact (j_fun hM F A B).mp hf
    · rw [((hpair γ hγ).mp h1).2, ((hpair F hF).mp h2).2]
      let decF : SFormula := all 20 (all 21 (all 22 (all 23
        ((mem 20 0 ⊓ mem 21 0 ⊓ mem 20 21 ⊓ pairIn 1 20 22 ⊓ pairIn 1 21 23) ⟹ subset 23 22))))
      let env : ℕ → M := Function.update (Function.update (fun _ => γ) 0 γ) 1 F
      have hr : Formula.Realize decF env := by
        simp only [decF, realize_all, Formula.realize_imp, Formula.realize_inf, realize_mem,
          r_pairIn (f := 1) (a := 20) (b := 22) _ (by omega)
            ⟨by omega, by omega, by omega, by omega⟩ ⟨by omega, by omega, by omega⟩,
          r_pairIn (f := 1) (a := 21) (b := 23) _ (by omega)
            ⟨by omega, by omega, by omega, by omega⟩ ⟨by omega, by omega, by omega⟩,
          r_subset (x := 23) (y := 22) _ (by omega) (by omega), env]
        intro ξ₁ ξ₂ A₁ A₂ h
        simp only [Function.update_self,
          Function.update_of_ne (by omega : (0 : ℕ) ≠ 1), Function.update_of_ne (by omega : (0 : ℕ) ≠ 20),
          Function.update_of_ne (by omega : (0 : ℕ) ≠ 21), Function.update_of_ne (by omega : (0 : ℕ) ≠ 22),
          Function.update_of_ne (by omega : (0 : ℕ) ≠ 23), Function.update_of_ne (by omega : (1 : ℕ) ≠ 20),
          Function.update_of_ne (by omega : (1 : ℕ) ≠ 21), Function.update_of_ne (by omega : (1 : ℕ) ≠ 22),
          Function.update_of_ne (by omega : (1 : ℕ) ≠ 23), Function.update_of_ne (by omega : (20 : ℕ) ≠ 21),
          Function.update_of_ne (by omega : (20 : ℕ) ≠ 22), Function.update_of_ne (by omega : (20 : ℕ) ≠ 23),
          Function.update_of_ne (by omega : (21 : ℕ) ≠ 22), Function.update_of_ne (by omega : (21 : ℕ) ≠ 23),
          Function.update_of_ne (by omega : (22 : ℕ) ≠ 23)] at h ⊢
        exact hdec ξ₁ ξ₂ A₁ A₂ h.1.1.1.1 h.1.1.1.2 h.1.1.2 h.1.2 h.2
      have hr' := (ax_elem hM decF env).mp hr
      simp only [decF, realize_all, Formula.realize_imp, Formula.realize_inf, realize_mem,
        r_pairIn (f := 1) (a := 20) (b := 22) _ (by omega)
          ⟨by omega, by omega, by omega, by omega⟩ ⟨by omega, by omega, by omega⟩,
        r_pairIn (f := 1) (a := 21) (b := 23) _ (by omega)
          ⟨by omega, by omega, by omega, by omega⟩ ⟨by omega, by omega, by omega⟩,
        r_subset (x := 23) (y := 22) _ (by omega) (by omega)] at hr'
      intro ξ₁ ξ₂ A₁ A₂ a1 a2 a3 a4 a5
      have hres := hr' ξ₁ ξ₂ A₁ A₂
      simp only [Function.update_self, Function.comp_apply, env,
        Function.update_of_ne (by omega : (0 : ℕ) ≠ 1), Function.update_of_ne (by omega : (0 : ℕ) ≠ 20),
        Function.update_of_ne (by omega : (0 : ℕ) ≠ 21), Function.update_of_ne (by omega : (0 : ℕ) ≠ 22),
        Function.update_of_ne (by omega : (0 : ℕ) ≠ 23), Function.update_of_ne (by omega : (1 : ℕ) ≠ 20),
        Function.update_of_ne (by omega : (1 : ℕ) ≠ 21), Function.update_of_ne (by omega : (1 : ℕ) ≠ 22),
        Function.update_of_ne (by omega : (1 : ℕ) ≠ 23), Function.update_of_ne (by omega : (20 : ℕ) ≠ 21),
        Function.update_of_ne (by omega : (20 : ℕ) ≠ 22), Function.update_of_ne (by omega : (20 : ℕ) ≠ 23),
        Function.update_of_ne (by omega : (21 : ℕ) ≠ 22), Function.update_of_ne (by omega : (21 : ℕ) ≠ 23),
        Function.update_of_ne (by omega : (22 : ℕ) ≠ 23)] at hres
      exact hres ⟨⟨⟨⟨a1, a2⟩, a3⟩, a4⟩, a5⟩
    · rw [((hpair γ hγ).mp h1).2, ((hpair F hF).mp h2).2, ((hpair B hB).mp h3).2, ((hpair I hI).mp h4).2]
      let bigIntF : SFormula := all 20 (mem 20 3 ⇔
        (mem 20 2 ⊓ all 21 (all 22 ((mem 21 0 ⊓ pairIn 1 21 22) ⟹ mem 20 22))))
      let env : ℕ → M := Function.update (Function.update (Function.update (Function.update (fun _ => γ) 0 γ) 1 F) 2 B) 3 I
      have hr : Formula.Realize bigIntF env := by
        simp only [bigIntF, realize_all, Formula.realize_iff, Formula.realize_inf, Formula.realize_imp,
          realize_mem,
          r_pairIn (f := 1) (a := 21) (b := 22) _ (by omega)
            ⟨by omega, by omega, by omega, by omega⟩ ⟨by omega, by omega, by omega⟩, env]
        intro z
        simp only [Function.update_self,
          Function.update_of_ne (by omega : (0 : ℕ) ≠ 1), Function.update_of_ne (by omega : (0 : ℕ) ≠ 2),
          Function.update_of_ne (by omega : (0 : ℕ) ≠ 3), Function.update_of_ne (by omega : (0 : ℕ) ≠ 20),
          Function.update_of_ne (by omega : (0 : ℕ) ≠ 21), Function.update_of_ne (by omega : (0 : ℕ) ≠ 22),
          Function.update_of_ne (by omega : (1 : ℕ) ≠ 2), Function.update_of_ne (by omega : (1 : ℕ) ≠ 3),
          Function.update_of_ne (by omega : (1 : ℕ) ≠ 20), Function.update_of_ne (by omega : (1 : ℕ) ≠ 21),
          Function.update_of_ne (by omega : (1 : ℕ) ≠ 22), Function.update_of_ne (by omega : (2 : ℕ) ≠ 3),
          Function.update_of_ne (by omega : (2 : ℕ) ≠ 20), Function.update_of_ne (by omega : (3 : ℕ) ≠ 20),
          Function.update_of_ne (by omega : (20 : ℕ) ≠ 21), Function.update_of_ne (by omega : (20 : ℕ) ≠ 22),
          Function.update_of_ne (by omega : (21 : ℕ) ≠ 22)]
        rw [hbig z]
        exact and_congr_right fun _ => forall_congr' fun ξ => forall_congr' fun A =>
          ⟨fun h ⟨a1, a2⟩ => h a1 a2, fun h a1 a2 => h ⟨a1, a2⟩⟩
      have hr' := (ax_elem hM bigIntF env).mp hr
      simp only [bigIntF, realize_all, Formula.realize_iff, Formula.realize_inf, Formula.realize_imp,
        realize_mem,
        r_pairIn (f := 1) (a := 21) (b := 22) _ (by omega)
          ⟨by omega, by omega, by omega, by omega⟩ ⟨by omega, by omega, by omega⟩] at hr'
      intro z
      have hz := hr' z
      simp only [Function.update_self, Function.comp_apply, env,
        Function.update_of_ne (by omega : (0 : ℕ) ≠ 1), Function.update_of_ne (by omega : (0 : ℕ) ≠ 2),
        Function.update_of_ne (by omega : (0 : ℕ) ≠ 3), Function.update_of_ne (by omega : (0 : ℕ) ≠ 20),
        Function.update_of_ne (by omega : (0 : ℕ) ≠ 21), Function.update_of_ne (by omega : (0 : ℕ) ≠ 22),
        Function.update_of_ne (by omega : (1 : ℕ) ≠ 2), Function.update_of_ne (by omega : (1 : ℕ) ≠ 3),
        Function.update_of_ne (by omega : (1 : ℕ) ≠ 20), Function.update_of_ne (by omega : (1 : ℕ) ≠ 21),
        Function.update_of_ne (by omega : (1 : ℕ) ≠ 22), Function.update_of_ne (by omega : (2 : ℕ) ≠ 3),
        Function.update_of_ne (by omega : (2 : ℕ) ≠ 20), Function.update_of_ne (by omega : (3 : ℕ) ≠ 20),
        Function.update_of_ne (by omega : (20 : ℕ) ≠ 21), Function.update_of_ne (by omega : (20 : ℕ) ≠ 22),
        Function.update_of_ne (by omega : (21 : ℕ) ≠ 22)] at hz
      rw [hz]
      exact and_congr_right fun _ => forall_congr' fun ξ => forall_congr' fun A =>
        ⟨fun h a1 a2 => h ⟨a1, a2⟩, fun h ⟨a1, a2⟩ => h a1 a2⟩
  have hTheta : GoodEmbTheta h u := by
    intro P η S hP hη hS _ _ _ h1 h2 h3 hspec
    rw [((hpair P hP).mp h1).2, ((hpair η hη).mp h2).2, ((hpair S hS).mp h3).2]
    let thF : SFormula := all 20 (mem 20 2 ⇔
      (mem 20 0 ⊓ ex 21 (mem 21 1 ⊓ ∼(ex 22 (isPartSurjF 22 20 21)))))
    let env : ℕ → M := Function.update (Function.update (Function.update (fun _ => P) 0 P) 1 η) 2 S
    have hr : Formula.Realize thF env := by
      simp only [thF, realize_all, realize_ex, Formula.realize_iff, Formula.realize_inf,
        Formula.realize_not, realize_mem,
        r_isPartSurjF (q := 22) (X := 20) (β := 21) _ (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega)), env]
      simpa using hspec
    have hr' := (ax_elem hM thF env).mp hr
    simp only [thF, realize_all, realize_ex, Formula.realize_iff, Formula.realize_inf,
      Formula.realize_not, realize_mem,
      r_isPartSurjF (q := 22) (X := 20) (β := 21) _ (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega))] at hr'
    simpa [env, Function.comp_apply] using hr'
  exact ⟨h, ⟨hu.1, hν', u, jApp u, hu, hu', hBasic, hFilter, hSeq, hTheta⟩, hpair⟩

private lemma extSeq_agree {e₁ e₂ γ θ₁ θ₂ : M}
    (h1 : IsExtSeq e₁ γ θ₁) (h2 : IsExtSeq e₂ γ θ₂) :
    ∀ ξ v₁ v₂ : M, PairInZ e₁ ξ v₁ → PairInZ e₂ ξ v₂ → v₁ = v₂ := by
  obtain ⟨hθ₁, a₁, ha₁, h1_p, h1_d, h1_f, h1_0, h1_s, h1_l⟩ := h1
  obtain ⟨hθ₂, a₂, ha₂, h2_p, h2_d, h2_f, h2_0, h2_s, h2_l⟩ := h2
  have ha₁Ord : IsOrdZ a₁ := ord_succ hθ₁ ha₁
  have ha₂Ord : IsOrdZ a₂ := ord_succ hθ₂ ha₂
  let diffF : SFormulaJ := exJ 20 (exJ 21
    (incl.onBoundedFormula (pairIn 1 0 20) ⊓ incl.onBoundedFormula (pairIn 2 0 21) ⊓ ∼(eqJ 20 21)))
  have hSafe : SafeJ diffF :=
    bandJ_exJ (bandJ_exJ (bandJ_inf (bandJ_inf
      (bandJ_of_band (band_pairIn (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega))))
      (bandJ_of_band (band_pairIn (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega)))))
      (bandJ_not (bandJ_eqJ (Or.inl (by omega)) (Or.inl (by omega))))))
  let env : ℕ → M := Function.update (Function.update (fun _ => e₁) 1 e₁) 2 e₂
  obtain ⟨B, hB⟩ := ax_sepJ hM diffF 0 (by omega) hSafe a₁ env
  have hB_m : ∀ ξ : M, MemZ ξ B ↔ MemZ ξ a₁ ∧ ∃ v₁ v₂ : M, PairInZ e₁ ξ v₁ ∧ PairInZ e₂ ξ v₂ ∧ v₁ ≠ v₂ := fun ξ => by
    rw [hB ξ]
    refine and_congr_right fun _ => ?_
    simp only [diffF, realize_exJ, Formula.realize_inf, Formula.realize_not, realize_eqJ,
      realize_onBoundedFormula_formula,
      r_pairIn (f := 1) (a := 0) (b := 20) _ (by omega)
        ⟨by omega, by omega, by omega, by omega⟩ ⟨by omega, by omega, by omega⟩,
      r_pairIn (f := 2) (a := 0) (b := 21) _ (by omega)
        ⟨by omega, by omega, by omega, by omega⟩ ⟨by omega, by omega, by omega⟩, env]
    simp [and_assoc]
  intro ξ₀ v₁₀ v₂₀ p1₀ p2₀
  have hξ₀a₁ : MemZ ξ₀ a₁ := by
    obtain ⟨p, hp, hpe⟩ := p1₀; obtain ⟨k, hk, _, hp'⟩ := h1_p p hpe; rwa [(kpair_inj hM hp hp').1]
  by_contra hne₀
  obtain ⟨ξ, hξB, hmin⟩ := ax_found hM B ⟨ξ₀, (hB_m ξ₀).mpr ⟨hξ₀a₁, v₁₀, v₂₀, p1₀, p2₀, hne₀⟩⟩
  obtain ⟨hξa₁, v₁, v₂, hv₁, hv₂, hvne⟩ := (hB_m ξ).mp hξB
  have hξa₂ : MemZ ξ a₂ := by
    obtain ⟨p, hp, hpe⟩ := hv₂; obtain ⟨k, hk, _, hp'⟩ := h2_p p hpe; rwa [(kpair_inj hM hp hp').1]
  have hξOrd : IsOrdZ ξ := ord_mem ha₁Ord hξa₁
  rcases ord_zero_or_succ_or_lim hM hξOrd with hemp | ⟨τ, hτ⟩ | hlim
  · obtain ⟨sγ, hsγ⟩ := exists_succ hM γ
    exact hvne ((h1_f ξ v₁ sγ hv₁ (h1_0 ξ sγ hemp hsγ)).trans (h2_f ξ v₂ sγ hv₂ (h2_0 ξ sγ hemp hsγ)).symm)
  · have hτξ : MemZ τ ξ := (hτ τ).mpr (Or.inr rfl)
    have hτθ₁ : MemZ τ θ₁ := by
      rcases (ha₁ ξ).mp hξa₁ with hlt | hEq
      · exact hθ₁.1 ξ hlt τ hτξ
      · rw [hEq] at hτξ; exact hτξ
    have hτθ₂ : MemZ τ θ₂ := by
      rcases (ha₂ ξ).mp hξa₂ with hlt | hEq
      · exact hθ₂.1 ξ hlt τ hτξ
      · rw [hEq] at hτξ; exact hτξ
    obtain ⟨u₁, _, hu₁⟩ := h1_d τ ((ha₁ τ).mpr (Or.inl hτθ₁))
    obtain ⟨u₂, _, hu₂⟩ := h2_d τ ((ha₂ τ).mpr (Or.inl hτθ₂))
    have hueq : u₁ = u₂ := by
      by_contra hune
      exact hmin τ ⟨hτξ, (hB_m τ).mpr ⟨(ha₁ τ).mpr (Or.inl hτθ₁), u₁, u₂, hu₁, hu₂, hune⟩⟩
    obtain ⟨hv₁O, hu₁v₁, hno₁, hmin₁⟩ := h1_s τ ξ u₁ v₁ hτθ₁ hτ hu₁ hv₁
    obtain ⟨hv₂O, hu₂v₂, hno₂, hmin₂⟩ := h2_s τ ξ u₂ v₂ hτθ₂ hτ hu₂ hv₂
    rw [← hueq] at hu₂v₂ hno₂ hmin₂
    rcases ord_trichotomy hM hv₁O hv₂O with hlt | heq | hgt
    · exact hno₁ (hmin₂ v₁ hlt hu₁v₁)
    · exact hvne heq
    · exact hno₂ (hmin₁ v₂ hgt hu₂v₂)
  · apply hvne
    apply ax_ext hM v₁ v₂
    intro z
    rw [h1_l ξ v₁ hξa₁ hlim hv₁ z, h2_l ξ v₂ hξa₂ hlim hv₂ z]
    constructor
    · rintro ⟨τ, u₁, hτξ, hu₁, hzu₁⟩
      obtain ⟨u₂, _, hu₂⟩ := h2_d τ (ha₂Ord.1 ξ hξa₂ τ hτξ)
      have hueq : u₁ = u₂ := by
        by_contra hune
        exact hmin τ ⟨hτξ, (hB_m τ).mpr ⟨ha₁Ord.1 ξ hξa₁ τ hτξ, u₁, u₂, hu₁, hu₂, hune⟩⟩
      exact ⟨τ, u₂, hτξ, hu₂, hueq ▸ hzu₁⟩
    · rintro ⟨τ, u₂, hτξ, hu₂, hzu₂⟩
      obtain ⟨u₁, _, hu₁⟩ := h1_d τ (ha₁Ord.1 ξ hξa₁ τ hτξ)
      have hueq : u₁ = u₂ := by
        by_contra hune
        exact hmin τ ⟨hτξ, (hB_m τ).mpr ⟨ha₁Ord.1 ξ hξa₁ τ hτξ, u₁, u₂, hu₁, hu₂, hune⟩⟩
      exact ⟨τ, u₁, hτξ, hu₁, hueq.symm ▸ hzu₂⟩

private lemma extSeq_mono {e γ θ : M} (he : IsExtSeq e γ θ) :
    ∀ ξ₁ ξ₂ v₁ v₂ : M, MemZ ξ₁ ξ₂ → PairInZ e ξ₁ v₁ → PairInZ e ξ₂ v₂ → MemZ v₁ v₂ := by
  obtain ⟨hθ, a, ha, he_p, he_d, he_f, _, he_s, he_l⟩ := he
  have haOrd : IsOrdZ a := ord_succ hθ ha
  let badF : SFormulaJ := exJ 20 (exJ 21 (exJ 22
    (memJ 20 0 ⊓ incl.onBoundedFormula (pairIn 1 20 21) ⊓
      incl.onBoundedFormula (pairIn 1 0 22) ⊓ ∼(memJ 21 22))))
  have hSafe : SafeJ badF :=
    bandJ_exJ (bandJ_exJ (bandJ_exJ (bandJ_inf (bandJ_inf (bandJ_inf
      (bandJ_memJ (Or.inl (by omega)) (Or.inl (by omega)))
      (bandJ_of_band (band_pairIn (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega)))))
      (bandJ_of_band (band_pairIn (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega)))))
      (bandJ_not (bandJ_memJ (Or.inl (by omega)) (Or.inl (by omega)))))))
  let env : ℕ → M := Function.update (fun _ => e) 1 e
  obtain ⟨B, hB⟩ := ax_sepJ hM badF 0 (by omega) hSafe a env
  have hB_m : ∀ ξ₂ : M, MemZ ξ₂ B ↔ MemZ ξ₂ a ∧
      ∃ ξ₁ v₁ v₂ : M, MemZ ξ₁ ξ₂ ∧ PairInZ e ξ₁ v₁ ∧ PairInZ e ξ₂ v₂ ∧ ¬ MemZ v₁ v₂ := fun ξ₂ => by
    rw [hB ξ₂]
    refine and_congr_right fun _ => ?_
    simp only [badF, realize_exJ, Formula.realize_inf, Formula.realize_not, realize_memJ,
      realize_onBoundedFormula_formula,
      r_pairIn (f := 1) (a := 20) (b := 21) _ (by omega)
        ⟨by omega, by omega, by omega, by omega⟩ ⟨by omega, by omega, by omega⟩,
      r_pairIn (f := 1) (a := 0) (b := 22) _ (by omega)
        ⟨by omega, by omega, by omega, by omega⟩ ⟨by omega, by omega, by omega⟩, env]
    simp [and_assoc]
  intro ξ₁₀ ξ₂₀ v₁₀ v₂₀ hlt₀ hp1₀ hp2₀
  have hξ₂₀a : MemZ ξ₂₀ a := by
    obtain ⟨p, hp, hpe⟩ := hp2₀; obtain ⟨k, hk, _, hp'⟩ := he_p p hpe; rwa [(kpair_inj hM hp hp').1]
  by_contra hno₀
  obtain ⟨ξ₂, hξ₂B, hmin⟩ := ax_found hM B ⟨ξ₂₀, (hB_m ξ₂₀).mpr ⟨hξ₂₀a, ξ₁₀, v₁₀, v₂₀, hlt₀, hp1₀, hp2₀, hno₀⟩⟩
  obtain ⟨hξ₂a, ξ₁, v₁, v₂, hlt, hp1, hp2, hno⟩ := (hB_m ξ₂).mp hξ₂B
  have hξ₂Ord : IsOrdZ ξ₂ := ord_mem haOrd hξ₂a
  rcases ord_zero_or_succ_or_lim hM hξ₂Ord with hemp | ⟨τ, hτ⟩ | hlim
  · exact hemp ξ₁ hlt
  · have hτξ₂ : MemZ τ ξ₂ := (hτ τ).mpr (Or.inr rfl)
    have hτθ : MemZ τ θ := by
      rcases (ha ξ₂).mp hξ₂a with h1 | hEq
      · exact hθ.1 ξ₂ h1 τ hτξ₂
      · rw [hEq] at hτξ₂; exact hτξ₂
    obtain ⟨u, _, hu⟩ := he_d τ ((ha τ).mpr (Or.inl hτθ))
    obtain ⟨hv₂O, huv₂, _, _⟩ := he_s τ ξ₂ u v₂ hτθ hτ hu hp2
    rcases (hτ ξ₁).mp hlt with hξ₁τ | hEq
    · have hv₁u : MemZ v₁ u := by
        by_contra hnu
        exact hmin τ ⟨hτξ₂, (hB_m τ).mpr ⟨(ha τ).mpr (Or.inl hτθ), ξ₁, v₁, u, hξ₁τ, hp1, hu, hnu⟩⟩
      exact hno (hv₂O.1 u huv₂ v₁ hv₁u)
    · rw [hEq] at hp1
      exact hno (he_f τ v₁ u hp1 hu ▸ huv₂)
  · obtain ⟨s, hs, hsξ₂⟩ := hlim.2.2 ξ₁ hlt
    have hξ₁s : MemZ ξ₁ s := (hs ξ₁).mpr (Or.inr rfl)
    have hsa : MemZ s a := haOrd.1 ξ₂ hξ₂a s hsξ₂
    obtain ⟨us, _, hus⟩ := he_d s hsa
    have hv₁us : MemZ v₁ us := by
      by_contra hnu
      exact hmin s ⟨hsξ₂, (hB_m s).mpr ⟨hsa, ξ₁, v₁, us, hξ₁s, hp1, hus, hnu⟩⟩
    exact hno ((he_l ξ₂ v₂ hξ₂a hlim hp2 v₁).mpr ⟨s, us, hsξ₂, hus, hv₁us⟩)

private lemma extSeq_ex {γ : M} (hγ : IsOrdZ γ) (hno : ∀ η : M, IsOrdZ η → ¬ IsGammaExt γ η) :
    ∀ θ : M, IsOrdZ θ → ∃ e : M, IsExtSeq e γ θ := by
  intro θ₀ hθ₀
  obtain ⟨sθ₀, hsθ₀⟩ := exists_succ hM θ₀
  have hsθ₀Ord : IsOrdZ sθ₀ := ord_succ hθ₀ hsθ₀
  let badF : SFormulaJ := ∼(exJ 20 (incl.onBoundedFormula (isExtSeqF 20 1 0)))
  have hSafeB : SafeJ badF :=
    bandJ_not (bandJ_exJ (bandJ_of_band (band_isExtSeqF (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega)))))
  let vB : ℕ → M := Function.update (fun _ => γ) 1 γ
  obtain ⟨B, hB⟩ := ax_sepJ hM badF 0 (by omega) hSafeB sθ₀ vB
  have hB_m : ∀ θ : M, MemZ θ B ↔ MemZ θ sθ₀ ∧ ¬ ∃ e : M, IsExtSeq e γ θ := fun θ => by
    rw [hB θ]
    refine and_congr_right fun _ => ?_
    simp only [badF, Formula.realize_not, realize_exJ, realize_onBoundedFormula_formula,
      r_isExtSeqF (e := 20) (γ := 1) (θ := 0) _ (by omega) (by omega) (by omega), vB,
      Function.update_self, Function.update_of_ne (by omega : (0 : ℕ) ≠ 20),
      Function.update_of_ne (by omega : (1 : ℕ) ≠ 0), Function.update_of_ne (by omega : (1 : ℕ) ≠ 20)]
  by_contra hno₀
  obtain ⟨θ, hθB, hmin⟩ := ax_found hM B ⟨θ₀, (hB_m θ₀).mpr ⟨(hsθ₀ θ₀).mpr (Or.inr rfl), hno₀⟩⟩
  obtain ⟨hθsθ₀, hθno⟩ := (hB_m θ).mp hθB
  have hθOrd : IsOrdZ θ := ord_mem hsθ₀Ord hθsθ₀
  apply hθno
  rcases ord_zero_or_succ_or_lim hM hθOrd with hemp | ⟨τ, hτ⟩ | hlim
  · -- Base case `θ = 0`: `e = {⟨0, succ γ⟩}`.
    obtain ⟨a, ha⟩ := exists_succ hM θ
    obtain ⟨sγ, hsγ⟩ := exists_succ hM γ
    have hsγOrd : IsOrdZ sγ := ord_succ hγ hsγ
    obtain ⟨p0, hp0⟩ := exists_kpair hM θ sγ
    obtain ⟨e, he⟩ := exists_sing hM p0
    have hep : ∀ ξ v : M, PairInZ e ξ v ↔ ξ = θ ∧ v = sγ := fun ξ v => by
      constructor
      · rintro ⟨p, hp, hpe⟩; rw [(he p).mp hpe] at hp; exact kpair_inj hM hp hp0
      · rintro ⟨rfl, rfl⟩; exact ⟨p0, hp0, (he p0).mpr rfl⟩
    refine ⟨e, hθOrd, a, ha, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro p hpe; rw [(he p).mp hpe]; exact ⟨θ, (ha θ).mpr (Or.inr rfl), sγ, hp0⟩
    · intro ξ hξa
      rcases (ha ξ).mp hξa with hlt | hEq
      · exact absurd hlt (hemp ξ)
      · exact ⟨sγ, hsγOrd, (hep ξ sγ).mpr ⟨hEq, rfl⟩⟩
    · intro ξ v₁ v₂ h1 h2; rw [((hep ξ v₁).mp h1).2, ((hep ξ v₂).mp h2).2]
    · intro z sγ' hz hsγ'; exact (hep z sγ').mpr ⟨emp_uniq hM hz hemp, succ_uniq hM hsγ' hsγ⟩
    · intro ξ _ _ _ hξθ; exact absurd hξθ (hemp ξ)
    · intro lam _ hlama hlamLim
      rcases (ha lam).mp hlama with hlt | rfl
      · exact absurd hlt (hemp lam)
      · obtain ⟨z, hz⟩ := hlamLim.2.1; exact absurd hz (hemp z)
  · -- Successor case `θ = succ τ`: extend `e_τ` by least counterexample `w > e_τ(τ)`.
    have hτθ : MemZ τ θ := (hτ τ).mpr (Or.inr rfl)
    have hτex : ∃ e : M, IsExtSeq e γ τ := by
      by_contra hnoτ; exact hmin τ ⟨hτθ, (hB_m τ).mpr ⟨hsθ₀Ord.1 θ hθsθ₀ τ hτθ, hnoτ⟩⟩
    obtain ⟨eτ, heτ⟩ := hτex
    obtain ⟨hτOrd, aτ, haτ, hτ_p, hτ_d, hτ_f, hτ_0, hτ_s, hτ_l⟩ := heτ
    rw [succ_uniq hM haτ hτ] at hτ_p hτ_d hτ_l
    obtain ⟨v, hvOrd, hv⟩ := hτ_d τ hτθ
    have hγv : MemZ γ v := by
      obtain ⟨e0, he0⟩ := exists_emp hM γ
      obtain ⟨sγ, hsγ⟩ := exists_succ hM γ
      have h0v : PairInZ eτ e0 sγ := hτ_0 e0 sγ he0 hsγ
      have hγsγ : MemZ γ sγ := (hsγ γ).mpr (Or.inr rfl)
      rcases ord_trichotomy hM (ord_emp he0) hτOrd with hlt | hEq | hgt
      · exact hvOrd.1 sγ (extSeq_mono hM ⟨hτOrd, θ, hτ, hτ_p, hτ_d, hτ_f, hτ_0, hτ_s, hτ_l⟩ e0 τ sγ v hlt h0v hv) γ hγsγ
      · rw [hEq] at h0v; exact (hτ_f τ sγ v h0v hv) ▸ hγsγ
      · exact absurd hgt (he0 τ)
    -- Since `¬ IsGammaExt γ v`, there is some `ν₀ > v` lacking a good embedding witness.
    have hfail : ∃ ν₀ : M, IsOrdZ ν₀ ∧ MemZ v ν₀ ∧
        ¬ ∃ ν' h : M, IsGoodEmb h ν₀ ν' ∧ PairInZ h γ γ ∧ ∃ η' : M, PairInZ h v η' ∧ MemZ ν₀ η' := by
      by_contra hall
      push Not at hall
      exact hno v hvOrd ⟨hvOrd, hγv, hall⟩
    obtain ⟨ν₀, hν₀Ord, hvν₀, hν₀no⟩ := hfail
    obtain ⟨sν₀, hsν₀⟩ := exists_succ hM ν₀
    have hsν₀Ord : IsOrdZ sν₀ := ord_succ hν₀Ord hsν₀
    let failF : SFormulaJ := memJ 2 0 ⊓ ∼(exJ 20 (exJ 21
      (incl.onBoundedFormula (isGoodEmbF 21 0 20) ⊓
       incl.onBoundedFormula (pairIn 21 1 1) ⊓
       exJ 22 (incl.onBoundedFormula (pairIn 21 2 22) ⊓ memJ 0 22))))
    have hSafeFail : SafeJ failF :=
      bandJ_inf (bandJ_memJ (Or.inl (by omega)) (Or.inl (by omega)))
        (bandJ_not (bandJ_exJ (bandJ_exJ (bandJ_inf (bandJ_inf
          (bandJ_of_band (band_isGoodEmbF (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega))))
          (bandJ_of_band (band_pairIn (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega)))))
          (bandJ_exJ (bandJ_inf
            (bandJ_of_band (band_pairIn (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega))))
            (bandJ_memJ (Or.inl (by omega)) (Or.inl (by omega)))))))))
    let vFail : ℕ → M := Function.update (Function.update (fun _ => γ) 1 γ) 2 v
    obtain ⟨F, hF⟩ := ax_sepJ hM failF 0 (by omega) hSafeFail sν₀ vFail
    have hF_m : ∀ ν : M, MemZ ν F ↔ MemZ ν sν₀ ∧ MemZ v ν ∧
        ¬ ∃ ν' h : M, IsGoodEmb h ν ν' ∧ PairInZ h γ γ ∧ ∃ η' : M, PairInZ h v η' ∧ MemZ ν η' := fun ν => by
      rw [hF ν]
      refine and_congr_right fun _ => ?_
      simp only [failF, Formula.realize_inf, Formula.realize_not, realize_exJ, realize_memJ,
        realize_onBoundedFormula_formula,
        r_isGoodEmbF (h := 21) (ν := 0) (ν' := 20) _ (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega)),
        r_pairIn (f := 21) (a := 1) (b := 1) _ (by omega)
          ⟨by omega, by omega, by omega, by omega⟩ ⟨by omega, by omega, by omega⟩,
        r_pairIn (f := 21) (a := 2) (b := 22) _ (by omega)
          ⟨by omega, by omega, by omega, by omega⟩ ⟨by omega, by omega, by omega⟩, vFail]
      simp [and_assoc]
    obtain ⟨w, hwF, hwmin⟩ := ax_found hM F ⟨ν₀, (hF_m ν₀).mpr ⟨(hsν₀ ν₀).mpr (Or.inr rfl), hvν₀, hν₀no⟩⟩
    obtain ⟨hwsν₀, hvw, hwno⟩ := (hF_m w).mp hwF
    have hwOrd : IsOrdZ w := ord_mem hsν₀Ord hwsν₀
    have hw_below : ∀ ν : M, MemZ ν w → MemZ v ν →
        ∃ ν' h : M, IsGoodEmb h ν ν' ∧ PairInZ h γ γ ∧ ∃ η' : M, PairInZ h v η' ∧ MemZ ν η' := by
      intro ν hνw hvν
      by_contra hnoν
      exact hwmin ν ⟨hνw, (hF_m ν).mpr ⟨hsν₀Ord.1 w hwsν₀ ν hνw, hvν, hnoν⟩⟩
    -- Adjoin `⟨θ, w⟩` to `eτ`.
    obtain ⟨a, ha⟩ := exists_succ hM θ
    obtain ⟨pθ, hpθ⟩ := exists_kpair hM θ w
    obtain ⟨spθ, hspθ⟩ := exists_sing hM pθ
    obtain ⟨e, he⟩ := exists_bunion hM eτ spθ
    have hep : ∀ ξ u : M, PairInZ e ξ u ↔ PairInZ eτ ξ u ∨ (ξ = θ ∧ u = w) := fun ξ u => by
      constructor
      · rintro ⟨p, hp, hpe⟩
        rcases (he p).mp hpe with h1 | h2
        · exact Or.inl ⟨p, hp, h1⟩
        · rw [(hspθ p).mp h2] at hp; exact Or.inr (kpair_inj hM hp hpθ)
      · rintro (⟨p, hp, h1⟩ | ⟨rfl, rfl⟩)
        · exact ⟨p, hp, (he p).mpr (Or.inl h1)⟩
        · exact ⟨pθ, hpθ, (he pθ).mpr (Or.inr ((hspθ pθ).mpr rfl))⟩
    have hdom_eτ : ∀ ξ u : M, PairInZ eτ ξ u → MemZ ξ θ := by
      rintro ξ u ⟨p, hp, hpe⟩; obtain ⟨k, hk, _, hp'⟩ := hτ_p p hpe; rwa [(kpair_inj hM hp hp').1]
    have hep_lt : ∀ ξ u : M, MemZ ξ θ → (PairInZ e ξ u ↔ PairInZ eτ ξ u) := fun ξ u hξθ => by
      rw [hep]
      exact ⟨fun h => h.elim id fun ⟨heq, _⟩ => absurd (heq ▸ hξθ) (mem_irrefl hM θ), Or.inl⟩
    refine ⟨e, hθOrd, a, ha, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro p hpe
      rcases (he p).mp hpe with h1 | h2
      · obtain ⟨ξ, hξθ, u, hp⟩ := hτ_p p h1; exact ⟨ξ, (ha ξ).mpr (Or.inl hξθ), u, hp⟩
      · rw [(hspθ p).mp h2]; exact ⟨θ, (ha θ).mpr (Or.inr rfl), w, hpθ⟩
    · intro ξ hξa
      rcases (ha ξ).mp hξa with hξθ | hEq
      · obtain ⟨u, huO, hu⟩ := hτ_d ξ hξθ; exact ⟨u, huO, (hep ξ u).mpr (Or.inl hu)⟩
      · exact ⟨w, hwOrd, (hep ξ w).mpr (Or.inr ⟨hEq, rfl⟩)⟩
    · intro ξ u₁ u₂ h1 h2
      rcases (hep ξ u₁).mp h1 with h1' | ⟨hEq1, hu1⟩
      · rcases (hep ξ u₂).mp h2 with h2' | ⟨hEq2, _⟩
        · exact hτ_f ξ u₁ u₂ h1' h2'
        · exact absurd (hEq2 ▸ hdom_eτ ξ u₁ h1') (mem_irrefl hM θ)
      · rw [hEq1] at h2
        rcases (hep θ u₂).mp h2 with h2' | ⟨_, hu2⟩
        · exact absurd (hdom_eτ θ u₂ h2') (mem_irrefl hM θ)
        · exact hu1.trans hu2.symm
    · intro z sγ hz hsγ; exact (hep z sγ).mpr (Or.inl (hτ_0 z sγ hz hsγ))
    · intro ξ ξ' u₁ u₂ hξθ hξ' h1 h2
      rcases (hτ ξ).mp hξθ with hξτ | hEq
      · have hξ'θ : MemZ ξ' θ := by
          rcases ord_succ_le_of_lt hM (ord_mem hτOrd hξτ) hτOrd hξ' hξτ with hlt | hEq'
          · exact (hτ ξ').mpr (Or.inl hlt)
          · exact (hτ ξ').mpr (Or.inr hEq')
        exact hτ_s ξ ξ' u₁ u₂ hξτ hξ' ((hep_lt ξ u₁ hξθ).mp h1) ((hep_lt ξ' u₂ hξ'θ).mp h2)
      · rw [hEq] at hξ' h1 hξθ
        rw [succ_uniq hM hξ' hτ] at h2
        have hu1 : u₁ = v := hτ_f τ u₁ v ((hep_lt τ u₁ hξθ).mp h1) hv
        have hu2 : u₂ = w := by
          rcases (hep θ u₂).mp h2 with h2' | ⟨_, rfl⟩
          · exact absurd (hdom_eτ θ u₂ h2') (mem_irrefl hM θ)
          · rfl
        exact hu1 ▸ hu2 ▸ ⟨hwOrd, hvw, hwno, hw_below⟩
    · intro lam u hlama hlamLim hu z
      rcases (ha lam).mp hlama with hlamθ | hEq
      · rw [hτ_l lam u hlamθ hlamLim ((hep_lt lam u hlamθ).mp hu) z]
        refine exists_congr fun ξ => exists_congr fun t => and_congr_right fun hξlam => ?_
        rw [hep_lt ξ t (hθOrd.1 lam hlamθ ξ hξlam)]
      · exfalso
        rw [hEq] at hlamLim
        obtain ⟨s, hs, hsθ⟩ := hlamLim.2.2 τ hτθ
        exact mem_irrefl hM θ (succ_uniq hM hs hτ ▸ hsθ)
  · -- Limit case `θ` limit ordinal: glue `{e_τ | τ ∈ θ}` and adjoin `⟨θ, ⋃_{τ < θ} e(τ)⟩`!
    let extF : SFormulaJ := incl.onBoundedFormula (isExtSeqF 1 2 0)
    have hBandE : BandJ 10 extF :=
      bandJ_of_band (band_isExtSeqF (B := 10) (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega)))
    have hSafeE : SafeJ extF := bandJ_mono (by omega) hBandE
    let vE : ℕ → M := Function.update (fun _ => γ) 2 γ
    have hext_r : ∀ τ s : M, Formula.Realize extF (Function.update (Function.update vE 0 τ) 1 s) ↔
        IsExtSeq s γ τ := fun τ s => by
      simp only [extF, realize_onBoundedFormula_formula,
        r_isExtSeqF (e := 1) (γ := 2) (θ := 0) _ (by omega) (by omega) (by omega), vE,
        Function.update_self, Function.update_of_ne (by omega : (0 : ℕ) ≠ 1),
        Function.update_of_ne (by omega : (2 : ℕ) ≠ 0), Function.update_of_ne (by omega : (2 : ℕ) ≠ 1)]
    obtain ⟨C, hC⟩ := ax_collJ hM extF 0 1 (by omega) (by omega) (by omega) hSafeE θ vE (fun τ hτθ => by
      have hτex : ∃ s : M, IsExtSeq s γ τ := by
        by_contra hnoτ; exact hmin τ ⟨hτθ, (hB_m τ).mpr ⟨hsθ₀Ord.1 θ hθsθ₀ τ hτθ, hnoτ⟩⟩
      obtain ⟨s, hs⟩ := hτex
      exact ⟨s, (hext_r τ s).mpr hs⟩)
    let keepF : SFormulaJ := exJ 0 (memJ 0 250 ⊓ extF)
    have hSafeK : SafeJ keepF :=
      bandJ_exJ (bandJ_inf (bandJ_memJ (Or.inl (by omega)) (Or.inl (by omega))) hSafeE)
    have h250_not : (250 : ℕ) ∉ extF.freeVarFinset := bandJ_not_mem hBandE (by omega) (by omega)
    obtain ⟨C', hC'⟩ := ax_sepJ hM keepF 1 (by omega) hSafeK C (Function.update vE 250 θ)
    have hC'_m : ∀ s : M, MemZ s C' ↔ MemZ s C ∧ ∃ τ : M, MemZ τ θ ∧ IsExtSeq s γ τ := fun s => by
      rw [hC' s]
      refine and_congr_right fun _ => ?_
      simp only [keepF, realize_exJ, Formula.realize_inf, realize_memJ]
      refine exists_congr fun τ => ?_
      have h250 : Function.update (Function.update (Function.update vE 250 θ) 1 s) 0 τ 250 = θ := by simp
      rw [Function.update_self, h250]
      refine and_congr_right fun _ => ?_
      have hcon : Formula.Realize extF (Function.update (Function.update (Function.update vE 250 θ) 1 s) 0 τ) ↔
          Formula.Realize extF (Function.update (Function.update vE 0 τ) 1 s) := by
        refine realize_congr_freeVar fun r hr => ?_
        have hne250 : r ≠ 250 := fun h => h250_not (h ▸ hr)
        by_cases h0 : r = 0
        · subst h0; simp
        · by_cases h1 : r = 1
          · subst h1; simp [h0]
          · simp [h0, h1, hne250]
      rw [hcon, hext_r τ s]
    obtain ⟨e₀, he₀⟩ := ax_union hM C'
    have he₀_p : ∀ ξ u : M, PairInZ e₀ ξ u ↔ ∃ s : M, MemZ s C' ∧ PairInZ s ξ u := fun ξ u => by
      constructor
      · rintro ⟨p, hp, hpe⟩; obtain ⟨s, hsC', hps⟩ := (he₀ p).mp hpe; exact ⟨s, hsC', p, hp, hps⟩
      · rintro ⟨s, hsC', p, hp, hps⟩; exact ⟨p, hp, (he₀ p).mpr ⟨s, hsC', hps⟩⟩
    have he₀_dom : ∀ p : M, MemZ p e₀ → ∃ ξ : M, MemZ ξ θ ∧ ∃ u : M, IsPairZ p ξ u := by
      intro p hpe
      obtain ⟨s, hsC', hps⟩ := (he₀ p).mp hpe
      obtain ⟨_, τ, hτθ, hs⟩ := (hC'_m s).mp hsC'
      obtain ⟨_, aτ, haτ, hs_p, _, _, _, _, _⟩ := hs
      obtain ⟨ξ, hξaτ, u, hpu⟩ := hs_p p hps
      obtain ⟨sτ, hsτ, hsτθ⟩ := hlim.2.2 τ hτθ
      rw [succ_uniq hM haτ hsτ] at hξaτ
      exact ⟨ξ, hθOrd.1 sτ hsτθ ξ hξaτ, u, hpu⟩
    have he₀_tot : ∀ ξ : M, MemZ ξ θ → ∃ u : M, IsOrdZ u ∧ PairInZ e₀ ξ u := by
      intro ξ hξθ
      obtain ⟨s, hsC, hs⟩ := hC ξ hξθ
      have hsE : IsExtSeq s γ ξ := (hext_r ξ s).mp hs
      have hsC' : MemZ s C' := (hC'_m s).mpr ⟨hsC, ξ, hξθ, hsE⟩
      obtain ⟨_, aξ, haξ, _, hs_d, _, _, _, _⟩ := hsE
      obtain ⟨u, huO, hu⟩ := hs_d ξ ((haξ ξ).mpr (Or.inr rfl))
      exact ⟨u, huO, (he₀_p ξ u).mpr ⟨s, hsC', hu⟩⟩
    have he₀_fun : ∀ ξ u₁ u₂ : M, PairInZ e₀ ξ u₁ → PairInZ e₀ ξ u₂ → u₁ = u₂ := by
      intro ξ u₁ u₂ h1 h2
      obtain ⟨s₁, hs₁, hp₁⟩ := (he₀_p ξ u₁).mp h1
      obtain ⟨s₂, hs₂, hp₂⟩ := (he₀_p ξ u₂).mp h2
      exact extSeq_agree hM ((hC'_m s₁).mp hs₁).2.choose_spec.2 ((hC'_m s₂).mp hs₂).2.choose_spec.2 ξ u₁ u₂ hp₁ hp₂
    -- Collect `vals = {e₀(ξ) | ξ ∈ θ}` via `ax_repl_exactJ` and set `vθ = ⋃ vals`!
    let valF : SFormulaJ := incl.onBoundedFormula (pairIn 2 0 1)
    have hStepVal : StepSafeJ valF :=
      bandJ_of_band (band_pairIn (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega)))
    obtain ⟨vals, hvals⟩ := ax_repl_exactJ hM valF hStepVal θ (Function.update (fun _ => e₀) 2 e₀) (fun ξ hξθ => by
      obtain ⟨u, _, hu⟩ := he₀_tot ξ hξθ
      refine ⟨u, ?_, fun u' hu' => he₀_fun ξ u' u ?_ hu⟩
      · simpa [valF, realize_onBoundedFormula_formula,
          r_pairIn (f := 2) (a := 0) (b := 1) _ (by omega)
            ⟨by omega, by omega, by omega, by omega⟩ ⟨by omega, by omega, by omega⟩] using hu
      · simpa [valF, realize_onBoundedFormula_formula,
          r_pairIn (f := 2) (a := 0) (b := 1) _ (by omega)
            ⟨by omega, by omega, by omega, by omega⟩ ⟨by omega, by omega, by omega⟩] using hu')
    have hvals_m : ∀ u : M, MemZ u vals ↔ ∃ ξ : M, MemZ ξ θ ∧ PairInZ e₀ ξ u := fun u => by
      rw [hvals u]
      refine exists_congr fun ξ => and_congr_right fun _ => ?_
      simp [valF, realize_onBoundedFormula_formula,
        r_pairIn (f := 2) (a := 0) (b := 1) _ (by omega)
          ⟨by omega, by omega, by omega, by omega⟩ ⟨by omega, by omega, by omega⟩]
    obtain ⟨vθ, hvθ⟩ := ax_union hM vals
    have hvθ_m : ∀ z : M, MemZ z vθ ↔ ∃ τ u : M, MemZ τ θ ∧ PairInZ e₀ τ u ∧ MemZ z u := fun z => by
      rw [hvθ z]
      constructor
      · rintro ⟨u, huV, hzu⟩; obtain ⟨τ, hτθ, hτu⟩ := (hvals_m u).mp huV; exact ⟨τ, u, hτθ, hτu, hzu⟩
      · rintro ⟨τ, u, hτθ, hτu, hzu⟩; exact ⟨u, (hvals_m u).mpr ⟨τ, hτθ, hτu⟩, hzu⟩
    have hvθOrd : IsOrdZ vθ := ord_union (fun u huV => by
      obtain ⟨τ, hτθ, hτu⟩ := (hvals_m u).mp huV
      obtain ⟨u', hu'O, hτu'⟩ := he₀_tot τ hτθ
      exact he₀_fun τ u u' hτu hτu' ▸ hu'O) hvθ
    -- Adjoin `⟨θ, vθ⟩` to `e₀`.
    obtain ⟨a, ha⟩ := exists_succ hM θ
    obtain ⟨pθ, hpθ⟩ := exists_kpair hM θ vθ
    obtain ⟨spθ, hspθ⟩ := exists_sing hM pθ
    obtain ⟨e, he⟩ := exists_bunion hM e₀ spθ
    have hep : ∀ ξ u : M, PairInZ e ξ u ↔ PairInZ e₀ ξ u ∨ (ξ = θ ∧ u = vθ) := fun ξ u => by
      constructor
      · rintro ⟨p, hp, hpe⟩
        rcases (he p).mp hpe with h1 | h2
        · exact Or.inl ⟨p, hp, h1⟩
        · rw [(hspθ p).mp h2] at hp; exact Or.inr (kpair_inj hM hp hpθ)
      · rintro (⟨p, hp, h1⟩ | ⟨rfl, rfl⟩)
        · exact ⟨p, hp, (he p).mpr (Or.inl h1)⟩
        · exact ⟨pθ, hpθ, (he pθ).mpr (Or.inr ((hspθ pθ).mpr rfl))⟩
    have hdom_e₀ : ∀ ξ u : M, PairInZ e₀ ξ u → MemZ ξ θ := by
      rintro ξ u ⟨p, hp, hpe⟩; obtain ⟨k, hk, _, hp'⟩ := he₀_dom p hpe; rwa [(kpair_inj hM hp hp').1]
    have hep_lt : ∀ ξ u : M, MemZ ξ θ → (PairInZ e ξ u ↔ PairInZ e₀ ξ u) := fun ξ u hξθ => by
      rw [hep]
      exact ⟨fun h => h.elim id fun ⟨heq, _⟩ => absurd (heq ▸ hξθ) (mem_irrefl hM θ), Or.inl⟩
    refine ⟨e, hθOrd, a, ha, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro p hpe
      rcases (he p).mp hpe with h1 | h2
      · obtain ⟨ξ, hξθ, u, hp⟩ := he₀_dom p h1; exact ⟨ξ, (ha ξ).mpr (Or.inl hξθ), u, hp⟩
      · rw [(hspθ p).mp h2]; exact ⟨θ, (ha θ).mpr (Or.inr rfl), vθ, hpθ⟩
    · intro ξ hξa
      rcases (ha ξ).mp hξa with hξθ | hEq
      · obtain ⟨u, huO, hu⟩ := he₀_tot ξ hξθ; exact ⟨u, huO, (hep ξ u).mpr (Or.inl hu)⟩
      · exact ⟨vθ, hvθOrd, (hep ξ vθ).mpr (Or.inr ⟨hEq, rfl⟩)⟩
    · intro ξ u₁ u₂ h1 h2
      rcases (hep ξ u₁).mp h1 with h1' | ⟨hEq1, hu1⟩
      · rcases (hep ξ u₂).mp h2 with h2' | ⟨hEq2, _⟩
        · exact he₀_fun ξ u₁ u₂ h1' h2'
        · exact absurd (hEq2 ▸ hdom_e₀ ξ u₁ h1') (mem_irrefl hM θ)
      · rw [hEq1] at h2
        rcases (hep θ u₂).mp h2 with h2' | ⟨_, hu2⟩
        · exact absurd (hdom_e₀ θ u₂ h2') (mem_irrefl hM θ)
        · exact hu1.trans hu2.symm
    · intro z sγ hz hsγ
      have hzθ : MemZ z θ := by
        obtain ⟨x, hxθ⟩ := hlim.2.1
        rcases ord_trichotomy hM (ord_emp hz) hθOrd with hlt | rfl | hgt
        · exact hlt
        · exact absurd hxθ (hz x)
        · exact absurd hgt (hz θ)
      obtain ⟨s, hsC, hs⟩ := hC z hzθ
      have hsE : IsExtSeq s γ z := (hext_r z s).mp hs
      have hsC' : MemZ s C' := (hC'_m s).mpr ⟨hsC, z, hzθ, hsE⟩
      obtain ⟨_, _, _, _, _, _, hs_0, _, _⟩ := hsE
      exact (hep z sγ).mpr (Or.inl ((he₀_p z sγ).mpr ⟨s, hsC', hs_0 z sγ hz hsγ⟩))
    · intro ξ ξ' u₁ u₂ hξθ hξ' h1 h2
      obtain ⟨sξ, hsξ, hsξθ⟩ := hlim.2.2 ξ hξθ
      have hξ'eq : ξ' = sξ := succ_uniq hM hξ' hsξ
      have hξ'θ : MemZ ξ' θ := hξ'eq ▸ hsξθ
      obtain ⟨s, hsC, hs⟩ := hC ξ' hξ'θ
      have hsE : IsExtSeq s γ ξ' := (hext_r ξ' s).mp hs
      have hsC' : MemZ s C' := (hC'_m s).mpr ⟨hsC, ξ', hξ'θ, hsE⟩
      obtain ⟨_, a', ha', _, hs_d, _, _, hs_s, _⟩ := hsE
      have hξξ' : MemZ ξ ξ' := (hξ' ξ).mpr (Or.inr rfl)
      obtain ⟨w₁, _, hw₁⟩ := hs_d ξ ((ha' ξ).mpr (Or.inl hξξ'))
      obtain ⟨w₂, _, hw₂⟩ := hs_d ξ' ((ha' ξ').mpr (Or.inr rfl))
      have eu1 : u₁ = w₁ := he₀_fun ξ u₁ w₁ ((hep_lt ξ u₁ hξθ).mp h1) ((he₀_p ξ w₁).mpr ⟨s, hsC', hw₁⟩)
      have eu2 : u₂ = w₂ := he₀_fun ξ' u₂ w₂ ((hep_lt ξ' u₂ hξ'θ).mp h2) ((he₀_p ξ' w₂).mpr ⟨s, hsC', hw₂⟩)
      exact eu1 ▸ eu2 ▸ hs_s ξ ξ' w₁ w₂ hξξ' hξ' hw₁ hw₂
    · intro lam u hlama hlamLim hu z
      rcases (ha lam).mp hlama with hlamθ | hEq
      · obtain ⟨s, hsC, hs⟩ := hC lam hlamθ
        have hsE : IsExtSeq s γ lam := (hext_r lam s).mp hs
        have hsC' : MemZ s C' := (hC'_m s).mpr ⟨hsC, lam, hlamθ, hsE⟩
        obtain ⟨_, al, hal, _, hs_d, _, _, _, hs_l⟩ := hsE
        obtain ⟨u', _, hu'⟩ := hs_d lam ((hal lam).mpr (Or.inr rfl))
        have hueq : u = u' := he₀_fun lam u u' ((hep_lt lam u hlamθ).mp hu) ((he₀_p lam u').mpr ⟨s, hsC', hu'⟩)
        rw [hueq, hs_l lam u' ((hal lam).mpr (Or.inr rfl)) hlamLim hu' z]
        constructor
        · rintro ⟨τ, t, hτlam, hst, hzt⟩
          exact ⟨τ, t, hτlam, (hep τ t).mpr (Or.inl ((he₀_p τ t).mpr ⟨s, hsC', hst⟩)), hzt⟩
        · rintro ⟨τ, t, hτlam, het, hzt⟩
          have hτθ : MemZ τ θ := hθOrd.1 lam hlamθ τ hτlam
          obtain ⟨t', _, ht'⟩ := hs_d τ ((hal τ).mpr (Or.inl hτlam))
          have hteq : t = t' := he₀_fun τ t t' ((hep_lt τ t hτθ).mp het) ((he₀_p τ t').mpr ⟨s, hsC', ht'⟩)
          exact ⟨τ, t', hτlam, ht', hteq ▸ hzt⟩
      · rw [hEq] at hu ⊢
        have hueq : u = vθ := by
          rcases (hep θ u).mp hu with h1 | ⟨_, rfl⟩
          · exact absurd (hdom_e₀ θ u h1) (mem_irrefl hM θ)
          · rfl
        rw [hueq, hvθ_m z]
        refine exists_congr fun τ => exists_congr fun t => and_congr_right fun hτθ => ?_
        rw [hep_lt τ t hτθ]

private lemma j_extSeq (e γ θ : M) : IsExtSeq e γ θ ↔ IsExtSeq (jApp e) (jApp γ) (jApp θ) := by
  let v : ℕ → M := Function.update (Function.update (fun _ => θ) 0 e) 1 γ
  have h := ax_elem hM (isExtSeqF 0 1 2) v
  have h1 := r_isExtSeqF (M := M) v (e := 0) (γ := 1) (θ := 2) (by omega) (by omega) (by omega)
  have h2 := r_isExtSeqF (M := M) (jApp ∘ v) (e := 0) (γ := 1) (θ := 2) (by omega) (by omega) (by omega)
  rw [h1, h2] at h
  simpa [v, Function.comp] using h

/-- Direct pure-`ZF(j)` version of Goldberg (2021) Lemma 2.4: for every ordinal `γ`, there is an
ordinal `η > γ` that is `γ`-extendible for `IsGoodEmb` witnesses. -/
private lemma exists_gamma_ext [Nonempty M] {γ : M} (hγ : IsOrdZ γ) : ∃ η : M, IsGammaExt γ η := by
  by_contra hno₀
  obtain ⟨sγ, hsγ⟩ := exists_succ hM γ
  have hsγOrd : IsOrdZ sγ := ord_succ hγ hsγ
  let badF : SFormulaJ := ∼(exJ 20 (incl.onBoundedFormula (isGammaExtF 0 20)))
  have hSafeB : SafeJ badF :=
    bandJ_not (bandJ_exJ (bandJ_of_band (band_isGammaExtF (Or.inl (by omega)) (Or.inl (by omega)))))
  obtain ⟨B, hB⟩ := ax_sepJ hM badF 0 (by omega) hSafeB sγ (fun _ => sγ)
  have hB_m : ∀ δ : M, MemZ δ B ↔ MemZ δ sγ ∧ ¬ ∃ η : M, IsGammaExt δ η := fun δ => by
    rw [hB δ]
    refine and_congr_right fun _ => ?_
    simp only [badF, Formula.realize_not, realize_exJ, realize_onBoundedFormula_formula,
      r_isGammaExtF (γ := 0) (η := 20) _ (Or.inl (by omega)) (Or.inl (by omega)),
      Function.update_self, Function.update_of_ne (by omega : (0 : ℕ) ≠ 20)]
  obtain ⟨γ₀, hγ₀B, hmin⟩ := ax_found hM B ⟨γ, (hB_m γ).mpr ⟨(hsγ γ).mpr (Or.inr rfl), hno₀⟩⟩
  obtain ⟨hγ₀sγ, hγ₀no⟩ := (hB_m γ₀).mp hγ₀B
  have hγ₀Ord : IsOrdZ γ₀ := ord_mem hsγOrd hγ₀sγ
  have hγ₀_below : ∀ δ : M, MemZ δ γ₀ → ∃ η : M, IsGammaExt δ η := by
    intro δ hδγ₀
    by_contra hnoδ
    exact hmin δ ⟨hδγ₀, (hB_m δ).mpr ⟨hsγOrd.1 γ₀ hγ₀sγ δ hδγ₀, hnoδ⟩⟩
  -- Since `γ₀` is the least ordinal lacking a `γ`-extendibility witness, `j(γ₀) = γ₀` by elementarity!
  have hjγ₀ : jApp γ₀ = γ₀ := by
    let leastF : SFormula := isOrdF 0 ⊓ ∼(ex 20 (isGammaExtF 0 20)) ⊓
      all 21 (mem 21 0 ⟹ ex 20 (isGammaExtF 21 20))
    have hleast_r : ∀ v : ℕ → M, Formula.Realize leastF v ↔
        IsOrdZ (v 0) ∧ (¬ ∃ η : M, IsGammaExt (v 0) η) ∧
        ∀ δ : M, MemZ δ (v 0) → ∃ η : M, IsGammaExt δ η := fun v => by
      simp only [leastF, Formula.realize_inf, Formula.realize_not, realize_ex, realize_all,
        Formula.realize_imp, realize_mem,
        r_isOrdF (α := 0) _ (Or.inl (by omega)),
        r_isGammaExtF (γ := 0) (η := 20) _ (Or.inl (by omega)) (Or.inl (by omega)),
        r_isGammaExtF (γ := 21) (η := 20) _ (Or.inl (by omega)) (Or.inl (by omega)),
        Function.update_self, Function.update_of_ne (by omega : (0 : ℕ) ≠ 20),
        Function.update_of_ne (by omega : (0 : ℕ) ≠ 21), Function.update_of_ne (by omega : (21 : ℕ) ≠ 20),
        and_assoc]
    have hj_sat := (hleast_r (jApp ∘ fun _ => γ₀)).mp
      ((ax_elem hM leastF (fun _ => γ₀)).mp ((hleast_r (fun _ => γ₀)).mpr ⟨hγ₀Ord, hγ₀no, hγ₀_below⟩))
    simp only [Function.comp] at hj_sat
    rcases ord_trichotomy hM hj_sat.1 hγ₀Ord with hlt | heq | hgt
    · exact absurd (hγ₀_below (jApp γ₀) hlt) hj_sat.2.1
    · exact heq
    · exact absurd (hj_sat.2.2 γ₀ hgt) hγ₀no
  -- Grab `κ₀ = crit(j)` from `reinhardt_critical_seq_measurable` and build `e = ⟨η_ξ | ξ ≤ κ₀ + 1⟩`!
  obtain ⟨w, _, κ₀, _, hcrit, hκ_lt_jκ, _, _, _, _, _, _, _⟩ :=
    KunenZF.reinhardt_critical_seq_measurable hM
  have hκLim : IsLimOrdZ κ₀ := crit_limOrd hM hcrit.1 hcrit.2.1
  have hjκLim : IsLimOrdZ (jApp κ₀) := (j_limOrd hM κ₀).mp hκLim
  obtain ⟨sκ, hsκ⟩ := exists_succ hM κ₀
  have hsκOrd : IsOrdZ sκ := ord_succ hκLim.1 hsκ
  have hκ_lt_sκ : MemZ κ₀ sκ := (hsκ κ₀).mpr (Or.inr rfl)
  have hsκ_lt_jκ : MemZ sκ (jApp κ₀) := by
    obtain ⟨s', hs', hs'jκ⟩ := hjκLim.2.2 κ₀ hκ_lt_jκ
    exact succ_uniq hM hsκ hs' ▸ hs'jκ
  obtain ⟨e, he⟩ := extSeq_ex hM hγ₀Ord (fun η _ h => hγ₀no ⟨η, h⟩) sκ hsκOrd
  have hje : IsExtSeq (jApp e) γ₀ (jApp sκ) := hjγ₀ ▸ (j_extSeq hM e γ₀ sκ).mp he
  have ⟨_, asκ, hasκ, _, he_d, _, he_0, he_s, _⟩ := he
  obtain ⟨ηκ, hηκO, hηκ⟩ := he_d κ₀ ((hasκ κ₀).mpr (Or.inl hκ_lt_sκ))
  obtain ⟨ηs, hηsO, hηs⟩ := he_d sκ ((hasκ sκ).mpr (Or.inr rfl))
  have hγ₀_lt_ηκ : MemZ γ₀ ηκ := by
    obtain ⟨e0, he0⟩ := exists_emp hM γ₀
    obtain ⟨sγ₀, hsγ₀⟩ := exists_succ hM γ₀
    have he0_lt_κ : MemZ e0 κ₀ := by
      obtain ⟨z, hzκ⟩ := hκLim.2.1
      rcases ord_trichotomy hM (ord_emp he0) hκLim.1 with hlt | rfl | hgt
      · exact hlt
      · exact absurd hzκ (he0 z)
      · exact absurd hgt (he0 κ₀)
    have h0lt : MemZ sγ₀ ηκ := extSeq_mono hM he e0 κ₀ sγ₀ ηκ he0_lt_κ (he_0 e0 sγ₀ he0 hsγ₀) hηκ
    exact hηκO.1 sγ₀ h0lt γ₀ ((hsγ₀ γ₀).mpr (Or.inr rfl))
  -- In `j(e)`: `(j(e))(sκ) = ηs` by `extSeq_agree`, and `(j(e))(j(κ₀)) = j(ηκ)` by `j_pairIn`!
  have ⟨_, jasκ, hjasκ, _, hje_d, _, _, _, _⟩ := hje
  have hjκ_lt_jsκ : MemZ (jApp κ₀) (jApp sκ) := (j_mem hM κ₀ sκ).mp hκ_lt_sκ
  have hsκ_lt_jsκ : MemZ sκ (jApp sκ) := ((j_ord hM sκ).mp hsκOrd).1 (jApp κ₀) hjκ_lt_jsκ sκ hsκ_lt_jκ
  obtain ⟨w', _, hw'⟩ := hje_d sκ ((hjasκ sκ).mpr (Or.inl hsκ_lt_jsκ))
  have hw'eq : w' = ηs := extSeq_agree hM hje he sκ w' ηs hw' hηs
  have hje_sκ : PairInZ (jApp e) sκ ηs := hw'eq ▸ hw'
  have hje_jκ : PairInZ (jApp e) (jApp κ₀) (jApp ηκ) := (j_pairIn hM e κ₀ ηκ).mp hηκ
  have hηs_lt_jηκ : MemZ ηs (jApp ηκ) := extSeq_mono hM hje sκ (jApp κ₀) ηs (jApp ηκ) hsκ_lt_jκ hje_sκ hje_jκ
  -- Restrict `j` to `V_{ηs}` to contradict the non-existence clause of `IsExtSeq` at `κ₀ → sκ`!
  obtain ⟨u, hu⟩ := vat_ex hM hηsO
  obtain ⟨h, hgood, hh_p⟩ := j_restrict_goodEmb hM hu
  obtain ⟨_, hηκ_lt_ηs, hno_sκ, _⟩ := he_s κ₀ sκ ηκ ηs hκ_lt_sκ hsκ hηκ hηs
  have hγ₀u : MemZ γ₀ u := ord_sub_vat hM hu γ₀ (hηsO.1 ηκ hηκ_lt_ηs γ₀ hγ₀_lt_ηκ)
  have hηκu : MemZ ηκ u := ord_sub_vat hM hu ηκ hηκ_lt_ηs
  exact hno_sκ ⟨jApp ηs, h, hgood, (hh_p γ₀ γ₀).mpr ⟨hγ₀u, hjγ₀.symm⟩,
    jApp ηκ, (hh_p ηκ (jApp ηκ)).mpr ⟨hηκu, rfl⟩, hηs_lt_jηκ⟩

private lemma gammaExt_upward {γ η₀ η : M} (h0 : IsGammaExt γ η₀) (hη : IsOrdZ η)
    (hle : MemZ η₀ η ∨ η₀ = η) : IsGammaExt γ η := by
  obtain ⟨hη₀, hγη₀, hext⟩ := h0
  have hγη : MemZ γ η := by
    rcases hle with hlt | rfl
    · exact hη.1 η₀ hlt γ hγη₀
    · exact hγη₀
  refine ⟨hη, hγη, fun ν hν hην => ?_⟩
  have hη₀ν : MemZ η₀ ν := by
    rcases hle with hlt | rfl
    · exact hν.1 η hην η₀ hlt
    · exact hην
  obtain ⟨ν', h, hgood, hfixγ, η₀', hhη₀, hνη₀'⟩ := hext ν hν hη₀ν
  have ⟨_, _, u, u', hu, _, hBasic, _, _, _⟩ := hgood
  have hηu : MemZ η u := ord_sub_vat hM hu η hην
  have hη₀u : MemZ η₀ u := ord_sub_vat hM hu η₀ hη₀ν
  obtain ⟨η', _, hhη⟩ := hBasic.1.1 η hηu
  have hη'Ord : IsOrdZ η' := hBasic.2.2.2.1 η η' hηu hhη hη
  refine ⟨ν', h, hgood, hfixγ, η', hhη, ?_⟩
  rcases hle with hlt | rfl
  · exact hη'Ord.1 η₀' ((hBasic.2.1 η₀ η η₀' η' hη₀u hηu hhη₀ hhη).mp hlt) ν hνη₀'
  · exact (hBasic.1.2 η₀ η₀' η' hη₀u hhη₀ hhη) ▸ hνη₀'

/-! ### Part 5: Rank containment, derived filter, Proposition 2.15 / Corollary 2.16, and Theorem 2.20 -/

/-- Builds `ν = max(η + 8, succ tΓ)` so that `η, η × η, Γ = 𝒫(η × η), P = 𝒫(Γ), P2 = 𝒫(P)`,
all subsets of `P`, and all functions `γ → P2` (`γ ⊆ η`) belong to `V_ν`. -/
private lemma exists_rank_cover {η tΓ η2 Γ P P2 : M} (hη : IsOrdZ η) (htΓ : IsOrdZ tΓ)
    (hη2 : ∀ p : M, MemZ p η2 ↔ ∃ a b : M, MemZ a η ∧ MemZ b η ∧ IsPairZ p a b)
    (hΓ : IsPowZ Γ η2) (hP : IsPowZ P Γ) (hP2 : IsPowZ P2 P) :
    ∃ ν : M, IsOrdZ ν ∧ MemZ η ν ∧ MemZ tΓ ν ∧
      ∀ u : M, IsVAtZ u ν →
        SubZ η u ∧ MemZ η u ∧ MemZ η2 u ∧ MemZ Γ u ∧ MemZ P u ∧ MemZ P2 u ∧
        (∀ E : M, MemZ E Γ → MemZ E u) ∧
        (∀ A : M, SubZ A P → MemZ A u) ∧
        (∀ γ F : M, SubZ γ η →
          (∀ p : M, MemZ p F → ∃ ξ A : M, MemZ ξ γ ∧ MemZ A P2 ∧ IsPairZ p ξ A) → MemZ F u) := by
  obtain ⟨s1, hs1⟩ := exists_succ hM η; have hs1O : IsOrdZ s1 := ord_succ hη hs1
  obtain ⟨s2, hs2⟩ := exists_succ hM s1; have hs2O : IsOrdZ s2 := ord_succ hs1O hs2
  obtain ⟨s3, hs3⟩ := exists_succ hM s2; have hs3O : IsOrdZ s3 := ord_succ hs2O hs3
  obtain ⟨s4, hs4⟩ := exists_succ hM s3; have hs4O : IsOrdZ s4 := ord_succ hs3O hs4
  obtain ⟨s5, hs5⟩ := exists_succ hM s4; have hs5O : IsOrdZ s5 := ord_succ hs4O hs5
  obtain ⟨s6, hs6⟩ := exists_succ hM s5; have hs6O : IsOrdZ s6 := ord_succ hs5O hs6
  obtain ⟨s7, hs7⟩ := exists_succ hM s6; have hs7O : IsOrdZ s7 := ord_succ hs6O hs7
  obtain ⟨s8, hs8⟩ := exists_succ hM s7; have hs8O : IsOrdZ s8 := ord_succ hs7O hs8
  obtain ⟨st, hst⟩ := exists_succ hM tΓ; have hstO : IsOrdZ st := ord_succ htΓ hst
  have hη_s8 : MemZ η s8 :=
    hs8O.1 s7 ((hs8 s7).mpr (Or.inr rfl)) η (hs7O.1 s6 ((hs7 s6).mpr (Or.inr rfl)) η
      (hs6O.1 s5 ((hs6 s5).mpr (Or.inr rfl)) η (hs5O.1 s4 ((hs5 s4).mpr (Or.inr rfl)) η
        (hs4O.1 s3 ((hs4 s3).mpr (Or.inr rfl)) η (hs3O.1 s2 ((hs3 s2).mpr (Or.inr rfl)) η
          (hs2O.1 s1 ((hs2 s1).mpr (Or.inr rfl)) η ((hs1 η).mpr (Or.inr rfl))))))))
  have hmax : ∃ ν : M, IsOrdZ ν ∧ (MemZ s8 ν ∨ s8 = ν) ∧ (MemZ st ν ∨ st = ν) := by
    rcases ord_trichotomy hM hs8O hstO with hlt | rfl | hgt
    · exact ⟨st, hstO, Or.inl hlt, Or.inr rfl⟩
    · exact ⟨s8, hs8O, Or.inr rfl, Or.inr rfl⟩
    · exact ⟨s8, hs8O, Or.inr rfl, Or.inl hgt⟩
  obtain ⟨ν, hνO, hs8ν, hstν⟩ := hmax
  have hην : MemZ η ν := by
    rcases hs8ν with hlt | rfl
    · exact hνO.1 s8 hlt η hη_s8
    · exact hη_s8
  have htΓν : MemZ tΓ ν := by
    have ht_st : MemZ tΓ st := (hst tΓ).mpr (Or.inr rfl)
    rcases hstν with hlt | rfl
    · exact hνO.1 st hlt tΓ ht_st
    · exact ht_st
  refine ⟨ν, hνO, hην, htΓν, fun u hu => ?_⟩
  obtain ⟨v0, hv0⟩ := vat_ex hM hη
  obtain ⟨v1, hv1⟩ := vat_ex hM hs1O
  obtain ⟨v2, hv2⟩ := vat_ex hM hs2O
  obtain ⟨v3, hv3⟩ := vat_ex hM hs3O
  obtain ⟨v4, hv4⟩ := vat_ex hM hs4O
  obtain ⟨v5, hv5⟩ := vat_ex hM hs5O
  obtain ⟨v6, hv6⟩ := vat_ex hM hs6O
  obtain ⟨v7, hv7⟩ := vat_ex hM hs7O
  obtain ⟨v8, hv8⟩ := vat_ex hM hs8O
  have hsub8u : SubZ v8 u := vat_mono hM hs8O hνO hs8ν hv8 hu
  have hsub05 : SubZ v0 v5 := vat_mono hM hη hs5O (Or.inl
    (hs5O.1 s4 ((hs5 s4).mpr (Or.inr rfl)) η (hs4O.1 s3 ((hs4 s3).mpr (Or.inr rfl)) η
      (hs3O.1 s2 ((hs3 s2).mpr (Or.inr rfl)) η (hs2O.1 s1 ((hs2 s1).mpr (Or.inr rfl)) η ((hs1 η).mpr (Or.inr rfl))))))) hv0 hv5
  have hsub18 : SubZ v1 v8 := vat_mono hM hs1O hs8O (Or.inl
    (hs8O.1 s7 ((hs8 s7).mpr (Or.inr rfl)) s1 (hs7O.1 s6 ((hs7 s6).mpr (Or.inr rfl)) s1
      (hs6O.1 s5 ((hs6 s5).mpr (Or.inr rfl)) s1 (hs5O.1 s4 ((hs5 s4).mpr (Or.inr rfl)) s1
        (hs4O.1 s3 ((hs4 s3).mpr (Or.inr rfl)) s1 (hs3O.1 s2 ((hs3 s2).mpr (Or.inr rfl)) s1 ((hs2 s1).mpr (Or.inr rfl))))))))) hv1 hv8
  have hsub38 : SubZ v3 v8 := vat_mono hM hs3O hs8O (Or.inl
    (hs8O.1 s7 ((hs8 s7).mpr (Or.inr rfl)) s3 (hs7O.1 s6 ((hs7 s6).mpr (Or.inr rfl)) s3
      (hs6O.1 s5 ((hs6 s5).mpr (Or.inr rfl)) s3 (hs5O.1 s4 ((hs5 s4).mpr (Or.inr rfl)) s3 ((hs4 s3).mpr (Or.inr rfl))))))) hv3 hv8
  have hsub48 : SubZ v4 v8 := vat_mono hM hs4O hs8O (Or.inl
    (hs8O.1 s7 ((hs8 s7).mpr (Or.inr rfl)) s4 (hs7O.1 s6 ((hs7 s6).mpr (Or.inr rfl)) s4
      (hs6O.1 s5 ((hs6 s5).mpr (Or.inr rfl)) s4 ((hs5 s4).mpr (Or.inr rfl)))))) hv4 hv8
  have hsub58 : SubZ v5 v8 := vat_mono hM hs5O hs8O (Or.inl
    (hs8O.1 s7 ((hs8 s7).mpr (Or.inr rfl)) s5 (hs7O.1 s6 ((hs7 s6).mpr (Or.inr rfl)) s5 ((hs6 s5).mpr (Or.inr rfl))))) hv5 hv8
  have hsub68 : SubZ v6 v8 := vat_mono hM hs6O hs8O (Or.inl
    (hs8O.1 s7 ((hs8 s7).mpr (Or.inr rfl)) s6 ((hs7 s6).mpr (Or.inr rfl)))) hv6 hv8
  have hη_v0 : SubZ η v0 := ord_sub_vat hM hv0
  have hη_v1 : MemZ η v1 := (vat_step hM hη hs1 hv0 hv1 η).mpr hη_v0
  have hη2_v2 : SubZ η2 v2 := fun p hp => by
    obtain ⟨a, b, ha, hb, hpab⟩ := (hη2 p).mp hp
    exact vat_kpair_mem hM hη hs1 hs2 hv0 hv1 hv2 (hη_v0 a ha) (hη_v0 b hb) hpab
  have hη2_v3 : MemZ η2 v3 := (vat_step hM hs2O hs3 hv2 hv3 η2).mpr hη2_v2
  have hΓ_v3 : SubZ Γ v3 := fun E hE =>
    (vat_step hM hs2O hs3 hv2 hv3 E).mpr fun p hp => hη2_v2 p ((hΓ E).mp hE p hp)
  have hΓ_v4 : MemZ Γ v4 := (vat_step hM hs3O hs4 hv3 hv4 Γ).mpr hΓ_v3
  have hP_v4 : SubZ P v4 := fun σ hσ =>
    (vat_step hM hs3O hs4 hv3 hv4 σ).mpr fun E hE => hΓ_v3 E ((hP σ).mp hσ E hE)
  have hP_v5 : MemZ P v5 := (vat_step hM hs4O hs5 hv4 hv5 P).mpr hP_v4
  have hP2_v5 : SubZ P2 v5 := fun A hA =>
    (vat_step hM hs4O hs5 hv4 hv5 A).mpr fun σ hσ => hP_v4 σ ((hP2 A).mp hA σ hσ)
  have hP2_v6 : MemZ P2 v6 := (vat_step hM hs5O hs6 hv5 hv6 P2).mpr hP2_v5
  refine ⟨fun x hx => hsub8u x (hsub58 x (hsub05 x (hη_v0 x hx))),
    hsub8u η (hsub18 η hη_v1),
    hsub8u η2 (hsub38 η2 hη2_v3),
    hsub8u Γ (hsub48 Γ hΓ_v4),
    hsub8u P (hsub58 P hP_v5),
    hsub8u P2 (hsub68 P2 hP2_v6),
    fun E hE => hsub8u E (hsub38 E (hΓ_v3 E hE)),
    fun A hA => hsub8u A (hsub58 A ((vat_step hM hs4O hs5 hv4 hv5 A).mpr fun σ hσ => hP_v4 σ (hA σ hσ))),
    fun γ F hγη hFp => hsub8u F ((vat_step hM hs7O hs8 hv7 hv8 F).mpr fun p hp => ?_)⟩
  obtain ⟨ξ, A, hξγ, hAP2, hpξA⟩ := hFp p hp
  exact vat_kpair_mem hM hs5O hs6 hs7 hv5 hv6 hv7 (hsub05 ξ (hη_v0 ξ (hγη ξ hξγ))) (hP2_v5 A hAP2) hpξA

/-- For a good embedding `h : V_ν → V_{ν'}` fixing the ordinal `γ ∈ V_ν`, every `ζ ∈ γ` satisfies
`ζ ≤ h(ζ) ∈ γ`. -/
private lemma goodEmb_ord_le {h ν u u' γ : M} (hu : IsVAtZ u ν) (hBasic : GoodEmbBasic h u u')
    (hγOrd : IsOrdZ γ) (hγu : MemZ γ u) (hfix : PairInZ h γ γ) :
    ∀ ζ : M, MemZ ζ γ → ∃ hζ : M, MemZ hζ γ ∧ PairInZ h ζ hζ ∧ (MemZ ζ hζ ∨ ζ = hζ) := by
  let ltF : SFormulaJ := exJ 20 (incl.onBoundedFormula (pairIn 1 0 20) ⊓ memJ 20 0)
  have hSafe : SafeJ ltF :=
    bandJ_exJ (bandJ_inf (bandJ_of_band (band_pairIn (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega))))
      (bandJ_memJ (Or.inl (by omega)) (Or.inl (by omega))))
  let env : ℕ → M := Function.update (fun _ => h) 1 h
  obtain ⟨B, hB⟩ := ax_sepJ hM ltF 0 (by omega) hSafe γ env
  have hB_m : ∀ ζ : M, MemZ ζ B ↔ MemZ ζ γ ∧ ∃ hζ : M, PairInZ h ζ hζ ∧ MemZ hζ ζ := fun ζ => by
    rw [hB ζ]
    refine and_congr_right fun _ => ?_
    simp only [ltF, realize_exJ, Formula.realize_inf, realize_memJ, realize_onBoundedFormula_formula,
      r_pairIn (f := 1) (a := 0) (b := 20) _ (by omega)
        ⟨by omega, by omega, by omega, by omega⟩ ⟨by omega, by omega, by omega⟩, env]
    simp
  have hno_down : ∀ ζ hζ : M, MemZ ζ γ → PairInZ h ζ hζ → ¬ MemZ hζ ζ := by
    intro ζ₀ hζ₀ hζ₀γ hhζ₀ hlt₀
    obtain ⟨ζ, hζB, hmin⟩ := ax_found hM B ⟨ζ₀, (hB_m ζ₀).mpr ⟨hζ₀γ, hζ₀, hhζ₀, hlt₀⟩⟩
    obtain ⟨hζγ, hζ, hhζ, hlt⟩ := (hB_m ζ).mp hζB
    have hhζγ : MemZ hζ γ := hγOrd.1 ζ hζγ hζ hlt
    have hζu : MemZ ζ u := vat_trans hM hu γ hγu ζ hζγ
    have hhζu : MemZ hζ u := vat_trans hM hu γ hγu hζ hhζγ
    obtain ⟨hh2, _, hhhζ⟩ := hBasic.1.1 hζ hhζu
    have hlt2 : MemZ hh2 hζ := (hBasic.2.1 hζ ζ hh2 hζ hhζu hζu hhhζ hhζ).mp hlt
    exact hmin hζ ⟨hlt, (hB_m hζ).mpr ⟨hhζγ, hh2, hhhζ, hlt2⟩⟩
  intro ζ hζγ
  have hζu : MemZ ζ u := vat_trans hM hu γ hγu ζ hζγ
  obtain ⟨hζ, _, hhζ⟩ := hBasic.1.1 ζ hζu
  have hhζγ : MemZ hζ γ := (hBasic.2.1 ζ γ hζ γ hζu hγu hhζ hfix).mp hζγ
  have hle : MemZ ζ hζ ∨ ζ = hζ := by
    rcases ord_trichotomy hM (ord_mem hγOrd hζγ) (ord_mem hγOrd hhζγ) with h1 | h2 | h3
    · exact Or.inl h1
    · exact Or.inr h2
    · exact absurd h3 (hno_down ζ hζ hζγ hhζ)
  exact ⟨hζ, hhζγ, hhζ, hle⟩

private noncomputable def isDxSpecF : SFormulaJ :=
  allJ 30 (memJ 30 24 ⇔ (memJ 30 2 ⊓
    exJ 31 (exJ 32 (exJ 33 (memJ 31 3 ⊓
      incl.onBoundedFormula (isRankFunF 32 31 1 33) ⊓
      incl.onBoundedFormula (pairIn 31 20 20) ⊓
      incl.onBoundedFormula (pairIn 32 20 30))))))

private noncomputable def isWxSpecF : SFormulaJ :=
  allJ 30 (memJ 30 25 ⇔
    exJ 31 (exJ 32 (memJ 31 24 ⊓ memJ 32 24 ⊓
      incl.onBoundedFormula (isPair 30 31 32) ⊓ (memJ 31 32 ⊔ eqJ 31 32))))

omit hM in
private lemma safe_isDxSpecF : SafeJ isDxSpecF :=
  bandJ_allJ (bandJ_iff (bandJ_memJ (Or.inl (by omega)) (Or.inl (by omega)))
    (bandJ_inf (bandJ_memJ (Or.inl (by omega)) (Or.inl (by omega)))
      (bandJ_exJ (bandJ_exJ (bandJ_exJ (bandJ_inf (bandJ_inf (bandJ_inf
        (bandJ_memJ (Or.inl (by omega)) (Or.inl (by omega)))
        (bandJ_of_band (band_isRankFunF (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega)))))
        (bandJ_of_band (band_pairIn (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega)))))
        (bandJ_of_band (band_pairIn (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega))))))))))

omit hM in
private lemma safe_isWxSpecF : SafeJ isWxSpecF :=
  bandJ_allJ (bandJ_iff (bandJ_memJ (Or.inl (by omega)) (Or.inl (by omega)))
    (bandJ_exJ (bandJ_exJ (bandJ_inf (bandJ_inf (bandJ_inf
      (bandJ_memJ (Or.inl (by omega)) (Or.inl (by omega)))
      (bandJ_memJ (Or.inl (by omega)) (Or.inl (by omega))))
      (bandJ_of_band (band_isPair (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega)))))
      (bandJ_sup (bandJ_memJ (Or.inl (by omega)) (Or.inl (by omega)))
        (bandJ_eqJ (Or.inl (by omega)) (Or.inl (by omega))))))))

omit hM in
private lemma r_isDxSpecF (v : ℕ → M) :
    Formula.Realize isDxSpecF v ↔
      ∀ ζ : M, MemZ ζ (v 24) ↔ MemZ ζ (v 2) ∧
        ∃ E r α : M, MemZ E (v 3) ∧ IsRankFunZ r E (v 1) α ∧ PairInZ E (v 20) (v 20) ∧ PairInZ r (v 20) ζ := by
  simp only [isDxSpecF, realize_allJ, realize_exJ, Formula.realize_iff, Formula.realize_inf,
    realize_memJ, realize_onBoundedFormula_formula,
    r_isRankFunF (r := 32) (E := 31) (X := 1) (α := 33) _ (by omega) (by omega) (by omega) (by omega),
    r_pairIn (f := 31) (a := 20) (b := 20) _ (by omega)
      ⟨by omega, by omega, by omega, by omega⟩ ⟨by omega, by omega, by omega⟩,
    r_pairIn (f := 32) (a := 20) (b := 30) _ (by omega)
      ⟨by omega, by omega, by omega, by omega⟩ ⟨by omega, by omega, by omega⟩]
  simp only [Function.update_self,
    Function.update_of_ne (by omega : (1 : ℕ) ≠ 30), Function.update_of_ne (by omega : (1 : ℕ) ≠ 31),
    Function.update_of_ne (by omega : (1 : ℕ) ≠ 32), Function.update_of_ne (by omega : (1 : ℕ) ≠ 33),
    Function.update_of_ne (by omega : (2 : ℕ) ≠ 30),
    Function.update_of_ne (by omega : (3 : ℕ) ≠ 30), Function.update_of_ne (by omega : (3 : ℕ) ≠ 31),
    Function.update_of_ne (by omega : (3 : ℕ) ≠ 32), Function.update_of_ne (by omega : (3 : ℕ) ≠ 33),
    Function.update_of_ne (by omega : (20 : ℕ) ≠ 30), Function.update_of_ne (by omega : (20 : ℕ) ≠ 31),
    Function.update_of_ne (by omega : (20 : ℕ) ≠ 32), Function.update_of_ne (by omega : (20 : ℕ) ≠ 33),
    Function.update_of_ne (by omega : (24 : ℕ) ≠ 30),
    Function.update_of_ne (by omega : (30 : ℕ) ≠ 31), Function.update_of_ne (by omega : (30 : ℕ) ≠ 32),
    Function.update_of_ne (by omega : (30 : ℕ) ≠ 33), Function.update_of_ne (by omega : (31 : ℕ) ≠ 32),
    Function.update_of_ne (by omega : (31 : ℕ) ≠ 33), Function.update_of_ne (by omega : (32 : ℕ) ≠ 33),
    and_assoc]

omit hM in
private lemma r_isWxSpecF (v : ℕ → M) :
    Formula.Realize isWxSpecF v ↔
      ∀ p : M, MemZ p (v 25) ↔
        ∃ ζ₁ ζ₂ : M, MemZ ζ₁ (v 24) ∧ MemZ ζ₂ (v 24) ∧ IsPairZ p ζ₁ ζ₂ ∧ (MemZ ζ₁ ζ₂ ∨ ζ₁ = ζ₂) := by
  simp only [isWxSpecF, realize_allJ, realize_exJ, Formula.realize_iff, Formula.realize_inf,
    Formula.realize_sup, realize_memJ, realize_eqJ, realize_onBoundedFormula_formula,
    r_isPair (z := 30) (a := 31) (b := 32) _ (by omega) ⟨by omega, by omega, by omega⟩ ⟨by omega, by omega⟩]
  simp only [Function.update_self,
    Function.update_of_ne (by omega : (24 : ℕ) ≠ 30), Function.update_of_ne (by omega : (24 : ℕ) ≠ 31),
    Function.update_of_ne (by omega : (24 : ℕ) ≠ 32), Function.update_of_ne (by omega : (25 : ℕ) ≠ 30),
    Function.update_of_ne (by omega : (30 : ℕ) ≠ 31), Function.update_of_ne (by omega : (30 : ℕ) ≠ 32),
    Function.update_of_ne (by omega : (31 : ℕ) ≠ 32), and_assoc]

/-- Goldberg (2021) Proposition 2.15 + Corollary 2.16: a family `σ` of prewellorders on `η` whose
ranks are cofinal in `μ = θ(η)` yet `θ(σ) < η` contradicts `η ⇀ η × η`. -/
private lemma partSurj_of_sigma_witness {η η2 μ γ f σ β₀ p : M}
    (hη : IsOrdZ η) (hη2 : ∀ q : M, MemZ q η2 ↔ ∃ a b : M, MemZ a η ∧ MemZ b η ∧ IsPairZ q a b)
    (hμ : IsThetaZ μ η) (hβ₀η : MemZ β₀ η) (hσ_no : ¬ ∃ q : M, IsPartSurjZ q σ β₀)
    (hf_unb : ∀ β : M, MemZ β μ → ∃ ξ y : M, MemZ ξ γ ∧ PairInZ f ξ y ∧ MemZ β y)
    (hσ_cof : ∀ ξ b : M, MemZ ξ γ → PairInZ f ξ b →
      ∃ E r α : M, MemZ E σ ∧ IsRankFunZ r E η α ∧ (MemZ b α ∨ b = α))
    (hp_fun : ∀ x q₁ q₂ : M, MemZ x η → PairInZ p x q₁ → PairInZ p x q₂ → q₁ = q₂)
    (hp_surj : ∀ a b : M, MemZ a η → MemZ b η → ∃ ξ q : M, MemZ ξ η ∧ IsPairZ q a b ∧ PairInZ p ξ q) :
    False := by
  have hβ₀Ord : IsOrdZ β₀ := ord_mem hη hβ₀η
  -- For any `x ∈ η`, construct the canonical well-order `(D_x, W_x)` and its unique collapse `(α_x, r_x)` with `α_x ∈ β₀ ∈ η`.
  have hdx_ex : ∀ x : M, MemZ x η →
      ∃ D W α r : M,
        (∀ ζ : M, MemZ ζ D ↔ MemZ ζ μ ∧
          ∃ E rE αE : M, MemZ E σ ∧ IsRankFunZ rE E η αE ∧ PairInZ E x x ∧ PairInZ rE x ζ) ∧
        (∀ pr : M, MemZ pr W ↔ ∃ ζ₁ ζ₂ : M, MemZ ζ₁ D ∧ MemZ ζ₂ D ∧ IsPairZ pr ζ₁ ζ₂ ∧ (MemZ ζ₁ ζ₂ ∨ ζ₁ = ζ₂)) ∧
        IsRankFunZ r W D α ∧ MemZ α η := by
    intro x hxη
    let dF : SFormulaJ := exJ 20 (exJ 21 (exJ 22
      (memJ 20 1 ⊓ incl.onBoundedFormula (isRankFunF 21 20 2 22) ⊓
       incl.onBoundedFormula (pairIn 20 3 3) ⊓ incl.onBoundedFormula (pairIn 21 3 0))))
    have hSafeD : SafeJ dF :=
      bandJ_exJ (bandJ_exJ (bandJ_exJ (bandJ_inf (bandJ_inf (bandJ_inf
        (bandJ_memJ (Or.inl (by omega)) (Or.inl (by omega)))
        (bandJ_of_band (band_isRankFunF (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega)))))
        (bandJ_of_band (band_pairIn (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega)))))
        (bandJ_of_band (band_pairIn (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega)))))))
    let vD : ℕ → M := Function.update (Function.update (Function.update (fun _ => σ) 1 σ) 2 η) 3 x
    obtain ⟨D, hD⟩ := ax_sepJ hM dF 0 (by omega) hSafeD μ vD
    have hD_m : ∀ ζ : M, MemZ ζ D ↔ MemZ ζ μ ∧
        ∃ E rE αE : M, MemZ E σ ∧ IsRankFunZ rE E η αE ∧ PairInZ E x x ∧ PairInZ rE x ζ := fun ζ => by
      rw [hD ζ]
      refine and_congr_right fun _ => ?_
      simp only [dF, realize_exJ, Formula.realize_inf, realize_memJ, realize_onBoundedFormula_formula,
        r_isRankFunF (r := 21) (E := 20) (X := 2) (α := 22) _ (by omega) (by omega) (by omega) (by omega),
        r_pairIn (f := 20) (a := 3) (b := 3) _ (by omega)
          ⟨by omega, by omega, by omega, by omega⟩ ⟨by omega, by omega, by omega⟩,
        r_pairIn (f := 21) (a := 3) (b := 0) _ (by omega)
          ⟨by omega, by omega, by omega, by omega⟩ ⟨by omega, by omega, by omega⟩, vD]
      simp [and_assoc]
    obtain ⟨DD, hDD⟩ := exists_cart hM D D
    let wF : SFormulaJ := exJ 20 (exJ 21 (incl.onBoundedFormula (isPair 0 20 21) ⊓ (memJ 20 21 ⊔ eqJ 20 21)))
    have hSafeW : SafeJ wF :=
      bandJ_exJ (bandJ_exJ (bandJ_inf
        (bandJ_of_band (band_isPair (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega))))
        (bandJ_sup (bandJ_memJ (Or.inl (by omega)) (Or.inl (by omega))) (bandJ_eqJ (Or.inl (by omega)) (Or.inl (by omega))))))
    obtain ⟨W, hW⟩ := ax_sepJ hM wF 0 (by omega) hSafeW DD (fun _ => D)
    have hW_m : ∀ pr : M, MemZ pr W ↔
        ∃ ζ₁ ζ₂ : M, MemZ ζ₁ D ∧ MemZ ζ₂ D ∧ IsPairZ pr ζ₁ ζ₂ ∧ (MemZ ζ₁ ζ₂ ∨ ζ₁ = ζ₂) := fun pr => by
      rw [hW pr, hDD pr]
      simp only [wF, realize_exJ, Formula.realize_inf, Formula.realize_sup, realize_memJ, realize_eqJ,
        realize_onBoundedFormula_formula,
        r_isPair (z := 0) (a := 20) (b := 21) _ (by omega) ⟨by omega, by omega, by omega⟩ ⟨by omega, by omega⟩,
        Function.update_self, Function.update_of_ne (by omega : (0 : ℕ) ≠ 20),
        Function.update_of_ne (by omega : (0 : ℕ) ≠ 21), Function.update_of_ne (by omega : (20 : ℕ) ≠ 21)]
      constructor
      · rintro ⟨⟨ζ₁, ζ₂, h1, h2, hp⟩, ⟨u₁, u₂, hpu, hle⟩⟩
        obtain ⟨rfl, rfl⟩ := kpair_inj hM hp hpu
        exact ⟨ζ₁, ζ₂, h1, h2, hp, hle⟩
      · rintro ⟨ζ₁, ζ₂, h1, h2, hp, hle⟩
        exact ⟨⟨ζ₁, ζ₂, h1, h2, hp⟩, ⟨ζ₁, ζ₂, hp, hle⟩⟩
    have hW_pair : ∀ ζ₁ ζ₂ : M, MemZ ζ₁ D → MemZ ζ₂ D → (PairInZ W ζ₁ ζ₂ ↔ MemZ ζ₁ ζ₂ ∨ ζ₁ = ζ₂) := fun ζ₁ ζ₂ h1 h2 => by
      constructor
      · rintro ⟨pr, hpr, hprW⟩
        obtain ⟨u₁, u₂, _, _, hpr', hle⟩ := (hW_m pr).mp hprW
        obtain ⟨rfl, rfl⟩ := kpair_inj hM hpr hpr'
        exact hle
      · intro hle
        obtain ⟨pr, hpr⟩ := exists_kpair hM ζ₁ ζ₂
        exact ⟨pr, hpr, (hW_m pr).mpr ⟨ζ₁, ζ₂, h1, h2, hpr, hle⟩⟩
    have hpwo : IsPWO D W := by
      refine ⟨fun a b ha hb => ?_, fun a b c ha hb hc h1 h2 => ?_, fun X hXD hXne => ?_⟩
      · rcases ord_trichotomy hM (ord_mem hμ.1 ((hD_m a).mp ha).1) (ord_mem hμ.1 ((hD_m b).mp hb).1) with h1 | rfl | h2
        · exact Or.inl ((hW_pair a b ha hb).mpr (Or.inl h1))
        · exact Or.inl ((hW_pair a a ha ha).mpr (Or.inr rfl))
        · exact Or.inr ((hW_pair b a hb ha).mpr (Or.inl h2))
      · have h1' := (hW_pair a b ha hb).mp h1
        have h2' := (hW_pair b c hb hc).mp h2
        refine (hW_pair a c ha hc).mpr ?_
        rcases h1' with hlt1 | rfl
        · rcases h2' with hlt2 | rfl
          · exact Or.inl ((ord_mem hμ.1 ((hD_m c).mp hc).1).1 b hlt2 a hlt1)
          · exact Or.inl hlt1
        · exact h2'
      · obtain ⟨m, hmX, hmin⟩ := ax_found hM X hXne
        refine ⟨m, hmX, fun y hyX ⟨hyW, hnmW⟩ => ?_⟩
        rcases (hW_pair y m (hXD y hyX) (hXD m hmX)).mp hyW with hlt | hEq
        · exact hmin y ⟨hlt, hyX⟩
        · exact hnmW ((hW_pair m y (hXD m hmX) (hXD y hyX)).mpr (Or.inr hEq.symm))
    obtain ⟨α, r, hαOrd, hr_fun, hr_surj, hr_le, _⟩ := pwo_rank_collapse hM hpwo
    have hW_refl : ∀ ζ : M, MemZ ζ D → PairInZ W ζ ζ := fun ζ hζ => (hW_pair ζ ζ hζ hζ).mpr (Or.inr rfl)
    have hr_rk : IsRankFunZ r W D α :=
      ⟨hαOrd, fun ζ hζ _ => hr_fun.1 ζ hζ, fun ζ a b hζ _ => hr_fun.2 ζ a b hζ,
        fun ι hι => let ⟨ζ, hζD, hrζ⟩ := hr_surj ι hι; ⟨ζ, hζD, hW_refl ζ hζD, hrζ⟩,
        fun a b ι₁ ι₂ ha _ hb _ => hr_le a b ι₁ ι₂ ha hb⟩
    -- Build partial surjection `q_x : σ ⇀ α` (`E ↦ r(r_E(x))`), yielding `α ∈ β₀ ∈ η`!
    obtain ⟨σα, hσα⟩ := exists_cart hM σ α
    let qxF : SFormulaJ := exJ 20 (exJ 21 (exJ 22 (exJ 23 (exJ 24
      (incl.onBoundedFormula (isPair 0 20 21) ⊓
       incl.onBoundedFormula (isRankFunF 22 20 1 23) ⊓
       incl.onBoundedFormula (pairIn 20 2 2) ⊓
       incl.onBoundedFormula (pairIn 22 2 24) ⊓
       memJ 24 4 ⊓
       incl.onBoundedFormula (pairIn 3 24 21))))))
    have hSafeQx : SafeJ qxF :=
      bandJ_exJ (bandJ_exJ (bandJ_exJ (bandJ_exJ (bandJ_exJ (bandJ_inf (bandJ_inf (bandJ_inf (bandJ_inf (bandJ_inf
        (bandJ_of_band (band_isPair (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega))))
        (bandJ_of_band (band_isRankFunF (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega)))))
        (bandJ_of_band (band_pairIn (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega)))))
        (bandJ_of_band (band_pairIn (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega)))))
        (bandJ_memJ (Or.inl (by omega)) (Or.inl (by omega))))
        (bandJ_of_band (band_pairIn (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega)))))))))
    let vQx : ℕ → M := Function.update (Function.update (Function.update (Function.update (fun _ => η) 1 η) 2 x) 3 r) 4 D
    obtain ⟨qx, hqx⟩ := ax_sepJ hM qxF 0 (by omega) hSafeQx σα vQx
    have hqx_p : ∀ E ι : M, PairInZ qx E ι ↔ MemZ E σ ∧ MemZ ι α ∧
        ∃ rE αE ζ : M, IsRankFunZ rE E η αE ∧ PairInZ E x x ∧ PairInZ rE x ζ ∧ MemZ ζ D ∧ PairInZ r ζ ι := fun E ι => by
      constructor
      · rintro ⟨pr, hpr, hprq⟩
        obtain ⟨hprσα, hφ⟩ := (hqx pr).mp hprq
        obtain ⟨E', ι', hE'σ, hι'α, hpr'⟩ := (hσα pr).mp hprσα
        obtain ⟨rfl, rfl⟩ := kpair_inj hM hpr hpr'
        simp only [qxF, realize_exJ, Formula.realize_inf, realize_memJ, realize_onBoundedFormula_formula,
          r_isPair (z := 0) (a := 20) (b := 21) _ (by omega) ⟨by omega, by omega, by omega⟩ ⟨by omega, by omega⟩,
          r_isRankFunF (r := 22) (E := 20) (X := 1) (α := 23) _ (by omega) (by omega) (by omega) (by omega),
          r_pairIn (f := 20) (a := 2) (b := 2) _ (by omega)
            ⟨by omega, by omega, by omega, by omega⟩ ⟨by omega, by omega, by omega⟩,
          r_pairIn (f := 22) (a := 2) (b := 24) _ (by omega)
            ⟨by omega, by omega, by omega, by omega⟩ ⟨by omega, by omega, by omega⟩,
          r_pairIn (f := 3) (a := 24) (b := 21) _ (by omega)
            ⟨by omega, by omega, by omega, by omega⟩ ⟨by omega, by omega, by omega⟩, vQx] at hφ
        obtain ⟨e1, i1, rE, αE, ζ, h⟩ := hφ
        simp only [Function.update_self,
          Function.update_of_ne (by omega : (0 : ℕ) ≠ 20), Function.update_of_ne (by omega : (0 : ℕ) ≠ 21),
          Function.update_of_ne (by omega : (0 : ℕ) ≠ 22), Function.update_of_ne (by omega : (0 : ℕ) ≠ 23),
          Function.update_of_ne (by omega : (0 : ℕ) ≠ 24), Function.update_of_ne (by omega : (1 : ℕ) ≠ 0),
          Function.update_of_ne (by omega : (1 : ℕ) ≠ 20), Function.update_of_ne (by omega : (1 : ℕ) ≠ 21),
          Function.update_of_ne (by omega : (1 : ℕ) ≠ 22), Function.update_of_ne (by omega : (1 : ℕ) ≠ 23),
          Function.update_of_ne (by omega : (1 : ℕ) ≠ 24), Function.update_of_ne (by omega : (1 : ℕ) ≠ 2),
          Function.update_of_ne (by omega : (1 : ℕ) ≠ 3), Function.update_of_ne (by omega : (1 : ℕ) ≠ 4),
          Function.update_of_ne (by omega : (2 : ℕ) ≠ 0), Function.update_of_ne (by omega : (2 : ℕ) ≠ 20),
          Function.update_of_ne (by omega : (2 : ℕ) ≠ 21), Function.update_of_ne (by omega : (2 : ℕ) ≠ 22),
          Function.update_of_ne (by omega : (2 : ℕ) ≠ 23), Function.update_of_ne (by omega : (2 : ℕ) ≠ 24),
          Function.update_of_ne (by omega : (2 : ℕ) ≠ 3), Function.update_of_ne (by omega : (2 : ℕ) ≠ 4),
          Function.update_of_ne (by omega : (3 : ℕ) ≠ 0), Function.update_of_ne (by omega : (3 : ℕ) ≠ 20),
          Function.update_of_ne (by omega : (3 : ℕ) ≠ 21), Function.update_of_ne (by omega : (3 : ℕ) ≠ 22),
          Function.update_of_ne (by omega : (3 : ℕ) ≠ 23), Function.update_of_ne (by omega : (3 : ℕ) ≠ 24),
          Function.update_of_ne (by omega : (3 : ℕ) ≠ 4),
          Function.update_of_ne (by omega : (4 : ℕ) ≠ 0), Function.update_of_ne (by omega : (4 : ℕ) ≠ 20),
          Function.update_of_ne (by omega : (4 : ℕ) ≠ 21), Function.update_of_ne (by omega : (4 : ℕ) ≠ 22),
          Function.update_of_ne (by omega : (4 : ℕ) ≠ 23), Function.update_of_ne (by omega : (4 : ℕ) ≠ 24),
          Function.update_of_ne (by omega : (20 : ℕ) ≠ 21), Function.update_of_ne (by omega : (20 : ℕ) ≠ 22),
          Function.update_of_ne (by omega : (20 : ℕ) ≠ 23), Function.update_of_ne (by omega : (20 : ℕ) ≠ 24),
          Function.update_of_ne (by omega : (21 : ℕ) ≠ 22), Function.update_of_ne (by omega : (21 : ℕ) ≠ 23),
          Function.update_of_ne (by omega : (21 : ℕ) ≠ 24), Function.update_of_ne (by omega : (22 : ℕ) ≠ 23),
          Function.update_of_ne (by omega : (22 : ℕ) ≠ 24), Function.update_of_ne (by omega : (23 : ℕ) ≠ 24)] at h
        obtain ⟨rfl, rfl⟩ := kpair_inj hM hpr h.1.1.1.1.1
        exact ⟨hE'σ, hι'α, rE, αE, ζ, h.1.1.1.1.2, h.1.1.1.2, h.1.1.2, h.1.2, h.2⟩
      · rintro ⟨hEσ, hια, rE, αE, ζ, hrkE, hExx, hrEx, hζD, hrζ⟩
        obtain ⟨pr, hpr⟩ := exists_kpair hM E ι
        refine ⟨pr, hpr, (hqx pr).mpr ⟨(hσα pr).mpr ⟨E, ι, hEσ, hια, hpr⟩, ?_⟩⟩
        simp only [qxF, realize_exJ, Formula.realize_inf, realize_memJ, realize_onBoundedFormula_formula,
          r_isPair (z := 0) (a := 20) (b := 21) _ (by omega) ⟨by omega, by omega, by omega⟩ ⟨by omega, by omega⟩,
          r_isRankFunF (r := 22) (E := 20) (X := 1) (α := 23) _ (by omega) (by omega) (by omega) (by omega),
          r_pairIn (f := 20) (a := 2) (b := 2) _ (by omega)
            ⟨by omega, by omega, by omega, by omega⟩ ⟨by omega, by omega, by omega⟩,
          r_pairIn (f := 22) (a := 2) (b := 24) _ (by omega)
            ⟨by omega, by omega, by omega, by omega⟩ ⟨by omega, by omega, by omega⟩,
          r_pairIn (f := 3) (a := 24) (b := 21) _ (by omega)
            ⟨by omega, by omega, by omega, by omega⟩ ⟨by omega, by omega, by omega⟩, vQx]
        refine ⟨E, ι, rE, αE, ζ, ?_⟩
        simpa [Function.update_self,
          Function.update_of_ne (by omega : (0 : ℕ) ≠ 20), Function.update_of_ne (by omega : (0 : ℕ) ≠ 21),
          Function.update_of_ne (by omega : (0 : ℕ) ≠ 22), Function.update_of_ne (by omega : (0 : ℕ) ≠ 23),
          Function.update_of_ne (by omega : (0 : ℕ) ≠ 24), Function.update_of_ne (by omega : (1 : ℕ) ≠ 0),
          Function.update_of_ne (by omega : (1 : ℕ) ≠ 20), Function.update_of_ne (by omega : (1 : ℕ) ≠ 21),
          Function.update_of_ne (by omega : (1 : ℕ) ≠ 22), Function.update_of_ne (by omega : (1 : ℕ) ≠ 23),
          Function.update_of_ne (by omega : (1 : ℕ) ≠ 24), Function.update_of_ne (by omega : (1 : ℕ) ≠ 2),
          Function.update_of_ne (by omega : (1 : ℕ) ≠ 3), Function.update_of_ne (by omega : (1 : ℕ) ≠ 4),
          Function.update_of_ne (by omega : (2 : ℕ) ≠ 0), Function.update_of_ne (by omega : (2 : ℕ) ≠ 20),
          Function.update_of_ne (by omega : (2 : ℕ) ≠ 21), Function.update_of_ne (by omega : (2 : ℕ) ≠ 22),
          Function.update_of_ne (by omega : (2 : ℕ) ≠ 23), Function.update_of_ne (by omega : (2 : ℕ) ≠ 24),
          Function.update_of_ne (by omega : (2 : ℕ) ≠ 3), Function.update_of_ne (by omega : (2 : ℕ) ≠ 4),
          Function.update_of_ne (by omega : (3 : ℕ) ≠ 0), Function.update_of_ne (by omega : (3 : ℕ) ≠ 20),
          Function.update_of_ne (by omega : (3 : ℕ) ≠ 21), Function.update_of_ne (by omega : (3 : ℕ) ≠ 22),
          Function.update_of_ne (by omega : (3 : ℕ) ≠ 23), Function.update_of_ne (by omega : (3 : ℕ) ≠ 24),
          Function.update_of_ne (by omega : (3 : ℕ) ≠ 4),
          Function.update_of_ne (by omega : (4 : ℕ) ≠ 0), Function.update_of_ne (by omega : (4 : ℕ) ≠ 20),
          Function.update_of_ne (by omega : (4 : ℕ) ≠ 21), Function.update_of_ne (by omega : (4 : ℕ) ≠ 22),
          Function.update_of_ne (by omega : (4 : ℕ) ≠ 23), Function.update_of_ne (by omega : (4 : ℕ) ≠ 24),
          Function.update_of_ne (by omega : (20 : ℕ) ≠ 21), Function.update_of_ne (by omega : (20 : ℕ) ≠ 22),
          Function.update_of_ne (by omega : (20 : ℕ) ≠ 23), Function.update_of_ne (by omega : (20 : ℕ) ≠ 24),
          Function.update_of_ne (by omega : (21 : ℕ) ≠ 22), Function.update_of_ne (by omega : (21 : ℕ) ≠ 23),
          Function.update_of_ne (by omega : (21 : ℕ) ≠ 24), Function.update_of_ne (by omega : (22 : ℕ) ≠ 23),
          Function.update_of_ne (by omega : (22 : ℕ) ≠ 24), Function.update_of_ne (by omega : (23 : ℕ) ≠ 24)]
          using And.intro (And.intro (And.intro (And.intro (And.intro hpr hrkE) hExx) hrEx) hζD) hrζ
    have hqx_ps : IsPartSurjZ qx σ α := by
      refine ⟨fun E ι₁ ι₂ _ h1 h2 => ?_, fun ι hια => ?_⟩
      · obtain ⟨_, _, r₁, α₁, ζ₁, hrk₁, hExx₁, hr₁x, hζ₁D, hrζ₁⟩ := (hqx_p E ι₁).mp h1
        obtain ⟨_, _, r₂, α₂, ζ₂, hrk₂, _, hr₂x, _, hrζ₂⟩ := (hqx_p E ι₂).mp h2
        have hζeq : ζ₁ = ζ₂ := (rankFun_uniq hM hrk₁ hrk₂).2 x ζ₁ ζ₂ (by assumption) hExx₁ hr₁x hr₂x
        exact hr_fun.2 ζ₁ ι₁ ι₂ hζ₁D hrζ₁ (hζeq ▸ hrζ₂)
      · obtain ⟨ζ, hζD, hrζ⟩ := hr_surj ι hια
        obtain ⟨_, E, rE, αE, hEσ, hrkE, hExx, hrEx⟩ := (hD_m ζ).mp hζD
        exact ⟨E, hEσ, (hqx_p E ι).mpr ⟨hEσ, hια, rE, αE, ζ, hrkE, hExx, hrEx, hζD, hrζ⟩⟩
    have hα_lt_β₀ : MemZ α β₀ := by
      rcases ord_trichotomy hM hαOrd hβ₀Ord with hlt | rfl | hgt
      · exact hlt
      · exact absurd ⟨qx, hqx_ps⟩ hσ_no
      · exact absurd ⟨qx, hqx_ps.1, fun ξ hξβ₀ => hqx_ps.2 ξ (hαOrd.1 β₀ hgt ξ hξβ₀)⟩ hσ_no
    exact ⟨D, W, α, r, hD_m, hW_m, hr_rk, hη.1 β₀ hβ₀η α hα_lt_β₀⟩
  -- Separate the partial surjection `G ⊆ (η × η) × μ` canonically!
  obtain ⟨η2μ, hη2μ⟩ := exists_cart hM η2 μ
  let gMemF : SFormulaJ := exJ 20 (exJ 21 (exJ 22 (exJ 23 (exJ 24 (exJ 25 (exJ 26 (exJ 27
    (memJ 20 1 ⊓ memJ 21 1 ⊓ memJ 22 2 ⊓
     incl.onBoundedFormula (isPair 23 20 21) ⊓
     incl.onBoundedFormula (isPair 0 23 22) ⊓
     isDxSpecF ⊓ isWxSpecF ⊓
     incl.onBoundedFormula (isRankFunF 27 25 24 26) ⊓
     memJ 21 26 ⊓ memJ 22 24 ⊓
     incl.onBoundedFormula (pairIn 27 22 21)))))))))
  have hSafeG : SafeJ gMemF :=
    bandJ_exJ (bandJ_exJ (bandJ_exJ (bandJ_exJ (bandJ_exJ (bandJ_exJ (bandJ_exJ (bandJ_exJ
      (bandJ_inf (bandJ_inf (bandJ_inf (bandJ_inf (bandJ_inf (bandJ_inf (bandJ_inf (bandJ_inf (bandJ_inf (bandJ_inf
        (bandJ_memJ (Or.inl (by omega)) (Or.inl (by omega)))
        (bandJ_memJ (Or.inl (by omega)) (Or.inl (by omega))))
        (bandJ_memJ (Or.inl (by omega)) (Or.inl (by omega))))
        (bandJ_of_band (band_isPair (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega)))))
        (bandJ_of_band (band_isPair (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega)))))
        safe_isDxSpecF)
        safe_isWxSpecF)
        (bandJ_of_band (band_isRankFunF (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega)))))
        (bandJ_memJ (Or.inl (by omega)) (Or.inl (by omega))))
        (bandJ_memJ (Or.inl (by omega)) (Or.inl (by omega))))
        (bandJ_of_band (band_pairIn (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega))))))))))))
  let vG : ℕ → M := Function.update (Function.update (Function.update (fun _ => η) 1 η) 2 μ) 3 σ
  obtain ⟨G, hG⟩ := ax_sepJ hM gMemF 0 (by omega) hSafeG η2μ vG
  have hG_p : ∀ x y q ζ : M, MemZ x η → MemZ y η → IsPairZ q x y →
      (PairInZ G q ζ ↔ MemZ ζ μ ∧
        ∃ D W α r : M,
          (∀ ξ : M, MemZ ξ D ↔ MemZ ξ μ ∧
            ∃ E rE αE : M, MemZ E σ ∧ IsRankFunZ rE E η αE ∧ PairInZ E x x ∧ PairInZ rE x ξ) ∧
          (∀ pr : M, MemZ pr W ↔ ∃ ζ₁ ζ₂ : M, MemZ ζ₁ D ∧ MemZ ζ₂ D ∧ IsPairZ pr ζ₁ ζ₂ ∧ (MemZ ζ₁ ζ₂ ∨ ζ₁ = ζ₂)) ∧
          IsRankFunZ r W D α ∧ MemZ y α ∧ MemZ ζ D ∧ PairInZ r ζ y) := fun x y q ζ hx hy hq => by
    constructor
    · rintro ⟨pr, hpr, hprG⟩
      have hφ := ((hG pr).mp hprG).2
      simp only [gMemF, realize_exJ, Formula.realize_inf, realize_memJ, realize_onBoundedFormula_formula,
        r_isPair (z := 23) (a := 20) (b := 21) _ (by omega) ⟨by omega, by omega, by omega⟩ ⟨by omega, by omega⟩,
        r_isPair (z := 0) (a := 23) (b := 22) _ (by omega) ⟨by omega, by omega, by omega⟩ ⟨by omega, by omega⟩,
        r_isDxSpecF, r_isWxSpecF,
        r_isRankFunF (r := 27) (E := 25) (X := 24) (α := 26) _ (by omega) (by omega) (by omega) (by omega),
        r_pairIn (f := 27) (a := 22) (b := 21) _ (by omega)
          ⟨by omega, by omega, by omega, by omega⟩ ⟨by omega, by omega, by omega⟩] at hφ
      obtain ⟨x', y', ζ', q', D, W, α, r, h⟩ := hφ
      simp only [Function.update_self, vG,
        Function.update_of_ne (by omega : (0 : ℕ) ≠ 20), Function.update_of_ne (by omega : (0 : ℕ) ≠ 21),
        Function.update_of_ne (by omega : (0 : ℕ) ≠ 22), Function.update_of_ne (by omega : (0 : ℕ) ≠ 23),
        Function.update_of_ne (by omega : (0 : ℕ) ≠ 24), Function.update_of_ne (by omega : (0 : ℕ) ≠ 25),
        Function.update_of_ne (by omega : (0 : ℕ) ≠ 26), Function.update_of_ne (by omega : (0 : ℕ) ≠ 27),
        Function.update_of_ne (by omega : (1 : ℕ) ≠ 0), Function.update_of_ne (by omega : (1 : ℕ) ≠ 2),
        Function.update_of_ne (by omega : (1 : ℕ) ≠ 3), Function.update_of_ne (by omega : (1 : ℕ) ≠ 20),
        Function.update_of_ne (by omega : (1 : ℕ) ≠ 21), Function.update_of_ne (by omega : (1 : ℕ) ≠ 22),
        Function.update_of_ne (by omega : (1 : ℕ) ≠ 23), Function.update_of_ne (by omega : (1 : ℕ) ≠ 24),
        Function.update_of_ne (by omega : (1 : ℕ) ≠ 25), Function.update_of_ne (by omega : (1 : ℕ) ≠ 26),
        Function.update_of_ne (by omega : (1 : ℕ) ≠ 27), Function.update_of_ne (by omega : (2 : ℕ) ≠ 0),
        Function.update_of_ne (by omega : (2 : ℕ) ≠ 3), Function.update_of_ne (by omega : (2 : ℕ) ≠ 20),
        Function.update_of_ne (by omega : (2 : ℕ) ≠ 21), Function.update_of_ne (by omega : (2 : ℕ) ≠ 22),
        Function.update_of_ne (by omega : (2 : ℕ) ≠ 23), Function.update_of_ne (by omega : (2 : ℕ) ≠ 24),
        Function.update_of_ne (by omega : (2 : ℕ) ≠ 25), Function.update_of_ne (by omega : (2 : ℕ) ≠ 26),
        Function.update_of_ne (by omega : (2 : ℕ) ≠ 27), Function.update_of_ne (by omega : (3 : ℕ) ≠ 0),
        Function.update_of_ne (by omega : (3 : ℕ) ≠ 20), Function.update_of_ne (by omega : (3 : ℕ) ≠ 21),
        Function.update_of_ne (by omega : (3 : ℕ) ≠ 22), Function.update_of_ne (by omega : (3 : ℕ) ≠ 23),
        Function.update_of_ne (by omega : (3 : ℕ) ≠ 24), Function.update_of_ne (by omega : (3 : ℕ) ≠ 25),
        Function.update_of_ne (by omega : (3 : ℕ) ≠ 26), Function.update_of_ne (by omega : (3 : ℕ) ≠ 27),
        Function.update_of_ne (by omega : (20 : ℕ) ≠ 21), Function.update_of_ne (by omega : (20 : ℕ) ≠ 22),
        Function.update_of_ne (by omega : (20 : ℕ) ≠ 23), Function.update_of_ne (by omega : (20 : ℕ) ≠ 24),
        Function.update_of_ne (by omega : (20 : ℕ) ≠ 25), Function.update_of_ne (by omega : (20 : ℕ) ≠ 26),
        Function.update_of_ne (by omega : (20 : ℕ) ≠ 27), Function.update_of_ne (by omega : (21 : ℕ) ≠ 22),
        Function.update_of_ne (by omega : (21 : ℕ) ≠ 23), Function.update_of_ne (by omega : (21 : ℕ) ≠ 24),
        Function.update_of_ne (by omega : (21 : ℕ) ≠ 25), Function.update_of_ne (by omega : (21 : ℕ) ≠ 26),
        Function.update_of_ne (by omega : (21 : ℕ) ≠ 27), Function.update_of_ne (by omega : (22 : ℕ) ≠ 23),
        Function.update_of_ne (by omega : (22 : ℕ) ≠ 24), Function.update_of_ne (by omega : (22 : ℕ) ≠ 25),
        Function.update_of_ne (by omega : (22 : ℕ) ≠ 26), Function.update_of_ne (by omega : (22 : ℕ) ≠ 27),
        Function.update_of_ne (by omega : (23 : ℕ) ≠ 24), Function.update_of_ne (by omega : (23 : ℕ) ≠ 25),
        Function.update_of_ne (by omega : (23 : ℕ) ≠ 26), Function.update_of_ne (by omega : (23 : ℕ) ≠ 27),
        Function.update_of_ne (by omega : (24 : ℕ) ≠ 25), Function.update_of_ne (by omega : (24 : ℕ) ≠ 26),
        Function.update_of_ne (by omega : (24 : ℕ) ≠ 27), Function.update_of_ne (by omega : (25 : ℕ) ≠ 26),
        Function.update_of_ne (by omega : (25 : ℕ) ≠ 27), Function.update_of_ne (by omega : (26 : ℕ) ≠ 27)] at h
      obtain ⟨rfl, rfl⟩ := kpair_inj hM hpr h.1.1.1.1.1.1.2
      obtain ⟨rfl, rfl⟩ := kpair_inj hM hq h.1.1.1.1.1.1.1.2
      exact ⟨h.1.1.1.1.1.1.1.1.2, D, W, α, r, h.1.1.1.1.1.2, h.1.1.1.1.2, h.1.1.1.2, h.1.1.2, h.1.2, h.2⟩
    · rintro ⟨hζμ, D, W, α, r, hD, hW, hrk, hyα, hζD, hrζ⟩
      obtain ⟨pr, hpr⟩ := exists_kpair hM q ζ
      refine ⟨pr, hpr, (hG pr).mpr ⟨(hη2μ pr).mpr ⟨q, ζ, (hη2 q).mpr ⟨x, y, hx, hy, hq⟩, hζμ, hpr⟩, ?_⟩⟩
      simp only [gMemF, realize_exJ, Formula.realize_inf, realize_memJ, realize_onBoundedFormula_formula,
        r_isPair (z := 23) (a := 20) (b := 21) _ (by omega) ⟨by omega, by omega, by omega⟩ ⟨by omega, by omega⟩,
        r_isPair (z := 0) (a := 23) (b := 22) _ (by omega) ⟨by omega, by omega, by omega⟩ ⟨by omega, by omega⟩,
        r_isDxSpecF, r_isWxSpecF,
        r_isRankFunF (r := 27) (E := 25) (X := 24) (α := 26) _ (by omega) (by omega) (by omega) (by omega),
        r_pairIn (f := 27) (a := 22) (b := 21) _ (by omega)
          ⟨by omega, by omega, by omega, by omega⟩ ⟨by omega, by omega, by omega⟩]
      refine ⟨x, y, ζ, q, D, W, α, r, ?_⟩
      simpa [Function.update_self, vG,
        Function.update_of_ne (by omega : (0 : ℕ) ≠ 20), Function.update_of_ne (by omega : (0 : ℕ) ≠ 21),
        Function.update_of_ne (by omega : (0 : ℕ) ≠ 22), Function.update_of_ne (by omega : (0 : ℕ) ≠ 23),
        Function.update_of_ne (by omega : (0 : ℕ) ≠ 24), Function.update_of_ne (by omega : (0 : ℕ) ≠ 25),
        Function.update_of_ne (by omega : (0 : ℕ) ≠ 26), Function.update_of_ne (by omega : (0 : ℕ) ≠ 27),
        Function.update_of_ne (by omega : (1 : ℕ) ≠ 0), Function.update_of_ne (by omega : (1 : ℕ) ≠ 2),
        Function.update_of_ne (by omega : (1 : ℕ) ≠ 3), Function.update_of_ne (by omega : (1 : ℕ) ≠ 20),
        Function.update_of_ne (by omega : (1 : ℕ) ≠ 21), Function.update_of_ne (by omega : (1 : ℕ) ≠ 22),
        Function.update_of_ne (by omega : (1 : ℕ) ≠ 23), Function.update_of_ne (by omega : (1 : ℕ) ≠ 24),
        Function.update_of_ne (by omega : (1 : ℕ) ≠ 25), Function.update_of_ne (by omega : (1 : ℕ) ≠ 26),
        Function.update_of_ne (by omega : (1 : ℕ) ≠ 27), Function.update_of_ne (by omega : (2 : ℕ) ≠ 0),
        Function.update_of_ne (by omega : (2 : ℕ) ≠ 3), Function.update_of_ne (by omega : (2 : ℕ) ≠ 20),
        Function.update_of_ne (by omega : (2 : ℕ) ≠ 21), Function.update_of_ne (by omega : (2 : ℕ) ≠ 22),
        Function.update_of_ne (by omega : (2 : ℕ) ≠ 23), Function.update_of_ne (by omega : (2 : ℕ) ≠ 24),
        Function.update_of_ne (by omega : (2 : ℕ) ≠ 25), Function.update_of_ne (by omega : (2 : ℕ) ≠ 26),
        Function.update_of_ne (by omega : (2 : ℕ) ≠ 27), Function.update_of_ne (by omega : (3 : ℕ) ≠ 0),
        Function.update_of_ne (by omega : (3 : ℕ) ≠ 20), Function.update_of_ne (by omega : (3 : ℕ) ≠ 21),
        Function.update_of_ne (by omega : (3 : ℕ) ≠ 22), Function.update_of_ne (by omega : (3 : ℕ) ≠ 23),
        Function.update_of_ne (by omega : (3 : ℕ) ≠ 24), Function.update_of_ne (by omega : (3 : ℕ) ≠ 25),
        Function.update_of_ne (by omega : (3 : ℕ) ≠ 26), Function.update_of_ne (by omega : (3 : ℕ) ≠ 27),
        Function.update_of_ne (by omega : (20 : ℕ) ≠ 21), Function.update_of_ne (by omega : (20 : ℕ) ≠ 22),
        Function.update_of_ne (by omega : (20 : ℕ) ≠ 23), Function.update_of_ne (by omega : (20 : ℕ) ≠ 24),
        Function.update_of_ne (by omega : (20 : ℕ) ≠ 25), Function.update_of_ne (by omega : (20 : ℕ) ≠ 26),
        Function.update_of_ne (by omega : (20 : ℕ) ≠ 27), Function.update_of_ne (by omega : (21 : ℕ) ≠ 22),
        Function.update_of_ne (by omega : (21 : ℕ) ≠ 23), Function.update_of_ne (by omega : (21 : ℕ) ≠ 24),
        Function.update_of_ne (by omega : (21 : ℕ) ≠ 25), Function.update_of_ne (by omega : (21 : ℕ) ≠ 26),
        Function.update_of_ne (by omega : (21 : ℕ) ≠ 27), Function.update_of_ne (by omega : (22 : ℕ) ≠ 23),
        Function.update_of_ne (by omega : (22 : ℕ) ≠ 24), Function.update_of_ne (by omega : (22 : ℕ) ≠ 25),
        Function.update_of_ne (by omega : (22 : ℕ) ≠ 26), Function.update_of_ne (by omega : (22 : ℕ) ≠ 27),
        Function.update_of_ne (by omega : (23 : ℕ) ≠ 24), Function.update_of_ne (by omega : (23 : ℕ) ≠ 25),
        Function.update_of_ne (by omega : (23 : ℕ) ≠ 26), Function.update_of_ne (by omega : (23 : ℕ) ≠ 27),
        Function.update_of_ne (by omega : (24 : ℕ) ≠ 25), Function.update_of_ne (by omega : (24 : ℕ) ≠ 26),
        Function.update_of_ne (by omega : (24 : ℕ) ≠ 27), Function.update_of_ne (by omega : (25 : ℕ) ≠ 26),
        Function.update_of_ne (by omega : (25 : ℕ) ≠ 27), Function.update_of_ne (by omega : (26 : ℕ) ≠ 27)]
        using And.intro (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro
          (And.intro hx hy) hζμ) hq) hpr) hD) hW) hrk) hyα) hζD) hrζ
  -- Verify `G` is single-valued on `η2` and surjective onto `μ`, then compose with `p : η ⇀ η2`!
  have hG_fun : ∀ q ζ₁ ζ₂ : M, MemZ q η2 → PairInZ G q ζ₁ → PairInZ G q ζ₂ → ζ₁ = ζ₂ := by
    intro q ζ₁ ζ₂ hqη2 h1 h2
    obtain ⟨x, y, hx, hy, hq⟩ := (hη2 q).mp hqη2
    obtain ⟨_, D₁, W₁, α₁, r₁, hD₁, hW₁, hrk₁, _, hζ₁D₁, hr₁ζ₁⟩ := (hG_p x y q ζ₁ hx hy hq).mp h1
    obtain ⟨_, D₂, W₂, α₂, r₂, hD₂, hW₂, hrk₂, _, hζ₂D₂, hr₂ζ₂⟩ := (hG_p x y q ζ₂ hx hy hq).mp h2
    have hDeq : D₁ = D₂ := ax_ext hM D₁ D₂ fun ξ => (hD₁ ξ).trans (hD₂ ξ).symm
    subst hDeq
    have hWeq : W₁ = W₂ := ax_ext hM W₁ W₂ fun pr => (hW₁ pr).trans (hW₂ pr).symm
    subst hWeq
    obtain ⟨hαeq, hreq⟩ := rankFun_uniq hM hrk₁ hrk₂
    have hW1_refl : ∀ ξ : M, MemZ ξ D₁ → PairInZ W₁ ξ ξ := fun ξ hξ => by
      obtain ⟨pr, hpr⟩ := exists_kpair hM ξ ξ
      exact ⟨pr, hpr, (hW₁ pr).mpr ⟨ξ, ξ, hξ, hξ, hpr, Or.inr rfl⟩⟩
    obtain ⟨y', _, hr₁ζ₂⟩ := hrk₁.2.1 ζ₂ hζ₂D₂ (hW1_refl ζ₂ hζ₂D₂)
    have hy'eq : y' = y := hreq ζ₂ y' y hζ₂D₂ (hW1_refl ζ₂ hζ₂D₂) hr₁ζ₂ hr₂ζ₂
    have hr₁ζ₂' : PairInZ r₁ ζ₂ y := hy'eq ▸ hr₁ζ₂
    have hw12 := (hrk₁.2.2.2.2 ζ₁ ζ₂ y y hζ₁D₁ (hW1_refl ζ₁ hζ₁D₁) hζ₂D₂ (hW1_refl ζ₂ hζ₂D₂) hr₁ζ₁ hr₁ζ₂').mpr (Or.inr rfl)
    have hw21 := (hrk₁.2.2.2.2 ζ₂ ζ₁ y y hζ₂D₂ (hW1_refl ζ₂ hζ₂D₂) hζ₁D₁ (hW1_refl ζ₁ hζ₁D₁) hr₁ζ₂' hr₁ζ₁).mpr (Or.inr rfl)
    obtain ⟨p12, hp12, hp12W⟩ := hw12
    obtain ⟨u₁, u₂, _, _, hp12', hle12⟩ := (hW₁ p12).mp hp12W
    obtain ⟨rfl, rfl⟩ := kpair_inj hM hp12 hp12'
    obtain ⟨p21, hp21, hp21W⟩ := hw21
    obtain ⟨v₂, v₁, _, _, hp21', hle21⟩ := (hW₁ p21).mp hp21W
    obtain ⟨rfl, rfl⟩ := kpair_inj hM hp21 hp21'
    rcases hle12 with hlt1 | hEq1
    · rcases hle21 with hlt2 | hEq2
      · exact absurd hlt2 (fun h => mem_asymm hM hlt1 h)
      · exact hEq2.symm
    · exact hEq1
  have hG_surj : ∀ ζ : M, MemZ ζ μ → ∃ q : M, MemZ q η2 ∧ PairInZ G q ζ := by
    intro ζ hζμ
    obtain ⟨ξ, b, hξγ, hfb, hζb⟩ := hf_unb ζ hζμ
    obtain ⟨E, rE, αE, hEσ, hrkE, hbα⟩ := hσ_cof ξ b hξγ hfb
    have hζαE : MemZ ζ αE := by
      rcases hbα with hlt | rfl
      · exact hrkE.1.1 b hlt ζ hζb
      · exact hζb
    obtain ⟨x, hxη, hExx, hrEx⟩ := hrkE.2.2.2.1 ζ hζαE
    obtain ⟨D, W, α, r, hD, hW, hrk, hαη⟩ := hdx_ex x hxη
    have hζD : MemZ ζ D := (hD ζ).mpr ⟨hζμ, E, rE, αE, hEσ, hrkE, hExx, hrEx⟩
    have hWζ : PairInZ W ζ ζ := by
      obtain ⟨pr, hpr⟩ := exists_kpair hM ζ ζ
      exact ⟨pr, hpr, (hW pr).mpr ⟨ζ, ζ, hζD, hζD, hpr, Or.inr rfl⟩⟩
    obtain ⟨y, hyα, hrζy⟩ := hrk.2.1 ζ hζD hWζ
    have hyη : MemZ y η := hη.1 α hαη y hyα
    obtain ⟨q, hq⟩ := exists_kpair hM x y
    exact ⟨q, (hη2 q).mpr ⟨x, y, hxη, hyη, hq⟩,
      (hG_p x y q ζ hxη hyη hq).mpr ⟨hζμ, D, W, α, r, hD, hW, hrk, hyα, hζD, hrζy⟩⟩
  -- Compose `G` with `p : η ⇀ η2` on `η × μ` to contradict `IsThetaZ μ η`!
  obtain ⟨ημ, hημ⟩ := exists_cart hM η μ
  let compF : SFormulaJ := exJ 20 (exJ 21 (exJ 22
    (incl.onBoundedFormula (isPair 0 20 21) ⊓ memJ 22 1 ⊓
     incl.onBoundedFormula (pairIn 2 20 22) ⊓ incl.onBoundedFormula (pairIn 3 22 21))))
  have hSafeComp : SafeJ compF :=
    bandJ_exJ (bandJ_exJ (bandJ_exJ (bandJ_inf (bandJ_inf (bandJ_inf
      (bandJ_of_band (band_isPair (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega))))
      (bandJ_memJ (Or.inl (by omega)) (Or.inl (by omega))))
      (bandJ_of_band (band_pairIn (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega)))))
      (bandJ_of_band (band_pairIn (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega)))))))
  let vComp : ℕ → M := Function.update (Function.update (Function.update (fun _ => η2) 1 η2) 2 p) 3 G
  obtain ⟨Q, hQ⟩ := ax_sepJ hM compF 0 (by omega) hSafeComp ημ vComp
  have hQ_p : ∀ ξ ζ : M, PairInZ Q ξ ζ ↔ MemZ ξ η ∧ MemZ ζ μ ∧ ∃ q : M, MemZ q η2 ∧ PairInZ p ξ q ∧ PairInZ G q ζ := fun ξ ζ => by
    constructor
    · rintro ⟨pr, hpr, hprQ⟩
      obtain ⟨hprημ, hφ⟩ := (hQ pr).mp hprQ
      obtain ⟨ξ', ζ', hξ'η, hζ'μ, hpr'⟩ := (hημ pr).mp hprημ
      obtain ⟨rfl, rfl⟩ := kpair_inj hM hpr hpr'
      simp only [compF, realize_exJ, Formula.realize_inf, realize_memJ, realize_onBoundedFormula_formula,
        r_isPair (z := 0) (a := 20) (b := 21) _ (by omega) ⟨by omega, by omega, by omega⟩ ⟨by omega, by omega⟩,
        r_pairIn (f := 2) (a := 20) (b := 22) _ (by omega)
          ⟨by omega, by omega, by omega, by omega⟩ ⟨by omega, by omega, by omega⟩,
        r_pairIn (f := 3) (a := 22) (b := 21) _ (by omega)
          ⟨by omega, by omega, by omega, by omega⟩ ⟨by omega, by omega, by omega⟩, vComp] at hφ
      obtain ⟨x1, z1, q, h⟩ := hφ
      simp only [Function.update_self,
        Function.update_of_ne (by omega : (0 : ℕ) ≠ 20), Function.update_of_ne (by omega : (0 : ℕ) ≠ 21),
        Function.update_of_ne (by omega : (0 : ℕ) ≠ 22), Function.update_of_ne (by omega : (1 : ℕ) ≠ 0),
        Function.update_of_ne (by omega : (1 : ℕ) ≠ 2), Function.update_of_ne (by omega : (1 : ℕ) ≠ 3),
        Function.update_of_ne (by omega : (1 : ℕ) ≠ 20), Function.update_of_ne (by omega : (1 : ℕ) ≠ 21),
        Function.update_of_ne (by omega : (1 : ℕ) ≠ 22), Function.update_of_ne (by omega : (2 : ℕ) ≠ 0),
        Function.update_of_ne (by omega : (2 : ℕ) ≠ 3), Function.update_of_ne (by omega : (2 : ℕ) ≠ 20),
        Function.update_of_ne (by omega : (2 : ℕ) ≠ 21), Function.update_of_ne (by omega : (2 : ℕ) ≠ 22),
        Function.update_of_ne (by omega : (3 : ℕ) ≠ 0), Function.update_of_ne (by omega : (3 : ℕ) ≠ 20),
        Function.update_of_ne (by omega : (3 : ℕ) ≠ 21), Function.update_of_ne (by omega : (3 : ℕ) ≠ 22),
        Function.update_of_ne (by omega : (20 : ℕ) ≠ 21), Function.update_of_ne (by omega : (20 : ℕ) ≠ 22),
        Function.update_of_ne (by omega : (21 : ℕ) ≠ 22)] at h
      obtain ⟨rfl, rfl⟩ := kpair_inj hM hpr h.1.1.1
      exact ⟨hξ'η, hζ'μ, q, h.1.1.2, h.1.2, h.2⟩
    · rintro ⟨hξη, hζμ, q, hqη2, hpq, hGq⟩
      obtain ⟨pr, hpr⟩ := exists_kpair hM ξ ζ
      refine ⟨pr, hpr, (hQ pr).mpr ⟨(hημ pr).mpr ⟨ξ, ζ, hξη, hζμ, hpr⟩, ?_⟩⟩
      simp only [compF, realize_exJ, Formula.realize_inf, realize_memJ, realize_onBoundedFormula_formula,
        r_isPair (z := 0) (a := 20) (b := 21) _ (by omega) ⟨by omega, by omega, by omega⟩ ⟨by omega, by omega⟩,
        r_pairIn (f := 2) (a := 20) (b := 22) _ (by omega)
          ⟨by omega, by omega, by omega, by omega⟩ ⟨by omega, by omega, by omega⟩,
        r_pairIn (f := 3) (a := 22) (b := 21) _ (by omega)
          ⟨by omega, by omega, by omega, by omega⟩ ⟨by omega, by omega, by omega⟩, vComp]
      refine ⟨ξ, ζ, q, ?_⟩
      simpa [Function.update_self,
        Function.update_of_ne (by omega : (0 : ℕ) ≠ 20), Function.update_of_ne (by omega : (0 : ℕ) ≠ 21),
        Function.update_of_ne (by omega : (0 : ℕ) ≠ 22), Function.update_of_ne (by omega : (1 : ℕ) ≠ 0),
        Function.update_of_ne (by omega : (1 : ℕ) ≠ 2), Function.update_of_ne (by omega : (1 : ℕ) ≠ 3),
        Function.update_of_ne (by omega : (1 : ℕ) ≠ 20), Function.update_of_ne (by omega : (1 : ℕ) ≠ 21),
        Function.update_of_ne (by omega : (1 : ℕ) ≠ 22), Function.update_of_ne (by omega : (2 : ℕ) ≠ 0),
        Function.update_of_ne (by omega : (2 : ℕ) ≠ 3), Function.update_of_ne (by omega : (2 : ℕ) ≠ 20),
        Function.update_of_ne (by omega : (2 : ℕ) ≠ 21), Function.update_of_ne (by omega : (2 : ℕ) ≠ 22),
        Function.update_of_ne (by omega : (3 : ℕ) ≠ 0), Function.update_of_ne (by omega : (3 : ℕ) ≠ 20),
        Function.update_of_ne (by omega : (3 : ℕ) ≠ 21), Function.update_of_ne (by omega : (3 : ℕ) ≠ 22),
        Function.update_of_ne (by omega : (20 : ℕ) ≠ 21), Function.update_of_ne (by omega : (20 : ℕ) ≠ 22),
        Function.update_of_ne (by omega : (21 : ℕ) ≠ 22)] using And.intro (And.intro (And.intro hpr hqη2) hpq) hGq
  apply hμ.2.1
  refine ⟨Q, fun ξ ζ₁ ζ₂ hξη h1 h2 => ?_, fun ζ hζμ => ?_⟩
  · obtain ⟨_, _, q₁, hq₁η2, hp₁, hG₁⟩ := (hQ_p ξ ζ₁).mp h1
    obtain ⟨_, _, q₂, _, hp₂, hG₂⟩ := (hQ_p ξ ζ₂).mp h2
    exact hG_fun q₁ ζ₁ ζ₂ hq₁η2 hG₁ (hp_fun ξ q₁ q₂ hξη hp₁ hp₂ ▸ hG₂)
  · obtain ⟨q, hqη2, hGq⟩ := hG_surj ζ hζμ
    obtain ⟨a, b, ha, hb, hqab⟩ := (hη2 q).mp hqη2
    obtain ⟨ξ, q', hξη, hq'ab, hpξ⟩ := hp_surj a b ha hb
    have hqeq : q' = q := kpair_uniq hM hq'ab hqab
    exact ⟨ξ, hξη, (hQ_p ξ ζ).mpr ⟨hξη, hζμ, q, hqη2, hqeq ▸ hpξ, hGq⟩⟩

/-- Goldberg (2021), Theorem 2.20 in pure `ZF(j)`: every nonempty model of `reinhardtTheory`
contains a proper class of infinite regular cardinals. -/
private lemma main_thm [Nonempty M] :
    ∀ α : M, IsOrdZ α → ∃ δ : M, IsRegularCardZ δ ∧ MemZ α δ := by
  intro α hαOrd
  by_contra hno
  push Not at hno
  -- Step 1: Grab `ω` from `reinhardt_critical_seq_measurable`.
  obtain ⟨w, _, _, _, hcrit, _, _, _, _, _, _, _, _⟩ :=
    KunenZF.reinhardt_critical_seq_measurable hM
  have hw : IsOmegaZ w := hcrit.1
  have hwOrd : IsOrdZ w := omega_ord hM hw
  -- Step 2: Collect `γ`-extendibility witnesses for all `γ ≤ α` and build infinite `β₀ > α`.
  obtain ⟨sα, hsα⟩ := exists_succ hM α
  have hsαOrd : IsOrdZ sα := ord_succ hαOrd hsα
  let geF : SFormulaJ := incl.onBoundedFormula (isGammaExtF 0 1)
  have hSafeGE : SafeJ geF :=
    bandJ_of_band (band_isGammaExtF (Or.inl (by omega)) (Or.inl (by omega)))
  obtain ⟨C, hC⟩ := ax_collJ hM geF 0 1 (by omega) (by omega) (by omega) hSafeGE sα (fun _ => α) (fun γ hγsα => by
    obtain ⟨η, hη⟩ := exists_gamma_ext hM (ord_mem hsαOrd hγsα)
    refine ⟨η, ?_⟩
    simpa [geF, realize_onBoundedFormula_formula,
      r_isGammaExtF (γ := 0) (η := 1) _ (Or.inl (by omega)) (Or.inl (by omega))] using hη)
  let ordF0 : SFormulaJ := incl.onBoundedFormula (isOrdF 0)
  have hSafeO0 : SafeJ ordF0 := bandJ_of_band (band_isOrdF (Or.inl (by omega)))
  obtain ⟨Cord, hCord⟩ := ax_sepJ hM ordF0 0 (by omega) hSafeO0 C (fun _ => α)
  have hCord_m : ∀ x : M, MemZ x Cord ↔ MemZ x C ∧ IsOrdZ x := fun x => by
    rw [hCord x]; simp [ordF0, realize_onBoundedFormula_formula, r_isOrdF (α := 0) _ (Or.inl (by omega))]
  obtain ⟨U, hU⟩ := ax_union hM Cord
  have hUOrd : IsOrdZ U := ord_union (fun x hx => ((hCord_m x).mp hx).2) hU
  have hmax1 : ∃ m : M, IsOrdZ m ∧ (MemZ U m ∨ U = m) ∧ (MemZ α m ∨ α = m) := by
    rcases ord_trichotomy hM hUOrd hαOrd with hlt | rfl | hgt
    · exact ⟨α, hαOrd, Or.inl hlt, Or.inr rfl⟩
    · exact ⟨U, hUOrd, Or.inr rfl, Or.inr rfl⟩
    · exact ⟨U, hUOrd, Or.inr rfl, Or.inl hgt⟩
  obtain ⟨m1, hm1O, hUm1, hαm1⟩ := hmax1
  have hmax2 : ∃ m : M, IsOrdZ m ∧ (MemZ m1 m ∨ m1 = m) ∧ (MemZ w m ∨ w = m) := by
    rcases ord_trichotomy hM hm1O hwOrd with hlt | rfl | hgt
    · exact ⟨w, hwOrd, Or.inl hlt, Or.inr rfl⟩
    · exact ⟨m1, hm1O, Or.inr rfl, Or.inr rfl⟩
    · exact ⟨m1, hm1O, Or.inr rfl, Or.inl hgt⟩
  obtain ⟨m2, hm2O, hm1m2, hwm2⟩ := hmax2
  obtain ⟨β₀, hβ₀⟩ := exists_succ hM m2
  have hβ₀Ord : IsOrdZ β₀ := ord_succ hm2O hβ₀
  have hβ₀_inf : SubZ w β₀ := fun n hnw => by
    rcases hwm2 with hlt | rfl
    · exact (hβ₀ n).mpr (Or.inl (hm2O.1 w hlt n hnw))
    · exact (hβ₀ n).mpr (Or.inl hnw)
  have hU_lt_β₀ : MemZ U β₀ := by
    have hUm2 : MemZ U m2 ∨ U = m2 := by
      rcases hUm1 with h1 | rfl
      · rcases hm1m2 with h2 | rfl
        · exact Or.inl (hm2O.1 m1 h2 U h1)
        · exact Or.inl h1
      · exact hm1m2
    exact (hβ₀ U).mpr hUm2
  -- Step 3: Build `η > β₀` with partial surjection `p : η ⇀ η × η`; `IsGammaExt γ η` holds for all `γ ≤ α`!
  obtain ⟨η, p, hηOrd, hβ₀η, hp_fun, hp_surj⟩ := exists_ord_with_pair_surj hM hw hβ₀Ord hβ₀_inf
  have hall_ext : ∀ γ : M, MemZ γ sα → IsGammaExt γ η := by
    intro γ hγsα
    obtain ⟨η₀, hη₀C, hφ⟩ := hC γ hγsα
    have hη₀ext : IsGammaExt γ η₀ := by
      simpa [geF, realize_onBoundedFormula_formula,
        r_isGammaExtF (γ := 0) (η := 1) _ (Or.inl (by omega)) (Or.inl (by omega))] using hφ
    have hη₀U : SubZ η₀ U := fun z hz => (hU z).mpr ⟨η₀, (hCord_m η₀).mpr ⟨hη₀C, hη₀ext.1⟩, hz⟩
    have hη₀_le_U : MemZ η₀ U ∨ η₀ = U := ord_le_of_sub hM hη₀ext.1 hUOrd hη₀U
    have hη₀_lt_η : MemZ η₀ η := by
      have hUη : MemZ U η := hηOrd.1 β₀ hβ₀η U hU_lt_β₀
      rcases hη₀_le_U with hlt | rfl
      · exact hηOrd.1 U hUη η₀ hlt
      · exact hUη
    exact gammaExt_upward hM hη₀ext hηOrd (Or.inl hη₀_lt_η)
  -- Step 4: Let `μ = θ(η)` (a limit ordinal) and `γ = cf(μ)` (`IsRegularCardZ γ`, so `γ ≤ α` and `IsGammaExt γ η`)!
  obtain ⟨μ, hμ⟩ := exists_theta hM (X := η)
  have hμLim : IsLimOrdZ μ := by
    let idF : SFormulaJ := eqJ 1 0
    have hStepId : StepSafeJ idF := bandJ_eqJ (Or.inl (by omega)) (Or.inl (by omega))
    obtain ⟨idw, _, hid_p⟩ := ax_graphJ hM idF hStepId w (fun _ => w) (fun n _ =>
      ⟨n, by simp [idF, realize_eqJ], fun y hy => by simpa [idF, realize_eqJ] using hy⟩)
    refine theta_limOrd hM hw hμ ⟨idw, fun x y₁ y₂ _ h1 h2 => ?_, fun n hnw => ?_⟩
    · exact (by simpa [idF, realize_eqJ] using ((hid_p x y₁).mp h1).2 : y₁ = x).trans
        (by simpa [idF, realize_eqJ] using ((hid_p x y₂).mp h2).2 : y₂ = x).symm
    · exact ⟨n, hηOrd.1 β₀ hβ₀η n (hβ₀_inf n hnw), (hid_p n n).mpr ⟨hnw, by simp [idF, realize_eqJ]⟩⟩
  obtain ⟨γ, f, hγReg, hf_fun, hf_mono, hf_unb⟩ := exists_cf_reg hM hw hμLim
  have hγsα : MemZ γ sα := by
    rcases ord_trichotomy hM hγReg.1.1 hαOrd with hlt | rfl | hgt
    · exact (hsα γ).mpr (Or.inl hlt)
    · exact (hsα γ).mpr (Or.inr rfl)
    · exact absurd hgt (hno γ hγReg)
  have hγExt : IsGammaExt γ η := hall_ext γ hγsα
  have hγη : MemZ γ η := hγExt.2.1
  -- Step 5: Build `η2 = η × η`, `Γ = 𝒫(η2)`, `P = 𝒫(Γ)`, `P2 = 𝒫(P)`, `tΓ = θ(Γ)`, and cover `V_ν`!
  obtain ⟨η2, hη2⟩ := exists_cart hM η η
  obtain ⟨Γ, hΓ⟩ := ax_pow hM η2
  obtain ⟨P, hP⟩ := ax_pow hM Γ
  obtain ⟨P2, hP2⟩ := ax_pow hM P
  obtain ⟨tΓ, htΓ⟩ := exists_theta hM (X := Γ)
  obtain ⟨ν, hνO, hην, htΓν, hcover⟩ := exists_rank_cover hM hηOrd htΓ.1 hη2 hΓ hP hP2
  obtain ⟨ν', h, hgood, hfixγ, η', hhη, hνη'⟩ := hγExt.2.2 ν hνO hην
  obtain ⟨_, _, u, u', hu, _, hBasic, hFilter, hSeq, hTheta⟩ := hgood
  obtain ⟨hη_sub_u, hηu, _, hΓu, hPu, hP2u, hE_u, hsubP_u, hF_u⟩ := hcover u hu
  have hγu : MemZ γ u := hη_sub_u γ hγη
  have hη'Ord : IsOrdZ η' := hBasic.2.2.2.1 η η' hηu hhη hηOrd
  obtain ⟨hΓ', _, hhΓ⟩ := hBasic.1.1 Γ hΓu
  obtain ⟨hP', _, hhP⟩ := hBasic.1.1 P hPu
  obtain ⟨hP2', _, hhP2⟩ := hBasic.1.1 P2 hP2u
  -- Step 6: Build `HΓ = h''Γ` and prove `HΓ ∈ h(P)` and `HΓ ∈ h(S₀)`!
  let imF : SFormulaJ := incl.onBoundedFormula (pairIn 2 0 1)
  have hStepIm : StepSafeJ imF :=
    bandJ_of_band (band_pairIn (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega)))
  obtain ⟨HΓ, hHΓ⟩ := ax_repl_exactJ hM imF hStepIm Γ (Function.update (fun _ => h) 2 h) (fun E hEΓ => by
    obtain ⟨y, _, hEy⟩ := hBasic.1.1 E (hE_u E hEΓ)
    refine ⟨y, ?_, fun y' hy' => hBasic.1.2 E y' y (hE_u E hEΓ) ?_ hEy⟩
    · simpa [imF, realize_onBoundedFormula_formula,
        r_pairIn (f := 2) (a := 0) (b := 1) _ (by omega)
          ⟨by omega, by omega, by omega, by omega⟩ ⟨by omega, by omega, by omega⟩] using hEy
    · simpa [imF, realize_onBoundedFormula_formula,
        r_pairIn (f := 2) (a := 0) (b := 1) _ (by omega)
          ⟨by omega, by omega, by omega, by omega⟩ ⟨by omega, by omega, by omega⟩] using hy')
  have hHΓ_m : ∀ y : M, MemZ y HΓ ↔ ∃ E : M, MemZ E Γ ∧ PairInZ h E y := fun y => by
    rw [hHΓ y]
    refine exists_congr fun E => and_congr_right fun _ => ?_
    simp [imF, realize_onBoundedFormula_formula,
      r_pairIn (f := 2) (a := 0) (b := 1) _ (by omega)
        ⟨by omega, by omega, by omega, by omega⟩ ⟨by omega, by omega, by omega⟩]
  have hHΓ_sub_hΓ : SubZ HΓ hΓ' := fun y hy => by
    obtain ⟨E, hEΓ, hEy⟩ := (hHΓ_m y).mp hy
    exact (hBasic.2.1 E Γ y hΓ' (hE_u E hEΓ) hΓu hEy hhΓ).mp hEΓ
  have hHΓ_in_hP : MemZ HΓ hP' := (hBasic.2.2.2.2.2.2 Γ P hΓ' hP' hΓu hPu hhΓ hhP hP HΓ).mpr hHΓ_sub_hΓ
  -- Separate `S₀ = {σ ∈ P | ∃ β ∈ η, ¬ ∃ q, IsPartSurjZ q σ β}` and show `HΓ ∈ h(S₀)`.
  let s0F : SFormulaJ := exJ 20 (memJ 20 1 ⊓ ∼(exJ 21 (incl.onBoundedFormula (isPartSurjF 21 0 20))))
  have hSafeS0 : SafeJ s0F :=
    bandJ_exJ (bandJ_inf (bandJ_memJ (Or.inl (by omega)) (Or.inl (by omega)))
      (bandJ_not (bandJ_exJ (bandJ_of_band (band_isPartSurjF (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega)))))))
  obtain ⟨S₀, hS₀⟩ := ax_sepJ hM s0F 0 (by omega) hSafeS0 P (Function.update (fun _ => η) 1 η)
  have hS₀_m : ∀ σ : M, MemZ σ S₀ ↔ MemZ σ P ∧ ∃ β : M, MemZ β η ∧ ¬ ∃ q : M, IsPartSurjZ q σ β := fun σ => by
    rw [hS₀ σ]
    refine and_congr_right fun _ => ?_
    simp only [s0F, realize_exJ, Formula.realize_inf, Formula.realize_not, realize_memJ,
      realize_onBoundedFormula_formula,
      r_isPartSurjF (q := 21) (X := 0) (β := 20) _ (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega)),
      Function.update_self, Function.update_of_ne (by omega : (0 : ℕ) ≠ 20),
      Function.update_of_ne (by omega : (0 : ℕ) ≠ 21), Function.update_of_ne (by omega : (1 : ℕ) ≠ 0),
      Function.update_of_ne (by omega : (1 : ℕ) ≠ 20), Function.update_of_ne (by omega : (20 : ℕ) ≠ 21)]
  have hS₀u : MemZ S₀ u := hsubP_u S₀ fun σ hσ => ((hS₀_m σ).mp hσ).1
  obtain ⟨hS₀', _, hhS₀⟩ := hBasic.1.1 S₀ hS₀u
  have hHΓ_in_hS₀ : MemZ HΓ hS₀' := by
    rw [hTheta P η S₀ hP' η' hS₀' hPu hηu hS₀u hhP hhη hhS₀ hS₀_m HΓ]
    refine ⟨hHΓ_in_hP, tΓ, hη'Ord.1 ν hνη' tΓ htΓν, fun ⟨q, hq⟩ => htΓ.2.1 ?_⟩
    -- Compose `q : HΓ ⇀ tΓ` with `h ↾ Γ : Γ → HΓ` inside `Γ × tΓ`!
    obtain ⟨Γt, hΓt⟩ := exists_cart hM Γ tΓ
    let pullF : SFormulaJ := exJ 20 (exJ 21 (exJ 22
      (incl.onBoundedFormula (isPair 0 20 21) ⊓
       incl.onBoundedFormula (pairIn 1 20 22) ⊓ incl.onBoundedFormula (pairIn 2 22 21))))
    have hSafePull : SafeJ pullF :=
      bandJ_exJ (bandJ_exJ (bandJ_exJ (bandJ_inf (bandJ_inf
        (bandJ_of_band (band_isPair (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega))))
        (bandJ_of_band (band_pairIn (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega)))))
        (bandJ_of_band (band_pairIn (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega)))))))
    let vPull : ℕ → M := Function.update (Function.update (fun _ => h) 1 h) 2 q
    obtain ⟨q', hq'⟩ := ax_sepJ hM pullF 0 (by omega) hSafePull Γt vPull
    have hq'_p : ∀ E ξ : M, PairInZ q' E ξ ↔ MemZ E Γ ∧ MemZ ξ tΓ ∧ ∃ y : M, PairInZ h E y ∧ PairInZ q y ξ := fun E ξ => by
      constructor
      · rintro ⟨pr, hpr, hprq⟩
        obtain ⟨hprΓt, hφ⟩ := (hq' pr).mp hprq
        obtain ⟨E', ξ', hE'Γ, hξ't, hpr'⟩ := (hΓt pr).mp hprΓt
        obtain ⟨rfl, rfl⟩ := kpair_inj hM hpr hpr'
        simp only [pullF, realize_exJ, Formula.realize_inf, realize_onBoundedFormula_formula,
          r_isPair (z := 0) (a := 20) (b := 21) _ (by omega) ⟨by omega, by omega, by omega⟩ ⟨by omega, by omega⟩,
          r_pairIn (f := 1) (a := 20) (b := 22) _ (by omega)
            ⟨by omega, by omega, by omega, by omega⟩ ⟨by omega, by omega, by omega⟩,
          r_pairIn (f := 2) (a := 22) (b := 21) _ (by omega)
            ⟨by omega, by omega, by omega, by omega⟩ ⟨by omega, by omega, by omega⟩, vPull] at hφ
        obtain ⟨e1, x1, y, h1⟩ := hφ
        simp only [Function.update_self,
          Function.update_of_ne (by omega : (0 : ℕ) ≠ 20), Function.update_of_ne (by omega : (0 : ℕ) ≠ 21),
          Function.update_of_ne (by omega : (0 : ℕ) ≠ 22), Function.update_of_ne (by omega : (1 : ℕ) ≠ 0),
          Function.update_of_ne (by omega : (1 : ℕ) ≠ 2), Function.update_of_ne (by omega : (1 : ℕ) ≠ 20),
          Function.update_of_ne (by omega : (1 : ℕ) ≠ 21), Function.update_of_ne (by omega : (1 : ℕ) ≠ 22),
          Function.update_of_ne (by omega : (2 : ℕ) ≠ 0), Function.update_of_ne (by omega : (2 : ℕ) ≠ 20),
          Function.update_of_ne (by omega : (2 : ℕ) ≠ 21), Function.update_of_ne (by omega : (2 : ℕ) ≠ 22),
          Function.update_of_ne (by omega : (20 : ℕ) ≠ 21), Function.update_of_ne (by omega : (20 : ℕ) ≠ 22),
          Function.update_of_ne (by omega : (21 : ℕ) ≠ 22)] at h1
        obtain ⟨rfl, rfl⟩ := kpair_inj hM hpr h1.1.1
        exact ⟨hE'Γ, hξ't, y, h1.1.2, h1.2⟩
      · rintro ⟨hEΓ, hξt, y, hhy, hqy⟩
        obtain ⟨pr, hpr⟩ := exists_kpair hM E ξ
        refine ⟨pr, hpr, (hq' pr).mpr ⟨(hΓt pr).mpr ⟨E, ξ, hEΓ, hξt, hpr⟩, ?_⟩⟩
        simp only [pullF, realize_exJ, Formula.realize_inf, realize_onBoundedFormula_formula,
          r_isPair (z := 0) (a := 20) (b := 21) _ (by omega) ⟨by omega, by omega, by omega⟩ ⟨by omega, by omega⟩,
          r_pairIn (f := 1) (a := 20) (b := 22) _ (by omega)
            ⟨by omega, by omega, by omega, by omega⟩ ⟨by omega, by omega, by omega⟩,
          r_pairIn (f := 2) (a := 22) (b := 21) _ (by omega)
            ⟨by omega, by omega, by omega, by omega⟩ ⟨by omega, by omega, by omega⟩, vPull]
        refine ⟨E, ξ, y, ?_⟩
        simpa [Function.update_self,
          Function.update_of_ne (by omega : (0 : ℕ) ≠ 20), Function.update_of_ne (by omega : (0 : ℕ) ≠ 21),
          Function.update_of_ne (by omega : (0 : ℕ) ≠ 22), Function.update_of_ne (by omega : (1 : ℕ) ≠ 0),
          Function.update_of_ne (by omega : (1 : ℕ) ≠ 2), Function.update_of_ne (by omega : (1 : ℕ) ≠ 20),
          Function.update_of_ne (by omega : (1 : ℕ) ≠ 21), Function.update_of_ne (by omega : (1 : ℕ) ≠ 22),
          Function.update_of_ne (by omega : (2 : ℕ) ≠ 0), Function.update_of_ne (by omega : (2 : ℕ) ≠ 20),
          Function.update_of_ne (by omega : (2 : ℕ) ≠ 21), Function.update_of_ne (by omega : (2 : ℕ) ≠ 22),
          Function.update_of_ne (by omega : (20 : ℕ) ≠ 21), Function.update_of_ne (by omega : (20 : ℕ) ≠ 22),
          Function.update_of_ne (by omega : (21 : ℕ) ≠ 22)] using And.intro (And.intro hpr hhy) hqy
    refine ⟨q', fun E ξ₁ ξ₂ hEΓ h1 h2 => ?_, fun ξ hξt => ?_⟩
    · obtain ⟨_, _, y₁, hy₁, hq₁⟩ := (hq'_p E ξ₁).mp h1
      obtain ⟨_, _, y₂, hy₂, hq₂⟩ := (hq'_p E ξ₂).mp h2
      have hyeq : y₁ = y₂ := hBasic.1.2 E y₁ y₂ (hE_u E hEΓ) hy₁ hy₂
      exact hq.1 y₁ ξ₁ ξ₂ ((hHΓ_m y₁).mpr ⟨E, hEΓ, hy₁⟩) hq₁ (hyeq ▸ hq₂)
    · obtain ⟨y, hyHΓ, hqy⟩ := hq.2 ξ hξt
      obtain ⟨E, hEΓ, hEy⟩ := (hHΓ_m y).mp hyHΓ
      exact ⟨E, hEΓ, (hq'_p E ξ).mpr ⟨hEΓ, hξt, y, hEy, hqy⟩⟩
  -- Step 7: Build the decreasing sequence `F = ⟨A_ξ | ξ ∈ γ⟩ : γ → P2` in `U`, and its intersection `I ∈ U`!
  let aGraphF : SFormulaJ := allJ 20 (memJ 20 1 ⇔ (memJ 20 2 ⊓
    exJ 21 (exJ 22 (exJ 23 (exJ 24
      (memJ 21 20 ⊓ incl.onBoundedFormula (pairIn 4 0 22) ⊓
       incl.onBoundedFormula (isRankFunF 23 21 3 24) ⊓ (memJ 22 24 ⊔ eqJ 22 24)))))))
  have hStepAG : StepSafeJ aGraphF :=
    bandJ_allJ (bandJ_iff (bandJ_memJ (Or.inl (by omega)) (Or.inl (by omega)))
      (bandJ_inf (bandJ_memJ (Or.inl (by omega)) (Or.inl (by omega)))
        (bandJ_exJ (bandJ_exJ (bandJ_exJ (bandJ_exJ (bandJ_inf (bandJ_inf (bandJ_inf
          (bandJ_memJ (Or.inl (by omega)) (Or.inl (by omega)))
          (bandJ_of_band (band_pairIn (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega)))))
          (bandJ_of_band (band_isRankFunF (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega)))))
          (bandJ_sup (bandJ_memJ (Or.inl (by omega)) (Or.inl (by omega)))
            (bandJ_eqJ (Or.inl (by omega)) (Or.inl (by omega)))))))))))
  let vAG : ℕ → M := Function.update (Function.update (Function.update (fun _ => P) 2 P) 3 η) 4 f
  have hag_r : ∀ ξ A : M, Formula.Realize aGraphF (Function.update (Function.update vAG 0 ξ) 1 A) ↔
      ∀ σ : M, MemZ σ A ↔ MemZ σ P ∧
        ∃ E b r αE : M, MemZ E σ ∧ PairInZ f ξ b ∧ IsRankFunZ r E η αE ∧ (MemZ b αE ∨ b = αE) := fun ξ A => by
    simp only [aGraphF, realize_allJ, realize_exJ, Formula.realize_iff, Formula.realize_inf,
      Formula.realize_sup, realize_memJ, realize_eqJ, realize_onBoundedFormula_formula,
      r_pairIn (f := 4) (a := 0) (b := 22) _ (by omega)
        ⟨by omega, by omega, by omega, by omega⟩ ⟨by omega, by omega, by omega⟩,
      r_isRankFunF (r := 23) (E := 21) (X := 3) (α := 24) _ (by omega) (by omega) (by omega) (by omega)]
    simp only [Function.update_self, vAG,
      Function.update_of_ne (by omega : (0 : ℕ) ≠ 1), Function.update_of_ne (by omega : (0 : ℕ) ≠ 20),
      Function.update_of_ne (by omega : (0 : ℕ) ≠ 21), Function.update_of_ne (by omega : (0 : ℕ) ≠ 22),
      Function.update_of_ne (by omega : (0 : ℕ) ≠ 23), Function.update_of_ne (by omega : (0 : ℕ) ≠ 24),
      Function.update_of_ne (by omega : (1 : ℕ) ≠ 20),
      Function.update_of_ne (by omega : (2 : ℕ) ≠ 0), Function.update_of_ne (by omega : (2 : ℕ) ≠ 1),
      Function.update_of_ne (by omega : (2 : ℕ) ≠ 3), Function.update_of_ne (by omega : (2 : ℕ) ≠ 4),
      Function.update_of_ne (by omega : (2 : ℕ) ≠ 20),
      Function.update_of_ne (by omega : (3 : ℕ) ≠ 0), Function.update_of_ne (by omega : (3 : ℕ) ≠ 1),
      Function.update_of_ne (by omega : (3 : ℕ) ≠ 4), Function.update_of_ne (by omega : (3 : ℕ) ≠ 20),
      Function.update_of_ne (by omega : (3 : ℕ) ≠ 21), Function.update_of_ne (by omega : (3 : ℕ) ≠ 22),
      Function.update_of_ne (by omega : (3 : ℕ) ≠ 23), Function.update_of_ne (by omega : (3 : ℕ) ≠ 24),
      Function.update_of_ne (by omega : (4 : ℕ) ≠ 0), Function.update_of_ne (by omega : (4 : ℕ) ≠ 1),
      Function.update_of_ne (by omega : (4 : ℕ) ≠ 20), Function.update_of_ne (by omega : (4 : ℕ) ≠ 21),
      Function.update_of_ne (by omega : (4 : ℕ) ≠ 22), Function.update_of_ne (by omega : (4 : ℕ) ≠ 23),
      Function.update_of_ne (by omega : (4 : ℕ) ≠ 24),
      Function.update_of_ne (by omega : (20 : ℕ) ≠ 21), Function.update_of_ne (by omega : (20 : ℕ) ≠ 22),
      Function.update_of_ne (by omega : (20 : ℕ) ≠ 23), Function.update_of_ne (by omega : (20 : ℕ) ≠ 24),
      Function.update_of_ne (by omega : (21 : ℕ) ≠ 22), Function.update_of_ne (by omega : (21 : ℕ) ≠ 23),
      Function.update_of_ne (by omega : (21 : ℕ) ≠ 24), Function.update_of_ne (by omega : (22 : ℕ) ≠ 23),
      Function.update_of_ne (by omega : (22 : ℕ) ≠ 24), Function.update_of_ne (by omega : (23 : ℕ) ≠ 24),
      and_assoc]
  obtain ⟨F, hF_mem, hF_p⟩ := ax_graphJ hM aGraphF hStepAG γ vAG (fun ξ _ => by
    let aSepF : SFormulaJ := exJ 21 (exJ 22 (exJ 23 (exJ 24
      (memJ 21 0 ⊓ incl.onBoundedFormula (pairIn 2 1 22) ⊓
       incl.onBoundedFormula (isRankFunF 23 21 3 24) ⊓ (memJ 22 24 ⊔ eqJ 22 24)))))
    have hSafeAS : SafeJ aSepF :=
      bandJ_exJ (bandJ_exJ (bandJ_exJ (bandJ_exJ (bandJ_inf (bandJ_inf (bandJ_inf
        (bandJ_memJ (Or.inl (by omega)) (Or.inl (by omega)))
        (bandJ_of_band (band_pairIn (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega)))))
        (bandJ_of_band (band_isRankFunF (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega)))))
        (bandJ_sup (bandJ_memJ (Or.inl (by omega)) (Or.inl (by omega)))
          (bandJ_eqJ (Or.inl (by omega)) (Or.inl (by omega))))))))
    let vAS : ℕ → M := Function.update (Function.update (Function.update (fun _ => ξ) 1 ξ) 2 f) 3 η
    obtain ⟨A, hA⟩ := ax_sepJ hM aSepF 0 (by omega) hSafeAS P vAS
    have hA_m : ∀ σ : M, MemZ σ A ↔ MemZ σ P ∧
        ∃ E b r αE : M, MemZ E σ ∧ PairInZ f ξ b ∧ IsRankFunZ r E η αE ∧ (MemZ b αE ∨ b = αE) := fun σ => by
      rw [hA σ]
      refine and_congr_right fun _ => ?_
      simp only [aSepF, realize_exJ, Formula.realize_inf, Formula.realize_sup, realize_memJ,
        realize_eqJ, realize_onBoundedFormula_formula,
        r_pairIn (f := 2) (a := 1) (b := 22) _ (by omega)
          ⟨by omega, by omega, by omega, by omega⟩ ⟨by omega, by omega, by omega⟩,
        r_isRankFunF (r := 23) (E := 21) (X := 3) (α := 24) _ (by omega) (by omega) (by omega) (by omega), vAS]
      simp [and_assoc]
    exact ⟨A, (hag_r ξ A).mpr hA_m, fun A' hA' => ax_ext hM A' A fun σ => ((hag_r ξ A').mp hA' σ).trans (hA_m σ).symm⟩)
  have hF_spec : ∀ ξ A : M, PairInZ F ξ A ↔ MemZ ξ γ ∧
      ∀ σ : M, MemZ σ A ↔ MemZ σ P ∧
        ∃ E b r αE : M, MemZ E σ ∧ PairInZ f ξ b ∧ IsRankFunZ r E η αE ∧ (MemZ b αE ∨ b = αE) := fun ξ A => by
    rw [hF_p ξ A, hag_r ξ A]
  have hF_fun : IsFunZ F γ P2 := by
    refine ⟨fun ξ hξγ => ?_, fun ξ A₁ A₂ _ h1 h2 => ?_⟩
    · -- Get `A` via `hF_p`? We know `A` exists because `ax_graphJ` already built `F`! Just inspect `hF_mem`?
      -- Even quicker: separate `A` or grab it from `hF_p`!
      let aSepF : SFormulaJ := exJ 21 (exJ 22 (exJ 23 (exJ 24
        (memJ 21 0 ⊓ incl.onBoundedFormula (pairIn 2 1 22) ⊓
         incl.onBoundedFormula (isRankFunF 23 21 3 24) ⊓ (memJ 22 24 ⊔ eqJ 22 24)))))
      have hSafeAS : SafeJ aSepF :=
        bandJ_exJ (bandJ_exJ (bandJ_exJ (bandJ_exJ (bandJ_inf (bandJ_inf (bandJ_inf
          (bandJ_memJ (Or.inl (by omega)) (Or.inl (by omega)))
          (bandJ_of_band (band_pairIn (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega)))))
          (bandJ_of_band (band_isRankFunF (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega)))))
          (bandJ_sup (bandJ_memJ (Or.inl (by omega)) (Or.inl (by omega)))
            (bandJ_eqJ (Or.inl (by omega)) (Or.inl (by omega))))))))
      let vAS : ℕ → M := Function.update (Function.update (Function.update (fun _ => ξ) 1 ξ) 2 f) 3 η
      obtain ⟨A, hA⟩ := ax_sepJ hM aSepF 0 (by omega) hSafeAS P vAS
      have hA_m : ∀ σ : M, MemZ σ A ↔ MemZ σ P ∧
          ∃ E b r αE : M, MemZ E σ ∧ PairInZ f ξ b ∧ IsRankFunZ r E η αE ∧ (MemZ b αE ∨ b = αE) := fun σ => by
        rw [hA σ]
        refine and_congr_right fun _ => ?_
        simp only [aSepF, realize_exJ, Formula.realize_inf, Formula.realize_sup, realize_memJ,
          realize_eqJ, realize_onBoundedFormula_formula,
          r_pairIn (f := 2) (a := 1) (b := 22) _ (by omega)
            ⟨by omega, by omega, by omega, by omega⟩ ⟨by omega, by omega, by omega⟩,
          r_isRankFunF (r := 23) (E := 21) (X := 3) (α := 24) _ (by omega) (by omega) (by omega) (by omega), vAS]
        simp [and_assoc]
      exact ⟨A, (hP2 A).mpr fun σ hσ => ((hA_m σ).mp hσ).1, (hF_spec ξ A).mpr ⟨hξγ, hA_m⟩⟩
    · exact ax_ext hM A₁ A₂ fun σ => (((hF_spec ξ A₁).mp h1).2 σ).trans (((hF_spec ξ A₂).mp h2).2 σ).symm
  have hFu : MemZ F u := hF_u γ F (hηOrd.1 γ hγη) fun pr hpr => by
    obtain ⟨ξ, A, hξγ, hprξA, hφ⟩ := (hF_mem pr).mp hpr
    exact ⟨ξ, A, hξγ, (hP2 A).mpr fun σ hσ => (((hag_r ξ A).mp hφ σ).mp hσ).1, hprξA⟩
  obtain ⟨hF', _, hhF⟩ := hBasic.1.1 F hFu
  have hF_dec : ∀ ξ₁ ξ₂ A₁ A₂ : M, MemZ ξ₁ γ → MemZ ξ₂ γ → MemZ ξ₁ ξ₂ →
      PairInZ F ξ₁ A₁ → PairInZ F ξ₂ A₂ → SubZ A₂ A₁ := by
    intro ξ₁ ξ₂ A₁ A₂ hξ₁ hξ₂ hlt h1 h2 σ hσ
    obtain ⟨hσP, E, b₂, r, αE, hEσ, hfb₂, hrk, hb₂le⟩ := (((hF_spec ξ₂ A₂).mp h2).2 σ).mp hσ
    obtain ⟨b₁, _, hfb₁⟩ := hf_fun.1 ξ₁ hξ₁
    refine (((hF_spec ξ₁ A₁).mp h1).2 σ).mpr ⟨hσP, E, b₁, r, αE, hEσ, hfb₁, hrk, ?_⟩
    rcases hf_mono ξ₁ ξ₂ b₁ b₂ hξ₁ hξ₂ hlt hfb₁ hfb₂ with h12 | rfl
    · rcases hb₂le with h2α | rfl
      · exact Or.inl (hrk.1.1 b₂ h2α b₁ h12)
      · exact Or.inl h12
    · exact hb₂le
  -- Prove `∀ ξ ∈ γ, ∀ A, PairInZ F ξ A → ∃ hA, PairInZ h A hA ∧ MemZ HΓ hA` (via fineness `hFilter.2`)!
  have hF_in_U : ∀ ξ A : M, MemZ ξ γ → PairInZ F ξ A → ∃ hA : M, PairInZ h A hA ∧ MemZ HΓ hA := by
    intro ξ A hξγ hFA
    obtain ⟨b, hbμ, hfb⟩ := hf_fun.1 ξ hξγ
    obtain ⟨q, hq⟩ := hμ.2.2 b hbμ
    -- Build `E₀ ∈ Γ = 𝒫(η × η)` from `q : η ⇀ b` so `IsRankFunZ q E₀ η b` directly!
    let e0F : SFormulaJ := exJ 20 (exJ 21 (exJ 22 (exJ 23
      (incl.onBoundedFormula (isPair 0 20 21) ⊓ memJ 22 1 ⊓ memJ 23 1 ⊓
       incl.onBoundedFormula (pairIn 2 20 22) ⊓ incl.onBoundedFormula (pairIn 2 21 23) ⊓
       (memJ 22 23 ⊔ eqJ 22 23)))))
    have hSafeE0 : SafeJ e0F :=
      bandJ_exJ (bandJ_exJ (bandJ_exJ (bandJ_exJ (bandJ_inf (bandJ_inf (bandJ_inf (bandJ_inf (bandJ_inf
        (bandJ_of_band (band_isPair (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega))))
        (bandJ_memJ (Or.inl (by omega)) (Or.inl (by omega))))
        (bandJ_memJ (Or.inl (by omega)) (Or.inl (by omega))))
        (bandJ_of_band (band_pairIn (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega)))))
        (bandJ_of_band (band_pairIn (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega)))))
        (bandJ_sup (bandJ_memJ (Or.inl (by omega)) (Or.inl (by omega)))
          (bandJ_eqJ (Or.inl (by omega)) (Or.inl (by omega))))))))
    let vE0 : ℕ → M := Function.update (Function.update (fun _ => b) 1 b) 2 q
    obtain ⟨E₀, hE₀⟩ := ax_sepJ hM e0F 0 (by omega) hSafeE0 η2 vE0
    have hE₀Γ : MemZ E₀ Γ := (hΓ E₀).mpr fun pr hpr => ((hE₀ pr).mp hpr).1
    have hE₀_p : ∀ x y : M, MemZ x η → MemZ y η →
        (PairInZ E₀ x y ↔ ∃ ζ₁ ζ₂ : M, MemZ ζ₁ b ∧ MemZ ζ₂ b ∧ PairInZ q x ζ₁ ∧ PairInZ q y ζ₂ ∧ (MemZ ζ₁ ζ₂ ∨ ζ₁ = ζ₂)) :=
      fun x y hx hy => by
        constructor
        · rintro ⟨pr, hpr, hprE⟩
          have hφ := ((hE₀ pr).mp hprE).2
          simp only [e0F, realize_exJ, Formula.realize_inf, Formula.realize_sup, realize_memJ,
            realize_eqJ, realize_onBoundedFormula_formula,
            r_isPair (z := 0) (a := 20) (b := 21) _ (by omega) ⟨by omega, by omega, by omega⟩ ⟨by omega, by omega⟩,
            r_pairIn (f := 2) (a := 20) (b := 22) _ (by omega)
              ⟨by omega, by omega, by omega, by omega⟩ ⟨by omega, by omega, by omega⟩,
            r_pairIn (f := 2) (a := 21) (b := 23) _ (by omega)
              ⟨by omega, by omega, by omega, by omega⟩ ⟨by omega, by omega, by omega⟩, vE0] at hφ
          obtain ⟨a1, b1, z1, z2, h1⟩ := hφ
          simp only [Function.update_self,
            Function.update_of_ne (by omega : (0 : ℕ) ≠ 20), Function.update_of_ne (by omega : (0 : ℕ) ≠ 21),
            Function.update_of_ne (by omega : (0 : ℕ) ≠ 22), Function.update_of_ne (by omega : (0 : ℕ) ≠ 23),
            Function.update_of_ne (by omega : (1 : ℕ) ≠ 0), Function.update_of_ne (by omega : (1 : ℕ) ≠ 2),
            Function.update_of_ne (by omega : (1 : ℕ) ≠ 20), Function.update_of_ne (by omega : (1 : ℕ) ≠ 21),
            Function.update_of_ne (by omega : (1 : ℕ) ≠ 22), Function.update_of_ne (by omega : (1 : ℕ) ≠ 23),
            Function.update_of_ne (by omega : (2 : ℕ) ≠ 0), Function.update_of_ne (by omega : (2 : ℕ) ≠ 20),
            Function.update_of_ne (by omega : (2 : ℕ) ≠ 21), Function.update_of_ne (by omega : (2 : ℕ) ≠ 22),
            Function.update_of_ne (by omega : (2 : ℕ) ≠ 23), Function.update_of_ne (by omega : (20 : ℕ) ≠ 21),
            Function.update_of_ne (by omega : (20 : ℕ) ≠ 22), Function.update_of_ne (by omega : (20 : ℕ) ≠ 23),
            Function.update_of_ne (by omega : (21 : ℕ) ≠ 22), Function.update_of_ne (by omega : (21 : ℕ) ≠ 23),
            Function.update_of_ne (by omega : (22 : ℕ) ≠ 23)] at h1
          obtain ⟨rfl, rfl⟩ := kpair_inj hM hpr h1.1.1.1.1.1
          exact ⟨z1, z2, h1.1.1.1.1.2, h1.1.1.1.2, h1.1.1.2, h1.1.2, h1.2⟩
        · rintro ⟨z1, z2, hz1, hz2, hqx, hqy, hle⟩
          obtain ⟨pr, hpr⟩ := exists_kpair hM x y
          refine ⟨pr, hpr, (hE₀ pr).mpr ⟨(hη2 pr).mpr ⟨x, y, hx, hy, hpr⟩, ?_⟩⟩
          simp only [e0F, realize_exJ, Formula.realize_inf, Formula.realize_sup, realize_memJ,
            realize_eqJ, realize_onBoundedFormula_formula,
            r_isPair (z := 0) (a := 20) (b := 21) _ (by omega) ⟨by omega, by omega, by omega⟩ ⟨by omega, by omega⟩,
            r_pairIn (f := 2) (a := 20) (b := 22) _ (by omega)
              ⟨by omega, by omega, by omega, by omega⟩ ⟨by omega, by omega, by omega⟩,
            r_pairIn (f := 2) (a := 21) (b := 23) _ (by omega)
              ⟨by omega, by omega, by omega, by omega⟩ ⟨by omega, by omega, by omega⟩, vE0]
          refine ⟨x, y, z1, z2, ?_⟩
          simpa [Function.update_self,
            Function.update_of_ne (by omega : (0 : ℕ) ≠ 20), Function.update_of_ne (by omega : (0 : ℕ) ≠ 21),
            Function.update_of_ne (by omega : (0 : ℕ) ≠ 22), Function.update_of_ne (by omega : (0 : ℕ) ≠ 23),
            Function.update_of_ne (by omega : (1 : ℕ) ≠ 0), Function.update_of_ne (by omega : (1 : ℕ) ≠ 2),
            Function.update_of_ne (by omega : (1 : ℕ) ≠ 20), Function.update_of_ne (by omega : (1 : ℕ) ≠ 21),
            Function.update_of_ne (by omega : (1 : ℕ) ≠ 22), Function.update_of_ne (by omega : (1 : ℕ) ≠ 23),
            Function.update_of_ne (by omega : (2 : ℕ) ≠ 0), Function.update_of_ne (by omega : (2 : ℕ) ≠ 20),
            Function.update_of_ne (by omega : (2 : ℕ) ≠ 21), Function.update_of_ne (by omega : (2 : ℕ) ≠ 22),
            Function.update_of_ne (by omega : (2 : ℕ) ≠ 23), Function.update_of_ne (by omega : (20 : ℕ) ≠ 21),
            Function.update_of_ne (by omega : (20 : ℕ) ≠ 22), Function.update_of_ne (by omega : (20 : ℕ) ≠ 23),
            Function.update_of_ne (by omega : (21 : ℕ) ≠ 22), Function.update_of_ne (by omega : (21 : ℕ) ≠ 23),
            Function.update_of_ne (by omega : (22 : ℕ) ≠ 23)] using
              And.intro (And.intro (And.intro (And.intro (And.intro hpr hz1) hz2) hqx) hqy) hle
    have hq_rk : IsRankFunZ q E₀ η b := by
      refine ⟨ord_mem hμ.1 hbμ, fun x hx hExx => ?_, fun x z1 z2 hx _ => hq.1 x z1 z2 hx,
        fun ζ hζb => ?_, fun x y z1 z2 hx hExx hy hEyy hqx hqy => ?_⟩
      · obtain ⟨z1, _, hz1, _, hqx, _, _⟩ := (hE₀_p x x hx hx).mp hExx
        exact ⟨z1, hz1, hqx⟩
      · obtain ⟨x, hx, hqx⟩ := hq.2 ζ hζb
        exact ⟨x, hx, (hE₀_p x x hx hx).mpr ⟨ζ, ζ, hζb, hζb, hqx, hqx, Or.inr rfl⟩, hqx⟩
      · rw [hE₀_p x y hx hy]
        constructor
        · rintro ⟨w1, w2, _, _, hqw1, hqw2, hle⟩
          rw [hq.1 x w1 z1 hx hqw1 hqx, hq.1 y w2 z2 hy hqw2 hqy] at hle; exact hle
        · intro hle
          obtain ⟨w1, _, hw1b, _, hqw1, _, _⟩ := (hE₀_p x x hx hx).mp hExx
          obtain ⟨w2, _, hw2b, _, hqw2, _, _⟩ := (hE₀_p y y hy hy).mp hEyy
          exact ⟨z1, z2, hq.1 x z1 w1 hx hqx hqw1 ▸ hw1b, hq.1 y z2 w2 hy hqy hqw2 ▸ hw2b, hqx, hqy, hle⟩
    -- Principal fine set `B_E₀ = {σ ∈ P | E₀ ∈ σ}` lies in `U` and `B_E₀ ⊆ A`!
    let fineSepF : SFormulaJ := memJ 1 0
    have hSafeFine : SafeJ fineSepF := bandJ_memJ (Or.inl (by omega)) (Or.inl (by omega))
    obtain ⟨B0, hB0⟩ := ax_sepJ hM fineSepF 0 (by omega) hSafeFine P (Function.update (fun _ => E₀) 1 E₀)
    have hB0_m : ∀ σ : M, MemZ σ B0 ↔ SubZ σ Γ ∧ MemZ E₀ σ := fun σ => by
      rw [hB0 σ, hP σ]; simp [fineSepF, realize_memJ]
    have hB0u : MemZ B0 u := hsubP_u B0 fun σ hσ => ((hB0 σ).mp hσ).1
    have hAu : MemZ A u := hsubP_u A fun σ hσ => (((hF_spec ξ A).mp hFA).2 σ |>.mp hσ).1
    obtain ⟨hE₀', _, hhE₀⟩ := hBasic.1.1 E₀ (hE_u E₀ hE₀Γ)
    obtain ⟨hB0', _, hhB0⟩ := hBasic.1.1 B0 hB0u
    obtain ⟨hA', _, hhA⟩ := hBasic.1.1 A hAu
    have hHΓ_in_hB0 : MemZ HΓ hB0' :=
      (hFilter.2 Γ E₀ B0 hΓ' hE₀' hB0' hΓu (hE_u E₀ hE₀Γ) hB0u hhΓ hhE₀ hhB0 hB0_m HΓ).mpr
        ⟨hHΓ_sub_hΓ, (hHΓ_m hE₀').mpr ⟨E₀, hE₀Γ, hhE₀⟩⟩
    have hB0_sub_A : SubZ B0 A := fun σ hσ => by
      obtain ⟨hσsub, hE₀σ⟩ := (hB0_m σ).mp hσ
      exact (((hF_spec ξ A).mp hFA).2 σ).mpr ⟨(hP σ).mpr hσsub, E₀, b, q, b, hE₀σ, hfb, hq_rk, Or.inr rfl⟩
    exact ⟨hA', hhA, hBasic.2.2.2.2.1 B0 A hB0' hA' hB0u hAu hhB0 hhA hB0_sub_A HΓ hHΓ_in_hB0⟩
  -- Build `I = {σ ∈ P | ∀ ξ A, ξ ∈ γ → PairInZ F ξ A → σ ∈ A}` and show `HΓ ∈ h(I)`!
  let iF : SFormulaJ := allJ 20 (allJ 21 ((memJ 20 1 ⊓ incl.onBoundedFormula (pairIn 2 20 21)) ⟹ memJ 0 21))
  have hSafeI : SafeJ iF :=
    bandJ_allJ (bandJ_allJ (bandJ_imp
      (bandJ_inf (bandJ_memJ (Or.inl (by omega)) (Or.inl (by omega)))
        (bandJ_of_band (band_pairIn (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega)))))
      (bandJ_memJ (Or.inl (by omega)) (Or.inl (by omega)))))
  let vI : ℕ → M := Function.update (Function.update (fun _ => γ) 1 γ) 2 F
  obtain ⟨I, hI⟩ := ax_sepJ hM iF 0 (by omega) hSafeI P vI
  have hI_m : ∀ σ : M, MemZ σ I ↔ MemZ σ P ∧ ∀ ξ A : M, MemZ ξ γ → PairInZ F ξ A → MemZ σ A := fun σ => by
    rw [hI σ]
    refine and_congr_right fun _ => ?_
    simp only [iF, realize_allJ, Formula.realize_imp, Formula.realize_inf, realize_memJ,
      realize_onBoundedFormula_formula,
      r_pairIn (f := 2) (a := 20) (b := 21) _ (by omega)
        ⟨by omega, by omega, by omega, by omega⟩ ⟨by omega, by omega, by omega⟩, vI]
    simp [and_imp]
  have hIu : MemZ I u := hsubP_u I fun σ hσ => ((hI_m σ).mp hσ).1
  obtain ⟨hI', _, hhI⟩ := hBasic.1.1 I hIu
  have hHΓ_in_hI : MemZ HΓ hI' := by
    rw [hSeq.2.2.2 γ F P I γ hF' hP' hI' hγu hFu hPu hIu hfixγ hhF hhP hhI hI_m HΓ]
    refine ⟨hHΓ_in_hP, fun ξ A hξγ hhFA => ?_⟩
    obtain ⟨hξ, hhξγ, hhξ, hle⟩ := goodEmb_ord_le hM hu hBasic hγReg.1.1 hγu hfixγ ξ hξγ
    obtain ⟨Aξ, hAξP2, hFAξ⟩ := hF_fun.1 ξ hξγ
    obtain ⟨hAξ, hhAξ, hHΓAξ⟩ := hF_in_U ξ Aξ hξγ hFAξ
    have hAξu : MemZ Aξ u := hsubP_u Aξ ((hP2 Aξ).mp hAξP2)
    have hhF_hξ : PairInZ hF' hξ hAξ :=
      hSeq.1 F ξ Aξ hF' hξ hAξ hFu (hη_sub_u ξ (hηOrd.1 γ hγη ξ hξγ)) hAξu hhF hhξ hhAξ hFAξ
    rcases hle with hlt | hEq
    · have hsub := hSeq.2.2.1 γ F γ hF' hγu hFu hfixγ hhF hγReg.1.1 hF_dec ξ hξ A hAξ hξγ hhξγ hlt hhFA hhF_hξ
      exact hsub HΓ hHΓAξ
    · have hhF_fun : IsFunZ hF' γ hP2' := hSeq.2.1 F γ P2 hF' γ hP2' hFu hγu hP2u hhF hfixγ hhP2 hF_fun
      have hAeq : A = hAξ := hhF_fun.2 ξ A hAξ hξγ hhFA (hEq ▸ hhF_hξ)
      exact hAeq ▸ hHΓAξ
  -- Intersect `K = I ∩ S₀` (`MemZ HΓ hK'`, hence `K` is nonempty!), pick `σ ∈ K`, and conclude!
  let kF : SFormulaJ := memJ 0 1 ⊓ memJ 0 2
  have hSafeK : SafeJ kF :=
    bandJ_inf (bandJ_memJ (Or.inl (by omega)) (Or.inl (by omega)))
      (bandJ_memJ (Or.inl (by omega)) (Or.inl (by omega)))
  let vK : ℕ → M := Function.update (Function.update (fun _ => I) 1 I) 2 S₀
  obtain ⟨K, hK⟩ := ax_sepJ hM kF 0 (by omega) hSafeK P vK
  have hK_m : ∀ σ : M, MemZ σ K ↔ MemZ σ I ∧ MemZ σ S₀ := fun σ => by
    rw [hK σ]
    have hkr : Formula.Realize kF (Function.update vK 0 σ) ↔ MemZ σ I ∧ MemZ σ S₀ := by
      simp [kF, realize_memJ, vK]
    rw [hkr]
    exact ⟨fun h => h.2, fun h => ⟨((hI_m σ).mp h.1).1, h⟩⟩
  have hKu : MemZ K u := hsubP_u K fun σ hσ => ((hK σ).mp hσ).1
  obtain ⟨hK', _, hhK⟩ := hBasic.1.1 K hKu
  have hHΓ_in_hK : MemZ HΓ hK' :=
    (hFilter.1 I S₀ K hI' hS₀' hK' hIu hS₀u hKu hhI hhS₀ hhK hK_m HΓ).mpr ⟨hHΓ_in_hI, hHΓ_in_hS₀⟩
  have hKne : ∃ σ : M, MemZ σ K := by
    by_contra hemp
    push Not at hemp
    exact hBasic.2.2.2.2.2.1 K hK' hKu hhK hemp HΓ hHΓ_in_hK
  obtain ⟨σ, hσK⟩ := hKne
  obtain ⟨hσI, hσS₀⟩ := (hK_m σ).mp hσK
  obtain ⟨_, β₀', hβ₀'η, hσ_no⟩ := (hS₀_m σ).mp hσS₀
  have hσ_cof : ∀ ξ b : M, MemZ ξ γ → PairInZ f ξ b →
      ∃ E r αE : M, MemZ E σ ∧ IsRankFunZ r E η αE ∧ (MemZ b αE ∨ b = αE) := by
    intro ξ b hξγ hfb
    obtain ⟨A, _, hFA⟩ := hF_fun.1 ξ hξγ
    have hσA : MemZ σ A := ((hI_m σ).mp hσI).2 ξ A hξγ hFA
    obtain ⟨_, E, b', r, αE, hEσ, hfb', hrk, hb'le⟩ := (((hF_spec ξ A).mp hFA).2 σ).mp hσA
    exact ⟨E, r, αE, hEσ, hrk, hf_fun.2 ξ b' b hξγ hfb' hfb ▸ hb'le⟩
  exact partSurj_of_sigma_witness hM hηOrd hη2 hμ hβ₀'η hσ_no hf_unb hσ_cof hp_fun hp_surj

end Semantics

end GoldbergThm220Proof

theorem solution {M : Type u} [KunenZF.setLangJ.Structure M] [Nonempty M]
    (hM : M ⊨ KunenZF.reinhardtTheory) :
    let _ : ContinuumHypothesis.setLang.Structure M := KunenZF.incl.reduct M
    ∀ α : M, KunenZF.IsOrdZ α → ∃ δ : M, KunenZF.IsRegularCardZ δ ∧ KunenZF.MemZ α δ :=
  GoldbergThm220Proof.main_thm hM
