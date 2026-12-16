import Mathlib.ModelTheory.Semantics
import Definitions.Def_CH_SetTheoryLanguage
import Definitions.Def_CH_ZFC
import Definitions.Def_KunenZF_language
import Definitions.Def_KunenZF_theory
import Definitions.Def_KunenZF_stationary
import Definitions.Def_KunenZF_critical
import Theorems.Thm_KunenZF_reinhardt_no_eventually_dominating_in_range

set_option autoImplicit false

universe u

open FirstOrder FirstOrder.Language ContinuumHypothesis ContinuumHypothesis.SFormula
open KunenZF KunenZF.SFormulaJ

namespace MohammdThm310Proof

/-! ### Part 1: Variable hygiene and pure `{∈}`-formulas -/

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

private lemma bandJ_not {B : ℕ} {φ : SFormulaJ} (h : BandJ B φ) : BandJ B (∼φ) :=
  fun _ hv => h _ (mem_freeVarFinset_not hv)

private lemma bandJ_inf {B : ℕ} {φ ψ : SFormulaJ} (h1 : BandJ B φ) (h2 : BandJ B ψ) :
    BandJ B (φ ⊓ ψ) :=
  fun _ hv => (mem_freeVarFinset_inf hv).elim (h1 _) (h2 _)

private lemma bandJ_sup {B : ℕ} {φ ψ : SFormulaJ} (h1 : BandJ B φ) (h2 : BandJ B ψ) :
    BandJ B (φ ⊔ ψ) :=
  fun _ hv => (mem_freeVarFinset_sup hv).elim (h1 _) (h2 _)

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

noncomputable def isTransF (t : ℕ) : SFormula :=
  all 2000 (mem 2000 t ⟹ subset 2000 t)

noncomputable def isOrdF (α : ℕ) : SFormula :=
  isTransF α ⊓ all 2001 (mem 2001 α ⟹ isTransF 2001)

private lemma band_isTransF {B t : ℕ} (ht : BandVar B t) : Band B (isTransF t) :=
  band_all (band_imp (band_mem (Or.inr (by omega)) ht) (band_subset (Or.inr (by omega)) ht))

private lemma band_isOrdF {B α : ℕ} (hα : BandVar B α) : Band B (isOrdF α) :=
  band_inf (band_isTransF hα)
    (band_all (band_imp (band_mem (Or.inr (by omega)) hα) (band_isTransF (Or.inr (by omega)))))

noncomputable def isFunF (f A B : ℕ) : SFormula :=
  all 2010 (mem 2010 A ⟹ ex 2011 (mem 2011 B ⊓ pairIn f 2010 2011)) ⊓
  all 2010 (all 2011 (all 2012
    ((mem 2010 A ⊓ pairIn f 2010 2011 ⊓ pairIn f 2010 2012) ⟹ eq 2011 2012)))

noncomputable def domBoundF (f X δ : ℕ) : SFormula :=
  all 2020 (all 2021 (all 2022 (all 2023
    ((mem 2020 δ ⊓ pairIn f 2020 2021 ⊓ mem 2022 X ⊓ pairIn 2022 2020 2023) ⟹
      (mem 2023 2021 ⊔ eq 2023 2021)))))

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

private lemma r_domBoundF (v : ℕ → M) {f X δ : ℕ}
    (hf : f < 1000 ∨ 2024 ≤ f) (hX : X < 1000 ∨ 2024 ≤ X) (hδ : δ < 1000 ∨ 2024 ≤ δ) :
    Formula.Realize (domBoundF f X δ) v ↔
      ∀ ξ u k y : M, MemZ ξ (v δ) → PairInZ (v f) ξ u → MemZ k (v X) → PairInZ k ξ y →
        (MemZ y u ∨ y = u) := by
  simp only [domBoundF, realize_all, Formula.realize_imp, Formula.realize_inf, Formula.realize_sup,
    realize_mem, realize_eq,
    r_pairIn (f := f) (a := 2020) (b := 2021) _ (by omega)
      ⟨by omega, by omega, by omega, by omega⟩ ⟨by omega, by omega, by omega⟩,
    r_pairIn (f := 2022) (a := 2020) (b := 2023) _ (by omega)
      ⟨by omega, by omega, by omega, by omega⟩ ⟨by omega, by omega, by omega⟩]
  simp only [Function.update_self,
    Function.update_of_ne (by omega : (2020 : ℕ) ≠ 2021),
    Function.update_of_ne (by omega : (2020 : ℕ) ≠ 2022),
    Function.update_of_ne (by omega : (2020 : ℕ) ≠ 2023),
    Function.update_of_ne (by omega : (2021 : ℕ) ≠ 2022),
    Function.update_of_ne (by omega : (2021 : ℕ) ≠ 2023),
    Function.update_of_ne (by omega : (2022 : ℕ) ≠ 2023),
    Function.update_of_ne (by omega : f ≠ 2020),
    Function.update_of_ne (by omega : f ≠ 2021),
    Function.update_of_ne (by omega : f ≠ 2022),
    Function.update_of_ne (by omega : f ≠ 2023),
    Function.update_of_ne (by omega : X ≠ 2020),
    Function.update_of_ne (by omega : X ≠ 2021),
    Function.update_of_ne (by omega : X ≠ 2022),
    Function.update_of_ne (by omega : X ≠ 2023),
    Function.update_of_ne (by omega : δ ≠ 2020),
    Function.update_of_ne (by omega : δ ≠ 2021),
    Function.update_of_ne (by omega : δ ≠ 2022),
    Function.update_of_ne (by omega : δ ≠ 2023)]
  simp [and_assoc]

end Realization

/-! ### Part 2: `ZF(j)` extractors and Mohammd Theorem 3.10 proof -/

section Proof

variable {M : Type u} [setLangJ.Structure M]
local instance : ContinuumHypothesis.setLang.Structure M := incl.reduct M
variable (hM : M ⊨ reinhardtTheory)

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

private lemma exists_sing (a : M) : ∃ s : M, IsSingZ s a := by
  obtain ⟨p, hp⟩ := ax_pair hM a a
  exact ⟨p, fun z => by rw [hp z, or_self]⟩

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
  refine ⟨G, fun a b => ?_⟩
  constructor
  · rintro ⟨p, hp, hpG⟩
    obtain ⟨a', b', ha'A, hp', hφ⟩ := (hG_mem p).mp hpG
    obtain ⟨rfl, rfl⟩ := kpair_inj hM hp hp'
    exact ⟨ha'A, hφ⟩
  · rintro ⟨haA, hφ⟩
    obtain ⟨p, hp⟩ := exists_kpair hM a b
    exact ⟨p, hp, (hG_mem p).mpr ⟨a, b, haA, hp, hφ⟩⟩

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

private lemma mem_irrefl (x : M) : ¬ MemZ x x := by
  intro hxx
  obtain ⟨s, hs⟩ := exists_sing hM x
  obtain ⟨y, hys, hmin⟩ := ax_found hM s ⟨x, (hs x).mpr rfl⟩
  rw [(hs y).mp hys] at hmin
  exact hmin x hxx ((hs x).mpr rfl)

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

private lemma ord_le_of_sub {α β : M} (hα : IsOrdZ α) (hβ : IsOrdZ β) (hsub : SubZ α β) :
    MemZ α β ∨ α = β := by
  rcases ord_trichotomy hM hα hβ with h | rfl | h
  · exact Or.inl h
  · exact Or.inr rfl
  · exact absurd (hsub β h) (mem_irrefl hM β)

private lemma j_fun {f A B : M} (h : IsFunZ f A B) : IsFunZ (jApp f) (jApp A) (jApp B) := by
  let v : ℕ → M := Function.update (Function.update (Function.update (fun _ => f) 0 f) 1 A) 2 B
  have h1 : Formula.Realize (isFunF 0 1 2) v := by
    rw [r_isFunF v (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega))]
    simpa [v] using h
  have h2 : Formula.Realize (isFunF 0 1 2) (jApp ∘ v) := (ax_elem hM (isFunF 0 1 2) v).mp h1
  rw [r_isFunF (jApp ∘ v) (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega))] at h2
  simpa [v] using h2

private lemma j_domBound {f X δ : M}
    (h : ∀ ξ u k y : M, MemZ ξ δ → PairInZ f ξ u → MemZ k X → PairInZ k ξ y → (MemZ y u ∨ y = u)) :
    ∀ ξ u k y : M, MemZ ξ (jApp δ) → PairInZ (jApp f) ξ u → MemZ k (jApp X) → PairInZ k ξ y →
      (MemZ y u ∨ y = u) := by
  let v : ℕ → M := Function.update (Function.update (Function.update (fun _ => f) 0 f) 1 X) 2 δ
  have h1 : Formula.Realize (domBoundF 0 1 2) v := by
    rw [r_domBoundF v (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega))]
    simpa [v] using h
  have h2 : Formula.Realize (domBoundF 0 1 2) (jApp ∘ v) := (ax_elem hM (domBoundF 0 1 2) v).mp h1
  rw [r_domBoundF (jApp ∘ v) (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega))] at h2
  simpa [v] using h2

/-- Core proof of Mohammd (2025, `arXiv:2505.00637`) Theorem 3.10 in pure `ZF(j)`. -/
theorem main_no_j_delta_small [Nonempty M] (κ δ X : M)
    (hκ : IsCritPointJ κ)
    (hδ : IsRegularCardZ δ)
    (hκδ : MemZ κ δ)
    (hjδ : jApp δ = δ)
    (_hX : ∀ k : M, MemZ k X → IsFunZ k δ δ)
    (hk₀ : ∃ k₀ : M, MemZ k₀ (jApp X) ∧ ∀ ξ : M, MemZ ξ δ → PairInZ k₀ ξ (jApp ξ))
    (hbdd : ∀ ξ : M, MemZ ξ δ →
      ∃ γ : M, MemZ γ δ ∧ ∀ k y : M, MemZ k X → PairInZ k ξ y → MemZ y γ) : False := by
  have hδOrd : IsOrdZ δ := hδ.1.1
  let inSupF : SFormulaJ :=
    exJ 21 (exJ 22 (memJ 21 2 ⊓ incl.onBoundedFormula (pairIn 21 0 22) ⊓ memJ 20 22))
  let supStepF : SFormulaJ := allJ 20 (memJ 20 1 ⇔ inSupF)
  have hStepInSup : StepSafeJ inSupF :=
    bandJ_exJ (bandJ_exJ (bandJ_inf (bandJ_inf
      (bandJ_memJ (Or.inl (by omega)) (Or.inl (by omega)))
      (bandJ_of_band (band_pairIn (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega)))))
      (bandJ_memJ (Or.inl (by omega)) (Or.inl (by omega)))))
  have hStepSup : StepSafeJ supStepF :=
    bandJ_allJ (bandJ_iff (bandJ_memJ (Or.inl (by omega)) (Or.inl (by omega))) hStepInSup)
  let vX : ℕ → M := fun _ => X
  have r_inSup : ∀ (v : ℕ → M) (ξ z : M), v 2 = X →
      (Formula.Realize inSupF (Function.update (Function.update v 0 ξ) 20 z) ↔
        ∃ k y : M, MemZ k X ∧ PairInZ k ξ y ∧ MemZ z y) := by
    intro v ξ z hv2
    simp only [inSupF, realize_exJ, Formula.realize_inf, realize_memJ,
      realize_onBoundedFormula_formula,
      r_pairIn (f := 21) (a := 0) (b := 22) _ (by omega)
        ⟨by omega, by omega, by omega, by omega⟩ ⟨by omega, by omega, by omega⟩,
      Function.update_self,
      Function.update_of_ne (by omega : (21 : ℕ) ≠ 22),
      Function.update_of_ne (by omega : (20 : ℕ) ≠ 21),
      Function.update_of_ne (by omega : (20 : ℕ) ≠ 22),
      Function.update_of_ne (by omega : (0 : ℕ) ≠ 20),
      Function.update_of_ne (by omega : (0 : ℕ) ≠ 21),
      Function.update_of_ne (by omega : (0 : ℕ) ≠ 22),
      Function.update_of_ne (by omega : (2 : ℕ) ≠ 0),
      Function.update_of_ne (by omega : (2 : ℕ) ≠ 20),
      Function.update_of_ne (by omega : (2 : ℕ) ≠ 21),
      Function.update_of_ne (by omega : (2 : ℕ) ≠ 22), hv2]
    simp [and_assoc]
  have r_supStep : ∀ ξ u : M,
      (Formula.Realize supStepF (Function.update (Function.update vX 0 ξ) 1 u) ↔
        ∀ z : M, MemZ z u ↔ ∃ k y : M, MemZ k X ∧ PairInZ k ξ y ∧ MemZ z y) := by
    intro ξ u
    simp only [supStepF, realize_allJ, Formula.realize_iff, realize_memJ,
      Function.update_self, Function.update_of_ne (by omega : (1 : ℕ) ≠ 20)]
    refine forall_congr' fun z => iff_congr Iff.rfl ?_
    have hcongr : Formula.Realize inSupF
        (Function.update (Function.update (Function.update vX 0 ξ) 1 u) 20 z) ↔
        Formula.Realize inSupF (Function.update (Function.update vX 0 ξ) 20 z) := by
      refine realize_congr_freeVar fun n hn => ?_
      have hn1 : n ≠ 1 := by
        intro heq
        subst heq
        rcases mem_freeVarFinset_exJ hn with ⟨h1, _⟩
        rcases mem_freeVarFinset_exJ h1 with ⟨h2, _⟩
        rcases mem_freeVarFinset_inf h2 with h3 | h4
        · rcases mem_freeVarFinset_inf h3 with h5 | h6
          · rcases mem_freeVarFinset_memJ h5 with h | h <;> omega
          · have h6' := mem_freeVarFinset_onBoundedFormula incl _ h6
            rcases mem_freeVarFinset_ex h6' with ⟨h7, _⟩
            rcases mem_freeVarFinset_inf h7 with h8 | h9
            · rcases mem_freeVarFinset_all h8 with ⟨h10, _⟩
              rcases mem_freeVarFinset_iff h10 with h11 | h12
              · rcases mem_freeVarFinset_mem h11 with h | h <;> omega
              · rcases mem_freeVarFinset_sup h12 with h13 | h14
                · rcases mem_freeVarFinset_all h13 with ⟨h15, _⟩
                  rcases mem_freeVarFinset_iff h15 with h16 | h17
                  · rcases mem_freeVarFinset_mem h16 with h | h <;> omega
                  · rcases mem_freeVarFinset_eq h17 with h | h <;> omega
                · rcases mem_freeVarFinset_all h14 with ⟨h15, _⟩
                  rcases mem_freeVarFinset_iff h15 with h16 | h17
                  · rcases mem_freeVarFinset_mem h16 with h | h <;> omega
                  · rcases mem_freeVarFinset_sup h17 with h18 | h19
                    · rcases mem_freeVarFinset_eq h18 with h | h <;> omega
                    · rcases mem_freeVarFinset_eq h19 with h | h <;> omega
            · rcases mem_freeVarFinset_mem h9 with h | h <;> omega
        · rcases mem_freeVarFinset_memJ h4 with h | h <;> omega
      by_cases hn20 : n = 20
      · subst hn20; simp
      · by_cases hn0 : n = 0
        · subst hn0; simp
        · simp [hn20, hn0, hn1]
    exact hcongr.trans (r_inSup vX ξ z rfl)
  -- For each `ξ ∈ δ`, construct `u_ξ = sup { k(ξ) | k ∈ X } ∈ δ` as an ordinal.
  have hsup_exist : ∀ ξ : M, MemZ ξ δ →
      ∃ u : M, MemZ u δ ∧ IsOrdZ u ∧
        (∀ z : M, MemZ z u ↔ ∃ k y : M, MemZ k X ∧ PairInZ k ξ y ∧ MemZ z y) := by
    intro ξ hξ
    obtain ⟨γ, hγδ, hγbdd⟩ := hbdd ξ hξ
    have hγOrd : IsOrdZ γ := ord_mem hδOrd hγδ
    obtain ⟨u, hu⟩ := ax_sepJ hM inSupF 20 (by omega) (bandJ_mono (by omega) hStepInSup)
      γ (Function.update vX 0 ξ)
    have hu_spec : ∀ z : M, MemZ z u ↔ ∃ k y : M, MemZ k X ∧ PairInZ k ξ y ∧ MemZ z y := by
      intro z
      rw [hu z, r_inSup vX ξ z rfl]
      constructor
      · exact fun h => h.2
      · rintro ⟨k, y, hk, hky, hzy⟩
        exact ⟨hγOrd.1 y (hγbdd k y hk hky) z hzy, k, y, hk, hky, hzy⟩
    have huOrd : IsOrdZ u := by
      refine ⟨fun x hx w hwx => ?_, fun x hx => ?_⟩
      · obtain ⟨k, y, hk, hky, hxy⟩ := (hu_spec x).mp hx
        have hyOrd : IsOrdZ y := ord_mem hγOrd (hγbdd k y hk hky)
        exact (hu_spec w).mpr ⟨k, y, hk, hky, hyOrd.1 x hxy w hwx⟩
      · obtain ⟨k, y, hk, hky, hxy⟩ := (hu_spec x).mp hx
        have hyOrd : IsOrdZ y := ord_mem hγOrd (hγbdd k y hk hky)
        exact hyOrd.2 x hxy
    have hu_sub_γ : SubZ u γ := fun z hz => ((hu z).mp hz).1
    have huδ : MemZ u δ := by
      rcases ord_le_of_sub hM huOrd hγOrd hu_sub_γ with h | rfl
      · exact hδOrd.1 γ hγδ u h
      · exact hγδ
    exact ⟨u, huδ, huOrd, hu_spec⟩
  -- Build the graph of `f : δ → δ`, `f(ξ) = sup { k(ξ) | k ∈ X }`.
  have hfunSup : ∀ ξ : M, MemZ ξ δ →
      ∃ u : M, Formula.Realize supStepF (Function.update (Function.update vX 0 ξ) 1 u) ∧
        ∀ u' : M, Formula.Realize supStepF (Function.update (Function.update vX 0 ξ) 1 u') → u' = u := by
    intro ξ hξ
    obtain ⟨u, _, _, hu_spec⟩ := hsup_exist ξ hξ
    refine ⟨u, (r_supStep ξ u).mpr hu_spec, fun u' hu' => ?_⟩
    have hu'_spec := (r_supStep ξ u').mp hu'
    exact ax_ext hM u' u fun z => (hu'_spec z).trans (hu_spec z).symm
  obtain ⟨f, hf⟩ := ax_graphJ hM supStepF hStepSup δ vX hfunSup
  have hf_fun : IsFunZ f δ δ := by
    refine ⟨fun ξ hξ => ?_, fun ξ u₁ u₂ hξ h1 h2 => ?_⟩
    · obtain ⟨u, huδ, _, hu_spec⟩ := hsup_exist ξ hξ
      exact ⟨u, huδ, (hf ξ u).mpr ⟨hξ, (r_supStep ξ u).mpr hu_spec⟩⟩
    · have h1' := (r_supStep ξ u₁).mp ((hf ξ u₁).mp h1).2
      have h2' := (r_supStep ξ u₂).mp ((hf ξ u₂).mp h2).2
      exact ax_ext hM u₁ u₂ fun z => (h1' z).trans (h2' z).symm
  have hf_dom : ∀ ξ u k y : M, MemZ ξ δ → PairInZ f ξ u → MemZ k X → PairInZ k ξ y →
      (MemZ y u ∨ y = u) := by
    intro ξ u k y hξ hfu hk hky
    obtain ⟨u₀, _, hu₀Ord, hu₀_spec⟩ := hsup_exist ξ hξ
    have hu_spec := (r_supStep ξ u).mp ((hf ξ u).mp hfu).2
    have hu_eq : u = u₀ := ax_ext hM u u₀ fun z => (hu_spec z).trans (hu₀_spec z).symm
    subst hu_eq
    obtain ⟨γ, hγδ, hγbdd⟩ := hbdd ξ hξ
    have hyOrd : IsOrdZ y := ord_mem (ord_mem hδOrd hγδ) (hγbdd k y hk hky)
    have hsub : SubZ y u := fun z hzy => (hu₀_spec z).mpr ⟨k, y, hk, hky, hzy⟩
    exact ord_le_of_sub hM hyOrd hu₀Ord hsub
  -- Push `f` and its dominance bound across `j` using `j(δ) = δ`.
  let g : M := jApp f
  have hg_fun : IsFunZ g δ δ := by
    have h := j_fun hM hf_fun
    rwa [hjδ] at h
  have hg_dom : ∀ ξ u k y : M, MemZ ξ δ → PairInZ g ξ u → MemZ k (jApp X) → PairInZ k ξ y →
      (MemZ y u ∨ y = u) := by
    have h := j_domBound hM hf_dom
    rwa [hjδ] at h
  -- Instantiate at `k₀ ∈ j(X)` to show `g = j(f)` dominates `j ↾ δ`, contradicting Camp 3b.
  obtain ⟨k₀, hk₀X, hk₀val⟩ := hk₀
  exact KunenZF.reinhardt_no_eventually_dominating_in_range hM κ δ g hκ hδ hκδ hjδ ⟨f, rfl⟩ hg_fun
    ⟨κ, hκδ, fun β u hβ _ hgu => hg_dom β u k₀ (jApp β) hβ hgu hk₀X (hk₀val β hβ)⟩

end Proof

end MohammdThm310Proof

theorem solution {M : Type u} [setLangJ.Structure M] [Nonempty M]
    (hM : M ⊨ reinhardtTheory) :
    let _ : ContinuumHypothesis.setLang.Structure M := incl.reduct M
    ∀ κ δ X : M,
      IsCritPointJ κ →
      IsRegularCardZ δ →
      MemZ κ δ →
      jApp δ = δ →
      (∀ k : M, MemZ k X → IsFunZ k δ δ) →
      (∃ k₀ : M, MemZ k₀ (jApp X) ∧ ∀ ξ : M, MemZ ξ δ → PairInZ k₀ ξ (jApp ξ)) →
      ¬ ∀ ξ : M, MemZ ξ δ →
          ∃ γ : M, MemZ γ δ ∧ ∀ k y : M, MemZ k X → PairInZ k ξ y → MemZ y γ := by
  intro _ κ δ X hκ hδ hκδ hjδ hX hk₀ hbdd
  exact MohammdThm310Proof.main_no_j_delta_small hM κ δ X hκ hδ hκδ hjδ hX hk₀ hbdd
