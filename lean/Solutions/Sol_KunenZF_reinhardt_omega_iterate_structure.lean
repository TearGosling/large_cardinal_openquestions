import Mathlib.ModelTheory.Semantics
import Definitions.Def_CH_SetTheoryLanguage
import Definitions.Def_CH_ZFC
import Definitions.Def_KunenZF_language
import Definitions.Def_KunenZF_theory
import Definitions.Def_KunenZF_stationary
import Definitions.Def_KunenZF_critical
import Definitions.Def_KunenZF_iterates
import Theorems.Thm_KunenZF_reinhardt_critical_seq_measurable

set_option autoImplicit false

universe u

open FirstOrder FirstOrder.Language ContinuumHypothesis ContinuumHypothesis.SFormula
open KunenZF KunenZF.SFormulaJ

namespace SchlutzenbergOmegaIterProof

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

/-! #### Pure `{∈}`-formulas with strictly monotone bound-variable bands `2000..2130` -/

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

/-- Finite transition path `p` along `H` from `(m, x)` to `(n, y)` (`m ≤ n ∈ w`). -/
def isIterPathF (w H m n x y : ℕ) : SFormula :=
  mem m w ⊓ mem n w ⊓ (mem m n ⊔ eq m n) ⊓
  ex 2030 (pairIn 2030 m x ⊓ pairIn 2030 n y ⊓
    all 2031 ((mem 2031 w ⊓ (mem m 2031 ⊔ eq m 2031) ⊓ (mem 2031 n ⊔ eq 2031 n)) ⟹
      ex 2032 (pairIn 2030 2031 2032)) ⊓
    all 2031 (all 2032 (all 2033 ((pairIn 2030 2031 2032 ⊓ pairIn 2030 2031 2033) ⟹ eq 2032 2033))) ⊓
    all 2031 (all 2034 (all 2035 (all 2032 (all 2033
      ((mem 2031 n ⊓ (mem m 2031 ⊔ eq m 2031) ⊓ isSucc 2034 2031 ⊓
        pairIn H 2031 2035 ⊓ pairIn 2030 2031 2032 ⊓ pairIn 2030 2034 2033) ⟹
        pairIn 2035 2032 2033))))))

/-- Direct-limit equivalence relation `SimRelZ w H m x n y`. -/
def simRelF (w H m x n y : ℕ) : SFormula :=
  ex 2036 (ex 2037 (mem 2036 w ⊓ (mem m 2036 ⊔ eq m 2036) ⊓ (mem n 2036 ⊔ eq n 2036) ⊓
    isIterPathF w H m 2036 x 2037 ⊓ isIterPathF w H n 2036 y 2037))

/-- Direct-limit membership relation `MemRelZ w H m x n y`. -/
def memRelF (w H m x n y : ℕ) : SFormula :=
  ex 2038 (ex 2039 (ex 2040 (mem 2038 w ⊓ (mem m 2038 ⊔ eq m 2038) ⊓ (mem n 2038 ⊔ eq n 2038) ⊓
    isIterPathF w H m 2038 x 2039 ⊓ isIterPathF w H n 2038 y 2040 ⊓ mem 2039 2040)))

/-- `⟨e, α⟩` lies in a nonempty `MemRelZ`-descending set `S ⊆ w × β`. -/
def isIllFndAtF (w H β e α : ℕ) : SFormula :=
  ex 2041 (all 2042 (mem 2042 2041 ⟹ ex 2043 (ex 2044 (mem 2043 w ⊓ mem 2044 β ⊓ isPair 2042 2043 2044))) ⊓
    pairIn 2041 e α ⊓
    all 2043 (all 2044 (pairIn 2041 2043 2044 ⟹
      ex 2045 (ex 2046 (pairIn 2041 2045 2046 ⊓ memRelF w H 2045 2046 2043 2044)))))

def isLeastIllFndF (w H β e α : ℕ) : SFormula :=
  mem α β ⊓ isIllFndAtF w H β e α ⊓ all 2047 (mem 2047 α ⟹ ∼(isIllFndAtF w H β e 2047))

def isOmegaIterateF (w F v N I jw : ℕ) : SFormula :=
  isTransF N ⊓
  all 2050 (mem 2050 w ⟹ ex 2051 (pairIn I 2050 2051 ⊓ isMemHomF 2051 v N)) ⊓
  all 2050 (all 2051 (all 2052 ((mem 2050 w ⊓ pairIn I 2050 2051 ⊓ pairIn I 2050 2052) ⟹ eq 2051 2052))) ⊓
  all 2053 (mem 2053 N ⟹ ex 2050 (ex 2051 (ex 2054 (mem 2050 w ⊓ pairIn I 2050 2051 ⊓ mem 2054 v ⊓ pairIn 2051 2054 2053)))) ⊓
  all 2050 (all 2055 (all 2056 (all 2051 (all 2052 (all 2054 (all 2057 (all 2053
    ((mem 2050 w ⊓ isSucc 2055 2050 ⊓ pairIn F 2050 2056 ⊓ pairIn I 2050 2051 ⊓ pairIn I 2055 2052 ⊓
      mem 2054 v ⊓ pairIn 2056 2054 2057 ⊓ pairIn 2051 2054 2053) ⟹ pairIn 2052 2057 2053)))))))) ⊓
  isMemHomF jw N N ⊓
  all 2050 (all 2056 (all 2051 (all 2054 (all 2057 (all 2053 (all 2058
    ((mem 2050 w ⊓ pairIn F 2050 2056 ⊓ pairIn I 2050 2051 ⊓
      mem 2054 v ⊓ pairIn 2056 2054 2057 ⊓ pairIn 2051 2054 2053 ⊓ pairIn 2051 2057 2058) ⟹
      pairIn jw 2053 2058)))))))

def isGoodColF (f A R : ℕ) : SFormula :=
  all 2060 (mem 2060 f ⟹ ex 2061 (ex 2062 (mem 2061 A ⊓ isPair 2060 2061 2062))) ⊓
  all 2061 (all 2062 (all 2063 ((pairIn f 2061 2062 ⊓ pairIn f 2061 2063) ⟹ eq 2062 2063))) ⊓
  all 2061 (all 2064 ((mem 2061 A ⊓ mem 2064 A ⊓ pairIn R 2064 2061 ⊓ ex 2062 (pairIn f 2061 2062)) ⟹
    ex 2065 (pairIn f 2064 2065))) ⊓
  all 2061 (all 2062 ((mem 2061 A ⊓ pairIn f 2061 2062) ⟹
    all 2066 (mem 2066 2062 ⇔ ex 2064 (mem 2064 A ⊓ pairIn R 2064 2061 ⊓ pairIn f 2064 2066))))

def isWOF (A R : ℕ) : SFormula :=
  all 2070 (mem 2070 A ⟹ ∼(pairIn R 2070 2070)) ⊓
  all 2070 (all 2071 (all 2072
    ((mem 2070 A ⊓ mem 2071 A ⊓ mem 2072 A ⊓ pairIn R 2070 2071 ⊓ pairIn R 2071 2072) ⟹
      pairIn R 2070 2072))) ⊓
  all 2070 (all 2071 ((mem 2070 A ⊓ mem 2071 A ⊓ ∼(eq 2070 2071)) ⟹
    (pairIn R 2070 2071 ⊔ pairIn R 2071 2070))) ⊓
  all 2073 ((subset 2073 A ⊓ ex 2074 (mem 2074 2073)) ⟹
    ex 2075 (mem 2075 2073 ⊓ all 2076 (mem 2076 2073 ⟹ ∼(pairIn R 2076 2075))))

def isIsoOrdF (θ A R : ℕ) : SFormula :=
  isOrdF θ ⊓
  ex 2080 (isInjection 2080 A θ ⊓
    all 2081 (mem 2081 θ ⟹ ex 2082 (mem 2082 A ⊓ pairIn 2080 2082 2081)) ⊓
    all 2082 (all 2083 (all 2084 (all 2085
      ((mem 2082 A ⊓ mem 2083 A ⊓ pairIn 2080 2082 2084 ⊓ pairIn 2080 2083 2085) ⟹
        (pairIn R 2082 2083 ⇔ mem 2084 2085))))))

def isHartogsF (μ X : ℕ) : SFormula :=
  isOrdF μ ⊓ ∼(injects μ X) ⊓ all 2086 (mem 2086 μ ⟹ injects 2086 X)

def isOmegaF (w : ℕ) : SFormula :=
  isInductive w ⊓ all 2087 (isInductive 2087 ⟹ subset w 2087)

def isCritFixF (k κ κnext : ℕ) : SFormula :=
  all 2088 (mem 2088 κ ⟹ pairIn k 2088 2088) ⊓ pairIn k κ κnext

def isDiagFixF (k i v : ℕ) : SFormula :=
  all 2089 (all 2090 ((mem 2089 v ⊓ pairIn i 2089 2090) ⟹ pairIn k 2090 2090))

def isFixVAtF (f u : ℕ) : SFormula :=
  all 2091 (mem 2091 u ⟹ pairIn f 2091 2091)

def isOrdLePresF (f β : ℕ) : SFormula :=
  all 2092 (all 2093 ((mem 2092 β ⊓ pairIn f 2092 2093) ⟹ (mem 2093 β ⊓ (mem 2092 2093 ⊔ eq 2092 2093))))

def isRankPresF (f s β : ℕ) : SFormula :=
  all 2094 (all 2095 (all 2096 (all 2097
    ((mem 2094 β ⊓ pairIn s 2094 2095 ⊓ pairIn f 2094 2096 ⊓ pairIn s 2096 2097) ⟹
      pairIn f 2095 2097))))

def isPathComm0F (w H v e : ℕ) : SFormula :=
  all 2100 (all 2101 (all 2102 (all 2103 (all 2104 (all 2105 (all 2106
    ((mem 2100 w ⊓ mem 2101 v ⊓ pairIn H e 2102 ⊓ pairIn H 2100 2103 ⊓
      isIterPathF w H e 2100 2101 2104 ⊓ pairIn 2102 2101 2105 ⊓
      isIterPathF w H e 2100 2105 2106) ⟹
      pairIn 2103 2104 2106)))))))

def isRankF (s β x α : ℕ) : SFormula :=
  mem α β ⊓
  ex 2110 (pairIn s α 2110 ⊓ mem x 2110) ⊓
  all 2111 (all 2112 ((mem 2111 α ⊓ pairIn s 2111 2112) ⟹ ∼(mem x 2112)))

def isRankExactF (f s β u : ℕ) : SFormula :=
  all 2113 (all 2114 (all 2115 (all 2116
    ((mem 2113 u ⊓ pairIn f 2113 2114 ⊓ isRankF s β 2113 2115 ⊓ pairIn f 2115 2116) ⟹
      isRankF s β 2114 2116))))

def isSingPresF (f u : ℕ) : SFormula :=
  all 2117 (all 2118 (all 2119 (all 2120
    ((mem 2117 u ⊓ mem 2118 u ⊓ pairIn f 2117 2119 ⊓ pairIn f 2118 2120 ⊓
      isSingleton 2117 2118) ⟹ isSingleton 2119 2120))))

def isDblPresF (f u : ℕ) : SFormula :=
  all 2121 (all 2122 (all 2123 (all 2124 (all 2125 (all 2126
    ((mem 2121 u ⊓ mem 2122 u ⊓ mem 2123 u ⊓ pairIn f 2121 2124 ⊓ pairIn f 2122 2125 ⊓
      pairIn f 2123 2126 ⊓ isDoubleton 2121 2122 2123) ⟹ isDoubleton 2124 2125 2126))))))

def isPairPresF (f u : ℕ) : SFormula :=
  all 2127 (all 2128 (all 2129 (all 2130 (all 2131 (all 2132
    ((mem 2127 u ⊓ mem 2128 u ⊓ mem 2129 u ⊓ pairIn f 2127 2130 ⊓ pairIn f 2128 2131 ⊓
      pairIn f 2129 2132 ⊓ isPair 2127 2128 2129) ⟹ isPair 2130 2131 2132))))))

def isPairInPresF (f u : ℕ) : SFormula :=
  all 2133 (all 2134 (all 2135 (all 2136 (all 2137 (all 2138
    ((mem 2133 u ⊓ mem 2134 u ⊓ mem 2135 u ⊓ pairIn f 2133 2136 ⊓ pairIn f 2134 2137 ⊓
      pairIn f 2135 2138 ⊓ pairIn 2133 2134 2135) ⟹ pairIn 2136 2137 2138))))))

def isHasValPresF (f u : ℕ) : SFormula :=
  all 2139 (all 2140 (all 2141 (all 2142 (all 2143 (all 2144
    ((mem 2139 u ⊓ mem 2140 u ⊓ mem 2141 u ⊓ pairIn f 2139 2142 ⊓ pairIn f 2140 2143 ⊓
      pairIn f 2141 2144) ⟹
      (ex 2145 (mem 2145 2141 ⊓ pairIn 2139 2140 2145) ⇔
        ex 2146 (mem 2146 2144 ⊓ pairIn 2142 2143 2146))))))))

def isOrdPresF (f u : ℕ) : SFormula :=
  all 2147 (all 2148 ((mem 2147 u ⊓ pairIn f 2147 2148 ⊓ isOrdF 2147) ⟹ isOrdF 2148))

def isFunPresF (f u : ℕ) : SFormula :=
  all 2149 (all 2150 (all 2151 (all 2152 (all 2153 (all 2154
    ((mem 2149 u ⊓ mem 2150 u ⊓ mem 2151 u ⊓ pairIn f 2149 2152 ⊓ pairIn f 2150 2153 ⊓
      pairIn f 2151 2154 ⊓ isFunF 2149 2150 2151) ⟹ isFunF 2152 2153 2154))))))

def isInjPresF (f u : ℕ) : SFormula :=
  all 2155 (all 2156 (all 2157 (all 2158 (all 2159 (all 2160
    ((mem 2155 u ⊓ mem 2156 u ⊓ mem 2157 u ⊓ pairIn f 2155 2158 ⊓ pairIn f 2156 2159 ⊓
      pairIn f 2157 2160 ⊓ isInjection 2155 2156 2157) ⟹ isInjection 2158 2159 2160))))))

end PureFormulas

/-! #### Structural `Band` proofs -/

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

private lemma band_isIterPathF {B w H m n x y : ℕ} (hw : BandVar B w) (hH : BandVar B H)
    (hm : BandVar B m) (hn : BandVar B n) (hx : BandVar B x) (hy : BandVar B y) :
    Band B (isIterPathF w H m n x y) :=
  band_inf (band_inf (band_inf (band_mem hm hw) (band_mem hn hw))
    (band_sup (band_mem hm hn) (band_eq hm hn)))
    (band_ex (band_inf (band_inf (band_inf (band_inf
      (band_pairIn (Or.inr (by omega)) hm hx)
      (band_pairIn (Or.inr (by omega)) hn hy))
      (band_all (band_imp
        (band_inf (band_inf (band_mem (Or.inr (by omega)) hw)
          (band_sup (band_mem hm (Or.inr (by omega))) (band_eq hm (Or.inr (by omega)))))
          (band_sup (band_mem (Or.inr (by omega)) hn) (band_eq (Or.inr (by omega)) hn)))
        (band_ex (band_pairIn (Or.inr (by omega)) (Or.inr (by omega)) (Or.inr (by omega)))))))
      (band_all (band_all (band_all (band_imp
        (band_inf (band_pairIn (Or.inr (by omega)) (Or.inr (by omega)) (Or.inr (by omega)))
          (band_pairIn (Or.inr (by omega)) (Or.inr (by omega)) (Or.inr (by omega))))
        (band_eq (Or.inr (by omega)) (Or.inr (by omega))))))))
      (band_all (band_all (band_all (band_all (band_all (band_imp
        (band_inf (band_inf (band_inf (band_inf (band_inf
          (band_mem (Or.inr (by omega)) hn)
          (band_sup (band_mem hm (Or.inr (by omega))) (band_eq hm (Or.inr (by omega)))))
          (band_isSucc (Or.inr (by omega)) (Or.inr (by omega))))
          (band_pairIn hH (Or.inr (by omega)) (Or.inr (by omega))))
          (band_pairIn (Or.inr (by omega)) (Or.inr (by omega)) (Or.inr (by omega))))
          (band_pairIn (Or.inr (by omega)) (Or.inr (by omega)) (Or.inr (by omega))))
        (band_pairIn (Or.inr (by omega)) (Or.inr (by omega)) (Or.inr (by omega)))))))))))

private lemma band_simRelF {B w H m x n y : ℕ} (hw : BandVar B w) (hH : BandVar B H)
    (hm : BandVar B m) (hx : BandVar B x) (hn : BandVar B n) (hy : BandVar B y) :
    Band B (simRelF w H m x n y) :=
  band_ex (band_ex (band_inf (band_inf (band_inf (band_inf
    (band_mem (Or.inr (by omega)) hw)
    (band_sup (band_mem hm (Or.inr (by omega))) (band_eq hm (Or.inr (by omega)))))
    (band_sup (band_mem hn (Or.inr (by omega))) (band_eq hn (Or.inr (by omega)))))
    (band_isIterPathF hw hH hm (Or.inr (by omega)) hx (Or.inr (by omega))))
    (band_isIterPathF hw hH hn (Or.inr (by omega)) hy (Or.inr (by omega)))))

private lemma band_memRelF {B w H m x n y : ℕ} (hw : BandVar B w) (hH : BandVar B H)
    (hm : BandVar B m) (hx : BandVar B x) (hn : BandVar B n) (hy : BandVar B y) :
    Band B (memRelF w H m x n y) :=
  band_ex (band_ex (band_ex (band_inf (band_inf (band_inf (band_inf (band_inf
    (band_mem (Or.inr (by omega)) hw)
    (band_sup (band_mem hm (Or.inr (by omega))) (band_eq hm (Or.inr (by omega)))))
    (band_sup (band_mem hn (Or.inr (by omega))) (band_eq hn (Or.inr (by omega)))))
    (band_isIterPathF hw hH hm (Or.inr (by omega)) hx (Or.inr (by omega))))
    (band_isIterPathF hw hH hn (Or.inr (by omega)) hy (Or.inr (by omega))))
    (band_mem (Or.inr (by omega)) (Or.inr (by omega))))))

private lemma band_isIllFndAtF {B w H β e α : ℕ} (hw : BandVar B w) (hH : BandVar B H)
    (hβ : BandVar B β) (he : BandVar B e) (hα : BandVar B α) :
    Band B (isIllFndAtF w H β e α) :=
  band_ex (band_inf (band_inf
    (band_all (band_imp (band_mem (Or.inr (by omega)) (Or.inr (by omega)))
      (band_ex (band_ex (band_inf (band_inf (band_mem (Or.inr (by omega)) hw)
        (band_mem (Or.inr (by omega)) hβ))
        (band_isPair (Or.inr (by omega)) (Or.inr (by omega)) (Or.inr (by omega))))))))
    (band_pairIn (Or.inr (by omega)) he hα))
    (band_all (band_all (band_imp (band_pairIn (Or.inr (by omega)) (Or.inr (by omega)) (Or.inr (by omega)))
      (band_ex (band_ex (band_inf (band_pairIn (Or.inr (by omega)) (Or.inr (by omega)) (Or.inr (by omega)))
        (band_memRelF hw hH (Or.inr (by omega)) (Or.inr (by omega)) (Or.inr (by omega)) (Or.inr (by omega))))))))))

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
        (band_mem (Or.inr (by omega)) hA))
        (band_mem (Or.inr (by omega)) hA))
        (band_pairIn hR (Or.inr (by omega)) (Or.inr (by omega))))
        (band_pairIn hR (Or.inr (by omega)) (Or.inr (by omega))))
      (band_pairIn hR (Or.inr (by omega)) (Or.inr (by omega))))))))
    (band_all (band_all (band_imp
      (band_inf (band_inf (band_mem (Or.inr (by omega)) hA) (band_mem (Or.inr (by omega)) hA))
        (band_not (band_eq (Or.inr (by omega)) (Or.inr (by omega)))))
      (band_sup (band_pairIn hR (Or.inr (by omega)) (Or.inr (by omega)))
        (band_pairIn hR (Or.inr (by omega)) (Or.inr (by omega))))))))
    (band_all (band_imp
      (band_inf (band_subset (Or.inr (by omega)) hA)
        (band_ex (band_mem (Or.inr (by omega)) (Or.inr (by omega)))))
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

private lemma band_isHartogsF {B μ X : ℕ} (hμ : BandVar B μ) (hX : BandVar B X) :
    Band B (isHartogsF μ X) :=
  band_inf (band_inf (band_isOrdF hμ) (band_not (band_injects hμ hX)))
    (band_all (band_imp (band_mem (Or.inr (by omega)) hμ) (band_injects (Or.inr (by omega)) hX)))

private lemma band_isCritFixF {B k κ κnext : ℕ} (hk : BandVar B k) (hκ : BandVar B κ) (hκ' : BandVar B κnext) :
    Band B (isCritFixF k κ κnext) :=
  band_inf (band_all (band_imp (band_mem (Or.inr (by omega)) hκ)
    (band_pairIn hk (Or.inr (by omega)) (Or.inr (by omega)))))
    (band_pairIn hk hκ hκ')

private lemma band_isDiagFixF {B k i v : ℕ} (hk : BandVar B k) (hi : BandVar B i) (hv : BandVar B v) :
    Band B (isDiagFixF k i v) :=
  band_all (band_all (band_imp
    (band_inf (band_mem (Or.inr (by omega)) hv) (band_pairIn hi (Or.inr (by omega)) (Or.inr (by omega))))
    (band_pairIn hk (Or.inr (by omega)) (Or.inr (by omega)))))

private lemma band_isFixVAtF {B f u : ℕ} (hf : BandVar B f) (hu : BandVar B u) : Band B (isFixVAtF f u) :=
  band_all (band_imp (band_mem (Or.inr (by omega)) hu) (band_pairIn hf (Or.inr (by omega)) (Or.inr (by omega))))

private lemma band_isOrdLePresF {B f β : ℕ} (hf : BandVar B f) (hβ : BandVar B β) : Band B (isOrdLePresF f β) :=
  band_all (band_all (band_imp
    (band_inf (band_mem (Or.inr (by omega)) hβ) (band_pairIn hf (Or.inr (by omega)) (Or.inr (by omega))))
    (band_inf (band_mem (Or.inr (by omega)) hβ)
      (band_sup (band_mem (Or.inr (by omega)) (Or.inr (by omega)))
        (band_eq (Or.inr (by omega)) (Or.inr (by omega)))))))

private lemma band_isRankPresF {B f s β : ℕ} (hf : BandVar B f) (hs : BandVar B s) (hβ : BandVar B β) :
    Band B (isRankPresF f s β) :=
  band_all (band_all (band_all (band_all (band_imp
    (band_inf (band_inf (band_inf (band_mem (Or.inr (by omega)) hβ)
      (band_pairIn hs (Or.inr (by omega)) (Or.inr (by omega))))
      (band_pairIn hf (Or.inr (by omega)) (Or.inr (by omega))))
      (band_pairIn hs (Or.inr (by omega)) (Or.inr (by omega))))
    (band_pairIn hf (Or.inr (by omega)) (Or.inr (by omega)))))))

private lemma band_isPathComm0F {B w H v e : ℕ} (hw : BandVar B w) (hH : BandVar B H)
    (hv : BandVar B v) (he : BandVar B e) : Band B (isPathComm0F w H v e) :=
  band_all (band_all (band_all (band_all (band_all (band_all (band_all (band_imp
    (band_inf (band_inf (band_inf (band_inf (band_inf (band_inf
      (band_mem (Or.inr (by omega)) hw)
      (band_mem (Or.inr (by omega)) hv))
      (band_pairIn hH he (Or.inr (by omega))))
      (band_pairIn hH (Or.inr (by omega)) (Or.inr (by omega))))
      (band_isIterPathF hw hH he (Or.inr (by omega)) (Or.inr (by omega)) (Or.inr (by omega))))
      (band_pairIn (Or.inr (by omega)) (Or.inr (by omega)) (Or.inr (by omega))))
      (band_isIterPathF hw hH he (Or.inr (by omega)) (Or.inr (by omega)) (Or.inr (by omega))))
    (band_pairIn (Or.inr (by omega)) (Or.inr (by omega)) (Or.inr (by omega))))))))))

private lemma band_isLeastIllFndF {B w H β e α : ℕ} (hw : BandVar B w) (hH : BandVar B H)
    (hβ : BandVar B β) (he : BandVar B e) (hα : BandVar B α) :
    Band B (isLeastIllFndF w H β e α) :=
  band_inf (band_inf (band_mem hα hβ) (band_isIllFndAtF hw hH hβ he hα))
    (band_all (band_imp (band_mem (Or.inr (by omega)) hα)
      (band_not (band_isIllFndAtF hw hH hβ he (Or.inr (by omega))))))

private lemma band_isRankF {B s β x α : ℕ} (hs : BandVar B s) (hβ : BandVar B β)
    (hx : BandVar B x) (hα : BandVar B α) : Band B (isRankF s β x α) :=
  band_inf (band_inf (band_mem hα hβ)
    (band_ex (band_inf (band_pairIn hs hα (Or.inr (by omega))) (band_mem hx (Or.inr (by omega))))))
    (band_all (band_all (band_imp
      (band_inf (band_mem (Or.inr (by omega)) hα) (band_pairIn hs (Or.inr (by omega)) (Or.inr (by omega))))
      (band_not (band_mem hx (Or.inr (by omega)))))))

private lemma band_isRankExactF {B f s β u : ℕ} (hf : BandVar B f) (hs : BandVar B s)
    (hβ : BandVar B β) (hu : BandVar B u) : Band B (isRankExactF f s β u) :=
  band_all (band_all (band_all (band_all (band_imp
    (band_inf (band_inf (band_inf (band_mem (Or.inr (by omega)) hu)
      (band_pairIn hf (Or.inr (by omega)) (Or.inr (by omega))))
      (band_isRankF hs hβ (Or.inr (by omega)) (Or.inr (by omega))))
      (band_pairIn hf (Or.inr (by omega)) (Or.inr (by omega))))
    (band_isRankF hs hβ (Or.inr (by omega)) (Or.inr (by omega)))))))

private lemma band_isSingPresF {B f u : ℕ} (hf : BandVar B f) (hu : BandVar B u) :
    Band B (isSingPresF f u) :=
  band_all (band_all (band_all (band_all (band_imp
    (band_inf (band_inf (band_inf (band_inf (band_mem (Or.inr (by omega)) hu)
      (band_mem (Or.inr (by omega)) hu))
      (band_pairIn hf (Or.inr (by omega)) (Or.inr (by omega))))
      (band_pairIn hf (Or.inr (by omega)) (Or.inr (by omega))))
      (band_isSingleton (Or.inr (by omega)) (Or.inr (by omega))))
    (band_isSingleton (Or.inr (by omega)) (Or.inr (by omega)))))))

private lemma band_isDblPresF {B f u : ℕ} (hf : BandVar B f) (hu : BandVar B u) :
    Band B (isDblPresF f u) :=
  band_all (band_all (band_all (band_all (band_all (band_all (band_imp
    (band_inf (band_inf (band_inf (band_inf (band_inf (band_inf
      (band_mem (Or.inr (by omega)) hu) (band_mem (Or.inr (by omega)) hu))
      (band_mem (Or.inr (by omega)) hu))
      (band_pairIn hf (Or.inr (by omega)) (Or.inr (by omega))))
      (band_pairIn hf (Or.inr (by omega)) (Or.inr (by omega))))
      (band_pairIn hf (Or.inr (by omega)) (Or.inr (by omega))))
      (band_isDoubleton (Or.inr (by omega)) (Or.inr (by omega)) (Or.inr (by omega))))
    (band_isDoubleton (Or.inr (by omega)) (Or.inr (by omega)) (Or.inr (by omega)))))))))

private lemma band_isPairPresF {B f u : ℕ} (hf : BandVar B f) (hu : BandVar B u) :
    Band B (isPairPresF f u) :=
  band_all (band_all (band_all (band_all (band_all (band_all (band_imp
    (band_inf (band_inf (band_inf (band_inf (band_inf (band_inf
      (band_mem (Or.inr (by omega)) hu) (band_mem (Or.inr (by omega)) hu))
      (band_mem (Or.inr (by omega)) hu))
      (band_pairIn hf (Or.inr (by omega)) (Or.inr (by omega))))
      (band_pairIn hf (Or.inr (by omega)) (Or.inr (by omega))))
      (band_pairIn hf (Or.inr (by omega)) (Or.inr (by omega))))
      (band_isPair (Or.inr (by omega)) (Or.inr (by omega)) (Or.inr (by omega))))
    (band_isPair (Or.inr (by omega)) (Or.inr (by omega)) (Or.inr (by omega)))))))))

private lemma band_isPairInPresF {B f u : ℕ} (hf : BandVar B f) (hu : BandVar B u) :
    Band B (isPairInPresF f u) :=
  band_all (band_all (band_all (band_all (band_all (band_all (band_imp
    (band_inf (band_inf (band_inf (band_inf (band_inf (band_inf
      (band_mem (Or.inr (by omega)) hu) (band_mem (Or.inr (by omega)) hu))
      (band_mem (Or.inr (by omega)) hu))
      (band_pairIn hf (Or.inr (by omega)) (Or.inr (by omega))))
      (band_pairIn hf (Or.inr (by omega)) (Or.inr (by omega))))
      (band_pairIn hf (Or.inr (by omega)) (Or.inr (by omega))))
      (band_pairIn (Or.inr (by omega)) (Or.inr (by omega)) (Or.inr (by omega))))
    (band_pairIn (Or.inr (by omega)) (Or.inr (by omega)) (Or.inr (by omega)))))))))

private lemma band_isHasValPresF {B f u : ℕ} (hf : BandVar B f) (hu : BandVar B u) :
    Band B (isHasValPresF f u) :=
  band_all (band_all (band_all (band_all (band_all (band_all (band_imp
    (band_inf (band_inf (band_inf (band_inf (band_inf
      (band_mem (Or.inr (by omega)) hu) (band_mem (Or.inr (by omega)) hu))
      (band_mem (Or.inr (by omega)) hu))
      (band_pairIn hf (Or.inr (by omega)) (Or.inr (by omega))))
      (band_pairIn hf (Or.inr (by omega)) (Or.inr (by omega))))
      (band_pairIn hf (Or.inr (by omega)) (Or.inr (by omega))))
    (band_iff
      (band_ex (band_inf (band_mem (Or.inr (by omega)) (Or.inr (by omega)))
        (band_pairIn (Or.inr (by omega)) (Or.inr (by omega)) (Or.inr (by omega)))))
      (band_ex (band_inf (band_mem (Or.inr (by omega)) (Or.inr (by omega)))
        (band_pairIn (Or.inr (by omega)) (Or.inr (by omega)) (Or.inr (by omega))))))))))))

private lemma band_isOrdPresF {B f u : ℕ} (hf : BandVar B f) (hu : BandVar B u) :
    Band B (isOrdPresF f u) :=
  band_all (band_all (band_imp
    (band_inf (band_inf (band_mem (Or.inr (by omega)) hu)
      (band_pairIn hf (Or.inr (by omega)) (Or.inr (by omega))))
      (band_isOrdF (Or.inr (by omega))))
    (band_isOrdF (Or.inr (by omega)))))

private lemma band_isFunPresF {B f u : ℕ} (hf : BandVar B f) (hu : BandVar B u) :
    Band B (isFunPresF f u) :=
  band_all (band_all (band_all (band_all (band_all (band_all (band_imp
    (band_inf (band_inf (band_inf (band_inf (band_inf (band_inf
      (band_mem (Or.inr (by omega)) hu) (band_mem (Or.inr (by omega)) hu))
      (band_mem (Or.inr (by omega)) hu))
      (band_pairIn hf (Or.inr (by omega)) (Or.inr (by omega))))
      (band_pairIn hf (Or.inr (by omega)) (Or.inr (by omega))))
      (band_pairIn hf (Or.inr (by omega)) (Or.inr (by omega))))
      (band_isFunF (Or.inr (by omega)) (Or.inr (by omega)) (Or.inr (by omega))))
    (band_isFunF (Or.inr (by omega)) (Or.inr (by omega)) (Or.inr (by omega)))))))))

private lemma band_isInjPresF {B f u : ℕ} (hf : BandVar B f) (hu : BandVar B u) :
    Band B (isInjPresF f u) :=
  band_all (band_all (band_all (band_all (band_all (band_all (band_imp
    (band_inf (band_inf (band_inf (band_inf (band_inf (band_inf
      (band_mem (Or.inr (by omega)) hu) (band_mem (Or.inr (by omega)) hu))
      (band_mem (Or.inr (by omega)) hu))
      (band_pairIn hf (Or.inr (by omega)) (Or.inr (by omega))))
      (band_pairIn hf (Or.inr (by omega)) (Or.inr (by omega))))
      (band_pairIn hf (Or.inr (by omega)) (Or.inr (by omega))))
      (band_isInjection (Or.inr (by omega)) (Or.inr (by omega)) (Or.inr (by omega))))
    (band_isInjection (Or.inr (by omega)) (Or.inr (by omega)) (Or.inr (by omega)))))))))

/-! #### Semantic helper predicates & realization lemmas -/

section Realization

variable {M : Type u} [setLangJ.Structure M]
local instance : ContinuumHypothesis.setLang.Structure M := incl.reduct M

def IsIterPathZ (w H m n x y : M) : Prop :=
  MemZ m w ∧ MemZ n w ∧ (MemZ m n ∨ m = n) ∧
  ∃ p : M,
    PairInZ p m x ∧ PairInZ p n y ∧
    (∀ k : M, MemZ k w → (MemZ m k ∨ m = k) → (MemZ k n ∨ k = n) → ∃ a : M, PairInZ p k a) ∧
    (∀ k a₁ a₂ : M, PairInZ p k a₁ → PairInZ p k a₂ → a₁ = a₂) ∧
    (∀ k sk hk a b : M, MemZ k n → (MemZ m k ∨ m = k) → IsSuccZ sk k →
      PairInZ H k hk → PairInZ p k a → PairInZ p sk b → PairInZ hk a b)

def SimRelZ (w H m x n y : M) : Prop :=
  ∃ k z : M, MemZ k w ∧ (MemZ m k ∨ m = k) ∧ (MemZ n k ∨ n = k) ∧
    IsIterPathZ w H m k x z ∧ IsIterPathZ w H n k y z

def MemRelZ (w H m x n y : M) : Prop :=
  ∃ k z₁ z₂ : M, MemZ k w ∧ (MemZ m k ∨ m = k) ∧ (MemZ n k ∨ n = k) ∧
    IsIterPathZ w H m k x z₁ ∧ IsIterPathZ w H n k y z₂ ∧ MemZ z₁ z₂

def IsIllFndAtZ (w H β e α : M) : Prop :=
  ∃ S : M,
    (∀ q : M, MemZ q S → ∃ m ξ : M, MemZ m w ∧ MemZ ξ β ∧ IsPairZ q m ξ) ∧
    PairInZ S e α ∧
    ∀ m ξ : M, PairInZ S m ξ → ∃ n η : M, PairInZ S n η ∧ MemRelZ w H n η m ξ

def IsLeastIllFndZ (w H β e α : M) : Prop :=
  MemZ α β ∧ IsIllFndAtZ w H β e α ∧ ∀ γ : M, MemZ γ α → ¬ IsIllFndAtZ w H β e γ

def IsGoodCol (f A R : M) : Prop :=
  (∀ p : M, MemZ p f → ∃ x v : M, MemZ x A ∧ IsPairZ p x v) ∧
  (∀ x v₁ v₂ : M, PairInZ f x v₁ → PairInZ f x v₂ → v₁ = v₂) ∧
  (∀ x y : M, MemZ x A → MemZ y A → PairInZ R y x → (∃ v : M, PairInZ f x v) → ∃ u : M, PairInZ f y u) ∧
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

def IsWFRel (A R : M) : Prop :=
  (∀ x : M, MemZ x A → ¬ PairInZ R x x) ∧
  ∀ X : M, SubZ X A → (∃ x : M, MemZ x X) → ∃ m : M, MemZ m X ∧ ∀ y : M, MemZ y X → ¬ PairInZ R y m

def IsRankZ (s β x α : M) : Prop :=
  MemZ α β ∧
  (∃ u : M, PairInZ s α u ∧ MemZ x u) ∧
  ∀ γ u : M, MemZ γ α → PairInZ s γ u → ¬ MemZ x u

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

private lemma r_isIterPathF (v : ℕ → M) {w H m n x y : ℕ}
    (hw : w < 1000 ∨ 2036 ≤ w) (hH : H < 1000 ∨ 2036 ≤ H)
    (hm : m < 1000 ∨ 2036 ≤ m) (hn : n < 1000 ∨ 2036 ≤ n)
    (hx : x < 1000 ∨ 2036 ≤ x) (hy : y < 1000 ∨ 2036 ≤ y) :
    Formula.Realize (isIterPathF w H m n x y) v ↔
      IsIterPathZ (v w) (v H) (v m) (v n) (v x) (v y) := by
  simp only [isIterPathF, IsIterPathZ, Formula.realize_inf, Formula.realize_sup, Formula.realize_imp,
    realize_ex, realize_all, realize_mem, realize_eq,
    r_pairIn (f := 2030) (a := m) (b := x) _ (by omega) ⟨by omega, by omega, by omega, by omega⟩ ⟨by omega, by omega, by omega⟩,
    r_pairIn (f := 2030) (a := n) (b := y) _ (by omega) ⟨by omega, by omega, by omega, by omega⟩ ⟨by omega, by omega, by omega⟩,
    r_pairIn (f := 2030) (a := 2031) (b := 2032) _ (by omega) ⟨by omega, by omega, by omega, by omega⟩ ⟨by omega, by omega, by omega⟩,
    r_pairIn (f := 2030) (a := 2031) (b := 2033) _ (by omega) ⟨by omega, by omega, by omega, by omega⟩ ⟨by omega, by omega, by omega⟩,
    r_pairIn (f := H) (a := 2031) (b := 2035) _ (by omega) ⟨by omega, by omega, by omega, by omega⟩ ⟨by omega, by omega, by omega⟩,
    r_pairIn (f := 2030) (a := 2034) (b := 2033) _ (by omega) ⟨by omega, by omega, by omega, by omega⟩ ⟨by omega, by omega, by omega⟩,
    r_pairIn (f := 2035) (a := 2032) (b := 2033) _ (by omega) ⟨by omega, by omega, by omega, by omega⟩ ⟨by omega, by omega, by omega⟩,
    r_isSucc (s := 2034) (z := 2031) _ (by omega) (by omega)]
  simp only [Function.update_self,
    Function.update_of_ne (by omega : (2030 : ℕ) ≠ 2031),
    Function.update_of_ne (by omega : (2030 : ℕ) ≠ 2032),
    Function.update_of_ne (by omega : (2030 : ℕ) ≠ 2033),
    Function.update_of_ne (by omega : (2030 : ℕ) ≠ 2034),
    Function.update_of_ne (by omega : (2030 : ℕ) ≠ 2035),
    Function.update_of_ne (by omega : (2031 : ℕ) ≠ 2032),
    Function.update_of_ne (by omega : (2031 : ℕ) ≠ 2033),
    Function.update_of_ne (by omega : (2031 : ℕ) ≠ 2034),
    Function.update_of_ne (by omega : (2031 : ℕ) ≠ 2035),
    Function.update_of_ne (by omega : (2032 : ℕ) ≠ 2033),
    Function.update_of_ne (by omega : (2034 : ℕ) ≠ 2032),
    Function.update_of_ne (by omega : (2034 : ℕ) ≠ 2033),
    Function.update_of_ne (by omega : (2034 : ℕ) ≠ 2035),
    Function.update_of_ne (by omega : (2035 : ℕ) ≠ 2032),
    Function.update_of_ne (by omega : (2035 : ℕ) ≠ 2033),
    Function.update_of_ne (by omega : w ≠ 2030),
    Function.update_of_ne (by omega : w ≠ 2031),
    Function.update_of_ne (by omega : H ≠ 2030),
    Function.update_of_ne (by omega : H ≠ 2031),
    Function.update_of_ne (by omega : H ≠ 2032),
    Function.update_of_ne (by omega : H ≠ 2033),
    Function.update_of_ne (by omega : H ≠ 2034),
    Function.update_of_ne (by omega : H ≠ 2035),
    Function.update_of_ne (by omega : m ≠ 2030),
    Function.update_of_ne (by omega : m ≠ 2031),
    Function.update_of_ne (by omega : m ≠ 2032),
    Function.update_of_ne (by omega : m ≠ 2033),
    Function.update_of_ne (by omega : m ≠ 2034),
    Function.update_of_ne (by omega : m ≠ 2035),
    Function.update_of_ne (by omega : n ≠ 2030),
    Function.update_of_ne (by omega : n ≠ 2031),
    Function.update_of_ne (by omega : n ≠ 2032),
    Function.update_of_ne (by omega : n ≠ 2033),
    Function.update_of_ne (by omega : n ≠ 2034),
    Function.update_of_ne (by omega : n ≠ 2035),
    Function.update_of_ne (by omega : x ≠ 2030),
    Function.update_of_ne (by omega : y ≠ 2030)]
  simp [and_assoc]

private lemma r_simRelF (v : ℕ → M) {w H m x n y : ℕ}
    (hw : w < 1000 ∨ 2038 ≤ w) (hH : H < 1000 ∨ 2038 ≤ H)
    (hm : m < 1000 ∨ 2038 ≤ m) (hx : x < 1000 ∨ 2038 ≤ x)
    (hn : n < 1000 ∨ 2038 ≤ n) (hy : y < 1000 ∨ 2038 ≤ y) :
    Formula.Realize (simRelF w H m x n y) v ↔ SimRelZ (v w) (v H) (v m) (v x) (v n) (v y) := by
  simp only [simRelF, SimRelZ, realize_ex, Formula.realize_inf, Formula.realize_sup,
    realize_mem, realize_eq,
    r_isIterPathF (w := w) (H := H) (m := m) (n := 2036) (x := x) (y := 2037) _
      (by omega) (by omega) (by omega) (Or.inr (by omega)) (by omega) (Or.inr (by omega)),
    r_isIterPathF (w := w) (H := H) (m := n) (n := 2036) (x := y) (y := 2037) _
      (by omega) (by omega) (by omega) (Or.inr (by omega)) (by omega) (Or.inr (by omega))]
  simp only [Function.update_self,
    Function.update_of_ne (by omega : (2036 : ℕ) ≠ 2037),
    Function.update_of_ne (by omega : w ≠ 2036),
    Function.update_of_ne (by omega : w ≠ 2037),
    Function.update_of_ne (by omega : H ≠ 2036),
    Function.update_of_ne (by omega : H ≠ 2037),
    Function.update_of_ne (by omega : m ≠ 2036),
    Function.update_of_ne (by omega : m ≠ 2037),
    Function.update_of_ne (by omega : x ≠ 2036),
    Function.update_of_ne (by omega : x ≠ 2037),
    Function.update_of_ne (by omega : n ≠ 2036),
    Function.update_of_ne (by omega : n ≠ 2037),
    Function.update_of_ne (by omega : y ≠ 2036),
    Function.update_of_ne (by omega : y ≠ 2037)]
  simp [and_assoc]

private lemma r_memRelF (v : ℕ → M) {w H m x n y : ℕ}
    (hw : w < 1000 ∨ 2041 ≤ w) (hH : H < 1000 ∨ 2041 ≤ H)
    (hm : m < 1000 ∨ 2041 ≤ m) (hx : x < 1000 ∨ 2041 ≤ x)
    (hn : n < 1000 ∨ 2041 ≤ n) (hy : y < 1000 ∨ 2041 ≤ y) :
    Formula.Realize (memRelF w H m x n y) v ↔ MemRelZ (v w) (v H) (v m) (v x) (v n) (v y) := by
  simp only [memRelF, MemRelZ, realize_ex, Formula.realize_inf, Formula.realize_sup,
    realize_mem, realize_eq,
    r_isIterPathF (w := w) (H := H) (m := m) (n := 2038) (x := x) (y := 2039) _
      (by omega) (by omega) (by omega) (Or.inr (by omega)) (by omega) (Or.inr (by omega)),
    r_isIterPathF (w := w) (H := H) (m := n) (n := 2038) (x := y) (y := 2040) _
      (by omega) (by omega) (by omega) (Or.inr (by omega)) (by omega) (Or.inr (by omega))]
  simp only [Function.update_self,
    Function.update_of_ne (by omega : (2038 : ℕ) ≠ 2039),
    Function.update_of_ne (by omega : (2038 : ℕ) ≠ 2040),
    Function.update_of_ne (by omega : (2039 : ℕ) ≠ 2040),
    Function.update_of_ne (by omega : w ≠ 2038),
    Function.update_of_ne (by omega : w ≠ 2039),
    Function.update_of_ne (by omega : w ≠ 2040),
    Function.update_of_ne (by omega : H ≠ 2038),
    Function.update_of_ne (by omega : H ≠ 2039),
    Function.update_of_ne (by omega : H ≠ 2040),
    Function.update_of_ne (by omega : m ≠ 2038),
    Function.update_of_ne (by omega : m ≠ 2039),
    Function.update_of_ne (by omega : m ≠ 2040),
    Function.update_of_ne (by omega : x ≠ 2038),
    Function.update_of_ne (by omega : x ≠ 2039),
    Function.update_of_ne (by omega : x ≠ 2040),
    Function.update_of_ne (by omega : n ≠ 2038),
    Function.update_of_ne (by omega : n ≠ 2039),
    Function.update_of_ne (by omega : n ≠ 2040),
    Function.update_of_ne (by omega : y ≠ 2038),
    Function.update_of_ne (by omega : y ≠ 2039),
    Function.update_of_ne (by omega : y ≠ 2040)]
  simp [and_assoc]

private lemma r_isIllFndAtF (v : ℕ → M) {w H β e α : ℕ}
    (hw : w < 1000 ∨ 2047 ≤ w) (hH : H < 1000 ∨ 2047 ≤ H)
    (hβ : β < 1000 ∨ 2047 ≤ β) (he : e < 1000 ∨ 2047 ≤ e) (hα : α < 1000 ∨ 2047 ≤ α) :
    Formula.Realize (isIllFndAtF w H β e α) v ↔ IsIllFndAtZ (v w) (v H) (v β) (v e) (v α) := by
  simp only [isIllFndAtF, IsIllFndAtZ, realize_ex, realize_all, Formula.realize_inf,
    Formula.realize_imp, realize_mem,
    r_isPair (z := 2042) (a := 2043) (b := 2044) _ (by omega) ⟨by omega, by omega, by omega⟩ ⟨by omega, by omega⟩,
    r_pairIn (f := 2041) (a := e) (b := α) _ (by omega) ⟨by omega, by omega, by omega, by omega⟩ ⟨by omega, by omega, by omega⟩,
    r_pairIn (f := 2041) (a := 2043) (b := 2044) _ (by omega) ⟨by omega, by omega, by omega, by omega⟩ ⟨by omega, by omega, by omega⟩,
    r_pairIn (f := 2041) (a := 2045) (b := 2046) _ (by omega) ⟨by omega, by omega, by omega, by omega⟩ ⟨by omega, by omega, by omega⟩,
    r_memRelF (w := w) (H := H) (m := 2045) (x := 2046) (n := 2043) (y := 2044) _
      (by omega) (by omega) (Or.inr (by omega)) (Or.inr (by omega)) (Or.inr (by omega)) (Or.inr (by omega))]
  simp only [Function.update_self,
    Function.update_of_ne (by omega : (2041 : ℕ) ≠ 2042),
    Function.update_of_ne (by omega : (2041 : ℕ) ≠ 2043),
    Function.update_of_ne (by omega : (2041 : ℕ) ≠ 2044),
    Function.update_of_ne (by omega : (2041 : ℕ) ≠ 2045),
    Function.update_of_ne (by omega : (2041 : ℕ) ≠ 2046),
    Function.update_of_ne (by omega : (2042 : ℕ) ≠ 2043),
    Function.update_of_ne (by omega : (2042 : ℕ) ≠ 2044),
    Function.update_of_ne (by omega : (2043 : ℕ) ≠ 2044),
    Function.update_of_ne (by omega : (2043 : ℕ) ≠ 2045),
    Function.update_of_ne (by omega : (2043 : ℕ) ≠ 2046),
    Function.update_of_ne (by omega : (2044 : ℕ) ≠ 2045),
    Function.update_of_ne (by omega : (2044 : ℕ) ≠ 2046),
    Function.update_of_ne (by omega : (2045 : ℕ) ≠ 2046),
    Function.update_of_ne (by omega : w ≠ 2041),
    Function.update_of_ne (by omega : w ≠ 2042),
    Function.update_of_ne (by omega : w ≠ 2043),
    Function.update_of_ne (by omega : w ≠ 2044),
    Function.update_of_ne (by omega : w ≠ 2045),
    Function.update_of_ne (by omega : w ≠ 2046),
    Function.update_of_ne (by omega : H ≠ 2041),
    Function.update_of_ne (by omega : H ≠ 2043),
    Function.update_of_ne (by omega : H ≠ 2044),
    Function.update_of_ne (by omega : H ≠ 2045),
    Function.update_of_ne (by omega : H ≠ 2046),
    Function.update_of_ne (by omega : β ≠ 2041),
    Function.update_of_ne (by omega : β ≠ 2042),
    Function.update_of_ne (by omega : β ≠ 2043),
    Function.update_of_ne (by omega : β ≠ 2044),
    Function.update_of_ne (by omega : e ≠ 2041),
    Function.update_of_ne (by omega : α ≠ 2041)]
  simp [and_assoc]

private lemma r_isLeastIllFndF (v : ℕ → M) {w H β e α : ℕ}
    (hw : w < 1000 ∨ 2048 ≤ w) (hH : H < 1000 ∨ 2048 ≤ H)
    (hβ : β < 1000 ∨ 2048 ≤ β) (he : e < 1000 ∨ 2048 ≤ e) (hα : α < 1000 ∨ 2048 ≤ α) :
    Formula.Realize (isLeastIllFndF w H β e α) v ↔ IsLeastIllFndZ (v w) (v H) (v β) (v e) (v α) := by
  simp only [isLeastIllFndF, IsLeastIllFndZ, Formula.realize_inf, realize_all, Formula.realize_imp,
    Formula.realize_not, realize_mem,
    r_isIllFndAtF (w := w) (H := H) (β := β) (e := e) (α := α) _ (by omega) (by omega) (by omega) (by omega) (by omega),
    r_isIllFndAtF (w := w) (H := H) (β := β) (e := e) (α := 2047) _ (by omega) (by omega) (by omega) (by omega) (Or.inr (by omega))]
  simp only [Function.update_self,
    Function.update_of_ne (by omega : w ≠ 2047),
    Function.update_of_ne (by omega : H ≠ 2047),
    Function.update_of_ne (by omega : β ≠ 2047),
    Function.update_of_ne (by omega : e ≠ 2047),
    Function.update_of_ne (by omega : α ≠ 2047)]
  simp [and_assoc]

private lemma r_isOmegaIterateF (v : ℕ → M) {w F u N I jw : ℕ}
    (hw : w < 1000 ∨ 2059 ≤ w) (hF : F < 1000 ∨ 2059 ≤ F) (hu : u < 1000 ∨ 2059 ≤ u)
    (hN : N < 1000 ∨ 2059 ≤ N) (hI : I < 1000 ∨ 2059 ≤ I) (hjw : jw < 1000 ∨ 2059 ≤ jw) :
    Formula.Realize (isOmegaIterateF w F u N I jw) v ↔
      IsOmegaIterateZ (v w) (v F) (v u) (v N) (v I) (v jw) := by
  simp only [isOmegaIterateF, IsOmegaIterateZ, Formula.realize_inf, realize_all, realize_ex,
    Formula.realize_imp, realize_mem, realize_eq,
    r_isTransF (t := N) _ (by omega),
    r_isMemHomF (h := 2051) (A := u) (B := N) _ (Or.inr (by omega)) (by omega) (by omega),
    r_isMemHomF (h := jw) (A := N) (B := N) _ (by omega) (by omega) (by omega),
    r_isSucc (s := 2055) (z := 2050) _ (by omega) (by omega),
    r_pairIn (f := I) (a := 2050) (b := 2051) _ (by omega) ⟨by omega, by omega, by omega, by omega⟩ ⟨by omega, by omega, by omega⟩,
    r_pairIn (f := I) (a := 2050) (b := 2052) _ (by omega) ⟨by omega, by omega, by omega, by omega⟩ ⟨by omega, by omega, by omega⟩,
    r_pairIn (f := I) (a := 2055) (b := 2052) _ (by omega) ⟨by omega, by omega, by omega, by omega⟩ ⟨by omega, by omega, by omega⟩,
    r_pairIn (f := F) (a := 2050) (b := 2056) _ (by omega) ⟨by omega, by omega, by omega, by omega⟩ ⟨by omega, by omega, by omega⟩,
    r_pairIn (f := 2051) (a := 2054) (b := 2053) _ (by omega) ⟨by omega, by omega, by omega, by omega⟩ ⟨by omega, by omega, by omega⟩,
    r_pairIn (f := 2056) (a := 2054) (b := 2057) _ (by omega) ⟨by omega, by omega, by omega, by omega⟩ ⟨by omega, by omega, by omega⟩,
    r_pairIn (f := 2052) (a := 2057) (b := 2053) _ (by omega) ⟨by omega, by omega, by omega, by omega⟩ ⟨by omega, by omega, by omega⟩,
    r_pairIn (f := 2051) (a := 2057) (b := 2058) _ (by omega) ⟨by omega, by omega, by omega, by omega⟩ ⟨by omega, by omega, by omega⟩,
    r_pairIn (f := jw) (a := 2053) (b := 2058) _ (by omega) ⟨by omega, by omega, by omega, by omega⟩ ⟨by omega, by omega, by omega⟩]
  simp only [Function.update_self,
    Function.update_of_ne (by omega : (2050 : ℕ) ≠ 2051),
    Function.update_of_ne (by omega : (2050 : ℕ) ≠ 2052),
    Function.update_of_ne (by omega : (2050 : ℕ) ≠ 2053),
    Function.update_of_ne (by omega : (2050 : ℕ) ≠ 2054),
    Function.update_of_ne (by omega : (2050 : ℕ) ≠ 2055),
    Function.update_of_ne (by omega : (2050 : ℕ) ≠ 2056),
    Function.update_of_ne (by omega : (2050 : ℕ) ≠ 2057),
    Function.update_of_ne (by omega : (2050 : ℕ) ≠ 2058),
    Function.update_of_ne (by omega : (2051 : ℕ) ≠ 2052),
    Function.update_of_ne (by omega : (2051 : ℕ) ≠ 2053),
    Function.update_of_ne (by omega : (2051 : ℕ) ≠ 2054),
    Function.update_of_ne (by omega : (2051 : ℕ) ≠ 2057),
    Function.update_of_ne (by omega : (2051 : ℕ) ≠ 2058),
    Function.update_of_ne (by omega : (2052 : ℕ) ≠ 2053),
    Function.update_of_ne (by omega : (2052 : ℕ) ≠ 2054),
    Function.update_of_ne (by omega : (2052 : ℕ) ≠ 2057),
    Function.update_of_ne (by omega : (2053 : ℕ) ≠ 2054),
    Function.update_of_ne (by omega : (2053 : ℕ) ≠ 2058),
    Function.update_of_ne (by omega : (2054 : ℕ) ≠ 2058),
    Function.update_of_ne (by omega : (2055 : ℕ) ≠ 2051),
    Function.update_of_ne (by omega : (2055 : ℕ) ≠ 2052),
    Function.update_of_ne (by omega : (2055 : ℕ) ≠ 2053),
    Function.update_of_ne (by omega : (2055 : ℕ) ≠ 2054),
    Function.update_of_ne (by omega : (2055 : ℕ) ≠ 2056),
    Function.update_of_ne (by omega : (2055 : ℕ) ≠ 2057),
    Function.update_of_ne (by omega : (2056 : ℕ) ≠ 2051),
    Function.update_of_ne (by omega : (2056 : ℕ) ≠ 2052),
    Function.update_of_ne (by omega : (2056 : ℕ) ≠ 2053),
    Function.update_of_ne (by omega : (2056 : ℕ) ≠ 2054),
    Function.update_of_ne (by omega : (2056 : ℕ) ≠ 2057),
    Function.update_of_ne (by omega : (2056 : ℕ) ≠ 2058),
    Function.update_of_ne (by omega : (2057 : ℕ) ≠ 2058),
    Function.update_of_ne (by omega : w ≠ 2050),
    Function.update_of_ne (by omega : w ≠ 2051),
    Function.update_of_ne (by omega : w ≠ 2052),
    Function.update_of_ne (by omega : w ≠ 2053),
    Function.update_of_ne (by omega : w ≠ 2054),
    Function.update_of_ne (by omega : w ≠ 2055),
    Function.update_of_ne (by omega : w ≠ 2056),
    Function.update_of_ne (by omega : w ≠ 2057),
    Function.update_of_ne (by omega : w ≠ 2058),
    Function.update_of_ne (by omega : F ≠ 2050),
    Function.update_of_ne (by omega : F ≠ 2051),
    Function.update_of_ne (by omega : F ≠ 2052),
    Function.update_of_ne (by omega : F ≠ 2053),
    Function.update_of_ne (by omega : F ≠ 2054),
    Function.update_of_ne (by omega : F ≠ 2055),
    Function.update_of_ne (by omega : F ≠ 2056),
    Function.update_of_ne (by omega : F ≠ 2057),
    Function.update_of_ne (by omega : F ≠ 2058),
    Function.update_of_ne (by omega : u ≠ 2050),
    Function.update_of_ne (by omega : u ≠ 2051),
    Function.update_of_ne (by omega : u ≠ 2052),
    Function.update_of_ne (by omega : u ≠ 2053),
    Function.update_of_ne (by omega : u ≠ 2054),
    Function.update_of_ne (by omega : u ≠ 2055),
    Function.update_of_ne (by omega : u ≠ 2056),
    Function.update_of_ne (by omega : u ≠ 2057),
    Function.update_of_ne (by omega : u ≠ 2058),
    Function.update_of_ne (by omega : N ≠ 2050),
    Function.update_of_ne (by omega : N ≠ 2051),
    Function.update_of_ne (by omega : N ≠ 2053),
    Function.update_of_ne (by omega : I ≠ 2050),
    Function.update_of_ne (by omega : I ≠ 2051),
    Function.update_of_ne (by omega : I ≠ 2052),
    Function.update_of_ne (by omega : I ≠ 2053),
    Function.update_of_ne (by omega : I ≠ 2054),
    Function.update_of_ne (by omega : I ≠ 2055),
    Function.update_of_ne (by omega : I ≠ 2056),
    Function.update_of_ne (by omega : I ≠ 2057),
    Function.update_of_ne (by omega : I ≠ 2058),
    Function.update_of_ne (by omega : jw ≠ 2050),
    Function.update_of_ne (by omega : jw ≠ 2051),
    Function.update_of_ne (by omega : jw ≠ 2053),
    Function.update_of_ne (by omega : jw ≠ 2054),
    Function.update_of_ne (by omega : jw ≠ 2056),
    Function.update_of_ne (by omega : jw ≠ 2057),
    Function.update_of_ne (by omega : jw ≠ 2058)]
  simp [and_assoc]

private lemma r_isGoodColF (v : ℕ → M) {f A R : ℕ}
    (hf : f < 1000 ∨ 2067 ≤ f) (hA : A < 1000 ∨ 2067 ≤ A) (hR : R < 1000 ∨ 2067 ≤ R) :
    Formula.Realize (isGoodColF f A R) v ↔ IsGoodCol (v f) (v A) (v R) := by
  simp only [isGoodColF, IsGoodCol, Formula.realize_inf, realize_all, realize_ex,
    Formula.realize_imp, Formula.realize_iff, realize_mem, realize_eq,
    r_isPair (z := 2060) (a := 2061) (b := 2062) _ (by omega) ⟨by omega, by omega, by omega⟩ ⟨by omega, by omega⟩,
    r_pairIn (f := f) (a := 2061) (b := 2062) _ (by omega) ⟨by omega, by omega, by omega, by omega⟩ ⟨by omega, by omega, by omega⟩,
    r_pairIn (f := f) (a := 2061) (b := 2063) _ (by omega) ⟨by omega, by omega, by omega, by omega⟩ ⟨by omega, by omega, by omega⟩,
    r_pairIn (f := R) (a := 2064) (b := 2061) _ (by omega) ⟨by omega, by omega, by omega, by omega⟩ ⟨by omega, by omega, by omega⟩,
    r_pairIn (f := f) (a := 2064) (b := 2065) _ (by omega) ⟨by omega, by omega, by omega, by omega⟩ ⟨by omega, by omega, by omega⟩,
    r_pairIn (f := f) (a := 2064) (b := 2066) _ (by omega) ⟨by omega, by omega, by omega, by omega⟩ ⟨by omega, by omega, by omega⟩]
  simp only [Function.update_self,
    Function.update_of_ne (by omega : (2060 : ℕ) ≠ 2061),
    Function.update_of_ne (by omega : (2060 : ℕ) ≠ 2062),
    Function.update_of_ne (by omega : (2061 : ℕ) ≠ 2062),
    Function.update_of_ne (by omega : (2061 : ℕ) ≠ 2063),
    Function.update_of_ne (by omega : (2061 : ℕ) ≠ 2064),
    Function.update_of_ne (by omega : (2061 : ℕ) ≠ 2066),
    Function.update_of_ne (by omega : (2062 : ℕ) ≠ 2063),
    Function.update_of_ne (by omega : (2062 : ℕ) ≠ 2066),
    Function.update_of_ne (by omega : (2064 : ℕ) ≠ 2065),
    Function.update_of_ne (by omega : f ≠ 2060),
    Function.update_of_ne (by omega : f ≠ 2061),
    Function.update_of_ne (by omega : f ≠ 2062),
    Function.update_of_ne (by omega : f ≠ 2063),
    Function.update_of_ne (by omega : f ≠ 2064),
    Function.update_of_ne (by omega : f ≠ 2065),
    Function.update_of_ne (by omega : f ≠ 2066),
    Function.update_of_ne (by omega : A ≠ 2060),
    Function.update_of_ne (by omega : A ≠ 2061),
    Function.update_of_ne (by omega : A ≠ 2062),
    Function.update_of_ne (by omega : A ≠ 2064),
    Function.update_of_ne (by omega : A ≠ 2066),
    Function.update_of_ne (by omega : R ≠ 2061),
    Function.update_of_ne (by omega : R ≠ 2062),
    Function.update_of_ne (by omega : R ≠ 2064),
    Function.update_of_ne (by omega : R ≠ 2066)]
  simp [and_assoc]

private lemma r_isWOF (v : ℕ → M) {A R : ℕ}
    (hA : A < 1000 ∨ 2077 ≤ A) (hR : R < 1000 ∨ 2077 ≤ R) :
    Formula.Realize (isWOF A R) v ↔ IsWO (v A) (v R) := by
  simp only [isWOF, IsWO, Formula.realize_inf, realize_all, realize_ex, Formula.realize_imp,
    Formula.realize_not, Formula.realize_sup, realize_mem, realize_eq,
    r_subset (x := 2073) (y := A) _ (by omega) (by omega),
    r_pairIn (f := R) (a := 2070) (b := 2070) _ (by omega) ⟨by omega, by omega, by omega, by omega⟩ ⟨by omega, by omega, by omega⟩,
    r_pairIn (f := R) (a := 2070) (b := 2071) _ (by omega) ⟨by omega, by omega, by omega, by omega⟩ ⟨by omega, by omega, by omega⟩,
    r_pairIn (f := R) (a := 2071) (b := 2070) _ (by omega) ⟨by omega, by omega, by omega, by omega⟩ ⟨by omega, by omega, by omega⟩,
    r_pairIn (f := R) (a := 2071) (b := 2072) _ (by omega) ⟨by omega, by omega, by omega, by omega⟩ ⟨by omega, by omega, by omega⟩,
    r_pairIn (f := R) (a := 2070) (b := 2072) _ (by omega) ⟨by omega, by omega, by omega, by omega⟩ ⟨by omega, by omega, by omega⟩,
    r_pairIn (f := R) (a := 2076) (b := 2075) _ (by omega) ⟨by omega, by omega, by omega, by omega⟩ ⟨by omega, by omega, by omega⟩]
  simp only [Function.update_self,
    Function.update_of_ne (by omega : (2070 : ℕ) ≠ 2071),
    Function.update_of_ne (by omega : (2070 : ℕ) ≠ 2072),
    Function.update_of_ne (by omega : (2071 : ℕ) ≠ 2072),
    Function.update_of_ne (by omega : (2073 : ℕ) ≠ 2074),
    Function.update_of_ne (by omega : (2073 : ℕ) ≠ 2075),
    Function.update_of_ne (by omega : (2073 : ℕ) ≠ 2076),
    Function.update_of_ne (by omega : (2075 : ℕ) ≠ 2076),
    Function.update_of_ne (by omega : A ≠ 2070),
    Function.update_of_ne (by omega : A ≠ 2071),
    Function.update_of_ne (by omega : A ≠ 2072),
    Function.update_of_ne (by omega : A ≠ 2073),
    Function.update_of_ne (by omega : R ≠ 2070),
    Function.update_of_ne (by omega : R ≠ 2071),
    Function.update_of_ne (by omega : R ≠ 2072),
    Function.update_of_ne (by omega : R ≠ 2073),
    Function.update_of_ne (by omega : R ≠ 2075),
    Function.update_of_ne (by omega : R ≠ 2076)]
  simp [and_assoc]

private lemma r_isIsoOrdF (v : ℕ → M) {θ A R : ℕ}
    (hθ : θ < 1000 ∨ 2086 ≤ θ) (hA : A < 1000 ∨ 2086 ≤ A) (hR : R < 1000 ∨ 2086 ≤ R) :
    Formula.Realize (isIsoOrdF θ A R) v ↔ IsIsoOrd (v θ) (v A) (v R) := by
  simp only [isIsoOrdF, IsIsoOrd, Formula.realize_inf, realize_all, realize_ex,
    Formula.realize_imp, Formula.realize_iff, realize_mem,
    r_isOrdF (α := θ) _ (by omega),
    r_isInjection (f := 2080) (x := A) (y := θ) _ (Or.inr (by omega)) (by omega) (by omega),
    r_pairIn (f := 2080) (a := 2082) (b := 2081) _ (by omega) ⟨by omega, by omega, by omega, by omega⟩ ⟨by omega, by omega, by omega⟩,
    r_pairIn (f := 2080) (a := 2082) (b := 2084) _ (by omega) ⟨by omega, by omega, by omega, by omega⟩ ⟨by omega, by omega, by omega⟩,
    r_pairIn (f := 2080) (a := 2083) (b := 2085) _ (by omega) ⟨by omega, by omega, by omega, by omega⟩ ⟨by omega, by omega, by omega⟩,
    r_pairIn (f := R) (a := 2082) (b := 2083) _ (by omega) ⟨by omega, by omega, by omega, by omega⟩ ⟨by omega, by omega, by omega⟩]
  simp only [Function.update_self,
    Function.update_of_ne (by omega : (2080 : ℕ) ≠ 2081),
    Function.update_of_ne (by omega : (2080 : ℕ) ≠ 2082),
    Function.update_of_ne (by omega : (2080 : ℕ) ≠ 2083),
    Function.update_of_ne (by omega : (2080 : ℕ) ≠ 2084),
    Function.update_of_ne (by omega : (2080 : ℕ) ≠ 2085),
    Function.update_of_ne (by omega : (2081 : ℕ) ≠ 2082),
    Function.update_of_ne (by omega : (2082 : ℕ) ≠ 2083),
    Function.update_of_ne (by omega : (2082 : ℕ) ≠ 2084),
    Function.update_of_ne (by omega : (2082 : ℕ) ≠ 2085),
    Function.update_of_ne (by omega : (2083 : ℕ) ≠ 2084),
    Function.update_of_ne (by omega : (2083 : ℕ) ≠ 2085),
    Function.update_of_ne (by omega : (2084 : ℕ) ≠ 2085),
    Function.update_of_ne (by omega : θ ≠ 2080),
    Function.update_of_ne (by omega : θ ≠ 2081),
    Function.update_of_ne (by omega : A ≠ 2080),
    Function.update_of_ne (by omega : A ≠ 2081),
    Function.update_of_ne (by omega : A ≠ 2082),
    Function.update_of_ne (by omega : A ≠ 2083),
    Function.update_of_ne (by omega : A ≠ 2084),
    Function.update_of_ne (by omega : A ≠ 2085),
    Function.update_of_ne (by omega : R ≠ 2080),
    Function.update_of_ne (by omega : R ≠ 2082),
    Function.update_of_ne (by omega : R ≠ 2083),
    Function.update_of_ne (by omega : R ≠ 2084),
    Function.update_of_ne (by omega : R ≠ 2085)]
  simp [and_assoc]

private lemma r_isHartogsF (v : ℕ → M) {μ X : ℕ}
    (hμ : μ < 1000 ∨ 2087 ≤ μ) (hX : X < 1000 ∨ 2087 ≤ X) :
    Formula.Realize (isHartogsF μ X) v ↔ IsHartogsZ (v μ) (v X) := by
  simp only [isHartogsF, IsHartogsZ, Formula.realize_inf, Formula.realize_not, realize_all,
    Formula.realize_imp, realize_mem,
    r_isOrdF (α := μ) _ (by omega),
    r_injects (x := μ) (y := X) _ (by omega) (by omega),
    r_injects (x := 2086) (y := X) _ (Or.inr (by omega)) (by omega)]
  simp only [Function.update_self,
    Function.update_of_ne (by omega : μ ≠ 2086),
    Function.update_of_ne (by omega : X ≠ 2086)]
  simp [and_assoc]

private lemma r_isOmegaF (v : ℕ → M) {w : ℕ} (hw : w < 1000 ∨ 2088 ≤ w) :
    Formula.Realize (isOmegaF w) v ↔ IsOmegaZ (v w) := by
  simp only [isOmegaF, IsOmegaZ, Formula.realize_inf, realize_all, Formula.realize_imp,
    r_isInductive (w := w) _ (by omega),
    r_isInductive (w := 2087) _ (Or.inr (by omega)),
    r_subset (x := w) (y := 2087) _ (by omega) (by omega)]
  simp only [Function.update_self, Function.update_of_ne (by omega : w ≠ 2087)]

private lemma r_isCritFixF (v : ℕ → M) {k κ κnext : ℕ}
    (hk : k < 1000 ∨ 2089 ≤ k) (hκ : κ < 1000 ∨ 2089 ≤ κ) (hκ' : κnext < 1000 ∨ 2089 ≤ κnext) :
    Formula.Realize (isCritFixF k κ κnext) v ↔
      (∀ α : M, MemZ α (v κ) → PairInZ (v k) α α) ∧ PairInZ (v k) (v κ) (v κnext) := by
  simp only [isCritFixF, Formula.realize_inf, realize_all, Formula.realize_imp, realize_mem,
    r_pairIn (f := k) (a := 2088) (b := 2088) _ (by omega) ⟨by omega, by omega, by omega, by omega⟩ ⟨by omega, by omega, by omega⟩,
    r_pairIn (f := k) (a := κ) (b := κnext) _ (by omega) ⟨by omega, by omega, by omega, by omega⟩ ⟨by omega, by omega, by omega⟩]
  simp only [Function.update_self,
    Function.update_of_ne (by omega : k ≠ 2088),
    Function.update_of_ne (by omega : κ ≠ 2088)]

private lemma r_isDiagFixF (v : ℕ → M) {k i u : ℕ}
    (hk : k < 1000 ∨ 2091 ≤ k) (hi : i < 1000 ∨ 2091 ≤ i) (hu : u < 1000 ∨ 2091 ≤ u) :
    Formula.Realize (isDiagFixF k i u) v ↔
      ∀ x y : M, MemZ x (v u) → PairInZ (v i) x y → PairInZ (v k) y y := by
  simp only [isDiagFixF, realize_all, Formula.realize_imp, Formula.realize_inf, realize_mem,
    r_pairIn (f := i) (a := 2089) (b := 2090) _ (by omega) ⟨by omega, by omega, by omega, by omega⟩ ⟨by omega, by omega, by omega⟩,
    r_pairIn (f := k) (a := 2090) (b := 2090) _ (by omega) ⟨by omega, by omega, by omega, by omega⟩ ⟨by omega, by omega, by omega⟩]
  simp only [Function.update_self,
    Function.update_of_ne (by omega : (2089 : ℕ) ≠ 2090),
    Function.update_of_ne (by omega : k ≠ 2089),
    Function.update_of_ne (by omega : k ≠ 2090),
    Function.update_of_ne (by omega : i ≠ 2089),
    Function.update_of_ne (by omega : i ≠ 2090),
    Function.update_of_ne (by omega : u ≠ 2089),
    Function.update_of_ne (by omega : u ≠ 2090)]
  simp [and_imp]

private lemma r_isFixVAtF (v : ℕ → M) {f u : ℕ}
    (hf : f < 1000 ∨ 2092 ≤ f) (hu : u < 1000 ∨ 2092 ≤ u) :
    Formula.Realize (isFixVAtF f u) v ↔ ∀ x : M, MemZ x (v u) → PairInZ (v f) x x := by
  simp only [isFixVAtF, realize_all, Formula.realize_imp, realize_mem,
    r_pairIn (f := f) (a := 2091) (b := 2091) _ (by omega) ⟨by omega, by omega, by omega, by omega⟩ ⟨by omega, by omega, by omega⟩]
  simp only [Function.update_self,
    Function.update_of_ne (by omega : f ≠ 2091),
    Function.update_of_ne (by omega : u ≠ 2091)]

private lemma r_isOrdLePresF (v : ℕ → M) {f β : ℕ}
    (hf : f < 1000 ∨ 2094 ≤ f) (hβ : β < 1000 ∨ 2094 ≤ β) :
    Formula.Realize (isOrdLePresF f β) v ↔
      ∀ α y : M, MemZ α (v β) → PairInZ (v f) α y → MemZ y (v β) ∧ (MemZ α y ∨ α = y) := by
  simp only [isOrdLePresF, realize_all, Formula.realize_imp, Formula.realize_inf, Formula.realize_sup,
    realize_mem, realize_eq,
    r_pairIn (f := f) (a := 2092) (b := 2093) _ (by omega) ⟨by omega, by omega, by omega, by omega⟩ ⟨by omega, by omega, by omega⟩]
  simp only [Function.update_self,
    Function.update_of_ne (by omega : (2092 : ℕ) ≠ 2093),
    Function.update_of_ne (by omega : f ≠ 2092),
    Function.update_of_ne (by omega : f ≠ 2093),
    Function.update_of_ne (by omega : β ≠ 2092),
    Function.update_of_ne (by omega : β ≠ 2093)]
  simp [and_imp]

private lemma r_isRankPresF (v : ℕ → M) {f s β : ℕ}
    (hf : f < 1000 ∨ 2098 ≤ f) (hs : s < 1000 ∨ 2098 ≤ s) (hβ : β < 1000 ∨ 2098 ≤ β) :
    Formula.Realize (isRankPresF f s β) v ↔
      ∀ α u y u' : M, MemZ α (v β) → PairInZ (v s) α u → PairInZ (v f) α y →
        PairInZ (v s) y u' → PairInZ (v f) u u' := by
  simp only [isRankPresF, realize_all, Formula.realize_imp, Formula.realize_inf, realize_mem,
    r_pairIn (f := s) (a := 2094) (b := 2095) _ (by omega) ⟨by omega, by omega, by omega, by omega⟩ ⟨by omega, by omega, by omega⟩,
    r_pairIn (f := f) (a := 2094) (b := 2096) _ (by omega) ⟨by omega, by omega, by omega, by omega⟩ ⟨by omega, by omega, by omega⟩,
    r_pairIn (f := s) (a := 2096) (b := 2097) _ (by omega) ⟨by omega, by omega, by omega, by omega⟩ ⟨by omega, by omega, by omega⟩,
    r_pairIn (f := f) (a := 2095) (b := 2097) _ (by omega) ⟨by omega, by omega, by omega, by omega⟩ ⟨by omega, by omega, by omega⟩]
  simp only [Function.update_self,
    Function.update_of_ne (by omega : (2094 : ℕ) ≠ 2095),
    Function.update_of_ne (by omega : (2094 : ℕ) ≠ 2096),
    Function.update_of_ne (by omega : (2094 : ℕ) ≠ 2097),
    Function.update_of_ne (by omega : (2095 : ℕ) ≠ 2096),
    Function.update_of_ne (by omega : (2095 : ℕ) ≠ 2097),
    Function.update_of_ne (by omega : (2096 : ℕ) ≠ 2097),
    Function.update_of_ne (by omega : f ≠ 2094),
    Function.update_of_ne (by omega : f ≠ 2095),
    Function.update_of_ne (by omega : f ≠ 2096),
    Function.update_of_ne (by omega : f ≠ 2097),
    Function.update_of_ne (by omega : s ≠ 2094),
    Function.update_of_ne (by omega : s ≠ 2095),
    Function.update_of_ne (by omega : s ≠ 2096),
    Function.update_of_ne (by omega : s ≠ 2097),
    Function.update_of_ne (by omega : β ≠ 2094),
    Function.update_of_ne (by omega : β ≠ 2095),
    Function.update_of_ne (by omega : β ≠ 2096),
    Function.update_of_ne (by omega : β ≠ 2097)]
  simp [and_imp]

private lemma r_isPathComm0F (v : ℕ → M) {w H u e : ℕ}
    (hw : w < 1000 ∨ 2107 ≤ w) (hH : H < 1000 ∨ 2107 ≤ H)
    (hu : u < 1000 ∨ 2107 ≤ u) (he : e < 1000 ∨ 2107 ≤ e) :
    Formula.Realize (isPathComm0F w H u e) v ↔
      ∀ d x h0 hd y x' z : M, MemZ d (v w) → MemZ x (v u) →
        PairInZ (v H) (v e) h0 → PairInZ (v H) d hd →
        IsIterPathZ (v w) (v H) (v e) d x y → PairInZ h0 x x' →
        IsIterPathZ (v w) (v H) (v e) d x' z → PairInZ hd y z := by
  simp only [isPathComm0F, realize_all, Formula.realize_imp, Formula.realize_inf, realize_mem,
    r_pairIn (f := H) (a := e) (b := 2102) _ (by omega) ⟨by omega, by omega, by omega, by omega⟩ ⟨by omega, by omega, by omega⟩,
    r_pairIn (f := H) (a := 2100) (b := 2103) _ (by omega) ⟨by omega, by omega, by omega, by omega⟩ ⟨by omega, by omega, by omega⟩,
    r_isIterPathF (w := w) (H := H) (m := e) (n := 2100) (x := 2101) (y := 2104) _
      (by omega) (by omega) (by omega) (Or.inr (by omega)) (Or.inr (by omega)) (Or.inr (by omega)),
    r_pairIn (f := 2102) (a := 2101) (b := 2105) _ (by omega) ⟨by omega, by omega, by omega, by omega⟩ ⟨by omega, by omega, by omega⟩,
    r_isIterPathF (w := w) (H := H) (m := e) (n := 2100) (x := 2105) (y := 2106) _
      (by omega) (by omega) (by omega) (Or.inr (by omega)) (Or.inr (by omega)) (Or.inr (by omega)),
    r_pairIn (f := 2103) (a := 2104) (b := 2106) _ (by omega) ⟨by omega, by omega, by omega, by omega⟩ ⟨by omega, by omega, by omega⟩]
  simp only [Function.update_self,
    Function.update_of_ne (by omega : (2100 : ℕ) ≠ 2101),
    Function.update_of_ne (by omega : (2100 : ℕ) ≠ 2102),
    Function.update_of_ne (by omega : (2100 : ℕ) ≠ 2103),
    Function.update_of_ne (by omega : (2100 : ℕ) ≠ 2104),
    Function.update_of_ne (by omega : (2100 : ℕ) ≠ 2105),
    Function.update_of_ne (by omega : (2100 : ℕ) ≠ 2106),
    Function.update_of_ne (by omega : (2101 : ℕ) ≠ 2102),
    Function.update_of_ne (by omega : (2101 : ℕ) ≠ 2103),
    Function.update_of_ne (by omega : (2101 : ℕ) ≠ 2104),
    Function.update_of_ne (by omega : (2101 : ℕ) ≠ 2105),
    Function.update_of_ne (by omega : (2101 : ℕ) ≠ 2106),
    Function.update_of_ne (by omega : (2102 : ℕ) ≠ 2103),
    Function.update_of_ne (by omega : (2102 : ℕ) ≠ 2104),
    Function.update_of_ne (by omega : (2102 : ℕ) ≠ 2105),
    Function.update_of_ne (by omega : (2102 : ℕ) ≠ 2106),
    Function.update_of_ne (by omega : (2103 : ℕ) ≠ 2104),
    Function.update_of_ne (by omega : (2103 : ℕ) ≠ 2105),
    Function.update_of_ne (by omega : (2103 : ℕ) ≠ 2106),
    Function.update_of_ne (by omega : (2104 : ℕ) ≠ 2105),
    Function.update_of_ne (by omega : (2104 : ℕ) ≠ 2106),
    Function.update_of_ne (by omega : (2105 : ℕ) ≠ 2106),
    Function.update_of_ne (by omega : w ≠ 2100),
    Function.update_of_ne (by omega : w ≠ 2101),
    Function.update_of_ne (by omega : w ≠ 2102),
    Function.update_of_ne (by omega : w ≠ 2103),
    Function.update_of_ne (by omega : w ≠ 2104),
    Function.update_of_ne (by omega : w ≠ 2105),
    Function.update_of_ne (by omega : w ≠ 2106),
    Function.update_of_ne (by omega : H ≠ 2100),
    Function.update_of_ne (by omega : H ≠ 2101),
    Function.update_of_ne (by omega : H ≠ 2102),
    Function.update_of_ne (by omega : H ≠ 2103),
    Function.update_of_ne (by omega : H ≠ 2104),
    Function.update_of_ne (by omega : H ≠ 2105),
    Function.update_of_ne (by omega : H ≠ 2106),
    Function.update_of_ne (by omega : u ≠ 2100),
    Function.update_of_ne (by omega : u ≠ 2101),
    Function.update_of_ne (by omega : u ≠ 2102),
    Function.update_of_ne (by omega : u ≠ 2103),
    Function.update_of_ne (by omega : u ≠ 2104),
    Function.update_of_ne (by omega : u ≠ 2105),
    Function.update_of_ne (by omega : u ≠ 2106),
    Function.update_of_ne (by omega : e ≠ 2100),
    Function.update_of_ne (by omega : e ≠ 2101),
    Function.update_of_ne (by omega : e ≠ 2102),
    Function.update_of_ne (by omega : e ≠ 2103),
    Function.update_of_ne (by omega : e ≠ 2104),
    Function.update_of_ne (by omega : e ≠ 2105),
    Function.update_of_ne (by omega : e ≠ 2106)]
  simp [and_imp]

private lemma r_isRankF (v : ℕ → M) {s β x α : ℕ}
    (hs : s < 1000 ∨ 2113 ≤ s) (hβ : β < 1000 ∨ 2113 ≤ β)
    (hx : x < 1000 ∨ 2113 ≤ x) (hα : α < 1000 ∨ 2113 ≤ α) :
    Formula.Realize (isRankF s β x α) v ↔ IsRankZ (v s) (v β) (v x) (v α) := by
  simp only [isRankF, IsRankZ, Formula.realize_inf, realize_ex, realize_all, Formula.realize_imp,
    Formula.realize_not, realize_mem,
    r_pairIn (f := s) (a := α) (b := 2110) _ (by omega) ⟨by omega, by omega, by omega, by omega⟩ ⟨by omega, by omega, by omega⟩,
    r_pairIn (f := s) (a := 2111) (b := 2112) _ (by omega) ⟨by omega, by omega, by omega, by omega⟩ ⟨by omega, by omega, by omega⟩]
  simp only [Function.update_self,
    Function.update_of_ne (by omega : (2111 : ℕ) ≠ 2112),
    Function.update_of_ne (by omega : s ≠ 2110),
    Function.update_of_ne (by omega : s ≠ 2111),
    Function.update_of_ne (by omega : s ≠ 2112),
    Function.update_of_ne (by omega : x ≠ 2110),
    Function.update_of_ne (by omega : x ≠ 2111),
    Function.update_of_ne (by omega : x ≠ 2112),
    Function.update_of_ne (by omega : α ≠ 2110),
    Function.update_of_ne (by omega : α ≠ 2111),
    Function.update_of_ne (by omega : α ≠ 2112)]
  simp [and_assoc]

private lemma r_isRankExactF (v : ℕ → M) {f s β u : ℕ}
    (hf : f < 1000 ∨ 2117 ≤ f) (hs : s < 1000 ∨ 2117 ≤ s)
    (hβ : β < 1000 ∨ 2117 ≤ β) (hu : u < 1000 ∨ 2117 ≤ u) :
    Formula.Realize (isRankExactF f s β u) v ↔
      ∀ x y α α' : M, MemZ x (v u) → PairInZ (v f) x y → IsRankZ (v s) (v β) x α →
        PairInZ (v f) α α' → IsRankZ (v s) (v β) y α' := by
  simp only [isRankExactF, realize_all, Formula.realize_imp, Formula.realize_inf, realize_mem,
    r_pairIn (f := f) (a := 2113) (b := 2114) _ (by omega) ⟨by omega, by omega, by omega, by omega⟩ ⟨by omega, by omega, by omega⟩,
    r_pairIn (f := f) (a := 2115) (b := 2116) _ (by omega) ⟨by omega, by omega, by omega, by omega⟩ ⟨by omega, by omega, by omega⟩,
    r_isRankF (s := s) (β := β) (x := 2113) (α := 2115) _ (by omega) (by omega) (Or.inr (by omega)) (Or.inr (by omega)),
    r_isRankF (s := s) (β := β) (x := 2114) (α := 2116) _ (by omega) (by omega) (Or.inr (by omega)) (Or.inr (by omega))]
  simp only [Function.update_self,
    Function.update_of_ne (by omega : (2113 : ℕ) ≠ 2114),
    Function.update_of_ne (by omega : (2113 : ℕ) ≠ 2115),
    Function.update_of_ne (by omega : (2113 : ℕ) ≠ 2116),
    Function.update_of_ne (by omega : (2114 : ℕ) ≠ 2115),
    Function.update_of_ne (by omega : (2114 : ℕ) ≠ 2116),
    Function.update_of_ne (by omega : (2115 : ℕ) ≠ 2116),
    Function.update_of_ne (by omega : f ≠ 2113),
    Function.update_of_ne (by omega : f ≠ 2114),
    Function.update_of_ne (by omega : f ≠ 2115),
    Function.update_of_ne (by omega : f ≠ 2116),
    Function.update_of_ne (by omega : s ≠ 2113),
    Function.update_of_ne (by omega : s ≠ 2114),
    Function.update_of_ne (by omega : s ≠ 2115),
    Function.update_of_ne (by omega : s ≠ 2116),
    Function.update_of_ne (by omega : β ≠ 2113),
    Function.update_of_ne (by omega : β ≠ 2114),
    Function.update_of_ne (by omega : β ≠ 2115),
    Function.update_of_ne (by omega : β ≠ 2116),
    Function.update_of_ne (by omega : u ≠ 2113),
    Function.update_of_ne (by omega : u ≠ 2114),
    Function.update_of_ne (by omega : u ≠ 2115),
    Function.update_of_ne (by omega : u ≠ 2116)]
  simp [and_imp]

private lemma r_isSingPresF (v : ℕ → M) {f u : ℕ}
    (hf : f < 1000 ∨ 2121 ≤ f) (hu : u < 1000 ∨ 2121 ≤ u) :
    Formula.Realize (isSingPresF f u) v ↔
      ∀ s a s' a' : M, MemZ s (v u) → MemZ a (v u) → PairInZ (v f) s s' → PairInZ (v f) a a' →
        IsSingZ s a → IsSingZ s' a' := by
  simp only [isSingPresF, realize_all, Formula.realize_imp, Formula.realize_inf, realize_mem,
    r_pairIn (f := f) (a := 2117) (b := 2119) _ (by omega) ⟨by omega, by omega, by omega, by omega⟩ ⟨by omega, by omega, by omega⟩,
    r_pairIn (f := f) (a := 2118) (b := 2120) _ (by omega) ⟨by omega, by omega, by omega, by omega⟩ ⟨by omega, by omega, by omega⟩,
    r_isSingleton (t := 2117) (a := 2118) _ (by omega) (by omega),
    r_isSingleton (t := 2119) (a := 2120) _ (by omega) (by omega)]
  simp only [Function.update_self,
    Function.update_of_ne (by omega : (2117 : ℕ) ≠ 2118),
    Function.update_of_ne (by omega : (2117 : ℕ) ≠ 2119),
    Function.update_of_ne (by omega : (2117 : ℕ) ≠ 2120),
    Function.update_of_ne (by omega : (2118 : ℕ) ≠ 2119),
    Function.update_of_ne (by omega : (2118 : ℕ) ≠ 2120),
    Function.update_of_ne (by omega : (2119 : ℕ) ≠ 2120),
    Function.update_of_ne (by omega : f ≠ 2117),
    Function.update_of_ne (by omega : f ≠ 2118),
    Function.update_of_ne (by omega : f ≠ 2119),
    Function.update_of_ne (by omega : f ≠ 2120),
    Function.update_of_ne (by omega : u ≠ 2117),
    Function.update_of_ne (by omega : u ≠ 2118),
    Function.update_of_ne (by omega : u ≠ 2119),
    Function.update_of_ne (by omega : u ≠ 2120)]
  simp [and_imp]

private lemma r_isDblPresF (v : ℕ → M) {f u : ℕ}
    (hf : f < 1000 ∨ 2127 ≤ f) (hu : u < 1000 ∨ 2127 ≤ u) :
    Formula.Realize (isDblPresF f u) v ↔
      ∀ d a b d' a' b' : M, MemZ d (v u) → MemZ a (v u) → MemZ b (v u) →
        PairInZ (v f) d d' → PairInZ (v f) a a' → PairInZ (v f) b b' →
        IsDblZ d a b → IsDblZ d' a' b' := by
  simp only [isDblPresF, realize_all, Formula.realize_imp, Formula.realize_inf, realize_mem,
    r_pairIn (f := f) (a := 2121) (b := 2124) _ (by omega) ⟨by omega, by omega, by omega, by omega⟩ ⟨by omega, by omega, by omega⟩,
    r_pairIn (f := f) (a := 2122) (b := 2125) _ (by omega) ⟨by omega, by omega, by omega, by omega⟩ ⟨by omega, by omega, by omega⟩,
    r_pairIn (f := f) (a := 2123) (b := 2126) _ (by omega) ⟨by omega, by omega, by omega, by omega⟩ ⟨by omega, by omega, by omega⟩,
    r_isDoubleton (t := 2121) (a := 2122) (b := 2123) _ (by omega) (by omega) (by omega),
    r_isDoubleton (t := 2124) (a := 2125) (b := 2126) _ (by omega) (by omega) (by omega)]
  simp only [Function.update_self,
    Function.update_of_ne (by omega : (2121 : ℕ) ≠ 2122),
    Function.update_of_ne (by omega : (2121 : ℕ) ≠ 2123),
    Function.update_of_ne (by omega : (2121 : ℕ) ≠ 2124),
    Function.update_of_ne (by omega : (2121 : ℕ) ≠ 2125),
    Function.update_of_ne (by omega : (2121 : ℕ) ≠ 2126),
    Function.update_of_ne (by omega : (2122 : ℕ) ≠ 2123),
    Function.update_of_ne (by omega : (2122 : ℕ) ≠ 2124),
    Function.update_of_ne (by omega : (2122 : ℕ) ≠ 2125),
    Function.update_of_ne (by omega : (2122 : ℕ) ≠ 2126),
    Function.update_of_ne (by omega : (2123 : ℕ) ≠ 2124),
    Function.update_of_ne (by omega : (2123 : ℕ) ≠ 2125),
    Function.update_of_ne (by omega : (2123 : ℕ) ≠ 2126),
    Function.update_of_ne (by omega : (2124 : ℕ) ≠ 2125),
    Function.update_of_ne (by omega : (2124 : ℕ) ≠ 2126),
    Function.update_of_ne (by omega : (2125 : ℕ) ≠ 2126),
    Function.update_of_ne (by omega : f ≠ 2121),
    Function.update_of_ne (by omega : f ≠ 2122),
    Function.update_of_ne (by omega : f ≠ 2123),
    Function.update_of_ne (by omega : f ≠ 2124),
    Function.update_of_ne (by omega : f ≠ 2125),
    Function.update_of_ne (by omega : f ≠ 2126),
    Function.update_of_ne (by omega : u ≠ 2121),
    Function.update_of_ne (by omega : u ≠ 2122),
    Function.update_of_ne (by omega : u ≠ 2123),
    Function.update_of_ne (by omega : u ≠ 2124),
    Function.update_of_ne (by omega : u ≠ 2125),
    Function.update_of_ne (by omega : u ≠ 2126)]
  simp [and_imp]

private lemma r_isPairPresF (v : ℕ → M) {f u : ℕ}
    (hf : f < 1000 ∨ 2133 ≤ f) (hu : u < 1000 ∨ 2133 ≤ u) :
    Formula.Realize (isPairPresF f u) v ↔
      ∀ p a b p' a' b' : M, MemZ p (v u) → MemZ a (v u) → MemZ b (v u) →
        PairInZ (v f) p p' → PairInZ (v f) a a' → PairInZ (v f) b b' →
        IsPairZ p a b → IsPairZ p' a' b' := by
  simp only [isPairPresF, realize_all, Formula.realize_imp, Formula.realize_inf, realize_mem,
    r_pairIn (f := f) (a := 2127) (b := 2130) _ (by omega) ⟨by omega, by omega, by omega, by omega⟩ ⟨by omega, by omega, by omega⟩,
    r_pairIn (f := f) (a := 2128) (b := 2131) _ (by omega) ⟨by omega, by omega, by omega, by omega⟩ ⟨by omega, by omega, by omega⟩,
    r_pairIn (f := f) (a := 2129) (b := 2132) _ (by omega) ⟨by omega, by omega, by omega, by omega⟩ ⟨by omega, by omega, by omega⟩,
    r_isPair (z := 2127) (a := 2128) (b := 2129) _ (by omega) ⟨by omega, by omega, by omega⟩ ⟨by omega, by omega⟩,
    r_isPair (z := 2130) (a := 2131) (b := 2132) _ (by omega) ⟨by omega, by omega, by omega⟩ ⟨by omega, by omega⟩]
  simp only [Function.update_self,
    Function.update_of_ne (by omega : (2127 : ℕ) ≠ 2128),
    Function.update_of_ne (by omega : (2127 : ℕ) ≠ 2129),
    Function.update_of_ne (by omega : (2127 : ℕ) ≠ 2130),
    Function.update_of_ne (by omega : (2127 : ℕ) ≠ 2131),
    Function.update_of_ne (by omega : (2127 : ℕ) ≠ 2132),
    Function.update_of_ne (by omega : (2128 : ℕ) ≠ 2129),
    Function.update_of_ne (by omega : (2128 : ℕ) ≠ 2130),
    Function.update_of_ne (by omega : (2128 : ℕ) ≠ 2131),
    Function.update_of_ne (by omega : (2128 : ℕ) ≠ 2132),
    Function.update_of_ne (by omega : (2129 : ℕ) ≠ 2130),
    Function.update_of_ne (by omega : (2129 : ℕ) ≠ 2131),
    Function.update_of_ne (by omega : (2129 : ℕ) ≠ 2132),
    Function.update_of_ne (by omega : (2130 : ℕ) ≠ 2131),
    Function.update_of_ne (by omega : (2130 : ℕ) ≠ 2132),
    Function.update_of_ne (by omega : (2131 : ℕ) ≠ 2132),
    Function.update_of_ne (by omega : f ≠ 2127),
    Function.update_of_ne (by omega : f ≠ 2128),
    Function.update_of_ne (by omega : f ≠ 2129),
    Function.update_of_ne (by omega : f ≠ 2130),
    Function.update_of_ne (by omega : f ≠ 2131),
    Function.update_of_ne (by omega : f ≠ 2132),
    Function.update_of_ne (by omega : u ≠ 2127),
    Function.update_of_ne (by omega : u ≠ 2128),
    Function.update_of_ne (by omega : u ≠ 2129),
    Function.update_of_ne (by omega : u ≠ 2130),
    Function.update_of_ne (by omega : u ≠ 2131),
    Function.update_of_ne (by omega : u ≠ 2132)]
  simp [and_imp]

private lemma r_isPairInPresF (v : ℕ → M) {f u : ℕ}
    (hf : f < 1000 ∨ 2139 ≤ f) (hu : u < 1000 ∨ 2139 ≤ u) :
    Formula.Realize (isPairInPresF f u) v ↔
      ∀ g a b g' a' b' : M, MemZ g (v u) → MemZ a (v u) → MemZ b (v u) →
        PairInZ (v f) g g' → PairInZ (v f) a a' → PairInZ (v f) b b' →
        PairInZ g a b → PairInZ g' a' b' := by
  simp only [isPairInPresF, realize_all, Formula.realize_imp, Formula.realize_inf, realize_mem,
    r_pairIn (f := f) (a := 2133) (b := 2136) _ (by omega) ⟨by omega, by omega, by omega, by omega⟩ ⟨by omega, by omega, by omega⟩,
    r_pairIn (f := f) (a := 2134) (b := 2137) _ (by omega) ⟨by omega, by omega, by omega, by omega⟩ ⟨by omega, by omega, by omega⟩,
    r_pairIn (f := f) (a := 2135) (b := 2138) _ (by omega) ⟨by omega, by omega, by omega, by omega⟩ ⟨by omega, by omega, by omega⟩,
    r_pairIn (f := 2133) (a := 2134) (b := 2135) _ (by omega) ⟨by omega, by omega, by omega, by omega⟩ ⟨by omega, by omega, by omega⟩,
    r_pairIn (f := 2136) (a := 2137) (b := 2138) _ (by omega) ⟨by omega, by omega, by omega, by omega⟩ ⟨by omega, by omega, by omega⟩]
  simp only [Function.update_self,
    Function.update_of_ne (by omega : (2133 : ℕ) ≠ 2134),
    Function.update_of_ne (by omega : (2133 : ℕ) ≠ 2135),
    Function.update_of_ne (by omega : (2133 : ℕ) ≠ 2136),
    Function.update_of_ne (by omega : (2133 : ℕ) ≠ 2137),
    Function.update_of_ne (by omega : (2133 : ℕ) ≠ 2138),
    Function.update_of_ne (by omega : (2134 : ℕ) ≠ 2135),
    Function.update_of_ne (by omega : (2134 : ℕ) ≠ 2136),
    Function.update_of_ne (by omega : (2134 : ℕ) ≠ 2137),
    Function.update_of_ne (by omega : (2134 : ℕ) ≠ 2138),
    Function.update_of_ne (by omega : (2135 : ℕ) ≠ 2136),
    Function.update_of_ne (by omega : (2135 : ℕ) ≠ 2137),
    Function.update_of_ne (by omega : (2135 : ℕ) ≠ 2138),
    Function.update_of_ne (by omega : (2136 : ℕ) ≠ 2137),
    Function.update_of_ne (by omega : (2136 : ℕ) ≠ 2138),
    Function.update_of_ne (by omega : (2137 : ℕ) ≠ 2138),
    Function.update_of_ne (by omega : f ≠ 2133),
    Function.update_of_ne (by omega : f ≠ 2134),
    Function.update_of_ne (by omega : f ≠ 2135),
    Function.update_of_ne (by omega : f ≠ 2136),
    Function.update_of_ne (by omega : f ≠ 2137),
    Function.update_of_ne (by omega : f ≠ 2138),
    Function.update_of_ne (by omega : u ≠ 2133),
    Function.update_of_ne (by omega : u ≠ 2134),
    Function.update_of_ne (by omega : u ≠ 2135),
    Function.update_of_ne (by omega : u ≠ 2136),
    Function.update_of_ne (by omega : u ≠ 2137),
    Function.update_of_ne (by omega : u ≠ 2138)]
  simp [and_imp]

private lemma r_isHasValPresF (v : ℕ → M) {f u : ℕ}
    (hf : f < 1000 ∨ 2147 ≤ f) (hu : u < 1000 ∨ 2147 ≤ u) :
    Formula.Realize (isHasValPresF f u) v ↔
      ∀ h x B h' x' B' : M, MemZ h (v u) → MemZ x (v u) → MemZ B (v u) →
        PairInZ (v f) h h' → PairInZ (v f) x x' → PairInZ (v f) B B' →
        ((∃ y : M, MemZ y B ∧ PairInZ h x y) ↔ (∃ y' : M, MemZ y' B' ∧ PairInZ h' x' y')) := by
  simp only [isHasValPresF, realize_all, realize_ex, Formula.realize_imp, Formula.realize_inf,
    Formula.realize_iff, realize_mem,
    r_pairIn (f := f) (a := 2139) (b := 2142) _ (by omega) ⟨by omega, by omega, by omega, by omega⟩ ⟨by omega, by omega, by omega⟩,
    r_pairIn (f := f) (a := 2140) (b := 2143) _ (by omega) ⟨by omega, by omega, by omega, by omega⟩ ⟨by omega, by omega, by omega⟩,
    r_pairIn (f := f) (a := 2141) (b := 2144) _ (by omega) ⟨by omega, by omega, by omega, by omega⟩ ⟨by omega, by omega, by omega⟩,
    r_pairIn (f := 2139) (a := 2140) (b := 2145) _ (by omega) ⟨by omega, by omega, by omega, by omega⟩ ⟨by omega, by omega, by omega⟩,
    r_pairIn (f := 2142) (a := 2143) (b := 2146) _ (by omega) ⟨by omega, by omega, by omega, by omega⟩ ⟨by omega, by omega, by omega⟩]
  simp only [Function.update_self,
    Function.update_of_ne (by omega : (2139 : ℕ) ≠ 2140),
    Function.update_of_ne (by omega : (2139 : ℕ) ≠ 2141),
    Function.update_of_ne (by omega : (2139 : ℕ) ≠ 2142),
    Function.update_of_ne (by omega : (2139 : ℕ) ≠ 2143),
    Function.update_of_ne (by omega : (2139 : ℕ) ≠ 2144),
    Function.update_of_ne (by omega : (2139 : ℕ) ≠ 2145),
    Function.update_of_ne (by omega : (2140 : ℕ) ≠ 2141),
    Function.update_of_ne (by omega : (2140 : ℕ) ≠ 2142),
    Function.update_of_ne (by omega : (2140 : ℕ) ≠ 2143),
    Function.update_of_ne (by omega : (2140 : ℕ) ≠ 2144),
    Function.update_of_ne (by omega : (2140 : ℕ) ≠ 2145),
    Function.update_of_ne (by omega : (2141 : ℕ) ≠ 2142),
    Function.update_of_ne (by omega : (2141 : ℕ) ≠ 2143),
    Function.update_of_ne (by omega : (2141 : ℕ) ≠ 2144),
    Function.update_of_ne (by omega : (2141 : ℕ) ≠ 2145),
    Function.update_of_ne (by omega : (2142 : ℕ) ≠ 2143),
    Function.update_of_ne (by omega : (2142 : ℕ) ≠ 2144),
    Function.update_of_ne (by omega : (2142 : ℕ) ≠ 2146),
    Function.update_of_ne (by omega : (2143 : ℕ) ≠ 2144),
    Function.update_of_ne (by omega : (2143 : ℕ) ≠ 2146),
    Function.update_of_ne (by omega : (2144 : ℕ) ≠ 2146),
    Function.update_of_ne (by omega : f ≠ 2139),
    Function.update_of_ne (by omega : f ≠ 2140),
    Function.update_of_ne (by omega : f ≠ 2141),
    Function.update_of_ne (by omega : f ≠ 2142),
    Function.update_of_ne (by omega : f ≠ 2143),
    Function.update_of_ne (by omega : f ≠ 2144),
    Function.update_of_ne (by omega : u ≠ 2139),
    Function.update_of_ne (by omega : u ≠ 2140),
    Function.update_of_ne (by omega : u ≠ 2141),
    Function.update_of_ne (by omega : u ≠ 2142),
    Function.update_of_ne (by omega : u ≠ 2143),
    Function.update_of_ne (by omega : u ≠ 2144)]
  simp [and_imp]

private lemma r_isOrdPresF (v : ℕ → M) {f u : ℕ}
    (hf : f < 1000 ∨ 2149 ≤ f) (hu : u < 1000 ∨ 2149 ≤ u) :
    Formula.Realize (isOrdPresF f u) v ↔
      ∀ α α' : M, MemZ α (v u) → PairInZ (v f) α α' → IsOrdZ α → IsOrdZ α' := by
  simp only [isOrdPresF, realize_all, Formula.realize_imp, Formula.realize_inf, realize_mem,
    r_pairIn (f := f) (a := 2147) (b := 2148) _ (by omega) ⟨by omega, by omega, by omega, by omega⟩ ⟨by omega, by omega, by omega⟩,
    r_isOrdF (α := 2147) _ (Or.inr (by omega)),
    r_isOrdF (α := 2148) _ (Or.inr (by omega))]
  simp only [Function.update_self,
    Function.update_of_ne (by omega : (2147 : ℕ) ≠ 2148),
    Function.update_of_ne (by omega : f ≠ 2147),
    Function.update_of_ne (by omega : f ≠ 2148),
    Function.update_of_ne (by omega : u ≠ 2147),
    Function.update_of_ne (by omega : u ≠ 2148)]
  simp [and_imp]

private lemma r_isFunPresF (v : ℕ → M) {f u : ℕ}
    (hf : f < 1000 ∨ 2155 ≤ f) (hu : u < 1000 ∨ 2155 ≤ u) :
    Formula.Realize (isFunPresF f u) v ↔
      ∀ h A B h' A' B' : M, MemZ h (v u) → MemZ A (v u) → MemZ B (v u) →
        PairInZ (v f) h h' → PairInZ (v f) A A' → PairInZ (v f) B B' →
        IsFunZ h A B → IsFunZ h' A' B' := by
  simp only [isFunPresF, realize_all, Formula.realize_imp, Formula.realize_inf, realize_mem,
    r_pairIn (f := f) (a := 2149) (b := 2152) _ (by omega) ⟨by omega, by omega, by omega, by omega⟩ ⟨by omega, by omega, by omega⟩,
    r_pairIn (f := f) (a := 2150) (b := 2153) _ (by omega) ⟨by omega, by omega, by omega, by omega⟩ ⟨by omega, by omega, by omega⟩,
    r_pairIn (f := f) (a := 2151) (b := 2154) _ (by omega) ⟨by omega, by omega, by omega, by omega⟩ ⟨by omega, by omega, by omega⟩,
    r_isFunF (f := 2149) (A := 2150) (B := 2151) _ (Or.inr (by omega)) (Or.inr (by omega)) (Or.inr (by omega)),
    r_isFunF (f := 2152) (A := 2153) (B := 2154) _ (Or.inr (by omega)) (Or.inr (by omega)) (Or.inr (by omega))]
  simp only [Function.update_self,
    Function.update_of_ne (by omega : (2149 : ℕ) ≠ 2150),
    Function.update_of_ne (by omega : (2149 : ℕ) ≠ 2151),
    Function.update_of_ne (by omega : (2149 : ℕ) ≠ 2152),
    Function.update_of_ne (by omega : (2149 : ℕ) ≠ 2153),
    Function.update_of_ne (by omega : (2149 : ℕ) ≠ 2154),
    Function.update_of_ne (by omega : (2150 : ℕ) ≠ 2151),
    Function.update_of_ne (by omega : (2150 : ℕ) ≠ 2152),
    Function.update_of_ne (by omega : (2150 : ℕ) ≠ 2153),
    Function.update_of_ne (by omega : (2150 : ℕ) ≠ 2154),
    Function.update_of_ne (by omega : (2151 : ℕ) ≠ 2152),
    Function.update_of_ne (by omega : (2151 : ℕ) ≠ 2153),
    Function.update_of_ne (by omega : (2151 : ℕ) ≠ 2154),
    Function.update_of_ne (by omega : (2152 : ℕ) ≠ 2153),
    Function.update_of_ne (by omega : (2152 : ℕ) ≠ 2154),
    Function.update_of_ne (by omega : (2153 : ℕ) ≠ 2154),
    Function.update_of_ne (by omega : f ≠ 2149),
    Function.update_of_ne (by omega : f ≠ 2150),
    Function.update_of_ne (by omega : f ≠ 2151),
    Function.update_of_ne (by omega : f ≠ 2152),
    Function.update_of_ne (by omega : f ≠ 2153),
    Function.update_of_ne (by omega : f ≠ 2154),
    Function.update_of_ne (by omega : u ≠ 2149),
    Function.update_of_ne (by omega : u ≠ 2150),
    Function.update_of_ne (by omega : u ≠ 2151),
    Function.update_of_ne (by omega : u ≠ 2152),
    Function.update_of_ne (by omega : u ≠ 2153),
    Function.update_of_ne (by omega : u ≠ 2154)]
  simp [and_imp]

private lemma r_isInjPresF (v : ℕ → M) {f u : ℕ}
    (hf : f < 1000 ∨ 2161 ≤ f) (hu : u < 1000 ∨ 2161 ≤ u) :
    Formula.Realize (isInjPresF f u) v ↔
      ∀ h A B h' A' B' : M, MemZ h (v u) → MemZ A (v u) → MemZ B (v u) →
        PairInZ (v f) h h' → PairInZ (v f) A A' → PairInZ (v f) B B' →
        IsInjZ h A B → IsInjZ h' A' B' := by
  simp only [isInjPresF, realize_all, Formula.realize_imp, Formula.realize_inf, realize_mem,
    r_pairIn (f := f) (a := 2155) (b := 2158) _ (by omega) ⟨by omega, by omega, by omega, by omega⟩ ⟨by omega, by omega, by omega⟩,
    r_pairIn (f := f) (a := 2156) (b := 2159) _ (by omega) ⟨by omega, by omega, by omega, by omega⟩ ⟨by omega, by omega, by omega⟩,
    r_pairIn (f := f) (a := 2157) (b := 2160) _ (by omega) ⟨by omega, by omega, by omega, by omega⟩ ⟨by omega, by omega, by omega⟩,
    r_isInjection (f := 2155) (x := 2156) (y := 2157) _ (Or.inr (by omega)) (Or.inr (by omega)) (Or.inr (by omega)),
    r_isInjection (f := 2158) (x := 2159) (y := 2160) _ (Or.inr (by omega)) (Or.inr (by omega)) (Or.inr (by omega))]
  simp only [Function.update_self,
    Function.update_of_ne (by omega : (2155 : ℕ) ≠ 2156),
    Function.update_of_ne (by omega : (2155 : ℕ) ≠ 2157),
    Function.update_of_ne (by omega : (2155 : ℕ) ≠ 2158),
    Function.update_of_ne (by omega : (2155 : ℕ) ≠ 2159),
    Function.update_of_ne (by omega : (2155 : ℕ) ≠ 2160),
    Function.update_of_ne (by omega : (2156 : ℕ) ≠ 2157),
    Function.update_of_ne (by omega : (2156 : ℕ) ≠ 2158),
    Function.update_of_ne (by omega : (2156 : ℕ) ≠ 2159),
    Function.update_of_ne (by omega : (2156 : ℕ) ≠ 2160),
    Function.update_of_ne (by omega : (2157 : ℕ) ≠ 2158),
    Function.update_of_ne (by omega : (2157 : ℕ) ≠ 2159),
    Function.update_of_ne (by omega : (2157 : ℕ) ≠ 2160),
    Function.update_of_ne (by omega : (2158 : ℕ) ≠ 2159),
    Function.update_of_ne (by omega : (2158 : ℕ) ≠ 2160),
    Function.update_of_ne (by omega : (2159 : ℕ) ≠ 2160),
    Function.update_of_ne (by omega : f ≠ 2155),
    Function.update_of_ne (by omega : f ≠ 2156),
    Function.update_of_ne (by omega : f ≠ 2157),
    Function.update_of_ne (by omega : f ≠ 2158),
    Function.update_of_ne (by omega : f ≠ 2159),
    Function.update_of_ne (by omega : f ≠ 2160),
    Function.update_of_ne (by omega : u ≠ 2155),
    Function.update_of_ne (by omega : u ≠ 2156),
    Function.update_of_ne (by omega : u ≠ 2157),
    Function.update_of_ne (by omega : u ≠ 2158),
    Function.update_of_ne (by omega : u ≠ 2159),
    Function.update_of_ne (by omega : u ≠ 2160)]
  simp [and_imp]

end Realization

/-! ### Part 2: `ZF(j)` engine, `ω`-recursion, `V_α`, general Mostowski collapse, and Hartogs -/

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

private lemma exists_emp (x : M) : ∃ e : M, IsEmpZ e := by
  let botF : SFormulaJ := ∼(eqJ 0 0)
  have hSafe : SafeJ botF := bandJ_not (bandJ_eqJ (Or.inl (by omega)) (Or.inl (by omega)))
  obtain ⟨e, he⟩ := ax_sepJ hM botF 0 (by omega) hSafe x (fun _ => x)
  exact ⟨e, fun z hz => by have h := ((he z).mp hz).2; simp [botF, realize_eqJ] at h⟩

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

private lemma exists_cart (A B : M) :
    ∃ C : M, (∀ p : M, MemZ p C ↔ ∃ a b : M, MemZ a A ∧ MemZ b B ∧ IsPairZ p a b) ∧
      (∀ a b : M, PairInZ C a b ↔ MemZ a A ∧ MemZ b B) := by
  obtain ⟨u, hu⟩ := exists_bunion hM A B
  obtain ⟨p1, hp1⟩ := ax_pow hM u
  obtain ⟨p2, hp2⟩ := ax_pow hM p1
  let pairF : SFormulaJ := exJ 20 (exJ 21 (memJ 20 1 ⊓ memJ 21 2 ⊓ incl.onBoundedFormula (isPair 0 20 21)))
  have hSafe : SafeJ pairF :=
    bandJ_exJ (bandJ_exJ (bandJ_inf (bandJ_inf
      (bandJ_memJ (Or.inl (by omega)) (Or.inl (by omega)))
      (bandJ_memJ (Or.inl (by omega)) (Or.inl (by omega))))
      (bandJ_of_band (band_isPair (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega))))))
  let env : ℕ → M := Function.update (Function.update (fun _ => A) 1 A) 2 B
  obtain ⟨C, hC⟩ := ax_sepJ hM pairF 0 (by omega) hSafe p2 env
  have hCmem : ∀ p : M, MemZ p C ↔ ∃ a b : M, MemZ a A ∧ MemZ b B ∧ IsPairZ p a b := by
    intro p
    rw [hC p]
    have hreal : Formula.Realize pairF (Function.update env 0 p) ↔
        ∃ a b : M, MemZ a A ∧ MemZ b B ∧ IsPairZ p a b := by
      simp only [pairF, realize_exJ, Formula.realize_inf, realize_memJ,
        realize_onBoundedFormula_formula,
        r_isPair (z := 0) (a := 20) (b := 21) _ (by omega) ⟨by omega, by omega, by omega⟩ ⟨by omega, by omega⟩, env]
      simp [and_assoc]
    rw [hreal]
    constructor
    · exact fun h => h.2
    · rintro ⟨a, b, haA, hbB, hp⟩
      refine ⟨(hp2 p).mpr fun w hwp => (hp1 w).mpr fun z hzw => ?_, a, b, haA, hbB, hp⟩
      rcases (hp w).mp hwp with hsg | hdbl
      · rw [(hsg z).mp hzw]; exact (hu a).mpr (Or.inl haA)
      · rcases (hdbl z).mp hzw with rfl | rfl
        · exact (hu z).mpr (Or.inl haA)
        · exact (hu z).mpr (Or.inr hbB)
  refine ⟨C, hCmem, fun a b => ?_⟩
  constructor
  · rintro ⟨p, hp, hpC⟩
    obtain ⟨a', b', ha', hb', hp'⟩ := (hCmem p).mp hpC
    obtain ⟨rfl, rfl⟩ := kpair_inj hM hp hp'
    exact ⟨ha', hb'⟩
  · rintro ⟨haA, hbB⟩
    obtain ⟨p, hp⟩ := exists_kpair hM a b
    exact ⟨p, hp, (hCmem p).mpr ⟨a, b, haA, hbB, hp⟩⟩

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

private lemma ord_succ_le_of_lt {α β s : M} (hα : IsOrdZ α) (hβ : IsOrdZ β)
    (hlt : MemZ α β) (hs : IsSuccZ s α) : MemZ s β ∨ s = β := by
  rcases ord_trichotomy hM (ord_succ hα hs) hβ with h | rfl | h
  · exact Or.inl h
  · exact Or.inr rfl
  · rcases (hs β).mp h with hβα | rfl
    · exact absurd hβα (fun h' => mem_asymm hM hlt h')
    · exact absurd hlt (mem_irrefl hM β)

private lemma ord_zero_le {e α : M} (he : IsEmpZ e) (hα : IsOrdZ α) : MemZ e α ∨ e = α := by
  rcases ord_trichotomy hM (ord_emp he) hα with h | rfl | h
  · exact Or.inl h
  · exact Or.inr rfl
  · exact absurd h (he α)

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
  exact emp_uniq hM (h.mp he) he

private lemma j_succ {s a : M} (hs : IsSuccZ s a) : IsSuccZ (jApp s) (jApp a) := by
  have h := ax_elem hM (isSucc 0 1) (Function.update (fun _ => a) 0 s)
  simp only [r_isSucc (s := 0) (z := 1) _ (by omega) (by omega), Function.comp,
    Function.update_self, Function.update_of_ne (by omega : (1 : ℕ) ≠ 0)] at h
  exact h.mp hs

private lemma j_sing {s a : M} (hs : IsSingZ s a) : IsSingZ (jApp s) (jApp a) := by
  have h := ax_elem hM (isSingleton 0 1) (Function.update (fun _ => a) 0 s)
  simp only [r_isSingleton (t := 0) (a := 1) _ (by omega) (by omega), Function.comp,
    Function.update_self, Function.update_of_ne (by omega : (1 : ℕ) ≠ 0)] at h
  exact h.mp hs

private lemma j_dbl {d a b : M} (hd : IsDblZ d a b) : IsDblZ (jApp d) (jApp a) (jApp b) := by
  let v : ℕ → M := Function.update (Function.update (Function.update (fun _ => d) 0 d) 1 a) 2 b
  have h := ax_elem hM (isDoubleton 0 1 2) v
  simp only [r_isDoubleton (t := 0) (a := 1) (b := 2) _ (by omega) (by omega) (by omega),
    Function.comp, v] at h
  simpa using h.mp (by simpa [v] using hd)

private lemma j_isPair (p a b : M) : IsPairZ p a b ↔ IsPairZ (jApp p) (jApp a) (jApp b) := by
  let v : ℕ → M := Function.update (Function.update (Function.update (fun _ => p) 0 p) 1 a) 2 b
  have h := ax_elem hM (isPair 0 1 2) v
  simp only [r_isPair (z := 0) (a := 1) (b := 2) _ (by omega) ⟨by omega, by omega, by omega⟩
    ⟨by omega, by omega⟩, v, Function.comp] at h
  simpa using h

private lemma j_pairIn (f a b : M) : PairInZ f a b ↔ PairInZ (jApp f) (jApp a) (jApp b) := by
  let v : ℕ → M := Function.update (Function.update (Function.update (fun _ => f) 0 f) 1 a) 2 b
  have h := ax_elem hM (pairIn 0 1 2) v
  simp only [r_pairIn (f := 0) (a := 1) (b := 2) _ (by omega)
    ⟨by omega, by omega, by omega, by omega⟩ ⟨by omega, by omega, by omega⟩, v, Function.comp] at h
  simpa using h

private lemma j_pairIn_unique {H d z : M} (h : ∀ y : M, PairInZ H d y ↔ y = z) :
    ∀ y : M, PairInZ (jApp H) (jApp d) y ↔ y = jApp z := by
  let φ : SFormula := all 20 (pairIn 0 1 20 ⇔ eq 20 2)
  let v : ℕ → M := Function.update (Function.update (Function.update (fun _ => H) 0 H) 1 d) 2 z
  have hr : ∀ u : ℕ → M, Formula.Realize φ u ↔ ∀ y : M, PairInZ (u 0) (u 1) y ↔ y = u 2 := fun u => by
    simp only [φ, realize_all, Formula.realize_iff, realize_eq,
      r_pairIn (f := 0) (a := 1) (b := 20) _ (by omega)
        ⟨by omega, by omega, by omega, by omega⟩ ⟨by omega, by omega, by omega⟩]
    simp
  have h1 : Formula.Realize φ v := (hr v).mpr (by simpa [v] using h)
  have h2 := (hr (jApp ∘ v)).mp ((ax_elem hM φ v).mp h1)
  simpa [v, Function.comp] using h2

private lemma j_fun {f A B : M} (h : IsFunZ f A B) : IsFunZ (jApp f) (jApp A) (jApp B) := by
  let v : ℕ → M := Function.update (Function.update (Function.update (fun _ => f) 0 f) 1 A) 2 B
  have h1 : Formula.Realize (isFunF 0 1 2) v := by
    rw [r_isFunF v (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega))]; simpa [v] using h
  have h2 := (ax_elem hM (isFunF 0 1 2) v).mp h1
  rw [r_isFunF (jApp ∘ v) (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega))] at h2
  simpa [v] using h2

private lemma j_injFun {f A B : M} (h : IsInjZ f A B) : IsInjZ (jApp f) (jApp A) (jApp B) := by
  let v : ℕ → M := Function.update (Function.update (Function.update (fun _ => f) 0 f) 1 A) 2 B
  have h1 : Formula.Realize (isInjection 0 1 2) v := by
    rw [r_isInjection v (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega))]; simpa [v] using h
  have h2 := (ax_elem hM (isInjection 0 1 2) v).mp h1
  rw [r_isInjection (jApp ∘ v) (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega))] at h2
  simpa [v] using h2

private lemma j_memHom {h A B : M} (hh : IsMemHomZ h A B) :
    IsMemHomZ (jApp h) (jApp A) (jApp B) := by
  let v : ℕ → M := Function.update (Function.update (Function.update (fun _ => h) 0 h) 1 A) 2 B
  have h1 : Formula.Realize (isMemHomF 0 1 2) v := by
    rw [r_isMemHomF v (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega))]; simpa [v] using hh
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

private lemma j_iterPath (w H m n x y : M) :
    IsIterPathZ w H m n x y ↔ IsIterPathZ (jApp w) (jApp H) (jApp m) (jApp n) (jApp x) (jApp y) := by
  let v : ℕ → M := Function.update (Function.update (Function.update
    (Function.update (Function.update (Function.update (fun _ => w) 0 w) 1 H) 2 m) 3 n) 4 x) 5 y
  have h := ax_elem hM (isIterPathF 0 1 2 3 4 5) v
  simp only [r_isIterPathF (w := 0) (H := 1) (m := 2) (n := 3) (x := 4) (y := 5) _
    (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega))
    (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega)), v, Function.comp] at h
  simpa using h

private lemma j_leastIllFnd {w H β e α : M} (h : IsLeastIllFndZ w H β e α) :
    IsLeastIllFndZ (jApp w) (jApp H) (jApp β) (jApp e) (jApp α) := by
  let v : ℕ → M := Function.update (Function.update (Function.update
    (Function.update (Function.update (fun _ => w) 0 w) 1 H) 2 β) 3 e) 4 α
  have h1 : Formula.Realize (isLeastIllFndF 0 1 2 3 4) v := by
    rw [r_isLeastIllFndF v (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega))
      (Or.inl (by omega)) (Or.inl (by omega))]; simpa [v] using h
  have h2 := (ax_elem hM (isLeastIllFndF 0 1 2 3 4) v).mp h1
  rw [r_isLeastIllFndF (jApp ∘ v) (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega))
    (Or.inl (by omega)) (Or.inl (by omega))] at h2
  simpa [v] using h2

private lemma j_omegaIterate {w F u N I jw : M} (h : IsOmegaIterateZ w F u N I jw) :
    IsOmegaIterateZ (jApp w) (jApp F) (jApp u) (jApp N) (jApp I) (jApp jw) := by
  let v : ℕ → M := Function.update (Function.update (Function.update
    (Function.update (Function.update (Function.update (fun _ => w) 0 w) 1 F) 2 u) 3 N) 4 I) 5 jw
  have h1 : Formula.Realize (isOmegaIterateF 0 1 2 3 4 5) v := by
    rw [r_isOmegaIterateF v (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega))
      (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega))]; simpa [v] using h
  have h2 := (ax_elem hM (isOmegaIterateF 0 1 2 3 4 5) v).mp h1
  rw [r_isOmegaIterateF (jApp ∘ v) (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega))
    (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega))] at h2
  simpa [v] using h2

private lemma j_hartogs {μ X : M} (h : IsHartogsZ μ X) : IsHartogsZ (jApp μ) (jApp X) := by
  let v : ℕ → M := Function.update (Function.update (fun _ => μ) 0 μ) 1 X
  have h1 : Formula.Realize (isHartogsF 0 1) v := by
    rw [r_isHartogsF v (Or.inl (by omega)) (Or.inl (by omega))]; simpa [v] using h
  have h2 := (ax_elem hM (isHartogsF 0 1) v).mp h1
  rw [r_isHartogsF (jApp ∘ v) (Or.inl (by omega)) (Or.inl (by omega))] at h2
  simpa [v] using h2

private lemma j_critFix {k κ κnext : M}
    (h : (∀ α : M, MemZ α κ → PairInZ k α α) ∧ PairInZ k κ κnext) :
    (∀ α : M, MemZ α (jApp κ) → PairInZ (jApp k) α α) ∧ PairInZ (jApp k) (jApp κ) (jApp κnext) := by
  let v : ℕ → M := Function.update (Function.update (Function.update (fun _ => k) 0 k) 1 κ) 2 κnext
  have h1 : Formula.Realize (isCritFixF 0 1 2) v := by
    rw [r_isCritFixF v (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega))]; simpa [v] using h
  have h2 := (ax_elem hM (isCritFixF 0 1 2) v).mp h1
  rw [r_isCritFixF (jApp ∘ v) (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega))] at h2
  simpa [v] using h2

private lemma j_diagFix {k i u : M}
    (h : ∀ x y : M, MemZ x u → PairInZ i x y → PairInZ k y y) :
    ∀ x y : M, MemZ x (jApp u) → PairInZ (jApp i) x y → PairInZ (jApp k) y y := by
  let v : ℕ → M := Function.update (Function.update (Function.update (fun _ => k) 0 k) 1 i) 2 u
  have h1 : Formula.Realize (isDiagFixF 0 1 2) v := by
    rw [r_isDiagFixF v (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega))]; simpa [v] using h
  have h2 := (ax_elem hM (isDiagFixF 0 1 2) v).mp h1
  rw [r_isDiagFixF (jApp ∘ v) (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega))] at h2
  simpa [v] using h2

private lemma j_fixVAt {f u : M} (h : ∀ x : M, MemZ x u → PairInZ f x x) :
    ∀ x : M, MemZ x (jApp u) → PairInZ (jApp f) x x := by
  let v : ℕ → M := Function.update (Function.update (fun _ => f) 0 f) 1 u
  have h1 : Formula.Realize (isFixVAtF 0 1) v := by
    rw [r_isFixVAtF v (Or.inl (by omega)) (Or.inl (by omega))]; simpa [v] using h
  have h2 := (ax_elem hM (isFixVAtF 0 1) v).mp h1
  rw [r_isFixVAtF (jApp ∘ v) (Or.inl (by omega)) (Or.inl (by omega))] at h2
  simpa [v] using h2

private lemma j_ordLePres {f β : M}
    (h : ∀ α y : M, MemZ α β → PairInZ f α y → MemZ y β ∧ (MemZ α y ∨ α = y)) :
    ∀ α y : M, MemZ α (jApp β) → PairInZ (jApp f) α y → MemZ y (jApp β) ∧ (MemZ α y ∨ α = y) := by
  let v : ℕ → M := Function.update (Function.update (fun _ => f) 0 f) 1 β
  have h1 : Formula.Realize (isOrdLePresF 0 1) v := by
    rw [r_isOrdLePresF v (Or.inl (by omega)) (Or.inl (by omega))]; simpa [v] using h
  have h2 := (ax_elem hM (isOrdLePresF 0 1) v).mp h1
  rw [r_isOrdLePresF (jApp ∘ v) (Or.inl (by omega)) (Or.inl (by omega))] at h2
  simpa [v] using h2

private lemma j_rank (s β x α : M) :
    IsRankZ s β x α ↔ IsRankZ (jApp s) (jApp β) (jApp x) (jApp α) := by
  let v : ℕ → M := Function.update (Function.update (Function.update
    (Function.update (fun _ => s) 0 s) 1 β) 2 x) 3 α
  have h := ax_elem hM (isRankF 0 1 2 3) v
  simp only [r_isRankF (s := 0) (β := 1) (x := 2) (α := 3) _
    (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega)), v, Function.comp] at h
  simpa using h

private lemma j_rankExact {f s β u : M}
    (h : ∀ x y α α' : M, MemZ x u → PairInZ f x y → IsRankZ s β x α → PairInZ f α α' → IsRankZ s β y α') :
    ∀ x y α α' : M, MemZ x (jApp u) → PairInZ (jApp f) x y → IsRankZ (jApp s) (jApp β) x α →
      PairInZ (jApp f) α α' → IsRankZ (jApp s) (jApp β) y α' := by
  let v : ℕ → M := Function.update (Function.update (Function.update
    (Function.update (fun _ => f) 0 f) 1 s) 2 β) 3 u
  have h1 : Formula.Realize (isRankExactF 0 1 2 3) v := by
    rw [r_isRankExactF v (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega))
      (Or.inl (by omega))]; simpa [v] using h
  have h2 := (ax_elem hM (isRankExactF 0 1 2 3) v).mp h1
  rw [r_isRankExactF (jApp ∘ v) (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega))
    (Or.inl (by omega))] at h2
  simpa [v] using h2

private lemma j_pathComm0 {w H u e : M}
    (h : ∀ d x h0 hd y x' z : M, MemZ d w → MemZ x u →
      PairInZ H e h0 → PairInZ H d hd →
      IsIterPathZ w H e d x y → PairInZ h0 x x' →
      IsIterPathZ w H e d x' z → PairInZ hd y z) :
    ∀ d x h0 hd y x' z : M, MemZ d (jApp w) → MemZ x (jApp u) →
      PairInZ (jApp H) (jApp e) h0 → PairInZ (jApp H) d hd →
      IsIterPathZ (jApp w) (jApp H) (jApp e) d x y → PairInZ h0 x x' →
      IsIterPathZ (jApp w) (jApp H) (jApp e) d x' z → PairInZ hd y z := by
  let v : ℕ → M := Function.update (Function.update (Function.update
    (Function.update (fun _ => w) 0 w) 1 H) 2 u) 3 e
  have h1 : Formula.Realize (isPathComm0F 0 1 2 3) v := by
    rw [r_isPathComm0F v (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega))
      (Or.inl (by omega))]; simpa [v] using h
  have h2 := (ax_elem hM (isPathComm0F 0 1 2 3) v).mp h1
  rw [r_isPathComm0F (jApp ∘ v) (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega))
    (Or.inl (by omega))] at h2
  simpa [v] using h2

private lemma j_singPres {f u : M}
    (h : ∀ s a s' a' : M, MemZ s u → MemZ a u → PairInZ f s s' → PairInZ f a a' →
      IsSingZ s a → IsSingZ s' a') :
    ∀ s a s' a' : M, MemZ s (jApp u) → MemZ a (jApp u) → PairInZ (jApp f) s s' → PairInZ (jApp f) a a' →
      IsSingZ s a → IsSingZ s' a' := by
  let v : ℕ → M := Function.update (Function.update (fun _ => f) 0 f) 1 u
  have h1 : Formula.Realize (isSingPresF 0 1) v := by
    rw [r_isSingPresF v (Or.inl (by omega)) (Or.inl (by omega))]; simpa [v] using h
  have h2 := (ax_elem hM (isSingPresF 0 1) v).mp h1
  rw [r_isSingPresF (jApp ∘ v) (Or.inl (by omega)) (Or.inl (by omega))] at h2
  simpa [v] using h2

private lemma j_dblPres {f u : M}
    (h : ∀ d a b d' a' b' : M, MemZ d u → MemZ a u → MemZ b u →
      PairInZ f d d' → PairInZ f a a' → PairInZ f b b' → IsDblZ d a b → IsDblZ d' a' b') :
    ∀ d a b d' a' b' : M, MemZ d (jApp u) → MemZ a (jApp u) → MemZ b (jApp u) →
      PairInZ (jApp f) d d' → PairInZ (jApp f) a a' → PairInZ (jApp f) b b' →
      IsDblZ d a b → IsDblZ d' a' b' := by
  let v : ℕ → M := Function.update (Function.update (fun _ => f) 0 f) 1 u
  have h1 : Formula.Realize (isDblPresF 0 1) v := by
    rw [r_isDblPresF v (Or.inl (by omega)) (Or.inl (by omega))]; simpa [v] using h
  have h2 := (ax_elem hM (isDblPresF 0 1) v).mp h1
  rw [r_isDblPresF (jApp ∘ v) (Or.inl (by omega)) (Or.inl (by omega))] at h2
  simpa [v] using h2

private lemma j_pairPres {f u : M}
    (h : ∀ p a b p' a' b' : M, MemZ p u → MemZ a u → MemZ b u →
      PairInZ f p p' → PairInZ f a a' → PairInZ f b b' → IsPairZ p a b → IsPairZ p' a' b') :
    ∀ p a b p' a' b' : M, MemZ p (jApp u) → MemZ a (jApp u) → MemZ b (jApp u) →
      PairInZ (jApp f) p p' → PairInZ (jApp f) a a' → PairInZ (jApp f) b b' →
      IsPairZ p a b → IsPairZ p' a' b' := by
  let v : ℕ → M := Function.update (Function.update (fun _ => f) 0 f) 1 u
  have h1 : Formula.Realize (isPairPresF 0 1) v := by
    rw [r_isPairPresF v (Or.inl (by omega)) (Or.inl (by omega))]; simpa [v] using h
  have h2 := (ax_elem hM (isPairPresF 0 1) v).mp h1
  rw [r_isPairPresF (jApp ∘ v) (Or.inl (by omega)) (Or.inl (by omega))] at h2
  simpa [v] using h2

private lemma j_pairInPres {f u : M}
    (h : ∀ g a b g' a' b' : M, MemZ g u → MemZ a u → MemZ b u →
      PairInZ f g g' → PairInZ f a a' → PairInZ f b b' → PairInZ g a b → PairInZ g' a' b') :
    ∀ g a b g' a' b' : M, MemZ g (jApp u) → MemZ a (jApp u) → MemZ b (jApp u) →
      PairInZ (jApp f) g g' → PairInZ (jApp f) a a' → PairInZ (jApp f) b b' →
      PairInZ g a b → PairInZ g' a' b' := by
  let v : ℕ → M := Function.update (Function.update (fun _ => f) 0 f) 1 u
  have h1 : Formula.Realize (isPairInPresF 0 1) v := by
    rw [r_isPairInPresF v (Or.inl (by omega)) (Or.inl (by omega))]; simpa [v] using h
  have h2 := (ax_elem hM (isPairInPresF 0 1) v).mp h1
  rw [r_isPairInPresF (jApp ∘ v) (Or.inl (by omega)) (Or.inl (by omega))] at h2
  simpa [v] using h2

private lemma j_hasValPres {f u : M}
    (h : ∀ g x B g' x' B' : M, MemZ g u → MemZ x u → MemZ B u →
      PairInZ f g g' → PairInZ f x x' → PairInZ f B B' →
      ((∃ y : M, MemZ y B ∧ PairInZ g x y) ↔ (∃ y' : M, MemZ y' B' ∧ PairInZ g' x' y'))) :
    ∀ g x B g' x' B' : M, MemZ g (jApp u) → MemZ x (jApp u) → MemZ B (jApp u) →
      PairInZ (jApp f) g g' → PairInZ (jApp f) x x' → PairInZ (jApp f) B B' →
      ((∃ y : M, MemZ y B ∧ PairInZ g x y) ↔ (∃ y' : M, MemZ y' B' ∧ PairInZ g' x' y')) := by
  let v : ℕ → M := Function.update (Function.update (fun _ => f) 0 f) 1 u
  have h1 : Formula.Realize (isHasValPresF 0 1) v := by
    rw [r_isHasValPresF v (Or.inl (by omega)) (Or.inl (by omega))]; simpa [v] using h
  have h2 := (ax_elem hM (isHasValPresF 0 1) v).mp h1
  rw [r_isHasValPresF (jApp ∘ v) (Or.inl (by omega)) (Or.inl (by omega))] at h2
  simpa [v] using h2

private lemma j_ordPres {f u : M}
    (h : ∀ α α' : M, MemZ α u → PairInZ f α α' → IsOrdZ α → IsOrdZ α') :
    ∀ α α' : M, MemZ α (jApp u) → PairInZ (jApp f) α α' → IsOrdZ α → IsOrdZ α' := by
  let v : ℕ → M := Function.update (Function.update (fun _ => f) 0 f) 1 u
  have h1 : Formula.Realize (isOrdPresF 0 1) v := by
    rw [r_isOrdPresF v (Or.inl (by omega)) (Or.inl (by omega))]; simpa [v] using h
  have h2 := (ax_elem hM (isOrdPresF 0 1) v).mp h1
  rw [r_isOrdPresF (jApp ∘ v) (Or.inl (by omega)) (Or.inl (by omega))] at h2
  simpa [v] using h2

private lemma j_funPres {f u : M}
    (h : ∀ g A B g' A' B' : M, MemZ g u → MemZ A u → MemZ B u →
      PairInZ f g g' → PairInZ f A A' → PairInZ f B B' → IsFunZ g A B → IsFunZ g' A' B') :
    ∀ g A B g' A' B' : M, MemZ g (jApp u) → MemZ A (jApp u) → MemZ B (jApp u) →
      PairInZ (jApp f) g g' → PairInZ (jApp f) A A' → PairInZ (jApp f) B B' →
      IsFunZ g A B → IsFunZ g' A' B' := by
  let v : ℕ → M := Function.update (Function.update (fun _ => f) 0 f) 1 u
  have h1 : Formula.Realize (isFunPresF 0 1) v := by
    rw [r_isFunPresF v (Or.inl (by omega)) (Or.inl (by omega))]; simpa [v] using h
  have h2 := (ax_elem hM (isFunPresF 0 1) v).mp h1
  rw [r_isFunPresF (jApp ∘ v) (Or.inl (by omega)) (Or.inl (by omega))] at h2
  simpa [v] using h2

private lemma j_injPres {f u : M}
    (h : ∀ g A B g' A' B' : M, MemZ g u → MemZ A u → MemZ B u →
      PairInZ f g g' → PairInZ f A A' → PairInZ f B B' → IsInjZ g A B → IsInjZ g' A' B') :
    ∀ g A B g' A' B' : M, MemZ g (jApp u) → MemZ A (jApp u) → MemZ B (jApp u) →
      PairInZ (jApp f) g g' → PairInZ (jApp f) A A' → PairInZ (jApp f) B B' →
      IsInjZ g A B → IsInjZ g' A' B' := by
  let v : ℕ → M := Function.update (Function.update (fun _ => f) 0 f) 1 u
  have h1 : Formula.Realize (isInjPresF 0 1) v := by
    rw [r_isInjPresF v (Or.inl (by omega)) (Or.inl (by omega))]; simpa [v] using h
  have h2 := (ax_elem hM (isInjPresF 0 1) v).mp h1
  rw [r_isInjPresF (jApp ∘ v) (Or.inl (by omega)) (Or.inl (by omega))] at h2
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

/-! #### `ω`, induction, generic `ω`-recursion, and shift-addition `r + d` -/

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

private lemma omega_zero_or_succ {w : M} (hw : IsOmegaZ w) :
    ∀ n : M, MemZ n w → IsEmpZ n ∨ ∃ k : M, MemZ k w ∧ IsSuccZ n k := by
  let zsF : SFormulaJ := incl.onBoundedFormula (isEmpty 0) ⊔
    exJ 20 (memJ 20 1 ⊓ incl.onBoundedFormula (isSucc 0 20))
  have hSafe : SafeJ zsF :=
    bandJ_sup (bandJ_of_band (band_isEmpty (Or.inl (by omega))))
      (bandJ_exJ (bandJ_inf (bandJ_memJ (Or.inl (by omega)) (Or.inl (by omega)))
        (bandJ_of_band (band_isSucc (Or.inl (by omega)) (Or.inl (by omega))))))
  let vw : ℕ → M := Function.update (fun _ => w) 1 w
  have hr : ∀ n : M, Formula.Realize zsF (Function.update vw 0 n) ↔
      IsEmpZ n ∨ ∃ k : M, MemZ k w ∧ IsSuccZ n k := fun n => by
    simp only [zsF, Formula.realize_sup, realize_exJ, Formula.realize_inf, realize_memJ,
      realize_onBoundedFormula_formula, r_isEmpty (x := 0) _ (by omega),
      r_isSucc (s := 0) (z := 20) _ (by omega) (by omega), vw]
    simp
  intro n hnw
  exact (hr n).mp (omega_indJ hM hw zsF hSafe vw
    (fun e he => (hr e).mpr (Or.inl he))
    (fun k s hkw hs _ => (hr s).mpr (Or.inr ⟨k, hkw, hs⟩)) n hnw)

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
    have hst : ∀ (i i' y₁ y₂ : M),
        Formula.Realize stepF
          (Function.update (Function.update (Function.update (Function.update
            (Function.update (Function.update (Function.update va 0 n) 1 g) 20 s) 22 i) 26 i') 23 y₁) 24 y₂) ↔
        y₂ = step y₁ := fun i i' y₁ y₂ => by
      rw [← hstep_r va y₁ y₂]
      exact realize_congr_freeVar fun k hk => by
        rcases hStepFv k hk with rfl | rfl <;> simp
    simp only [hst, va, Function.update_self,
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
        rw [emp_uniq hM he' he]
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
    rw [emp_uniq hM he he₀]
    obtain ⟨g, hg⟩ := hex e₀ he₀w
    exact (hf_pair e₀ a₀).mpr ⟨e₀, g, he₀w, hg, hg.choose_spec.2.2.2.2.1 e₀ he₀⟩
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

/-- Shift-addition `A_r : d ↦ r + d` on `w` for any fixed `r ∈ w`. -/
private lemma omega_add_seq {w r : M} (hw : IsOmegaZ w) (hrw : MemZ r w) :
    ∃ A : M,
      (∀ d : M, MemZ d w → ∃ y : M, MemZ y w ∧ PairInZ A d y) ∧
      (∀ d y₁ y₂ : M, MemZ d w → PairInZ A d y₁ → PairInZ A d y₂ → y₁ = y₂) ∧
      (∀ e : M, IsEmpZ e → PairInZ A e r) ∧
      (∀ d sd y sy : M, MemZ d w → IsSuccZ sd d → PairInZ A d y → PairInZ A sd sy → IsSuccZ sy y) ∧
      (∀ d₁ d₂ y₁ y₂ : M, MemZ d₁ w → MemZ d₂ w → PairInZ A d₁ y₁ → PairInZ A d₂ y₂ →
        (MemZ d₁ d₂ ↔ MemZ y₁ y₂) ∧ (d₁ = d₂ ↔ y₁ = y₂)) ∧
      (∀ m : M, MemZ m w → (MemZ r m ∨ r = m) → ∃ d : M, MemZ d w ∧ PairInZ A d m) := by
  let stepF : SFormulaJ := incl.onBoundedFormula (isSucc 24 23)
  have hStepSafe : StepSafeJ stepF :=
    bandJ_of_band (band_isSucc (Or.inl (by omega)) (Or.inl (by omega)))
  have hStepFv : ∀ k : ℕ, k ∈ stepF.freeVarFinset → k = 23 ∨ k = 24 := by
    intro k hk
    have h1 := mem_freeVarFinset_onBoundedFormula incl _ hk
    obtain ⟨h2, hne⟩ := mem_freeVarFinset_all h1
    rcases mem_freeVarFinset_iff h2 with h3 | h4
    · rcases mem_freeVarFinset_mem h3 with rfl | rfl
      · exact absurd rfl hne
      · exact Or.inr rfl
    · rcases mem_freeVarFinset_sup h4 with h5 | h6
      · rcases mem_freeVarFinset_mem h5 with rfl | rfl
        · exact absurd rfl hne
        · exact Or.inl rfl
      · rcases mem_freeVarFinset_eq h6 with rfl | rfl
        · exact absurd rfl hne
        · exact Or.inl rfl
  let step : M → M := fun x => Classical.choose (exists_succ hM x)
  have hstep_s : ∀ x : M, IsSuccZ (step x) x := fun x => Classical.choose_spec (exists_succ hM x)
  have hstep_r : ∀ (v : ℕ → M) (y₁ y₂ : M),
      Formula.Realize stepF (Function.update (Function.update v 23 y₁) 24 y₂) ↔ y₂ = step y₁ := by
    intro v y₁ y₂
    simp only [stepF, realize_onBoundedFormula_formula, r_isSucc (s := 24) (z := 23) _ (by omega) (by omega),
      Function.update_self, Function.update_of_ne (by omega : (23 : ℕ) ≠ 24)]
    exact ⟨fun hs => succ_uniq hM hs (hstep_s y₁), fun h => h ▸ hstep_s y₁⟩
  obtain ⟨A, htot, hfun, hzero, hst⟩ := omega_recJ hM hw stepF hStepSafe hStepFv step hstep_r r
  have hmemw : ∀ d y : M, MemZ d w → PairInZ A d y → MemZ y w := by
    let inWF : SFormulaJ := allJ 20 (incl.onBoundedFormula (pairIn 1 0 20) ⟹ memJ 20 2)
    have hSafe : SafeJ inWF :=
      bandJ_allJ (bandJ_imp (bandJ_of_band (band_pairIn (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega))))
        (bandJ_memJ (Or.inl (by omega)) (Or.inl (by omega))))
    let env : ℕ → M := Function.update (Function.update (fun _ => w) 1 A) 2 w
    have hr : ∀ d : M, Formula.Realize inWF (Function.update env 0 d) ↔
        ∀ y : M, PairInZ A d y → MemZ y w := fun d => by
      simp only [inWF, realize_allJ, Formula.realize_imp, realize_memJ, realize_onBoundedFormula_formula,
        r_pairIn (f := 1) (a := 0) (b := 20) _ (by omega)
          ⟨by omega, by omega, by omega, by omega⟩ ⟨by omega, by omega, by omega⟩, env]
      simp
    intro d y hdw hdy
    refine (hr d).mp (omega_indJ hM hw inWF hSafe env ?_ ?_ d hdw) y hdy
    · intro e he
      refine (hr e).mpr fun y hey => ?_
      obtain ⟨e₀, he₀, he₀w⟩ := hw.1.1
      rw [hfun e y r (emp_uniq hM he he₀ ▸ he₀w) hey (hzero e he)]
      exact hrw
    · intro k sk hkw hsk ih
      refine (hr sk).mpr fun y hsky => ?_
      obtain ⟨yk, hyk⟩ := htot k hkw
      have hykw : MemZ yk w := (hr k).mp ih yk hyk
      rw [hst k sk yk y hkw hsk hyk hsky]
      obtain ⟨s', hs', hs'w⟩ := hw.1.2 yk hykw
      exact succ_uniq hM (hstep_s yk) hs' ▸ hs'w
  have hstep_succ : ∀ d sd y sy : M, MemZ d w → IsSuccZ sd d → PairInZ A d y → PairInZ A sd sy →
      IsSuccZ sy y := fun d sd y sy hdw hsd hdy hsdy =>
    hst d sd y sy hdw hsd hdy hsdy ▸ hstep_s y
  have hmono : ∀ d₁ d₂ y₁ y₂ : M, MemZ d₁ w → MemZ d₂ w → PairInZ A d₁ y₁ → PairInZ A d₂ y₂ →
      MemZ d₁ d₂ → MemZ y₁ y₂ := by
    let monoF : SFormulaJ := allJ 20 (allJ 21 (allJ 22
      ((memJ 20 0 ⊓ incl.onBoundedFormula (pairIn 1 20 21) ⊓ incl.onBoundedFormula (pairIn 1 0 22)) ⟹
        memJ 21 22)))
    have hSafe : SafeJ monoF :=
      bandJ_allJ (bandJ_allJ (bandJ_allJ (bandJ_imp (bandJ_inf (bandJ_inf
        (bandJ_memJ (Or.inl (by omega)) (Or.inl (by omega)))
        (bandJ_of_band (band_pairIn (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega)))))
        (bandJ_of_band (band_pairIn (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega)))))
        (bandJ_memJ (Or.inl (by omega)) (Or.inl (by omega))))))
    let env : ℕ → M := Function.update (fun _ => A) 1 A
    have hr : ∀ d₂ : M, Formula.Realize monoF (Function.update env 0 d₂) ↔
        ∀ d₁ y₁ y₂ : M, MemZ d₁ d₂ → PairInZ A d₁ y₁ → PairInZ A d₂ y₂ → MemZ y₁ y₂ := fun d₂ => by
      simp only [monoF, realize_allJ, Formula.realize_imp, Formula.realize_inf, realize_memJ,
        realize_onBoundedFormula_formula,
        r_pairIn (f := 1) (a := 20) (b := 21) _ (by omega)
          ⟨by omega, by omega, by omega, by omega⟩ ⟨by omega, by omega, by omega⟩,
        r_pairIn (f := 1) (a := 0) (b := 22) _ (by omega)
          ⟨by omega, by omega, by omega, by omega⟩ ⟨by omega, by omega, by omega⟩, env]
      simp [and_imp]
    intro d₁ d₂ y₁ y₂ _ hd₂w h1 h2 hlt
    refine (hr d₂).mp (omega_indJ hM hw monoF hSafe env ?_ ?_ d₂ hd₂w) d₁ y₁ y₂ hlt h1 h2
    · intro e he; exact (hr e).mpr fun d₁ _ _ hd₁ => absurd hd₁ (he d₁)
    · intro k sk hkw hsk ih
      have ih' := (hr k).mp ih
      refine (hr sk).mpr fun d₁ y₁ y₂ hd₁sk h1' h2' => ?_
      obtain ⟨yk, hyk⟩ := htot k hkw
      have hsucc : IsSuccZ y₂ yk := hstep_succ k sk yk y₂ hkw hsk hyk h2'
      rcases (hsk d₁).mp hd₁sk with hd₁k | rfl
      · exact (hsucc y₁).mpr (Or.inl (ih' d₁ y₁ yk hd₁k h1' hyk))
      · rw [hfun d₁ y₁ yk hkw h1' hyk]; exact (hsucc yk).mpr (Or.inr rfl)
  have hsurj : ∀ m : M, MemZ m w → (MemZ r m ∨ r = m) → ∃ d : M, MemZ d w ∧ PairInZ A d m := by
    let surjF : SFormulaJ := (memJ 2 0 ⊔ eqJ 2 0) ⟹
      exJ 20 (memJ 20 3 ⊓ incl.onBoundedFormula (pairIn 1 20 0))
    have hSafe : SafeJ surjF :=
      bandJ_imp (bandJ_sup (bandJ_memJ (Or.inl (by omega)) (Or.inl (by omega)))
        (bandJ_eqJ (Or.inl (by omega)) (Or.inl (by omega))))
        (bandJ_exJ (bandJ_inf (bandJ_memJ (Or.inl (by omega)) (Or.inl (by omega)))
          (bandJ_of_band (band_pairIn (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega))))))
    let env : ℕ → M := Function.update (Function.update (Function.update (fun _ => A) 1 A) 2 r) 3 w
    have hr : ∀ m : M, Formula.Realize surjF (Function.update env 0 m) ↔
        ((MemZ r m ∨ r = m) → ∃ d : M, MemZ d w ∧ PairInZ A d m) := fun m => by
      simp only [surjF, Formula.realize_imp, Formula.realize_sup, realize_exJ, Formula.realize_inf,
        realize_memJ, realize_eqJ, realize_onBoundedFormula_formula,
        r_pairIn (f := 1) (a := 20) (b := 0) _ (by omega)
          ⟨by omega, by omega, by omega, by omega⟩ ⟨by omega, by omega, by omega⟩, env]
      simp
    intro m hmw hle
    refine (hr m).mp (omega_indJ hM hw surjF hSafe env ?_ ?_ m hmw) hle
    · intro e he
      refine (hr e).mpr fun hle' => ?_
      rcases hle' with hre | rfl
      · exact absurd hre (he r)
      · obtain ⟨e₀, he₀, he₀w⟩ := hw.1.1
        exact ⟨e₀, he₀w, emp_uniq hM he₀ he ▸ hzero e₀ he₀⟩
    · intro k sk hkw hsk ih
      refine (hr sk).mpr fun hle' => ?_
      rcases hle' with hrsk | rfl
      · rcases (hsk r).mp hrsk with hrk | rfl
        · obtain ⟨d, hdw, hdk⟩ := (hr k).mp ih (Or.inl hrk)
          obtain ⟨sd, hsd, hsdw⟩ := hw.1.2 d hdw
          obtain ⟨y, hy⟩ := htot sd hsdw
          have hys : IsSuccZ y k := hstep_succ d sd k y hdw hsd hdk hy
          exact ⟨sd, hsdw, succ_uniq hM hys hsk ▸ hy⟩
        · obtain ⟨d, hdw, hdr⟩ := (hr r).mp ih (Or.inr rfl)
          obtain ⟨sd, hsd, hsdw⟩ := hw.1.2 d hdw
          obtain ⟨y, hy⟩ := htot sd hsdw
          have hys : IsSuccZ y r := hstep_succ d sd r y hdw hsd hdr hy
          exact ⟨sd, hsdw, succ_uniq hM hys hsk ▸ hy⟩
      · obtain ⟨e₀, he₀, he₀w⟩ := hw.1.1
        exact ⟨e₀, he₀w, hzero e₀ he₀⟩
  refine ⟨A, fun d hdw => let ⟨y, hy⟩ := htot d hdw; ⟨y, hmemw d y hdw hy, hy⟩,
    hfun, hzero, hstep_succ, fun d₁ d₂ y₁ y₂ hd₁w hd₂w h1 h2 => ?_, hsurj⟩
  have hd₁Ord : IsOrdZ d₁ := ord_mem (omega_ord hM hw) hd₁w
  have hd₂Ord : IsOrdZ d₂ := ord_mem (omega_ord hM hw) hd₂w
  refine ⟨⟨hmono d₁ d₂ y₁ y₂ hd₁w hd₂w h1 h2, fun hy => ?_⟩,
    ⟨fun h => hfun d₁ y₁ y₂ hd₁w h1 (h ▸ h2), fun hy => ?_⟩⟩
  · rcases ord_trichotomy hM hd₁Ord hd₂Ord with h | rfl | h
    · exact h
    · rw [hfun d₁ y₁ y₂ hd₁w h1 h2] at hy; exact absurd hy (mem_irrefl hM y₂)
    · exact absurd (hmono d₂ d₁ y₂ y₁ hd₂w hd₁w h2 h1 h) (fun h' => mem_asymm hM hy h')
  · rcases ord_trichotomy hM hd₁Ord hd₂Ord with h | rfl | h
    · exact absurd (hy ▸ hmono d₁ d₂ y₁ y₂ hd₁w hd₂w h1 h2 h) (mem_irrefl hM y₂)
    · rfl
    · exact absurd (hy ▸ hmono d₂ d₁ y₂ y₁ hd₂w hd₁w h2 h1 h) (mem_irrefl hM y₂)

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

private lemma vat_trans {v α : M} (hv : IsVAtZ v α) : IsTransZ v := by
  have ⟨hαOrd, s, hs, hps⟩ := hv
  have ⟨_, a, ha, _, hs_d, _, hs_r⟩ := hs
  have htrans_all : ∀ γ u : M, MemZ γ a → PairInZ s γ u → IsTransZ u := by
    let badF : SFormulaJ := exJ 20 (incl.onBoundedFormula (pairIn 1 0 20) ⊓ ∼(incl.onBoundedFormula (isTransF 20)))
    have hSafe : SafeJ badF :=
      bandJ_exJ (bandJ_inf (bandJ_of_band (band_pairIn (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega))))
        (bandJ_not (bandJ_of_band (band_isTransF (Or.inl (by omega))))))
    obtain ⟨B, hB⟩ := ax_sepJ hM badF 0 (by omega) hSafe a (Function.update (fun _ => s) 1 s)
    have hBspec : ∀ γ : M, MemZ γ B ↔ MemZ γ a ∧ ∃ u : M, PairInZ s γ u ∧ ¬ IsTransZ u := fun γ => by
      rw [hB γ]; refine and_congr_right fun _ => ?_
      simp [badF, realize_exJ, Formula.realize_inf, Formula.realize_not, realize_onBoundedFormula_formula,
        r_pairIn (f := 1) (a := 0) (b := 20) _ (by omega)
          ⟨by omega, by omega, by omega, by omega⟩ ⟨by omega, by omega, by omega⟩,
        r_isTransF (t := 20) _ (Or.inl (by omega))]
    intro γ u hγa hγu
    by_contra hno
    obtain ⟨γ₀, hγ₀B, hmin⟩ := ax_found hM B ⟨γ, (hBspec γ).mpr ⟨hγa, u, hγu, hno⟩⟩
    obtain ⟨hγ₀a, u₀, hu₀, hno₀⟩ := (hBspec γ₀).mp hγ₀B
    apply hno₀
    intro x hxu₀ z hzx
    obtain ⟨δ, hδγ₀, w, hδw, hxw⟩ := (hs_r γ₀ u₀ hγ₀a hu₀ x).mp hxu₀
    have hδa : MemZ δ a := (ord_succ hαOrd ha).1 γ₀ hγ₀a δ hδγ₀
    have hwTrans : IsTransZ w := by
      by_contra hwno
      exact hmin δ hδγ₀ ((hBspec δ).mpr ⟨hδa, w, hδw, hwno⟩)
    exact (hs_r γ₀ u₀ hγ₀a hu₀ z).mpr ⟨δ, hδγ₀, w, hδw, hwTrans z (hxw z hzx)⟩
  exact htrans_all α v ((ha α).mpr (Or.inr rfl)) hps

private lemma ord_mem_vat {s β γ u : M} (hs : IsVSeqZ s β) (hγβ : MemZ γ β ∨ γ = β)
    (hγu : PairInZ s γ u) : ∀ α : M, MemZ α γ → MemZ α u := by
  have ⟨hβOrd, a, ha, _, hs_d, _, hs_r⟩ := hs
  have haOrd : IsOrdZ a := ord_succ hβOrd ha
  let badF : SFormulaJ := exJ 20 (incl.onBoundedFormula (pairIn 1 0 20) ⊓
    exJ 21 (memJ 21 0 ⊓ ∼(memJ 21 20)))
  have hSafe : SafeJ badF :=
    bandJ_exJ (bandJ_inf (bandJ_of_band (band_pairIn (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega))))
      (bandJ_exJ (bandJ_inf (bandJ_memJ (Or.inl (by omega)) (Or.inl (by omega)))
        (bandJ_not (bandJ_memJ (Or.inl (by omega)) (Or.inl (by omega)))))))
  obtain ⟨B, hB⟩ := ax_sepJ hM badF 0 (by omega) hSafe a (Function.update (fun _ => s) 1 s)
  have hBspec : ∀ η : M, MemZ η B ↔ MemZ η a ∧ ∃ w : M, PairInZ s η w ∧ ∃ α : M, MemZ α η ∧ ¬ MemZ α w := fun η => by
    rw [hB η]; refine and_congr_right fun _ => ?_
    simp [badF, realize_exJ, Formula.realize_inf, Formula.realize_not, realize_memJ,
      realize_onBoundedFormula_formula,
      r_pairIn (f := 1) (a := 0) (b := 20) _ (by omega)
        ⟨by omega, by omega, by omega, by omega⟩ ⟨by omega, by omega, by omega⟩]
  intro α hαγ
  by_contra hno
  obtain ⟨η, hηB, hmin⟩ := ax_found hM B ⟨γ, (hBspec γ).mpr ⟨(ha γ).mpr hγβ, u, hγu, α, hαγ, hno⟩⟩
  obtain ⟨hηa, w, hw, α₀, hα₀η, hα₀no⟩ := (hBspec η).mp hηB
  have hα₀a : MemZ α₀ a := haOrd.1 η hηa α₀ hα₀η
  obtain ⟨w₀, hw₀⟩ := hs_d α₀ hα₀a
  have hsub : SubZ α₀ w₀ := fun ξ hξα₀ => by
    by_contra hξno
    exact hmin α₀ hα₀η ((hBspec α₀).mpr ⟨hα₀a, w₀, hw₀, ξ, hξα₀, hξno⟩)
  exact hα₀no ((hs_r η w hηa hw α₀).mpr ⟨α₀, hα₀η, w₀, hw₀, hsub⟩)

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

private lemma vat_sing_dbl_mem_lim {β s v x y : M} (hβ : IsLimOrdZ β) (hs : IsVSeqZ s β)
    (hv : PairInZ s β v) (hx : MemZ x v) (hy : MemZ y v) :
    (∀ sg : M, IsSingZ sg x → MemZ sg v) ∧ (∀ db : M, IsDblZ db x y → MemZ db v) := by
  obtain ⟨p, hp⟩ := exists_kpair hM x y
  have hpv : MemZ p v := vat_kpair_mem_lim hM hβ hs hv hx hy hp
  have hvTrans : IsTransZ v := vat_trans hM ⟨hβ.1, s, hs, hv⟩
  exact ⟨fun sg hsg => hvTrans p hpv sg ((hp sg).mpr (Or.inl hsg)),
    fun db hdb => hvTrans p hpv db ((hp db).mpr (Or.inr hdb))⟩

/-! #### General non-transitive Mostowski collapse and Hartogs successor -/

private lemma wf_collapse {A R : M} (hWF : IsWFRel A R) :
    ∃ g : M, IsGoodCol g A R ∧ ∀ x : M, MemZ x A → ∃ v : M, PairInZ g x v := by
  have hagree : ∀ f₁ f₂ : M, IsGoodCol f₁ A R → IsGoodCol f₂ A R →
      ∀ x v₁ v₂ : M, MemZ x A → PairInZ f₁ x v₁ → PairInZ f₂ x v₂ → v₁ = v₂ := by
    intro f₁ f₂ hf₁ hf₂ x₀ v₁₀ v₂₀ hx₀ h1₀ h2₀
    by_contra hne₀
    let badF : SFormulaJ := exJ 20 (exJ 21
      (incl.onBoundedFormula (pairIn 1 0 20) ⊓ incl.onBoundedFormula (pairIn 2 0 21) ⊓ ∼(eqJ 20 21)))
    have hSafe : SafeJ badF :=
      bandJ_exJ (bandJ_exJ (bandJ_inf (bandJ_inf
        (bandJ_of_band (band_pairIn (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega))))
        (bandJ_of_band (band_pairIn (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega)))))
        (bandJ_not (bandJ_eqJ (Or.inl (by omega)) (Or.inl (by omega))))))
    let env : ℕ → M := Function.update (Function.update (fun _ => f₁) 1 f₁) 2 f₂
    obtain ⟨B, hB⟩ := ax_sepJ hM badF 0 (by omega) hSafe A env
    have hBspec : ∀ x : M, MemZ x B ↔ MemZ x A ∧ ∃ v₁ v₂ : M, PairInZ f₁ x v₁ ∧ PairInZ f₂ x v₂ ∧ v₁ ≠ v₂ := fun x => by
      rw [hB x]; refine and_congr_right fun _ => ?_
      simp [badF, realize_exJ, Formula.realize_inf, Formula.realize_not, realize_eqJ,
        realize_onBoundedFormula_formula,
        r_pairIn (f := 1) (a := 0) (b := 20) _ (by omega)
          ⟨by omega, by omega, by omega, by omega⟩ ⟨by omega, by omega, by omega⟩,
        r_pairIn (f := 2) (a := 0) (b := 21) _ (by omega)
          ⟨by omega, by omega, by omega, by omega⟩ ⟨by omega, by omega, by omega⟩, env, and_assoc]
    obtain ⟨m, hmB, hmin⟩ := hWF.2 B (fun x hx => ((hBspec x).mp hx).1)
      ⟨x₀, (hBspec x₀).mpr ⟨hx₀, v₁₀, v₂₀, h1₀, h2₀, hne₀⟩⟩
    obtain ⟨hmA, v₁, v₂, hv₁, hv₂, hne⟩ := (hBspec m).mp hmB
    refine hne (ax_ext hM v₁ v₂ fun z => ?_)
    rw [hf₁.2.2.2 m v₁ hmA hv₁ z, hf₂.2.2.2 m v₂ hmA hv₂ z]
    constructor
    · rintro ⟨y, hyA, hRym, hyz⟩
      obtain ⟨z₂, hyz₂⟩ := hf₂.2.2.1 m y hmA hyA hRym ⟨v₂, hv₂⟩
      have hzeq : z = z₂ := by
        by_contra hzne
        exact hmin y ((hBspec y).mpr ⟨hyA, z, z₂, hyz, hyz₂, hzne⟩) hRym
      exact ⟨y, hyA, hRym, hzeq ▸ hyz₂⟩
    · rintro ⟨y, hyA, hRym, hyz⟩
      obtain ⟨z₁, hyz₁⟩ := hf₁.2.2.1 m y hmA hyA hRym ⟨v₁, hv₁⟩
      have hzeq : z₁ = z := by
        by_contra hzne
        exact hmin y ((hBspec y).mpr ⟨hyA, z₁, z, hyz₁, hyz, hzne⟩) hRym
      exact ⟨y, hyA, hRym, hzeq ▸ hyz₁⟩
  let defF : SFormulaJ := exJ 20 (exJ 21
    (incl.onBoundedFormula (isGoodColF 20 2 3) ⊓ incl.onBoundedFormula (pairIn 20 0 21)))
  have hSafeDef : SafeJ defF :=
    bandJ_exJ (bandJ_exJ (bandJ_inf
      (bandJ_of_band (band_isGoodColF (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega))))
      (bandJ_of_band (band_pairIn (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega))))))
  let envAR : ℕ → M := Function.update (Function.update (fun _ => A) 2 A) 3 R
  obtain ⟨D, hD⟩ := ax_sepJ hM defF 0 (by omega) hSafeDef A envAR
  have hDspec : ∀ x : M, MemZ x D ↔ MemZ x A ∧ ∃ f v : M, IsGoodCol f A R ∧ PairInZ f x v := fun x => by
    rw [hD x]; refine and_congr_right fun _ => ?_
    simp [defF, realize_exJ, Formula.realize_inf, realize_onBoundedFormula_formula,
      r_isGoodColF (f := 20) (A := 2) (R := 3) _ (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega)),
      r_pairIn (f := 20) (a := 0) (b := 21) _ (by omega)
        ⟨by omega, by omega, by omega, by omega⟩ ⟨by omega, by omega, by omega⟩, envAR]
  let valF : SFormulaJ := exJ 20
    (incl.onBoundedFormula (isGoodColF 20 2 3) ⊓ incl.onBoundedFormula (pairIn 20 0 1))
  have hStepVal : StepSafeJ valF :=
    bandJ_exJ (bandJ_inf
      (bandJ_of_band (band_isGoodColF (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega))))
      (bandJ_of_band (band_pairIn (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega)))))
  have hval_r : ∀ x v : M, Formula.Realize valF (Function.update (Function.update envAR 0 x) 1 v) ↔
      ∃ f : M, IsGoodCol f A R ∧ PairInZ f x v := fun x v => by
    simp [valF, realize_exJ, Formula.realize_inf, realize_onBoundedFormula_formula,
      r_isGoodColF (f := 20) (A := 2) (R := 3) _ (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega)),
      r_pairIn (f := 20) (a := 0) (b := 1) _ (by omega)
        ⟨by omega, by omega, by omega, by omega⟩ ⟨by omega, by omega, by omega⟩, envAR]
  obtain ⟨g, hg_mem, hg_pair⟩ := ax_graphJ hM valF hStepVal D envAR (fun x hxD => by
    obtain ⟨hxA, f, v, hf, hxv⟩ := (hDspec x).mp hxD
    refine ⟨v, (hval_r x v).mpr ⟨f, hf, hxv⟩, fun v' hv' => ?_⟩
    obtain ⟨f', hf', hxv'⟩ := (hval_r x v').mp hv'
    exact hagree f' f hf' hf x v' v hxA hxv' hxv)
  have hg_good : IsGoodCol g A R := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro p hpg
      obtain ⟨x, v, hxD, hp, _⟩ := (hg_mem p).mp hpg
      exact ⟨x, v, ((hDspec x).mp hxD).1, hp⟩
    · intro x v₁ v₂ h1 h2
      obtain ⟨hxD, h1'⟩ := (hg_pair x v₁).mp h1
      obtain ⟨_, h2'⟩ := (hg_pair x v₂).mp h2
      obtain ⟨f₁, hf₁, hx1⟩ := (hval_r x v₁).mp h1'
      obtain ⟨f₂, hf₂, hx2⟩ := (hval_r x v₂).mp h2'
      exact hagree f₁ f₂ hf₁ hf₂ x v₁ v₂ ((hDspec x).mp hxD).1 hx1 hx2
    · intro x y hxA hyA hRyx ⟨v, hxv⟩
      obtain ⟨_, h1'⟩ := (hg_pair x v).mp hxv
      obtain ⟨f, hf, hfxv⟩ := (hval_r x v).mp h1'
      obtain ⟨u, hfyu⟩ := hf.2.2.1 x y hxA hyA hRyx ⟨v, hfxv⟩
      exact ⟨u, (hg_pair y u).mpr ⟨(hDspec y).mpr ⟨hyA, f, u, hf, hfyu⟩, (hval_r y u).mpr ⟨f, hf, hfyu⟩⟩⟩
    · intro x v hxA hxv z
      obtain ⟨_, h1'⟩ := (hg_pair x v).mp hxv
      obtain ⟨f, hf, hfxv⟩ := (hval_r x v).mp h1'
      rw [hf.2.2.2 x v hxA hfxv z]
      constructor
      · rintro ⟨y, hyA, hRyx, hfyz⟩
        exact ⟨y, hyA, hRyx, (hg_pair y z).mpr ⟨(hDspec y).mpr ⟨hyA, f, z, hf, hfyz⟩, (hval_r y z).mpr ⟨f, hf, hfyz⟩⟩⟩
      · rintro ⟨y, hyA, hRyx, hgyz⟩
        obtain ⟨u, hfyu⟩ := hf.2.2.1 x y hxA hyA hRyx ⟨v, hfxv⟩
        obtain ⟨_, h2'⟩ := (hg_pair y z).mp hgyz
        obtain ⟨f₂, hf₂, hf₂yz⟩ := (hval_r y z).mp h2'
        have hzu : z = u := hagree f₂ f hf₂ hf y z u hyA hf₂yz hfyu
        exact ⟨y, hyA, hRyx, hzu ▸ hfyu⟩
  have htot : ∀ x : M, MemZ x A → ∃ v : M, PairInZ g x v := by
    intro x₀ hx₀A
    by_contra hno₀
    let notDF : SFormulaJ := ∼(memJ 0 1)
    have hSafeU : SafeJ notDF := bandJ_not (bandJ_memJ (Or.inl (by omega)) (Or.inl (by omega)))
    obtain ⟨U, hU⟩ := ax_sepJ hM notDF 0 (by omega) hSafeU A (Function.update (fun _ => D) 1 D)
    have hUspec : ∀ x : M, MemZ x U ↔ MemZ x A ∧ ¬ MemZ x D := fun x => by
      rw [hU x]; simp [notDF, realize_memJ]
    have hx₀notD : ¬ MemZ x₀ D := fun hx₀D => by
      obtain ⟨_, f, v, hf, hfv⟩ := (hDspec x₀).mp hx₀D
      exact hno₀ ⟨v, (hg_pair x₀ v).mpr ⟨hx₀D, (hval_r x₀ v).mpr ⟨f, hf, hfv⟩⟩⟩
    obtain ⟨m, hmU, hmin⟩ := hWF.2 U (fun x hx => ((hUspec x).mp hx).1) ⟨x₀, (hUspec x₀).mpr ⟨hx₀A, hx₀notD⟩⟩
    obtain ⟨hmA, hmnotD⟩ := (hUspec m).mp hmU
    have hpredD : ∀ y : M, MemZ y A → PairInZ R y m → MemZ y D := by
      intro y hyA hRym
      by_contra hynotD
      exact hmin y ((hUspec y).mpr ⟨hyA, hynotD⟩) hRym
    let predF : SFormulaJ := incl.onBoundedFormula (pairIn 1 0 2)
    have hSafeP : SafeJ predF :=
      bandJ_of_band (band_pairIn (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega)))
    let envRm : ℕ → M := Function.update (Function.update (fun _ => R) 1 R) 2 m
    obtain ⟨Pred, hPred⟩ := ax_sepJ hM predF 0 (by omega) hSafeP A envRm
    have hPredSpec : ∀ y : M, MemZ y Pred ↔ MemZ y A ∧ PairInZ R y m := fun y => by
      rw [hPred y]; refine and_congr_right fun _ => ?_
      simp [predF, realize_onBoundedFormula_formula,
        r_pairIn (f := 1) (a := 0) (b := 2) _ (by omega)
          ⟨by omega, by omega, by omega, by omega⟩ ⟨by omega, by omega, by omega⟩, envRm]
    let gValF : SFormulaJ := incl.onBoundedFormula (pairIn 2 0 1)
    have hStepG : StepSafeJ gValF :=
      bandJ_of_band (band_pairIn (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega)))
    let envG : ℕ → M := Function.update (fun _ => g) 2 g
    have hg_r : ∀ y z : M, Formula.Realize gValF (Function.update (Function.update envG 0 y) 1 z) ↔
        PairInZ g y z := fun y z => by
      simp [gValF, realize_onBoundedFormula_formula,
        r_pairIn (f := 2) (a := 0) (b := 1) _ (by omega)
          ⟨by omega, by omega, by omega, by omega⟩ ⟨by omega, by omega, by omega⟩, envG]
    obtain ⟨α, hα⟩ := ax_repl_exactJ hM gValF hStepG Pred envG (fun y hyP => by
      obtain ⟨hyA, hRym⟩ := (hPredSpec y).mp hyP
      have hyD : MemZ y D := hpredD y hyA hRym
      obtain ⟨_, f, z, hf, hfz⟩ := (hDspec y).mp hyD
      have hgyz : PairInZ g y z := (hg_pair y z).mpr ⟨hyD, (hval_r y z).mpr ⟨f, hf, hfz⟩⟩
      exact ⟨z, (hg_r y z).mpr hgyz, fun z' hz' => hg_good.2.1 y z' z ((hg_r y z').mp hz') hgyz⟩)
    have hαspec : ∀ z : M, MemZ z α ↔ ∃ y : M, MemZ y A ∧ PairInZ R y m ∧ PairInZ g y z := fun z => by
      rw [hα z]
      constructor
      · rintro ⟨y, hyP, hz⟩
        obtain ⟨hyA, hRym⟩ := (hPredSpec y).mp hyP
        exact ⟨y, hyA, hRym, (hg_r y z).mp hz⟩
      · rintro ⟨y, hyA, hRym, hgyz⟩
        exact ⟨y, (hPredSpec y).mpr ⟨hyA, hRym⟩, (hg_r y z).mpr hgyz⟩
    obtain ⟨pnew, hpnew⟩ := exists_kpair hM m α
    obtain ⟨sp, hsp⟩ := exists_sing hM pnew
    obtain ⟨g', hg'⟩ := exists_bunion hM g sp
    have hnotgm : ∀ v : M, ¬ PairInZ g m v := fun v hmv => hmnotD ((hg_pair m v).mp hmv).1
    have hg'_pair : ∀ x v : M, PairInZ g' x v ↔ PairInZ g x v ∨ (x = m ∧ v = α) := fun x v => by
      constructor
      · rintro ⟨p, hp, hpg'⟩
        rcases (hg' p).mp hpg' with hpg | hpsp
        · exact Or.inl ⟨p, hp, hpg⟩
        · rw [(hsp p).mp hpsp] at hp; exact Or.inr (kpair_inj hM hp hpnew)
      · rintro (⟨p, hp, hpg⟩ | ⟨rfl, rfl⟩)
        · exact ⟨p, hp, (hg' p).mpr (Or.inl hpg)⟩
        · exact ⟨pnew, hpnew, (hg' pnew).mpr (Or.inr ((hsp pnew).mpr rfl))⟩
    have hg'_good : IsGoodCol g' A R := by
      refine ⟨?_, ?_, ?_, ?_⟩
      · intro p hpg'
        rcases (hg' p).mp hpg' with hpg | hpsp
        · exact hg_good.1 p hpg
        · rw [(hsp p).mp hpsp]; exact ⟨m, α, hmA, hpnew⟩
      · intro x v₁ v₂ h1 h2
        rcases (hg'_pair x v₁).mp h1 with h1g | ⟨rfl, rfl⟩
        · rcases (hg'_pair x v₂).mp h2 with h2g | ⟨rfl, rfl⟩
          · exact hg_good.2.1 x v₁ v₂ h1g h2g
          · exact absurd h1g (hnotgm v₁)
        · rcases (hg'_pair x v₂).mp h2 with h2g | ⟨_, rfl⟩
          · exact absurd h2g (hnotgm v₂)
          · rfl
      · intro x y hxA hyA hRyx ⟨v, hxv⟩
        rcases (hg'_pair x v).mp hxv with hxg | ⟨rfl, _⟩
        · obtain ⟨u, hyu⟩ := hg_good.2.2.1 x y hxA hyA hRyx ⟨v, hxg⟩
          exact ⟨u, (hg'_pair y u).mpr (Or.inl hyu)⟩
        · have hyD : MemZ y D := hpredD y hyA hRyx
          obtain ⟨_, f, u, hf, hfu⟩ := (hDspec y).mp hyD
          exact ⟨u, (hg'_pair y u).mpr (Or.inl ((hg_pair y u).mpr ⟨hyD, (hval_r y u).mpr ⟨f, hf, hfu⟩⟩))⟩
      · intro x v hxA hxv z
        rcases (hg'_pair x v).mp hxv with hxg | ⟨rfl, rfl⟩
        · rw [hg_good.2.2.2 x v hxA hxg z]
          constructor
          · rintro ⟨y, hyA, hRyx, hgyz⟩
            exact ⟨y, hyA, hRyx, (hg'_pair y z).mpr (Or.inl hgyz)⟩
          · rintro ⟨y, hyA, hRyx, hg'yz⟩
            rcases (hg'_pair y z).mp hg'yz with hgyz | ⟨rfl, _⟩
            · exact ⟨y, hyA, hRyx, hgyz⟩
            · obtain ⟨u, hmu⟩ := hg_good.2.2.1 x y hxA hmA hRyx ⟨v, hxg⟩
              exact absurd hmu (hnotgm u)
        · rw [hαspec z]
          constructor
          · rintro ⟨y, hyA, hRym, hgyz⟩
            exact ⟨y, hyA, hRym, (hg'_pair y z).mpr (Or.inl hgyz)⟩
          · rintro ⟨y, hyA, hRym, hg'yz⟩
            rcases (hg'_pair y z).mp hg'yz with hgyz | ⟨rfl, _⟩
            · exact ⟨y, hyA, hRym, hgyz⟩
            · exact absurd hRym (hWF.1 y hmA)
    exact hmnotD ((hDspec m).mpr ⟨hmA, g', α, hg'_good, (hg'_pair m α).mpr (Or.inr ⟨rfl, rfl⟩)⟩)
  exact ⟨g, hg_good, htot⟩

private lemma wf_collapse_ext {A R : M} (hWF : IsWFRel A R)
    (hExt : ∀ x y : M, MemZ x A → MemZ y A →
      (∀ z : M, MemZ z A → (PairInZ R z x ↔ PairInZ R z y)) → x = y) :
    ∃ g N : M, IsTransZ N ∧ IsGraphFunZ g A N ∧
      (∀ v : M, MemZ v N ↔ ∃ x : M, MemZ x A ∧ PairInZ g x v) ∧
      (∀ x y gx gy : M, MemZ x A → MemZ y A → PairInZ g x gx → PairInZ g y gy →
        (PairInZ R x y ↔ MemZ gx gy) ∧ (x = y ↔ gx = gy)) := by
  obtain ⟨g, hg_good, hg_tot⟩ := wf_collapse hM hWF
  have hg_inj : ∀ x y v : M, MemZ x A → MemZ y A → PairInZ g x v → PairInZ g y v → x = y := by
    intro x₀ y₀ v₀ hx₀ hy₀ h1₀ h2₀
    by_contra hne₀
    let dupF : SFormulaJ := exJ 20 (memJ 20 1 ⊓ ∼(eqJ 0 20) ⊓
      exJ 21 (incl.onBoundedFormula (pairIn 2 0 21) ⊓ incl.onBoundedFormula (pairIn 2 20 21)))
    have hSafe : SafeJ dupF :=
      bandJ_exJ (bandJ_inf (bandJ_inf (bandJ_memJ (Or.inl (by omega)) (Or.inl (by omega)))
        (bandJ_not (bandJ_eqJ (Or.inl (by omega)) (Or.inl (by omega)))))
        (bandJ_exJ (bandJ_inf
          (bandJ_of_band (band_pairIn (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega))))
          (bandJ_of_band (band_pairIn (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega)))))))
    let env : ℕ → M := Function.update (Function.update (fun _ => A) 1 A) 2 g
    obtain ⟨B, hB⟩ := ax_sepJ hM dupF 0 (by omega) hSafe A env
    have hBspec : ∀ x : M, MemZ x B ↔ MemZ x A ∧ ∃ y : M, MemZ y A ∧ x ≠ y ∧
        ∃ v : M, PairInZ g x v ∧ PairInZ g y v := fun x => by
      rw [hB x]; refine and_congr_right fun _ => ?_
      simp [dupF, realize_exJ, Formula.realize_inf, Formula.realize_not, realize_memJ, realize_eqJ,
        realize_onBoundedFormula_formula,
        r_pairIn (f := 2) (a := 0) (b := 21) _ (by omega)
          ⟨by omega, by omega, by omega, by omega⟩ ⟨by omega, by omega, by omega⟩,
        r_pairIn (f := 2) (a := 20) (b := 21) _ (by omega)
          ⟨by omega, by omega, by omega, by omega⟩ ⟨by omega, by omega, by omega⟩, env, and_assoc]
    obtain ⟨x, hxB, hmin⟩ := hWF.2 B (fun a ha => ((hBspec a).mp ha).1)
      ⟨x₀, (hBspec x₀).mpr ⟨hx₀, y₀, hy₀, hne₀, v₀, h1₀, h2₀⟩⟩
    obtain ⟨hxA, y, hyA, hxy, v, hxv, hyv⟩ := (hBspec x).mp hxB
    apply hxy
    refine hExt x y hxA hyA fun z hzA => ⟨fun hRzx => ?_, fun hRzy => ?_⟩
    · obtain ⟨vz, hzvz⟩ := hg_tot z hzA
      have hvzv : MemZ vz v := (hg_good.2.2.2 x v hxA hxv vz).mpr ⟨z, hzA, hRzx, hzvz⟩
      obtain ⟨w, hwA, hRwy, hwvz⟩ := (hg_good.2.2.2 y v hyA hyv vz).mp hvzv
      by_cases hzw : z = w
      · exact hzw ▸ hRwy
      · exact absurd hRzx (hmin z ((hBspec z).mpr ⟨hzA, w, hwA, hzw, vz, hzvz, hwvz⟩))
    · obtain ⟨vz, hzvz⟩ := hg_tot z hzA
      have hvzv : MemZ vz v := (hg_good.2.2.2 y v hyA hyv vz).mpr ⟨z, hzA, hRzy, hzvz⟩
      obtain ⟨w, hwA, hRwx, hwvz⟩ := (hg_good.2.2.2 x v hxA hxv vz).mp hvzv
      by_cases hzw : z = w
      · exact hzw ▸ hRwx
      · exact absurd hRwx (hmin w ((hBspec w).mpr ⟨hwA, z, hzA, Ne.symm hzw, vz, hwvz, hzvz⟩))
  let valF : SFormulaJ := incl.onBoundedFormula (pairIn 2 0 1)
  have hStepVal : StepSafeJ valF :=
    bandJ_of_band (band_pairIn (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega)))
  let envG : ℕ → M := Function.update (fun _ => g) 2 g
  have hr : ∀ x v : M, Formula.Realize valF (Function.update (Function.update envG 0 x) 1 v) ↔
      PairInZ g x v := fun x v => by
    simp [valF, realize_onBoundedFormula_formula,
      r_pairIn (f := 2) (a := 0) (b := 1) _ (by omega)
        ⟨by omega, by omega, by omega, by omega⟩ ⟨by omega, by omega, by omega⟩, envG]
  obtain ⟨N, hN⟩ := ax_repl_exactJ hM valF hStepVal A envG (fun x hxA => by
    obtain ⟨v, hxv⟩ := hg_tot x hxA
    exact ⟨v, (hr x v).mpr hxv, fun v' hv' => hg_good.2.1 x v' v ((hr x v').mp hv') hxv⟩)
  have hNspec : ∀ v : M, MemZ v N ↔ ∃ x : M, MemZ x A ∧ PairInZ g x v := fun v => by
    rw [hN v]; exact exists_congr fun x => and_congr_right fun _ => hr x v
  refine ⟨g, N, ?_, ⟨⟨fun x hxA => ?_, fun x v₁ v₂ _ h1 h2 => hg_good.2.1 x v₁ v₂ h1 h2⟩, ?_⟩, hNspec, ?_⟩
  · intro v hvN u huv
    obtain ⟨x, hxA, hxv⟩ := (hNspec v).mp hvN
    obtain ⟨y, hyA, _, hyu⟩ := (hg_good.2.2.2 x v hxA hxv u).mp huv
    exact (hNspec u).mpr ⟨y, hyA, hyu⟩
  · obtain ⟨v, hxv⟩ := hg_tot x hxA
    exact ⟨v, (hNspec v).mpr ⟨x, hxA, hxv⟩, hxv⟩
  · intro p hpg
    obtain ⟨x, v, hxA, hp⟩ := hg_good.1 p hpg
    exact ⟨x, v, hxA, (hNspec v).mpr ⟨x, hxA, p, hp, hpg⟩, hp⟩
  · intro x y gx gy hxA hyA hxgx hygy
    refine ⟨⟨fun hRxy => (hg_good.2.2.2 y gy hyA hygy gx).mpr ⟨x, hxA, hRxy, hxgx⟩,
      fun hmem => ?_⟩, ⟨fun h => hg_good.2.1 x gx gy hxgx (h ▸ hygy), fun h => hg_inj x y gx hxA hyA hxgx (h ▸ hygy)⟩⟩
    obtain ⟨w, hwA, hRwy, hwgx⟩ := (hg_good.2.2.2 y gy hyA hygy gx).mp hmem
    rwa [hg_inj x w gx hxA hwA hxgx hwgx]

private lemma exists_iso_ordinal_of_wellOrder {A R : M} (hWO : IsWO A R) :
    ∃ θ : M, IsIsoOrd θ A R := by
  have hWF : IsWFRel A R := ⟨hWO.1, hWO.2.2.2⟩
  have hExt : ∀ x y : M, MemZ x A → MemZ y A →
      (∀ z : M, MemZ z A → (PairInZ R z x ↔ PairInZ R z y)) → x = y := by
    intro x y hxA hyA heq
    by_contra hne
    rcases hWO.2.2.1 x y hxA hyA hne with hxy | hyx
    · exact hWO.1 x hxA ((heq x hxA).mpr hxy)
    · exact hWO.1 y hyA ((heq y hyA).mp hyx)
  obtain ⟨g, θ, hθTrans, hgGraph, hθSpec, hgHom⟩ := wf_collapse_ext hM hWF hExt
  have hθOrd : IsOrdZ θ := by
    refine ⟨hθTrans, fun v hvθ u huv w hwu => ?_⟩
    obtain ⟨x, hxA, hxv⟩ := (hθSpec v).mp hvθ
    obtain ⟨y, hyA, hyu⟩ := (hθSpec u).mp (hθTrans v hvθ u huv)
    obtain ⟨z, hzA, hzw⟩ := (hθSpec w).mp (hθTrans u (hθTrans v hvθ u huv) w hwu)
    have hRyx : PairInZ R y x := (hgHom y x u v hyA hxA hyu hxv).1.mpr huv
    have hRzy : PairInZ R z y := (hgHom z y w u hzA hyA hzw hyu).1.mpr hwu
    exact (hgHom z x w v hzA hxA hzw hxv).1.mp (hWO.2.1 z y x hzA hyA hxA hRzy hRyx)
  refine ⟨θ, hθOrd, g, ⟨hgGraph.1, fun x₁ x₂ y hx₁ hx₂ h1 h2 => (hgHom x₁ x₂ y y hx₁ hx₂ h1 h2).2.mpr rfl⟩,
    fun α hα => (hθSpec α).mp hα, fun x y α β hx hy h1 h2 => (hgHom x y α β hx hy h1 h2).1⟩

private lemma isoOrd_uniq {θ₁ θ₂ A R : M} (h1 : IsIsoOrd θ₁ A R) (h2 : IsIsoOrd θ₂ A R) :
    θ₁ = θ₂ := by
  obtain ⟨hθ₁, e₁, he₁, hsurj₁, hord₁⟩ := h1
  obtain ⟨hθ₂, e₂, he₂, hsurj₂, hord₂⟩ := h2
  have hmatch : ∀ α : M, MemZ α θ₁ → ∀ x : M, MemZ x A → PairInZ e₁ x α → PairInZ e₂ x α := by
    let badF : SFormulaJ := exJ 20 (memJ 20 1 ⊓ incl.onBoundedFormula (pairIn 2 20 0) ⊓
      ∼(incl.onBoundedFormula (pairIn 3 20 0)))
    have hSafe : SafeJ badF :=
      bandJ_exJ (bandJ_inf (bandJ_inf (bandJ_memJ (Or.inl (by omega)) (Or.inl (by omega)))
        (bandJ_of_band (band_pairIn (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega)))))
        (bandJ_not (bandJ_of_band (band_pairIn (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega))))))
    let env : ℕ → M := Function.update (Function.update (Function.update (fun _ => A) 1 A) 2 e₁) 3 e₂
    obtain ⟨B, hB⟩ := ax_sepJ hM badF 0 (by omega) hSafe θ₁ env
    have hBspec : ∀ α : M, MemZ α B ↔ MemZ α θ₁ ∧ ∃ x : M, MemZ x A ∧ PairInZ e₁ x α ∧ ¬ PairInZ e₂ x α := fun α => by
      rw [hB α]; refine and_congr_right fun _ => ?_
      simp [badF, realize_exJ, Formula.realize_inf, Formula.realize_not, realize_memJ,
        realize_onBoundedFormula_formula,
        r_pairIn (f := 2) (a := 20) (b := 0) _ (by omega)
          ⟨by omega, by omega, by omega, by omega⟩ ⟨by omega, by omega, by omega⟩,
        r_pairIn (f := 3) (a := 20) (b := 0) _ (by omega)
          ⟨by omega, by omega, by omega, by omega⟩ ⟨by omega, by omega, by omega⟩, env, and_assoc]
    intro α₀ hα₀ x₀ hx₀ h1₀
    by_contra hno₀
    obtain ⟨α, hαB, hmin⟩ := ax_found hM B ⟨α₀, (hBspec α₀).mpr ⟨hα₀, x₀, hx₀, h1₀, hno₀⟩⟩
    obtain ⟨hαθ₁, x, hxA, he₁xα, hno⟩ := (hBspec α).mp hαB
    obtain ⟨β, hβθ₂, he₂xβ⟩ := he₂.1.1 x hxA
    have hαβ : α = β := by
      apply ax_ext hM α β
      intro γ
      constructor
      · intro hγα
        have hγθ₁ : MemZ γ θ₁ := hθ₁.1 α hαθ₁ γ hγα
        obtain ⟨y, hyA, he₁yγ⟩ := hsurj₁ γ hγθ₁
        have he₂yγ : PairInZ e₂ y γ := by
          by_contra hny
          exact hmin γ hγα ((hBspec γ).mpr ⟨hγθ₁, y, hyA, he₁yγ, hny⟩)
        exact (hord₂ y x γ β hyA hxA he₂yγ he₂xβ).mp ((hord₁ y x γ α hyA hxA he₁yγ he₁xα).mpr hγα)
      · intro hγβ
        have hγθ₂ : MemZ γ θ₂ := hθ₂.1 β hβθ₂ γ hγβ
        obtain ⟨y, hyA, he₂yγ⟩ := hsurj₂ γ hγθ₂
        obtain ⟨δ, hδθ₁, he₁yδ⟩ := he₁.1.1 y hyA
        have hδα : MemZ δ α := (hord₁ y x δ α hyA hxA he₁yδ he₁xα).mp ((hord₂ y x γ β hyA hxA he₂yγ he₂xβ).mpr hγβ)
        have he₂yδ : PairInZ e₂ y δ := by
          by_contra hny
          exact hmin δ hδα ((hBspec δ).mpr ⟨hδθ₁, y, hyA, he₁yδ, hny⟩)
        rw [he₂.1.2 y δ γ hyA he₂yδ he₂yγ] at hδα
        exact hδα
    exact hno (hαβ ▸ he₂xβ)
  apply ax_ext hM θ₁ θ₂
  intro α
  constructor
  · intro hα₁
    obtain ⟨x, hxA, hxα⟩ := hsurj₁ α hα₁
    obtain ⟨β, hβ₂, hxβ⟩ := he₂.1.1 x hxA
    rw [he₂.1.2 x α β hxA (hmatch α hα₁ x hxA hxα) hxβ]
    exact hβ₂
  · intro hα₂
    obtain ⟨x, hxA, hxα⟩ := hsurj₂ α hα₂
    obtain ⟨β, hβ₁, hxβ⟩ := he₁.1.1 x hxA
    rw [he₂.1.2 x α β hxA hxα (hmatch β hβ₁ x hxA hxβ)]
    exact hβ₁

private lemma exists_hartogs (X : M) : ∃ μ : M, IsHartogsZ μ X := by
  obtain ⟨PX, hPX⟩ := ax_pow hM X
  obtain ⟨XX, hXX_mem, hXX_pair⟩ := exists_cart hM X X
  obtain ⟨PXX, hPXX⟩ := ax_pow hM XX
  obtain ⟨C, hC_mem, hC_pair⟩ := exists_cart hM PX PXX
  let woPairF : SFormulaJ := exJ 20 (exJ 21
    (incl.onBoundedFormula (isPair 0 20 21) ⊓ incl.onBoundedFormula (isWOF 20 21)))
  have hSafeS : SafeJ woPairF :=
    bandJ_exJ (bandJ_exJ (bandJ_inf
      (bandJ_of_band (band_isPair (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega))))
      (bandJ_of_band (band_isWOF (Or.inl (by omega)) (Or.inl (by omega))))))
  obtain ⟨S, hS⟩ := ax_sepJ hM woPairF 0 (by omega) hSafeS C (fun _ => X)
  have hSspec : ∀ q : M, MemZ q S ↔
      ∃ A R : M, SubZ A X ∧ SubZ R XX ∧ IsPairZ q A R ∧ IsWO A R := fun q => by
    rw [hS q, hC_mem q]
    have hreal : Formula.Realize woPairF (Function.update (fun _ => X) 0 q) ↔
        ∃ A R : M, IsPairZ q A R ∧ IsWO A R := by
      simp [woPairF, realize_exJ, Formula.realize_inf, realize_onBoundedFormula_formula,
        r_isPair (z := 0) (a := 20) (b := 21) _ (by omega) ⟨by omega, by omega, by omega⟩ ⟨by omega, by omega⟩,
        r_isWOF (A := 20) (R := 21) _ (Or.inl (by omega)) (Or.inl (by omega))]
    rw [hreal]
    constructor
    · rintro ⟨⟨A, R, hAP, hRP, hq⟩, A', R', hq', hWO⟩
      obtain ⟨rfl, rfl⟩ := kpair_inj hM hq hq'
      exact ⟨A, R, (hPX A).mp hAP, (hPXX R).mp hRP, hq, hWO⟩
    · rintro ⟨A, R, hAX, hRXX, hq, hWO⟩
      exact ⟨⟨A, R, (hPX A).mpr hAX, (hPXX R).mpr hRXX, hq⟩, A, R, hq, hWO⟩
  let isoF : SFormulaJ := exJ 20 (exJ 21
    (incl.onBoundedFormula (isPair 0 20 21) ⊓ incl.onBoundedFormula (isIsoOrdF 1 20 21)))
  have hStepIso : StepSafeJ isoF :=
    bandJ_exJ (bandJ_exJ (bandJ_inf
      (bandJ_of_band (band_isPair (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega))))
      (bandJ_of_band (band_isIsoOrdF (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega))))))
  have hiso_r : ∀ q θ : M, Formula.Realize isoF (Function.update (Function.update (fun _ => X) 0 q) 1 θ) ↔
      ∃ A R : M, IsPairZ q A R ∧ IsIsoOrd θ A R := fun q θ => by
    simp [isoF, realize_exJ, Formula.realize_inf, realize_onBoundedFormula_formula,
      r_isPair (z := 0) (a := 20) (b := 21) _ (by omega) ⟨by omega, by omega, by omega⟩ ⟨by omega, by omega⟩,
      r_isIsoOrdF (θ := 1) (A := 20) (R := 21) _ (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega))]
  obtain ⟨μ, hμ⟩ := ax_repl_exactJ hM isoF hStepIso S (fun _ => X) (fun q hqS => by
    obtain ⟨A, R, _, _, hq, hWO⟩ := (hSspec q).mp hqS
    obtain ⟨θ, hθ⟩ := exists_iso_ordinal_of_wellOrder hM hWO
    refine ⟨θ, (hiso_r q θ).mpr ⟨A, R, hq, hθ⟩, fun θ' hθ' => ?_⟩
    obtain ⟨A', R', hq', hIso'⟩ := (hiso_r q θ').mp hθ'
    obtain ⟨rfl, rfl⟩ := kpair_inj hM hq hq'
    exact isoOrd_uniq hM hIso' hθ)
  have hμspec : ∀ θ : M, MemZ θ μ ↔ ∃ A R : M, SubZ A X ∧ SubZ R XX ∧ IsWO A R ∧ IsIsoOrd θ A R := fun θ => by
    rw [hμ θ]
    constructor
    · rintro ⟨q, hqS, hθq⟩
      obtain ⟨A, R, hAX, hRXX, hq, hWO⟩ := (hSspec q).mp hqS
      obtain ⟨A', R', hq', hIso⟩ := (hiso_r q θ).mp hθq
      obtain ⟨rfl, rfl⟩ := kpair_inj hM hq hq'
      exact ⟨A, R, hAX, hRXX, hWO, hIso⟩
    · rintro ⟨A, R, hAX, hRXX, hWO, hIso⟩
      obtain ⟨q, hq⟩ := exists_kpair hM A R
      exact ⟨q, (hSspec q).mpr ⟨A, R, hAX, hRXX, hq, hWO⟩, (hiso_r q θ).mpr ⟨A, R, hq, hIso⟩⟩
  refine ⟨μ, ⟨?_, fun α hαμ => ((hμspec α).mp hαμ).choose_spec.choose_spec.2.2.2.1.1⟩, ?_, ?_⟩
  · intro α hαμ β hβα
    obtain ⟨A, R, hAX, hRXX, hWO, hαOrd, e, heInj, heSurj, heOrd⟩ := (hμspec α).mp hαμ
    let ltβF : SFormulaJ := exJ 20 (memJ 20 1 ⊓ incl.onBoundedFormula (pairIn 2 0 20))
    have hSafeA' : SafeJ ltβF :=
      bandJ_exJ (bandJ_inf (bandJ_memJ (Or.inl (by omega)) (Or.inl (by omega)))
        (bandJ_of_band (band_pairIn (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega)))))
    let envβ : ℕ → M := Function.update (Function.update (fun _ => β) 1 β) 2 e
    obtain ⟨A', hA'⟩ := ax_sepJ hM ltβF 0 (by omega) hSafeA' A envβ
    have hA'spec : ∀ x : M, MemZ x A' ↔ MemZ x A ∧ ∃ γ : M, MemZ γ β ∧ PairInZ e x γ := fun x => by
      rw [hA' x]; refine and_congr_right fun _ => ?_
      simp [ltβF, realize_exJ, Formula.realize_inf, realize_memJ, realize_onBoundedFormula_formula,
        r_pairIn (f := 2) (a := 0) (b := 20) _ (by omega)
          ⟨by omega, by omega, by omega, by omega⟩ ⟨by omega, by omega, by omega⟩, envβ]
    obtain ⟨A'A', hA'A'_mem, _⟩ := exists_cart hM A' A'
    obtain ⟨R', hR'⟩ := exists_inter hM R A'A'
    have hA'subA : SubZ A' A := fun x hx => ((hA'spec x).mp hx).1
    have hR'pair : ∀ x y : M, MemZ x A' → MemZ y A' → (PairInZ R' x y ↔ PairInZ R x y) := by
      intro x y hx hy
      constructor
      · rintro ⟨p, hp, hpR'⟩; exact ⟨p, hp, ((hR' p).mp hpR').1⟩
      · rintro ⟨p, hp, hpR⟩; exact ⟨p, hp, (hR' p).mpr ⟨hpR, (hA'A'_mem p).mpr ⟨x, y, hx, hy, hp⟩⟩⟩
    have hWO' : IsWO A' R' :=
      ⟨fun x hx h => hWO.1 x (hA'subA x hx) ((hR'pair x x hx hx).mp h),
       fun x y z hx hy hz h1 h2 => (hR'pair x z hx hz).mpr
         (hWO.2.1 x y z (hA'subA x hx) (hA'subA y hy) (hA'subA z hz)
           ((hR'pair x y hx hy).mp h1) ((hR'pair y z hy hz).mp h2)),
       fun x y hx hy hne => (hWO.2.2.1 x y (hA'subA x hx) (hA'subA y hy) hne).elim
         (fun h => Or.inl ((hR'pair x y hx hy).mpr h)) (fun h => Or.inr ((hR'pair y x hy hx).mpr h)),
       fun Y hYA' hne => by
         obtain ⟨m, hmY, hmin⟩ := hWO.2.2.2 Y (fun z hz => hA'subA z (hYA' z hz)) hne
         exact ⟨m, hmY, fun y hyY h => hmin y hyY ((hR'pair y m (hYA' y hyY) (hYA' m hmY)).mp h)⟩⟩
    refine (hμspec β).mpr ⟨A', R', fun x hx => hAX x (hA'subA x hx), fun p hp => hRXX p ((hR' p).mp hp).1,
      hWO', ord_mem hαOrd hβα, e, ⟨⟨fun x hx => ((hA'spec x).mp hx).2,
        fun x y₁ y₂ hx => heInj.1.2 x y₁ y₂ (hA'subA x hx)⟩,
        fun x₁ x₂ y hx₁ hx₂ => heInj.2 x₁ x₂ y (hA'subA x₁ hx₁) (hA'subA x₂ hx₂)⟩,
      fun γ hγβ => by
        obtain ⟨x, hxA, hxγ⟩ := heSurj γ (hαOrd.1 β hβα γ hγβ)
        exact ⟨x, (hA'spec x).mpr ⟨hxA, γ, hγβ, hxγ⟩, hxγ⟩,
      fun x y γ δ hx hy h1 h2 => (hR'pair x y hx hy).trans (heOrd x y γ δ (hA'subA x hx) (hA'subA y hy) h1 h2)⟩
  · rintro ⟨h, hInj⟩
    have hμOrd : IsOrdZ μ :=
      ⟨fun α hαμ β hβα => by
        obtain ⟨A, R, hAX, hRXX, hWO, hαOrd, e, heInj, heSurj, heOrd⟩ := (hμspec α).mp hαμ
        let ltβF : SFormulaJ := exJ 20 (memJ 20 1 ⊓ incl.onBoundedFormula (pairIn 2 0 20))
        have hSafeA' : SafeJ ltβF :=
          bandJ_exJ (bandJ_inf (bandJ_memJ (Or.inl (by omega)) (Or.inl (by omega)))
            (bandJ_of_band (band_pairIn (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega)))))
        let envβ : ℕ → M := Function.update (Function.update (fun _ => β) 1 β) 2 e
        obtain ⟨A', hA'⟩ := ax_sepJ hM ltβF 0 (by omega) hSafeA' A envβ
        have hA'spec : ∀ x : M, MemZ x A' ↔ MemZ x A ∧ ∃ γ : M, MemZ γ β ∧ PairInZ e x γ := fun x => by
          rw [hA' x]; refine and_congr_right fun _ => ?_
          simp [ltβF, realize_exJ, Formula.realize_inf, realize_memJ, realize_onBoundedFormula_formula,
            r_pairIn (f := 2) (a := 0) (b := 20) _ (by omega)
              ⟨by omega, by omega, by omega, by omega⟩ ⟨by omega, by omega, by omega⟩, envβ]
        obtain ⟨A'A', hA'A'_mem, _⟩ := exists_cart hM A' A'
        obtain ⟨R', hR'⟩ := exists_inter hM R A'A'
        have hA'subA : SubZ A' A := fun x hx => ((hA'spec x).mp hx).1
        have hR'pair : ∀ x y : M, MemZ x A' → MemZ y A' → (PairInZ R' x y ↔ PairInZ R x y) := by
          intro x y hx hy
          constructor
          · rintro ⟨p, hp, hpR'⟩; exact ⟨p, hp, ((hR' p).mp hpR').1⟩
          · rintro ⟨p, hp, hpR⟩; exact ⟨p, hp, (hR' p).mpr ⟨hpR, (hA'A'_mem p).mpr ⟨x, y, hx, hy, hp⟩⟩⟩
        have hWO' : IsWO A' R' :=
          ⟨fun x hx h' => hWO.1 x (hA'subA x hx) ((hR'pair x x hx hx).mp h'),
           fun x y z hx hy hz h1 h2 => (hR'pair x z hx hz).mpr
             (hWO.2.1 x y z (hA'subA x hx) (hA'subA y hy) (hA'subA z hz)
               ((hR'pair x y hx hy).mp h1) ((hR'pair y z hy hz).mp h2)),
           fun x y hx hy hne => (hWO.2.2.1 x y (hA'subA x hx) (hA'subA y hy) hne).elim
             (fun h' => Or.inl ((hR'pair x y hx hy).mpr h')) (fun h' => Or.inr ((hR'pair y x hy hx).mpr h')),
           fun Y hYA' hne => by
             obtain ⟨m, hmY, hmin⟩ := hWO.2.2.2 Y (fun z hz => hA'subA z (hYA' z hz)) hne
             exact ⟨m, hmY, fun y hyY h' => hmin y hyY ((hR'pair y m (hYA' y hyY) (hYA' m hmY)).mp h')⟩⟩
        exact (hμspec β).mpr ⟨A', R', fun x hx => hAX x (hA'subA x hx), fun p hp => hRXX p ((hR' p).mp hp).1,
          hWO', ord_mem hαOrd hβα, e, ⟨⟨fun x hx => ((hA'spec x).mp hx).2,
            fun x y₁ y₂ hx => heInj.1.2 x y₁ y₂ (hA'subA x hx)⟩,
            fun x₁ x₂ y hx₁ hx₂ => heInj.2 x₁ x₂ y (hA'subA x₁ hx₁) (hA'subA x₂ hx₂)⟩,
          fun γ hγβ => by
            obtain ⟨x, hxA, hxγ⟩ := heSurj γ (hαOrd.1 β hβα γ hγβ)
            exact ⟨x, (hA'spec x).mpr ⟨hxA, γ, hγβ, hxγ⟩, hxγ⟩,
          fun x y γ δ hx hy h1 h2 => (hR'pair x y hx hy).trans (heOrd x y γ δ (hA'subA x hx) (hA'subA y hy) h1 h2)⟩,
       fun α hαμ => ((hμspec α).mp hαμ).choose_spec.choose_spec.2.2.2.1.1⟩
    let ranF : SFormulaJ := exJ 20 (memJ 20 1 ⊓ incl.onBoundedFormula (pairIn 2 20 0))
    have hSafeRan : SafeJ ranF :=
      bandJ_exJ (bandJ_inf (bandJ_memJ (Or.inl (by omega)) (Or.inl (by omega)))
        (bandJ_of_band (band_pairIn (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega)))))
    let envH : ℕ → M := Function.update (Function.update (fun _ => μ) 1 μ) 2 h
    obtain ⟨A, hA⟩ := ax_sepJ hM ranF 0 (by omega) hSafeRan X envH
    have hAspec : ∀ x : M, MemZ x A ↔ MemZ x X ∧ ∃ α : M, MemZ α μ ∧ PairInZ h α x := fun x => by
      rw [hA x]; refine and_congr_right fun _ => ?_
      simp [ranF, realize_exJ, Formula.realize_inf, realize_memJ, realize_onBoundedFormula_formula,
        r_pairIn (f := 2) (a := 20) (b := 0) _ (by omega)
          ⟨by omega, by omega, by omega, by omega⟩ ⟨by omega, by omega, by omega⟩, envH]
    let relF : SFormulaJ := exJ 20 (exJ 21 (exJ 22 (exJ 23
      (memJ 20 1 ⊓ memJ 21 1 ⊓ memJ 20 21 ⊓
        incl.onBoundedFormula (pairIn 2 20 22) ⊓ incl.onBoundedFormula (pairIn 2 21 23) ⊓
        incl.onBoundedFormula (isPair 0 22 23)))))
    have hSafeRel : SafeJ relF :=
      bandJ_exJ (bandJ_exJ (bandJ_exJ (bandJ_exJ (bandJ_inf (bandJ_inf (bandJ_inf (bandJ_inf (bandJ_inf
        (bandJ_memJ (Or.inl (by omega)) (Or.inl (by omega)))
        (bandJ_memJ (Or.inl (by omega)) (Or.inl (by omega))))
        (bandJ_memJ (Or.inl (by omega)) (Or.inl (by omega))))
        (bandJ_of_band (band_pairIn (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega)))))
        (bandJ_of_band (band_pairIn (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega)))))
        (bandJ_of_band (band_isPair (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega))))))))
    obtain ⟨R, hR⟩ := ax_sepJ hM relF 0 (by omega) hSafeRel XX envH
    have hRpair : ∀ x y : M, MemZ x A → MemZ y A →
        (PairInZ R x y ↔ ∃ α β : M, MemZ α μ ∧ MemZ β μ ∧ MemZ α β ∧ PairInZ h α x ∧ PairInZ h β y) := by
      intro x y hxA hyA
      have hreal : ∀ p : M, IsPairZ p x y → (Formula.Realize relF (Function.update envH 0 p) ↔
          ∃ α β : M, MemZ α μ ∧ MemZ β μ ∧ MemZ α β ∧ PairInZ h α x ∧ PairInZ h β y) := by
        intro p hp
        simp only [relF, realize_exJ, Formula.realize_inf, realize_memJ, realize_onBoundedFormula_formula,
          r_pairIn (f := 2) (a := 20) (b := 22) _ (by omega)
            ⟨by omega, by omega, by omega, by omega⟩ ⟨by omega, by omega, by omega⟩,
          r_pairIn (f := 2) (a := 21) (b := 23) _ (by omega)
            ⟨by omega, by omega, by omega, by omega⟩ ⟨by omega, by omega, by omega⟩,
          r_isPair (z := 0) (a := 22) (b := 23) _ (by omega) ⟨by omega, by omega, by omega⟩ ⟨by omega, by omega⟩, envH]
        simp only [Function.update_self,
          Function.update_of_ne (by omega : (0 : ℕ) ≠ 20), Function.update_of_ne (by omega : (0 : ℕ) ≠ 21),
          Function.update_of_ne (by omega : (0 : ℕ) ≠ 22), Function.update_of_ne (by omega : (0 : ℕ) ≠ 23),
          Function.update_of_ne (by omega : (1 : ℕ) ≠ 0), Function.update_of_ne (by omega : (1 : ℕ) ≠ 20),
          Function.update_of_ne (by omega : (1 : ℕ) ≠ 21), Function.update_of_ne (by omega : (1 : ℕ) ≠ 22),
          Function.update_of_ne (by omega : (1 : ℕ) ≠ 23), Function.update_of_ne (by omega : (2 : ℕ) ≠ 0),
          Function.update_of_ne (by omega : (2 : ℕ) ≠ 20), Function.update_of_ne (by omega : (2 : ℕ) ≠ 21),
          Function.update_of_ne (by omega : (2 : ℕ) ≠ 22), Function.update_of_ne (by omega : (2 : ℕ) ≠ 23),
          Function.update_of_ne (by omega : (20 : ℕ) ≠ 21), Function.update_of_ne (by omega : (20 : ℕ) ≠ 22),
          Function.update_of_ne (by omega : (20 : ℕ) ≠ 23), Function.update_of_ne (by omega : (21 : ℕ) ≠ 22),
          Function.update_of_ne (by omega : (21 : ℕ) ≠ 23), Function.update_of_ne (by omega : (22 : ℕ) ≠ 23)]
        constructor
        · rintro ⟨α, β, x', y', ⟨⟨⟨⟨⟨hα, hβ⟩, hαβ⟩, h1⟩, h2⟩, hp'⟩⟩
          obtain ⟨rfl, rfl⟩ := kpair_inj hM hp hp'
          exact ⟨α, β, hα, hβ, hαβ, h1, h2⟩
        · rintro ⟨α, β, hα, hβ, hαβ, h1, h2⟩
          exact ⟨α, β, x, y, ⟨⟨⟨⟨⟨hα, hβ⟩, hαβ⟩, h1⟩, h2⟩, hp⟩⟩
      constructor
      · rintro ⟨p, hp, hpR⟩; exact (hreal p hp).mp ((hR p).mp hpR).2
      · rintro h'
        obtain ⟨p, hp⟩ := exists_kpair hM x y
        exact ⟨p, hp, (hR p).mpr ⟨(hXX_mem p).mpr ⟨x, y, ((hAspec x).mp hxA).1, ((hAspec y).mp hyA).1, hp⟩, (hreal p hp).mpr h'⟩⟩
    let invF : SFormulaJ := memJ 1 2 ⊓ incl.onBoundedFormula (pairIn 3 1 0)
    have hStepInv : StepSafeJ invF :=
      bandJ_inf (bandJ_memJ (Or.inl (by omega)) (Or.inl (by omega)))
        (bandJ_of_band (band_pairIn (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega))))
    let envInv : ℕ → M := Function.update (Function.update (fun _ => μ) 2 μ) 3 h
    have hinv_r : ∀ x α : M, Formula.Realize invF (Function.update (Function.update envInv 0 x) 1 α) ↔
        MemZ α μ ∧ PairInZ h α x := fun x α => by
      simp [invF, Formula.realize_inf, realize_memJ, realize_onBoundedFormula_formula,
        r_pairIn (f := 3) (a := 1) (b := 0) _ (by omega)
          ⟨by omega, by omega, by omega, by omega⟩ ⟨by omega, by omega, by omega⟩, envInv]
    obtain ⟨e, _, he_pair⟩ := ax_graphJ hM invF hStepInv A envInv (fun x hxA => by
      obtain ⟨_, α, hαμ, hαx⟩ := (hAspec x).mp hxA
      exact ⟨α, (hinv_r x α).mpr ⟨hαμ, hαx⟩, fun α' hα' => by
        obtain ⟨hα'μ, hα'x⟩ := (hinv_r x α').mp hα'
        exact hInj.2 α' α x hα'μ hαμ hα'x hαx⟩)
    have he_iff : ∀ x α : M, PairInZ e x α ↔ MemZ x A ∧ MemZ α μ ∧ PairInZ h α x := fun x α => by
      rw [he_pair x α, hinv_r x α]
    have hWO : IsWO A R := by
      refine ⟨?_, ?_, ?_, ?_⟩
      · intro x hxA hRxx
        obtain ⟨α, β, hα, hβ, hαβ, h1, h2⟩ := (hRpair x x hxA hxA).mp hRxx
        rw [hInj.2 α β x hα hβ h1 h2] at hαβ
        exact mem_irrefl hM β hαβ
      · intro x y z hx hy hz h1 h2
        obtain ⟨α, β, hα, hβ, hαβ, hαx, hβy⟩ := (hRpair x y hx hy).mp h1
        obtain ⟨β', γ, hβ', hγ, hβ'γ, hβ'y, hγz⟩ := (hRpair y z hy hz).mp h2
        rw [hInj.2 β' β y hβ' hβ hβ'y hβy] at hβ'γ
        exact (hRpair x z hx hz).mpr ⟨α, γ, hα, hγ, (ord_mem hμOrd hγ).1 β hβ'γ α hαβ, hαx, hγz⟩
      · intro x y hx hy hne
        obtain ⟨_, α, hα, hαx⟩ := (hAspec x).mp hx
        obtain ⟨_, β, hβ, hβy⟩ := (hAspec y).mp hy
        rcases ord_trichotomy hM (ord_mem hμOrd hα) (ord_mem hμOrd hβ) with hlt | rfl | hgt
        · exact Or.inl ((hRpair x y hx hy).mpr ⟨α, β, hα, hβ, hlt, hαx, hβy⟩)
        · exact absurd (hInj.1.2 α x y hα hαx hβy) hne
        · exact Or.inr ((hRpair y x hy hx).mpr ⟨β, α, hβ, hα, hgt, hβy, hαx⟩)
      · intro Y hYA ⟨y₀, hy₀Y⟩
        let preF : SFormulaJ := exJ 20 (memJ 20 1 ⊓ incl.onBoundedFormula (pairIn 2 0 20))
        have hSafePre : SafeJ preF :=
          bandJ_exJ (bandJ_inf (bandJ_memJ (Or.inl (by omega)) (Or.inl (by omega)))
            (bandJ_of_band (band_pairIn (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega)))))
        let envY : ℕ → M := Function.update (Function.update (fun _ => Y) 1 Y) 2 h
        obtain ⟨Z, hZ⟩ := ax_sepJ hM preF 0 (by omega) hSafePre μ envY
        have hZspec : ∀ α : M, MemZ α Z ↔ MemZ α μ ∧ ∃ y : M, MemZ y Y ∧ PairInZ h α y := fun α => by
          rw [hZ α]; refine and_congr_right fun _ => ?_
          simp [preF, realize_exJ, Formula.realize_inf, realize_memJ, realize_onBoundedFormula_formula,
            r_pairIn (f := 2) (a := 0) (b := 20) _ (by omega)
              ⟨by omega, by omega, by omega, by omega⟩ ⟨by omega, by omega, by omega⟩, envY]
        obtain ⟨_, α₀, hα₀μ, hα₀y₀⟩ := (hAspec y₀).mp (hYA y₀ hy₀Y)
        obtain ⟨α, hαZ, hmin⟩ := ax_found hM Z ⟨α₀, (hZspec α₀).mpr ⟨hα₀μ, y₀, hy₀Y, hα₀y₀⟩⟩
        obtain ⟨hαμ, m, hmY, hαm⟩ := (hZspec α).mp hαZ
        refine ⟨m, hmY, fun y hyY hRym => ?_⟩
        obtain ⟨β, α', hβ, hα', hβα', hβy, hα'm⟩ := (hRpair y m (hYA y hyY) (hYA m hmY)).mp hRym
        rw [hInj.2 α' α m hα' hαμ hα'm hαm] at hβα'
        exact hmin β hβα' ((hZspec β).mpr ⟨hβ, y, hyY, hβy⟩)
    have hIso : IsIsoOrd μ A R := by
      refine ⟨hμOrd, e, ⟨⟨fun x hxA => ?_, fun x α₁ α₂ hxA h1 h2 => ?_⟩,
        fun x₁ x₂ α hx₁ hx₂ h1 h2 => ?_⟩, fun α hαμ => ?_, fun x y α β hx hy h1 h2 => ?_⟩
      · obtain ⟨_, α, hαμ, hαx⟩ := (hAspec x).mp hxA
        exact ⟨α, hαμ, (he_iff x α).mpr ⟨hxA, hαμ, hαx⟩⟩
      · obtain ⟨_, hα₁, h1'⟩ := (he_iff x α₁).mp h1
        obtain ⟨_, hα₂, h2'⟩ := (he_iff x α₂).mp h2
        exact hInj.2 α₁ α₂ x hα₁ hα₂ h1' h2'
      · obtain ⟨_, hα, h1'⟩ := (he_iff x₁ α).mp h1
        obtain ⟨_, _, h2'⟩ := (he_iff x₂ α).mp h2
        exact hInj.1.2 α x₁ x₂ hα h1' h2'
      · obtain ⟨x, hxX, hαx⟩ := hInj.1.1 α hαμ
        have hxA : MemZ x A := (hAspec x).mpr ⟨hxX, α, hαμ, hαx⟩
        exact ⟨x, hxA, (he_iff x α).mpr ⟨hxA, hαμ, hαx⟩⟩
      · obtain ⟨_, hαμ, hαx⟩ := (he_iff x α).mp h1
        obtain ⟨_, hβμ, hβy⟩ := (he_iff y β).mp h2
        rw [hRpair x y hx hy]
        constructor
        · rintro ⟨α', β', hα', hβ', hlt, hα'x, hβ'y⟩
          rw [hInj.2 α' α x hα' hαμ hα'x hαx, hInj.2 β' β y hβ' hβμ hβ'y hβy] at hlt
          exact hlt
        · intro hlt; exact ⟨α, β, hαμ, hβμ, hlt, hαx, hβy⟩
    have hμμ : MemZ μ μ := (hμspec μ).mpr ⟨A, R, fun x hx => ((hAspec x).mp hx).1,
      fun p hp => ((hR p).mp hp).1, hWO, hIso⟩
    exact mem_irrefl hM μ hμμ
  · intro γ hγμ
    obtain ⟨A, R, hAX, _, _, _, e, heInj, heSurj, _⟩ := (hμspec γ).mp hγμ
    let invF : SFormulaJ := memJ 1 2 ⊓ incl.onBoundedFormula (pairIn 3 1 0)
    have hStepInv : StepSafeJ invF :=
      bandJ_inf (bandJ_memJ (Or.inl (by omega)) (Or.inl (by omega)))
        (bandJ_of_band (band_pairIn (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega))))
    let envInv : ℕ → M := Function.update (Function.update (fun _ => A) 2 A) 3 e
    have hinv_r : ∀ α x : M, Formula.Realize invF (Function.update (Function.update envInv 0 α) 1 x) ↔
        MemZ x A ∧ PairInZ e x α := fun α x => by
      simp [invF, Formula.realize_inf, realize_memJ, realize_onBoundedFormula_formula,
        r_pairIn (f := 3) (a := 1) (b := 0) _ (by omega)
          ⟨by omega, by omega, by omega, by omega⟩ ⟨by omega, by omega, by omega⟩, envInv]
    obtain ⟨g, _, hg_pair⟩ := ax_graphJ hM invF hStepInv γ envInv (fun α hαγ => by
      obtain ⟨x, hxA, hxα⟩ := heSurj α hαγ
      exact ⟨x, (hinv_r α x).mpr ⟨hxA, hxα⟩, fun x' hx' => by
        obtain ⟨hx'A, hx'α⟩ := (hinv_r α x').mp hx'
        exact heInj.2 x' x α hx'A hxA hx'α hxα⟩)
    refine ⟨g, ⟨fun α hαγ => ?_, fun α x₁ x₂ _ h1 h2 => ?_⟩, fun α₁ α₂ x _ _ h1 h2 => ?_⟩
    · obtain ⟨x, hxA, hxα⟩ := heSurj α hαγ
      exact ⟨x, hAX x hxA, (hg_pair α x).mpr ⟨hαγ, (hinv_r α x).mpr ⟨hxA, hxα⟩⟩⟩
    · obtain ⟨hx₁, h1'⟩ := (hinv_r α x₁).mp ((hg_pair α x₁).mp h1).2
      obtain ⟨hx₂, h2'⟩ := (hinv_r α x₂).mp ((hg_pair α x₂).mp h2).2
      exact heInj.2 x₁ x₂ α hx₁ hx₂ h1' h2'
    · obtain ⟨hx, h1'⟩ := (hinv_r α₁ x).mp ((hg_pair α₁ x).mp h1).2
      obtain ⟨_, h2'⟩ := (hinv_r α₂ x).mp ((hg_pair α₂ x).mp h2).2
      exact heInj.1.2 x α₁ α₂ hx h1' h2'

end ZFjEngine

/-! ### Part 3: Transition paths, shifted iterates, well-founded direct limit `(Q, E_Q)`, and `IsOmegaIterateZ` -/

section DirectLimit

variable {M : Type u} [setLangJ.Structure M]
local instance : ContinuumHypothesis.setLang.Structure M := incl.reduct M
variable (hM : M ⊨ reinhardtTheory)

def IsHomSys (w H v : M) : Prop :=
  (∀ n : M, MemZ n w → ∃ hn : M, PairInZ H n hn ∧ IsMemHomZ hn v v) ∧
  (∀ n h₁ h₂ : M, MemZ n w → PairInZ H n h₁ → PairInZ H n h₂ → h₁ = h₂)

private lemma simRel_symm {w H m x n y : M} (h : SimRelZ w H m x n y) : SimRelZ w H n y m x :=
  let ⟨k, z, hkw, hmk, hnk, hx, hy⟩ := h; ⟨k, z, hkw, hnk, hmk, hy, hx⟩

include hM

private lemma iterPath_refl {w H m x : M} (_hw : IsOmegaZ w) (hm : MemZ m w) :
    IsIterPathZ w H m m x x := by
  obtain ⟨p0, hp0⟩ := exists_kpair hM m x
  obtain ⟨p, hp⟩ := exists_sing hM p0
  have hp_pair : ∀ k a : M, PairInZ p k a ↔ k = m ∧ a = x := fun k a => by
    constructor
    · rintro ⟨q, hq, hqp⟩; rw [(hp q).mp hqp] at hq; exact kpair_inj hM hq hp0
    · rintro ⟨rfl, rfl⟩; exact ⟨p0, hp0, (hp p0).mpr rfl⟩
  refine ⟨hm, hm, Or.inr rfl, p, (hp_pair m x).mpr ⟨rfl, rfl⟩, (hp_pair m x).mpr ⟨rfl, rfl⟩, ?_, ?_, ?_⟩
  · intro k _ hmk hkm
    have hkeq : k = m := by
      rcases hmk with h1 | h1
      · rcases hkm with h2 | h2
        · exact absurd h2 (fun h => mem_asymm hM h1 h)
        · exact h2
      · exact h1.symm
    exact ⟨x, (hp_pair k x).mpr ⟨hkeq, rfl⟩⟩
  · intro k a₁ a₂ h1 h2
    exact ((hp_pair k a₁).mp h1).2.trans ((hp_pair k a₂).mp h2).2.symm
  · intro k _ _ _ _ hkm hmk
    rcases hmk with h1 | rfl
    · exact absurd hkm (fun h => mem_asymm hM h1 h)
    · exact absurd hkm (mem_irrefl hM m)

private lemma iterPath_step_right {w H v m n sn hn x y z : M} (hw : IsOmegaZ w) (hH : IsHomSys w H v)
    (hp : IsIterPathZ w H m n x y) (hsn : IsSuccZ sn n) (hhn : PairInZ H n hn) (hyz : PairInZ hn y z) :
    IsIterPathZ w H m sn x z := by
  obtain ⟨hmw, hnw, hmn, p, hpmx, hpny, hptot, hpuniq, hpstep⟩ := hp
  have hsnw : MemZ sn w := by
    obtain ⟨s', hs', hs'w⟩ := hw.1.2 n hnw
    exact succ_uniq hM hsn hs' ▸ hs'w
  have hmsn : MemZ m sn := (hsn m).mpr hmn
  let leF : SFormulaJ := exJ 20 (exJ 21 ((memJ 20 1 ⊔ eqJ 20 1) ⊓ incl.onBoundedFormula (isPair 0 20 21)))
  have hSafe : SafeJ leF :=
    bandJ_exJ (bandJ_exJ (bandJ_inf (bandJ_sup (bandJ_memJ (Or.inl (by omega)) (Or.inl (by omega)))
      (bandJ_eqJ (Or.inl (by omega)) (Or.inl (by omega))))
      (bandJ_of_band (band_isPair (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega))))))
  obtain ⟨p0, hp0⟩ := ax_sepJ hM leF 0 (by omega) hSafe p (Function.update (fun _ => n) 1 n)
  have hp0_pair : ∀ k a : M, PairInZ p0 k a ↔ (MemZ k n ∨ k = n) ∧ PairInZ p k a := fun k a => by
    have hreal : ∀ q : M, IsPairZ q k a → (Formula.Realize leF (Function.update (Function.update (fun _ => n) 1 n) 0 q) ↔
        MemZ k n ∨ k = n) := fun q hq => by
      simp only [leF, realize_exJ, Formula.realize_inf, Formula.realize_sup, realize_memJ, realize_eqJ,
        realize_onBoundedFormula_formula,
        r_isPair (z := 0) (a := 20) (b := 21) _ (by omega) ⟨by omega, by omega, by omega⟩ ⟨by omega, by omega⟩]
      simp only [Function.update_self, Function.update_of_ne (by omega : (0 : ℕ) ≠ 20),
        Function.update_of_ne (by omega : (0 : ℕ) ≠ 21), Function.update_of_ne (by omega : (1 : ℕ) ≠ 0),
        Function.update_of_ne (by omega : (1 : ℕ) ≠ 20), Function.update_of_ne (by omega : (1 : ℕ) ≠ 21),
        Function.update_of_ne (by omega : (20 : ℕ) ≠ 21)]
      constructor
      · rintro ⟨k', a', hle, hq'⟩; obtain ⟨rfl, rfl⟩ := kpair_inj hM hq hq'; exact hle
      · intro hle; exact ⟨k, a, hle, hq⟩
    constructor
    · rintro ⟨q, hq, hqp0⟩
      obtain ⟨hqp, hr⟩ := (hp0 q).mp hqp0
      exact ⟨(hreal q hq).mp hr, q, hq, hqp⟩
    · rintro ⟨hle, q, hq, hqp⟩
      exact ⟨q, hq, (hp0 q).mpr ⟨hqp, (hreal q hq).mpr hle⟩⟩
  obtain ⟨qnew, hqnew⟩ := exists_kpair hM sn z
  obtain ⟨sq, hsq⟩ := exists_sing hM qnew
  obtain ⟨p', hp'⟩ := exists_bunion hM p0 sq
  have hp'_pair : ∀ k a : M, PairInZ p' k a ↔ ((MemZ k n ∨ k = n) ∧ PairInZ p k a) ∨ (k = sn ∧ a = z) := fun k a => by
    constructor
    · rintro ⟨q, hq, hqp'⟩
      rcases (hp' q).mp hqp' with hqp0 | hqsq
      · exact Or.inl ((hp0_pair k a).mp ⟨q, hq, hqp0⟩)
      · rw [(hsq q).mp hqsq] at hq; exact Or.inr (kpair_inj hM hq hqnew)
    · rintro (h0 | ⟨rfl, rfl⟩)
      · obtain ⟨q, hq, hqp0⟩ := (hp0_pair k a).mpr h0
        exact ⟨q, hq, (hp' q).mpr (Or.inl hqp0)⟩
      · exact ⟨qnew, hqnew, (hp' qnew).mpr (Or.inr ((hsq qnew).mpr rfl))⟩
  have hsn_not_le : ¬ (MemZ sn n ∨ sn = n) := by
    rintro (h1 | h2)
    · exact mem_asymm hM h1 ((hsn n).mpr (Or.inr rfl))
    · exact mem_irrefl hM n (h2 ▸ (hsn n).mpr (Or.inr rfl))
  refine ⟨hmw, hsnw, Or.inl hmsn, p', (hp'_pair m x).mpr (Or.inl ⟨hmn, hpmx⟩),
    (hp'_pair sn z).mpr (Or.inr ⟨rfl, rfl⟩), ?_, ?_, ?_⟩
  · intro k hkw hmk hksn
    rcases hksn with hlt | rfl
    · obtain ⟨a, ha⟩ := hptot k hkw hmk ((hsn k).mp hlt)
      exact ⟨a, (hp'_pair k a).mpr (Or.inl ⟨(hsn k).mp hlt, ha⟩)⟩
    · exact ⟨z, (hp'_pair k z).mpr (Or.inr ⟨rfl, rfl⟩)⟩
  · intro k a₁ a₂ h1 h2
    rcases (hp'_pair k a₁).mp h1 with ⟨hle1, hp1⟩ | ⟨rfl, rfl⟩
    · rcases (hp'_pair k a₂).mp h2 with ⟨_, hp2⟩ | ⟨rfl, rfl⟩
      · exact hpuniq k a₁ a₂ hp1 hp2
      · exact absurd hle1 hsn_not_le
    · rcases (hp'_pair k a₂).mp h2 with ⟨hle2, _⟩ | ⟨_, rfl⟩
      · exact absurd hle2 hsn_not_le
      · rfl
  · intro k sk hk a b hksn hmk hsk hhk hka hskb
    have hle_kn : MemZ k n ∨ k = n := (hsn k).mp hksn
    have hka_p : PairInZ p k a := by
      rcases (hp'_pair k a).mp hka with ⟨_, h⟩ | ⟨rfl, _⟩
      · exact h
      · exact absurd hle_kn hsn_not_le
    rcases hle_kn with hkn | rfl
    · have hsk_le_n : MemZ sk n ∨ sk = n :=
        ord_succ_le_of_lt hM (ord_mem (omega_ord hM hw) ((omega_ord hM hw).1 n hnw k hkn))
          (ord_mem (omega_ord hM hw) hnw) hkn hsk
      have hskb_p : PairInZ p sk b := by
        rcases (hp'_pair sk b).mp hskb with ⟨_, h⟩ | ⟨rfl, _⟩
        · exact h
        · exact absurd hsk_le_n hsn_not_le
      exact hpstep k sk hk a b hkn hmk hsk hhk hka_p hskb_p
    · have hsk_eq : sk = sn := succ_uniq hM hsk hsn
      rw [hsk_eq] at hskb
      have hay : a = y := hpuniq k a y hka_p hpny
      have hbz : b = z := by
        rcases (hp'_pair sn b).mp hskb with ⟨hle, _⟩ | ⟨_, rfl⟩
        · exact absurd hle hsn_not_le
        · rfl
      rw [hay, hbz, hH.2 k hk hn hnw hhk hhn]
      exact hyz

private lemma iterPath_mem_v_and_uniq {w H v m n x y₁ y₂ : M} (hw : IsOmegaZ w) (hH : IsHomSys w H v)
    (hxv : MemZ x v) (h1 : IsIterPathZ w H m n x y₁) (h2 : IsIterPathZ w H m n x y₂) :
    MemZ y₁ v ∧ y₁ = y₂ := by
  obtain ⟨hmw, hnw, hmn, p₁, hp₁m, hp₁n, hp₁tot, hp₁uniq, hp₁step⟩ := h1
  obtain ⟨_, _, _, p₂, hp₂m, hp₂n, hp₂tot, hp₂uniq, hp₂step⟩ := h2
  let eqF : SFormulaJ :=
    ((memJ 1 0 ⊔ eqJ 1 0) ⊓ (memJ 0 2 ⊔ eqJ 0 2)) ⟹
      allJ 20 (incl.onBoundedFormula (pairIn 3 0 20) ⟹
        (memJ 20 5 ⊓ allJ 21 (incl.onBoundedFormula (pairIn 4 0 21) ⟹ eqJ 20 21)))
  have hSafe : SafeJ eqF :=
    bandJ_imp (bandJ_inf (bandJ_sup (bandJ_memJ (Or.inl (by omega)) (Or.inl (by omega)))
        (bandJ_eqJ (Or.inl (by omega)) (Or.inl (by omega))))
      (bandJ_sup (bandJ_memJ (Or.inl (by omega)) (Or.inl (by omega)))
        (bandJ_eqJ (Or.inl (by omega)) (Or.inl (by omega)))))
      (bandJ_allJ (bandJ_imp (bandJ_of_band (band_pairIn (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega))))
        (bandJ_inf (bandJ_memJ (Or.inl (by omega)) (Or.inl (by omega)))
          (bandJ_allJ (bandJ_imp (bandJ_of_band (band_pairIn (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega))))
            (bandJ_eqJ (Or.inl (by omega)) (Or.inl (by omega))))))))
  let env : ℕ → M := Function.update (Function.update (Function.update
    (Function.update (Function.update (fun _ => m) 1 m) 2 n) 3 p₁) 4 p₂) 5 v
  have hr : ∀ k : M, Formula.Realize eqF (Function.update env 0 k) ↔
      ((MemZ m k ∨ m = k) ∧ (MemZ k n ∨ k = n) →
        ∀ a₁ : M, PairInZ p₁ k a₁ → MemZ a₁ v ∧ ∀ a₂ : M, PairInZ p₂ k a₂ → a₁ = a₂) := fun k => by
    simp only [eqF, Formula.realize_imp, Formula.realize_inf, Formula.realize_sup, realize_allJ,
      realize_memJ, realize_eqJ, realize_onBoundedFormula_formula,
      r_pairIn (f := 3) (a := 0) (b := 20) _ (by omega)
        ⟨by omega, by omega, by omega, by omega⟩ ⟨by omega, by omega, by omega⟩,
      r_pairIn (f := 4) (a := 0) (b := 21) _ (by omega)
        ⟨by omega, by omega, by omega, by omega⟩ ⟨by omega, by omega, by omega⟩, env]
    simp [and_imp]
  have hind := omega_indJ hM hw eqF hSafe env (fun e he => (hr e).mpr fun ⟨hme, _⟩ a₁ ha₁ => by
    have hmeq : m = e := by
      rcases hme with h | h
      · exact absurd h (he m)
      · exact h
    subst hmeq
    have ha1x : a₁ = x := hp₁uniq m a₁ x ha₁ hp₁m
    exact ⟨ha1x ▸ hxv, fun a₂ ha₂ => ha1x.trans (hp₂uniq m a₂ x ha₂ hp₂m).symm⟩)
    (fun k sk hkw hsk ih => (hr sk).mpr fun ⟨hmsk, hskn⟩ a₁ ha₁ => by
      rcases hmsk with hlt | rfl
      · have hmk : MemZ m k ∨ m = k := (hsk m).mp hlt
        have hkn : MemZ k n := by
          rcases hskn with h | rfl
          · exact (ord_mem (omega_ord hM hw) hnw).1 sk h k ((hsk k).mpr (Or.inr rfl))
          · exact (hsk k).mpr (Or.inr rfl)
        obtain ⟨b₁, hb₁⟩ := hp₁tot k hkw hmk (Or.inl hkn)
        obtain ⟨b₂, hb₂⟩ := hp₂tot k hkw hmk (Or.inl hkn)
        obtain ⟨hb₁v, hb₁eq⟩ := (hr k).mp ih ⟨hmk, Or.inl hkn⟩ b₁ hb₁
        have hbeq : b₁ = b₂ := hb₁eq b₂ hb₂
        obtain ⟨hk, hhk, hkhom⟩ := hH.1 k hkw
        have h1step : PairInZ hk b₁ a₁ := hp₁step k sk hk b₁ a₁ hkn hmk hsk hhk hb₁ ha₁
        have ha₁v : MemZ a₁ v := by
          obtain ⟨q, hq, hqhk⟩ := h1step
          obtain ⟨_, _, _, ha₁v', hq'⟩ := hkhom.1.2 q hqhk
          rwa [(kpair_inj hM hq hq').2]
        refine ⟨ha₁v, fun a₂ ha₂ => ?_⟩
        have h2step : PairInZ hk b₁ a₂ := hbeq ▸ hp₂step k sk hk b₂ a₂ hkn hmk hsk hhk hb₂ ha₂
        exact hkhom.1.1.2 b₁ a₁ a₂ hb₁v h1step h2step
      · have ha1x : a₁ = x := hp₁uniq m a₁ x ha₁ hp₁m
        exact ⟨ha1x ▸ hxv, fun a₂ ha₂ => ha1x.trans (hp₂uniq m a₂ x ha₂ hp₂m).symm⟩)
  exact (hr n).mp (hind n hnw) ⟨hmn, Or.inr rfl⟩ y₁ hp₁n |>.imp id (fun h => h y₂ hp₂n)

private lemma iterPath_mem_v {w H v m n x y : M} (hw : IsOmegaZ w) (hH : IsHomSys w H v)
    (hxv : MemZ x v) (hp : IsIterPathZ w H m n x y) : MemZ y v :=
  (iterPath_mem_v_and_uniq hM hw hH hxv hp hp).1

private lemma iterPath_uniq {w H v m n x y₁ y₂ : M} (hw : IsOmegaZ w) (hH : IsHomSys w H v)
    (hxv : MemZ x v) (h1 : IsIterPathZ w H m n x y₁) (h2 : IsIterPathZ w H m n x y₂) : y₁ = y₂ :=
  (iterPath_mem_v_and_uniq hM hw hH hxv h1 h2).2

private lemma iterPath_ex {w H v m n x : M} (hw : IsOmegaZ w) (hH : IsHomSys w H v)
    (hmw : MemZ m w) (hnw : MemZ n w) (hmn : MemZ m n ∨ m = n) (hxv : MemZ x v) :
    ∃ y : M, MemZ y v ∧ IsIterPathZ w H m n x y := by
  let exF : SFormulaJ := (memJ 1 0 ⊔ eqJ 1 0) ⟹
    exJ 20 (memJ 20 4 ⊓ incl.onBoundedFormula (isIterPathF 2 3 1 0 5 20))
  have hSafe : SafeJ exF :=
    bandJ_imp (bandJ_sup (bandJ_memJ (Or.inl (by omega)) (Or.inl (by omega)))
      (bandJ_eqJ (Or.inl (by omega)) (Or.inl (by omega))))
      (bandJ_exJ (bandJ_inf (bandJ_memJ (Or.inl (by omega)) (Or.inl (by omega)))
        (bandJ_of_band (band_isIterPathF (Or.inl (by omega)) (Or.inl (by omega))
          (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega))))))
  let env : ℕ → M := Function.update (Function.update (Function.update
    (Function.update (Function.update (fun _ => m) 1 m) 2 w) 3 H) 4 v) 5 x
  have hr : ∀ k : M, Formula.Realize exF (Function.update env 0 k) ↔
      ((MemZ m k ∨ m = k) → ∃ y : M, MemZ y v ∧ IsIterPathZ w H m k x y) := fun k => by
    simp only [exF, Formula.realize_imp, Formula.realize_sup, realize_exJ, Formula.realize_inf,
      realize_memJ, realize_eqJ, realize_onBoundedFormula_formula,
      r_isIterPathF (w := 2) (H := 3) (m := 1) (n := 0) (x := 5) (y := 20) _
        (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega))
        (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega)), env]
    simp
  refine (hr n).mp (omega_indJ hM hw exF hSafe env ?_ ?_ n hnw) hmn
  · intro e he
    refine (hr e).mpr fun hme => ?_
    have hmeq : m = e := by rcases hme with h | h; exact absurd h (he m); exact h
    subst hmeq
    exact ⟨x, hxv, iterPath_refl hM hw hmw⟩
  · intro k sk hkw hsk ih
    refine (hr sk).mpr fun hmsk => ?_
    rcases hmsk with hlt | rfl
    · obtain ⟨y, hyv, hp⟩ := (hr k).mp ih ((hsk m).mp hlt)
      obtain ⟨hk, hhk, hkhom⟩ := hH.1 k hkw
      obtain ⟨z, hzv, hyz⟩ := hkhom.1.1.1 y hyv
      exact ⟨z, hzv, iterPath_step_right hM hw hH hp hsk hhk hyz⟩
    · exact ⟨x, hxv, iterPath_refl hM hw hmw⟩

private lemma iterPath_comp {w H v m k n x y z : M} (hw : IsOmegaZ w) (hH : IsHomSys w H v)
    (hxv : MemZ x v) (h1 : IsIterPathZ w H m k x y) (h2 : IsIterPathZ w H k n y z) :
    IsIterPathZ w H m n x z := by
  have hyv : MemZ y v := iterPath_mem_v hM hw hH hxv h1
  let cmpF : SFormulaJ := allJ 20
    (incl.onBoundedFormula (isIterPathF 1 2 3 0 5 20) ⟹
      incl.onBoundedFormula (isIterPathF 1 2 4 0 6 20))
  have hSafe : SafeJ cmpF :=
    bandJ_allJ (bandJ_imp
      (bandJ_of_band (band_isIterPathF (Or.inl (by omega)) (Or.inl (by omega))
        (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega))))
      (bandJ_of_band (band_isIterPathF (Or.inl (by omega)) (Or.inl (by omega))
        (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega)))))
  let env : ℕ → M := Function.update (Function.update (Function.update
    (Function.update (Function.update (Function.update (fun _ => w) 1 w) 2 H) 3 k) 4 m) 5 y) 6 x
  have hr : ∀ r : M, Formula.Realize cmpF (Function.update env 0 r) ↔
      ∀ z' : M, IsIterPathZ w H k r y z' → IsIterPathZ w H m r x z' := fun r => by
    simp only [cmpF, realize_allJ, Formula.realize_imp, realize_onBoundedFormula_formula,
      r_isIterPathF (w := 1) (H := 2) (m := 3) (n := 0) (x := 5) (y := 20) _
        (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega))
        (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega)),
      r_isIterPathF (w := 1) (H := 2) (m := 4) (n := 0) (x := 6) (y := 20) _
        (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega))
        (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega)), env]
    simp
  refine (hr n).mp (omega_indJ hM hw cmpF hSafe env ?_ ?_ n h2.2.1) z h2
  · intro e he
    refine (hr e).mpr fun z' hz' => ?_
    have hke : k = e := by rcases hz'.2.2.1 with h | h; exact absurd h (he k); exact h
    subst hke
    have hzy : z' = y := iterPath_uniq hM hw hH hyv hz' (iterPath_refl hM hw hz'.1)
    exact hzy ▸ h1
  · intro r sr hrw hsr ih
    refine (hr sr).mpr fun z' hz' => ?_
    rcases hz'.2.2.1 with hkr | rfl
    · have hkrle : MemZ k r ∨ k = r := (hsr k).mp hkr
      obtain ⟨hkw, _, _, p, hpk, hpsr, hptot, hpuniq, hpstep⟩ := hz'
      obtain ⟨w₀, hpw₀⟩ := hptot r hrw hkrle (Or.inl ((hsr r).mpr (Or.inr rfl)))
      have hsubp : IsIterPathZ w H k r y w₀ :=
        ⟨hkw, hrw, hkrle, p, hpk, hpw₀,
         fun j hjw hkj hjr => hptot j hjw hkj (Or.inl ((hsr j).mpr hjr)),
         hpuniq,
         fun j sj hj a b hjr hkj hsj hhj hja hsjb =>
           hpstep j sj hj a b ((hsr j).mpr (Or.inl hjr)) hkj hsj hhj hja hsjb⟩
      have hmw₀ : IsIterPathZ w H m r x w₀ := (hr r).mp ih w₀ hsubp
      obtain ⟨hr_map, hhr, _⟩ := hH.1 r hrw
      have hw₀z' : PairInZ hr_map w₀ z' :=
        hpstep r sr hr_map w₀ z' ((hsr r).mpr (Or.inr rfl)) hkrle hsr hhr hpw₀ hpsr
      exact iterPath_step_right hM hw hH hmw₀ hsr hhr hw₀z'
    · have hzy : z' = y := iterPath_uniq hM hw hH hyv hz' (iterPath_refl hM hw hz'.1)
      exact hzy ▸ h1

private lemma iterPath_step_left {w H v m sm n hm x fx y : M} (hw : IsOmegaZ w) (hH : IsHomSys w H v)
    (hmw : MemZ m w) (hsm : IsSuccZ sm m) (hhm : PairInZ H m hm) (hxv : MemZ x v)
    (hfx : PairInZ hm x fx) (hp : IsIterPathZ w H sm n fx y) :
    IsIterPathZ w H m n x y :=
  iterPath_comp hM hw hH hxv (iterPath_step_right hM hw hH (iterPath_refl hM hw hmw) hsm hhm hfx) hp

private lemma iterPath_hom {w H v m n x₁ x₂ y₁ y₂ : M} (hw : IsOmegaZ w) (hH : IsHomSys w H v)
    (hx₁ : MemZ x₁ v) (hx₂ : MemZ x₂ v)
    (h1 : IsIterPathZ w H m n x₁ y₁) (h2 : IsIterPathZ w H m n x₂ y₂) :
    (MemZ x₁ x₂ ↔ MemZ y₁ y₂) ∧ (x₁ = x₂ ↔ y₁ = y₂) := by
  let homF : SFormulaJ := allJ 20 (allJ 21
    ((incl.onBoundedFormula (isIterPathF 1 2 3 0 4 20) ⊓ incl.onBoundedFormula (isIterPathF 1 2 3 0 5 21)) ⟹
      ((memJ 4 5 ⇔ memJ 20 21) ⊓ (eqJ 4 5 ⇔ eqJ 20 21))))
  have hSafe : SafeJ homF :=
    bandJ_allJ (bandJ_allJ (bandJ_imp (bandJ_inf
      (bandJ_of_band (band_isIterPathF (Or.inl (by omega)) (Or.inl (by omega))
        (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega))))
      (bandJ_of_band (band_isIterPathF (Or.inl (by omega)) (Or.inl (by omega))
        (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega)))))
      (bandJ_inf (bandJ_iff (bandJ_memJ (Or.inl (by omega)) (Or.inl (by omega)))
          (bandJ_memJ (Or.inl (by omega)) (Or.inl (by omega))))
        (bandJ_iff (bandJ_eqJ (Or.inl (by omega)) (Or.inl (by omega)))
          (bandJ_eqJ (Or.inl (by omega)) (Or.inl (by omega)))))))
  let env : ℕ → M := Function.update (Function.update (Function.update
    (Function.update (Function.update (fun _ => w) 1 w) 2 H) 3 m) 4 x₁) 5 x₂
  have hr : ∀ k : M, Formula.Realize homF (Function.update env 0 k) ↔
      ∀ a₁ a₂ : M, IsIterPathZ w H m k x₁ a₁ → IsIterPathZ w H m k x₂ a₂ →
        (MemZ x₁ x₂ ↔ MemZ a₁ a₂) ∧ (x₁ = x₂ ↔ a₁ = a₂) := fun k => by
    simp only [homF, realize_allJ, Formula.realize_imp, Formula.realize_inf, Formula.realize_iff,
      realize_memJ, realize_eqJ, realize_onBoundedFormula_formula,
      r_isIterPathF (w := 1) (H := 2) (m := 3) (n := 0) (x := 4) (y := 20) _
        (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega))
        (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega)),
      r_isIterPathF (w := 1) (H := 2) (m := 3) (n := 0) (x := 5) (y := 21) _
        (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega))
        (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega)), env]
    simp [and_imp]
  refine (hr n).mp (omega_indJ hM hw homF hSafe env ?_ ?_ n h1.2.1) y₁ y₂ h1 h2
  · intro e he
    refine (hr e).mpr fun a₁ a₂ ha₁ ha₂ => ?_
    have hme : m = e := by rcases ha₁.2.2.1 with h | h; exact absurd h (he m); exact h
    subst hme
    rw [iterPath_uniq hM hw hH hx₁ ha₁ (iterPath_refl hM hw ha₁.1),
      iterPath_uniq hM hw hH hx₂ ha₂ (iterPath_refl hM hw ha₂.1)]
    exact ⟨Iff.rfl, Iff.rfl⟩
  · intro k sk hkw hsk ih
    refine (hr sk).mpr fun a₁ a₂ ha₁ ha₂ => ?_
    rcases ha₁.2.2.1 with hmk | rfl
    · have hmkle : MemZ m k ∨ m = k := (hsk m).mp hmk
      obtain ⟨b₁, hb₁v, hb₁⟩ := iterPath_ex hM hw hH ha₁.1 hkw hmkle hx₁
      obtain ⟨b₂, hb₂v, hb₂⟩ := iterPath_ex hM hw hH ha₁.1 hkw hmkle hx₂
      obtain ⟨hk, hhk, hkhom⟩ := hH.1 k hkw
      obtain ⟨c₁, _, hc₁⟩ := hkhom.1.1.1 b₁ hb₁v
      obtain ⟨c₂, _, hc₂⟩ := hkhom.1.1.1 b₂ hb₂v
      have ha1c1 : a₁ = c₁ := iterPath_uniq hM hw hH hx₁ ha₁ (iterPath_step_right hM hw hH hb₁ hsk hhk hc₁)
      have ha2c2 : a₂ = c₂ := iterPath_uniq hM hw hH hx₂ ha₂ (iterPath_step_right hM hw hH hb₂ hsk hhk hc₂)
      have hih := (hr k).mp ih b₁ b₂ hb₁ hb₂
      have hstep := hkhom.2 b₁ b₂ c₁ c₂ hb₁v hb₂v hc₁ hc₂
      rw [ha1c1, ha2c2]
      exact ⟨hih.1.trans hstep.1, hih.2.trans hstep.2⟩
    · rw [iterPath_uniq hM hw hH hx₁ ha₁ (iterPath_refl hM hw ha₁.1),
        iterPath_uniq hM hw hH hx₂ ha₂ (iterPath_refl hM hw ha₂.1)]
      exact ⟨Iff.rfl, Iff.rfl⟩

private lemma simRel_iff_of_path {w H v m n k x y x' y' : M} (hw : IsOmegaZ w) (hH : IsHomSys w H v)
    (hxv : MemZ x v) (hyv : MemZ y v) (hkw : MemZ k w)
    (hmk : MemZ m k ∨ m = k) (hnk : MemZ n k ∨ n = k)
    (hx' : IsIterPathZ w H m k x x') (hy' : IsIterPathZ w H n k y y') :
    SimRelZ w H m x n y ↔ x' = y' := by
  constructor
  · rintro ⟨r, z, hrw, hmr, hnr, hxr, hyr⟩
    have hx'v : MemZ x' v := iterPath_mem_v hM hw hH hxv hx'
    have hy'v : MemZ y' v := iterPath_mem_v hM hw hH hyv hy'
    rcases ord_trichotomy hM (ord_mem (omega_ord hM hw) hkw) (ord_mem (omega_ord hM hw) hrw) with hkr | rfl | hrk
    · obtain ⟨x'', _, hx''⟩ := iterPath_ex hM hw hH hkw hrw (Or.inl hkr) hx'v
      obtain ⟨y'', _, hy''⟩ := iterPath_ex hM hw hH hkw hrw (Or.inl hkr) hy'v
      have h1 : x'' = z := iterPath_uniq hM hw hH hxv (iterPath_comp hM hw hH hxv hx' hx'') hxr
      have h2 : y'' = z := iterPath_uniq hM hw hH hyv (iterPath_comp hM hw hH hyv hy' hy'') hyr
      exact (iterPath_hom hM hw hH hx'v hy'v hx'' hy'').2.mpr (h1.trans h2.symm)
    · exact (iterPath_uniq hM hw hH hxv hx' hxr).trans (iterPath_uniq hM hw hH hyv hy' hyr).symm
    · have hzv : MemZ z v := iterPath_mem_v hM hw hH hxv hxr
      obtain ⟨z', _, hz'⟩ := iterPath_ex hM hw hH hrw hkw (Or.inl hrk) hzv
      exact (iterPath_uniq hM hw hH hxv hx' (iterPath_comp hM hw hH hxv hxr hz')).trans
        (iterPath_uniq hM hw hH hyv hy' (iterPath_comp hM hw hH hyv hyr hz')).symm
  · rintro rfl; exact ⟨k, x', hkw, hmk, hnk, hx', hy'⟩

private lemma memRel_iff_of_path {w H v m n k x y x' y' : M} (hw : IsOmegaZ w) (hH : IsHomSys w H v)
    (hxv : MemZ x v) (hyv : MemZ y v) (hkw : MemZ k w)
    (hmk : MemZ m k ∨ m = k) (hnk : MemZ n k ∨ n = k)
    (hx' : IsIterPathZ w H m k x x') (hy' : IsIterPathZ w H n k y y') :
    MemRelZ w H m x n y ↔ MemZ x' y' := by
  constructor
  · rintro ⟨r, z₁, z₂, hrw, hmr, hnr, hxr, hyr, hz12⟩
    have hx'v : MemZ x' v := iterPath_mem_v hM hw hH hxv hx'
    have hy'v : MemZ y' v := iterPath_mem_v hM hw hH hyv hy'
    rcases ord_trichotomy hM (ord_mem (omega_ord hM hw) hkw) (ord_mem (omega_ord hM hw) hrw) with hkr | rfl | hrk
    · obtain ⟨x'', _, hx''⟩ := iterPath_ex hM hw hH hkw hrw (Or.inl hkr) hx'v
      obtain ⟨y'', _, hy''⟩ := iterPath_ex hM hw hH hkw hrw (Or.inl hkr) hy'v
      have h1 : x'' = z₁ := iterPath_uniq hM hw hH hxv (iterPath_comp hM hw hH hxv hx' hx'') hxr
      have h2 : y'' = z₂ := iterPath_uniq hM hw hH hyv (iterPath_comp hM hw hH hyv hy' hy'') hyr
      exact (iterPath_hom hM hw hH hx'v hy'v hx'' hy'').1.mpr (h1 ▸ h2 ▸ hz12)
    · rw [iterPath_uniq hM hw hH hxv hx' hxr, iterPath_uniq hM hw hH hyv hy' hyr]; exact hz12
    · have hz1v : MemZ z₁ v := iterPath_mem_v hM hw hH hxv hxr
      have hz2v : MemZ z₂ v := iterPath_mem_v hM hw hH hyv hyr
      obtain ⟨z₁', _, hz₁'⟩ := iterPath_ex hM hw hH hrw hkw (Or.inl hrk) hz1v
      obtain ⟨z₂', _, hz₂'⟩ := iterPath_ex hM hw hH hrw hkw (Or.inl hrk) hz2v
      rw [iterPath_uniq hM hw hH hxv hx' (iterPath_comp hM hw hH hxv hxr hz₁'),
        iterPath_uniq hM hw hH hyv hy' (iterPath_comp hM hw hH hyv hyr hz₂')]
      exact (iterPath_hom hM hw hH hz1v hz2v hz₁' hz₂').1.mp hz12
  · intro hmem; exact ⟨k, x', y', hkw, hmk, hnk, hx', hy', hmem⟩

private lemma max_omega {w m n : M} (hw : IsOmegaZ w) (hmw : MemZ m w) (hnw : MemZ n w) :
    ∃ k : M, MemZ k w ∧ (MemZ m k ∨ m = k) ∧ (MemZ n k ∨ n = k) := by
  rcases ord_trichotomy hM (ord_mem (omega_ord hM hw) hmw) (ord_mem (omega_ord hM hw) hnw) with h | rfl | h
  · exact ⟨n, hnw, Or.inl h, Or.inr rfl⟩
  · exact ⟨m, hmw, Or.inr rfl, Or.inr rfl⟩
  · exact ⟨m, hmw, Or.inr rfl, Or.inl h⟩

private lemma simRel_trans {w H v m₁ x₁ m₂ x₂ m₃ x₃ : M} (hw : IsOmegaZ w) (hH : IsHomSys w H v)
    (hm₁ : MemZ m₁ w) (hm₂ : MemZ m₂ w) (hm₃ : MemZ m₃ w)
    (hx₁ : MemZ x₁ v) (hx₂ : MemZ x₂ v) (hx₃ : MemZ x₃ v)
    (h12 : SimRelZ w H m₁ x₁ m₂ x₂) (h23 : SimRelZ w H m₂ x₂ m₃ x₃) : SimRelZ w H m₁ x₁ m₃ x₃ := by
  obtain ⟨k₁, hk₁w, hm1k1, hm2k1⟩ := max_omega hM hw hm₁ hm₂
  obtain ⟨k, hkw, hk1k, hm3k⟩ := max_omega hM hw hk₁w hm₃
  have hm1k : MemZ m₁ k ∨ m₁ = k := by
    rcases hm1k1 with h1 | rfl
    · rcases hk1k with h2 | rfl
      · exact Or.inl ((ord_mem (omega_ord hM hw) hkw).1 k₁ h2 m₁ h1)
      · exact Or.inl h1
    · exact hk1k
  have hm2k : MemZ m₂ k ∨ m₂ = k := by
    rcases hm2k1 with h1 | rfl
    · rcases hk1k with h2 | rfl
      · exact Or.inl ((ord_mem (omega_ord hM hw) hkw).1 k₁ h2 m₂ h1)
      · exact Or.inl h1
    · exact hk1k
  obtain ⟨y₁, _, hy₁⟩ := iterPath_ex hM hw hH hm₁ hkw hm1k hx₁
  obtain ⟨y₂, _, hy₂⟩ := iterPath_ex hM hw hH hm₂ hkw hm2k hx₂
  obtain ⟨y₃, _, hy₃⟩ := iterPath_ex hM hw hH hm₃ hkw hm3k hx₃
  have e12 : y₁ = y₂ := (simRel_iff_of_path hM hw hH hx₁ hx₂ hkw hm1k hm2k hy₁ hy₂).mp h12
  have e23 : y₂ = y₃ := (simRel_iff_of_path hM hw hH hx₂ hx₃ hkw hm2k hm3k hy₂ hy₃).mp h23
  exact (simRel_iff_of_path hM hw hH hx₁ hx₃ hkw hm1k hm3k hy₁ hy₃).mpr (e12.trans e23)

private lemma memRel_congr {w H v m₁ x₁ m₁' x₁' m₂ x₂ m₂' x₂' : M} (hw : IsOmegaZ w) (hH : IsHomSys w H v)
    (hm₁ : MemZ m₁ w) (hm₁' : MemZ m₁' w) (hm₂ : MemZ m₂ w) (hm₂' : MemZ m₂' w)
    (hx₁ : MemZ x₁ v) (hx₁' : MemZ x₁' v) (hx₂ : MemZ x₂ v) (hx₂' : MemZ x₂' v)
    (h1 : SimRelZ w H m₁ x₁ m₁' x₁') (h2 : SimRelZ w H m₂ x₂ m₂' x₂')
    (hmem : MemRelZ w H m₁ x₁ m₂ x₂) : MemRelZ w H m₁' x₁' m₂' x₂' := by
  obtain ⟨k₁, hk₁w, a1, a2⟩ := max_omega hM hw hm₁ hm₁'
  obtain ⟨k₂, hk₂w, b1, b2⟩ := max_omega hM hw hm₂ hm₂'
  obtain ⟨k, hkw, c1, c2⟩ := max_omega hM hw hk₁w hk₂w
  have hle : ∀ {p q : M}, (MemZ p q ∨ p = q) → (MemZ q k ∨ q = k) → MemZ p k ∨ p = k := by
    intro p q h1' h2'
    rcases h1' with h1' | rfl
    · rcases h2' with h2' | rfl
      · exact Or.inl ((ord_mem (omega_ord hM hw) hkw).1 _ h2' _ h1')
      · exact Or.inl h1'
    · exact h2'
  have hm1k := hle a1 c1; have hm1'k := hle a2 c1; have hm2k := hle b1 c2; have hm2'k := hle b2 c2
  obtain ⟨y₁, _, hy₁⟩ := iterPath_ex hM hw hH hm₁ hkw hm1k hx₁
  obtain ⟨y₁', _, hy₁'⟩ := iterPath_ex hM hw hH hm₁' hkw hm1'k hx₁'
  obtain ⟨y₂, _, hy₂⟩ := iterPath_ex hM hw hH hm₂ hkw hm2k hx₂
  obtain ⟨y₂', _, hy₂'⟩ := iterPath_ex hM hw hH hm₂' hkw hm2'k hx₂'
  have e1 : y₁ = y₁' := (simRel_iff_of_path hM hw hH hx₁ hx₁' hkw hm1k hm1'k hy₁ hy₁').mp h1
  have e2 : y₂ = y₂' := (simRel_iff_of_path hM hw hH hx₂ hx₂' hkw hm2k hm2'k hy₂ hy₂').mp h2
  have h12 : MemZ y₁ y₂ := (memRel_iff_of_path hM hw hH hx₁ hx₂ hkw hm1k hm2k hy₁ hy₂).mp hmem
  exact (memRel_iff_of_path hM hw hH hx₁' hx₂' hkw hm1'k hm2'k hy₁' hy₂').mpr (e1 ▸ e2 ▸ h12)

/-! #### Ordinal rank `ρ(x)` on `v = V_β` -/

private lemma exists_rank {β s v x : M} (hβ : IsLimOrdZ β) (hs : IsVSeqZ s β)
    (hv : PairInZ s β v) (hxv : MemZ x v) : ∃ α : M, IsRankZ s β x α := by
  have hvAt : IsVAtZ v β := ⟨hβ.1, s, hs, hv⟩
  obtain ⟨δ, hδβ, u, huAt, hxu⟩ := (vat_mem_iff hM hvAt).mp hxv
  obtain ⟨sδ, hsδ, hsδβ⟩ := hβ.2.2 δ hδβ
  have ⟨_, a, ha, _, hs_d, _, _⟩ := hs
  obtain ⟨u', hu'⟩ := hs_d sδ ((ha sδ).mpr (Or.inl hsδβ))
  have hxu' : MemZ x u' :=
    (vat_step hM (ord_mem hβ.1 hδβ) hsδ huAt (vat_of_vseq hM hs (Or.inl hsδβ) hu') x).mpr hxu
  let inVF : SFormulaJ := exJ 20 (incl.onBoundedFormula (pairIn 1 0 20) ⊓ memJ 2 20)
  have hSafe : SafeJ inVF :=
    bandJ_exJ (bandJ_inf (bandJ_of_band (band_pairIn (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega))))
      (bandJ_memJ (Or.inl (by omega)) (Or.inl (by omega))))
  let env : ℕ → M := Function.update (Function.update (fun _ => s) 1 s) 2 x
  obtain ⟨B, hB⟩ := ax_sepJ hM inVF 0 (by omega) hSafe β env
  have hBspec : ∀ γ : M, MemZ γ B ↔ MemZ γ β ∧ ∃ w : M, PairInZ s γ w ∧ MemZ x w := fun γ => by
    rw [hB γ]; refine and_congr_right fun _ => ?_
    simp [inVF, realize_exJ, Formula.realize_inf, realize_memJ, realize_onBoundedFormula_formula,
      r_pairIn (f := 1) (a := 0) (b := 20) _ (by omega)
        ⟨by omega, by omega, by omega, by omega⟩ ⟨by omega, by omega, by omega⟩, env]
  obtain ⟨α, hαB, hmin⟩ := ax_found hM B ⟨sδ, (hBspec sδ).mpr ⟨hsδβ, u', hu', hxu'⟩⟩
  obtain ⟨hαβ, w, hαw, hxw⟩ := (hBspec α).mp hαB
  exact ⟨α, hαβ, ⟨w, hαw, hxw⟩, fun γ u₀ hγα hγu₀ hxu₀ =>
    hmin γ hγα ((hBspec γ).mpr ⟨hβ.1.1 α hαβ γ hγα, u₀, hγu₀, hxu₀⟩)⟩

private lemma rank_uniq {β s x α₁ α₂ : M} (hβ : IsOrdZ β)
    (h1 : IsRankZ s β x α₁) (h2 : IsRankZ s β x α₂) : α₁ = α₂ := by
  rcases ord_trichotomy hM (ord_mem hβ h1.1) (ord_mem hβ h2.1) with hlt | rfl | hgt
  · obtain ⟨u, h1u, hxu⟩ := h1.2.1
    exact absurd hxu (h2.2.2 α₁ u hlt h1u)
  · rfl
  · obtain ⟨u, h2u, hxu⟩ := h2.2.1
    exact absurd hxu (h1.2.2 α₂ u hgt h2u)

private lemma rank_mono {β s x y α γ : M} (hβ : IsOrdZ β) (hs : IsVSeqZ s β)
    (hxy : MemZ x y) (hx : IsRankZ s β x α) (hy : IsRankZ s β y γ) : MemZ α γ := by
  obtain ⟨u, hγu, hyu⟩ := hy.2.1
  have ⟨_, a, ha, _, _, _, hs_r⟩ := hs
  obtain ⟨δ, hδγ, w, hδw, hyw⟩ := (hs_r γ u ((ha γ).mpr (Or.inl hy.1)) hγu y).mp hyu
  have hxw : MemZ x w := hyw x hxy
  have hαleδ : MemZ α δ ∨ α = δ := by
    rcases ord_trichotomy hM (ord_mem hβ hx.1) (ord_mem (ord_mem hβ hy.1) hδγ) with h | rfl | h
    · exact Or.inl h
    · exact Or.inr rfl
    · exact absurd hxw (hx.2.2 δ w h hδw)
  rcases hαleδ with h | rfl
  · exact (ord_mem hβ hy.1).1 δ hδγ α h
  · exact hδγ

/-! #### Properties of `F`, `FS`, commutation, and well-foundedness of `(Q, E_Q)` -/

private lemma iterSeq_props {w β s v f₀ F : M}
    (hβ : IsLimOrdZ β) (hjβ : jApp β = β) (hs : IsVSeqZ s β) (hv : PairInZ s β v)
    (hIter : IsIterSeqZ w F f₀ v s β)
    (hf₀ : ∀ x : M, MemZ x v → PairInZ f₀ x (jApp x))
    (hFstep : ∀ n s_n fn fnext : M, MemZ n w → IsSuccZ s_n n →
      PairInZ F n fn → PairInZ F s_n fnext → fnext = jApp fn) :
    jApp w = w ∧ jApp s = s ∧ jApp v = v ∧
    IsHomSys w F v ∧
    (∀ n fn α y : M, MemZ n w → PairInZ F n fn → MemZ α β → PairInZ fn α y → MemZ y β ∧ (MemZ α y ∨ α = y)) ∧
    (∀ n fn x y α α' : M, MemZ n w → PairInZ F n fn → MemZ x v → PairInZ fn x y →
      IsRankZ s β x α → PairInZ fn α α' → IsRankZ s β y α') ∧
    (∀ n fn sg a sg' a' : M, MemZ n w → PairInZ F n fn → MemZ sg v → MemZ a v →
      PairInZ fn sg sg' → PairInZ fn a a' → IsSingZ sg a → IsSingZ sg' a') ∧
    (∀ n fn db a b db' a' b' : M, MemZ n w → PairInZ F n fn → MemZ db v → MemZ a v → MemZ b v →
      PairInZ fn db db' → PairInZ fn a a' → PairInZ fn b b' → IsDblZ db a b → IsDblZ db' a' b') ∧
    (∀ n fn p a b p' a' b' : M, MemZ n w → PairInZ F n fn → MemZ p v → MemZ a v → MemZ b v →
      PairInZ fn p p' → PairInZ fn a a' → PairInZ fn b b' → IsPairZ p a b → IsPairZ p' a' b') ∧
    (∀ n fn g a b g' a' b' : M, MemZ n w → PairInZ F n fn → MemZ g v → MemZ a v → MemZ b v →
      PairInZ fn g g' → PairInZ fn a a' → PairInZ fn b b' → PairInZ g a b → PairInZ g' a' b') ∧
    (∀ n fn g x B g' x' B' : M, MemZ n w → PairInZ F n fn → MemZ g v → MemZ x v → MemZ B v →
      PairInZ fn g g' → PairInZ fn x x' → PairInZ fn B B' →
      ((∃ y : M, MemZ y B ∧ PairInZ g x y) ↔ (∃ y' : M, MemZ y' B' ∧ PairInZ g' x' y'))) ∧
    (∀ n fn α α' : M, MemZ n w → PairInZ F n fn → MemZ α v → PairInZ fn α α' → IsOrdZ α → IsOrdZ α') ∧
    (∀ n fn g A B g' A' B' : M, MemZ n w → PairInZ F n fn → MemZ g v → MemZ A v → MemZ B v →
      PairInZ fn g g' → PairInZ fn A A' → PairInZ fn B B' → IsFunZ g A B → IsFunZ g' A' B') := by
  obtain ⟨hw, _, _, _, hFtot, hFuniq, hFzero, _⟩ := hIter
  have hjw : jApp w = w := j_omega hM hw
  have hjs : jApp s = s := vseq_uniq hM (hjβ ▸ (j_vseq hM s β).mp hs) hs
  have hjv : jApp v = v := by
    have hvAt : IsVAtZ v β := ⟨hβ.1, s, hs, hv⟩
    exact vat_uniq hM (hjβ ▸ (j_vat hM v β).mp hvAt) hvAt
  obtain ⟨e₀, he₀, he₀w⟩ := hw.1.1
  have hf₀_gf : IsGraphFunZ f₀ v v := by
    obtain ⟨fn, hfn, hgf⟩ := hFtot e₀ he₀w
    rwa [hFuniq e₀ fn f₀ he₀w hfn (hFzero e₀ he₀)] at hgf
  have hf₀_val : ∀ x y : M, MemZ x v → PairInZ f₀ x y → y = jApp x := fun x y hxv hxy =>
    hf₀_gf.1.2 x y (jApp x) hxv hxy (hf₀ x hxv)
  have hf₀_hom : IsMemHomZ f₀ v v := ⟨hf₀_gf, fun x y hx hy hxv hyv h1 h2 => by
    rw [hf₀_val x hx hxv h1, hf₀_val y hy hyv h2]
    exact ⟨j_mem hM x y, ⟨fun h => h ▸ rfl, j_inj hM⟩⟩⟩
  have hF_hom_all : ∀ n fn : M, MemZ n w → PairInZ F n fn → IsMemHomZ fn v v := by
    let pF : SFormulaJ := allJ 20 (incl.onBoundedFormula (pairIn 1 0 20) ⟹ incl.onBoundedFormula (isMemHomF 20 2 2))
    have hSafe : SafeJ pF :=
      bandJ_allJ (bandJ_imp (bandJ_of_band (band_pairIn (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega))))
        (bandJ_of_band (band_isMemHomF (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega)))))
    let env : ℕ → M := Function.update (Function.update (fun _ => F) 1 F) 2 v
    have hr : ∀ k : M, Formula.Realize pF (Function.update env 0 k) ↔
        ∀ fn : M, PairInZ F k fn → IsMemHomZ fn v v := fun k => by
      simp only [pF, realize_allJ, Formula.realize_imp, realize_onBoundedFormula_formula,
        r_pairIn (f := 1) (a := 0) (b := 20) _ (by omega)
          ⟨by omega, by omega, by omega, by omega⟩ ⟨by omega, by omega, by omega⟩,
        r_isMemHomF (h := 20) (A := 2) (B := 2) _ (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega)), env]
      simp
    intro n fn hnw hfn
    refine (hr n).mp (omega_indJ hM hw pF hSafe env
      (fun e he => (hr e).mpr fun g hg => hFuniq e g f₀ (emp_uniq hM he he₀ ▸ he₀w) hg (hFzero e he) ▸ hf₀_hom)
      (fun k sk hkw hsk ih => (hr sk).mpr fun g hg => by
        obtain ⟨fk, hfk, _⟩ := hFtot k hkw
        rw [hFstep k sk fk g hkw hsk hfk hg]
        simpa [hjv] using j_memHom hM ((hr k).mp ih fk hfk)) n hnw) fn hfn
  have hF_ordLe : ∀ n fn α y : M, MemZ n w → PairInZ F n fn → MemZ α β → PairInZ fn α y →
      MemZ y β ∧ (MemZ α y ∨ α = y) := by
    let pF : SFormulaJ := allJ 20 (incl.onBoundedFormula (pairIn 1 0 20) ⟹ incl.onBoundedFormula (isOrdLePresF 20 2))
    have hSafe : SafeJ pF :=
      bandJ_allJ (bandJ_imp (bandJ_of_band (band_pairIn (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega))))
        (bandJ_of_band (band_isOrdLePresF (Or.inl (by omega)) (Or.inl (by omega)))))
    let env : ℕ → M := Function.update (Function.update (fun _ => F) 1 F) 2 β
    have hr : ∀ k : M, Formula.Realize pF (Function.update env 0 k) ↔
        ∀ fn : M, PairInZ F k fn → ∀ α y : M, MemZ α β → PairInZ fn α y → MemZ y β ∧ (MemZ α y ∨ α = y) := fun k => by
      simp only [pF, realize_allJ, Formula.realize_imp, realize_onBoundedFormula_formula,
        r_pairIn (f := 1) (a := 0) (b := 20) _ (by omega)
          ⟨by omega, by omega, by omega, by omega⟩ ⟨by omega, by omega, by omega⟩,
        r_isOrdLePresF (f := 20) (β := 2) _ (Or.inl (by omega)) (Or.inl (by omega)), env]
      simp
    intro n fn α y hnw hfn
    refine (hr n).mp (omega_indJ hM hw pF hSafe env
      (fun e he => (hr e).mpr fun g hg α' y' hαβ hgy => by
        rw [hFuniq e g f₀ (emp_uniq hM he he₀ ▸ he₀w) hg (hFzero e he)] at hgy
        rw [hf₀_val α' y' (ord_mem_vat hM hs (Or.inr rfl) hv α' hαβ) hgy]
        exact ⟨hjβ ▸ (j_mem hM α' β).mp hαβ, j_ord_le hM (ord_mem hβ.1 hαβ)⟩)
      (fun k sk hkw hsk ih => (hr sk).mpr fun g hg => by
        obtain ⟨fk, hfk, _⟩ := hFtot k hkw
        rw [hFstep k sk fk g hkw hsk hfk hg]
        simpa [hjβ] using j_ordLePres hM ((hr k).mp ih fk hfk)) n hnw) fn hfn α y
  have hF_rankExact : ∀ n fn x y α α' : M, MemZ n w → PairInZ F n fn → MemZ x v → PairInZ fn x y →
      IsRankZ s β x α → PairInZ fn α α' → IsRankZ s β y α' := by
    let pF : SFormulaJ := allJ 20 (incl.onBoundedFormula (pairIn 1 0 20) ⟹ incl.onBoundedFormula (isRankExactF 20 2 3 4))
    have hSafe : SafeJ pF :=
      bandJ_allJ (bandJ_imp (bandJ_of_band (band_pairIn (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega))))
        (bandJ_of_band (band_isRankExactF (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega)))))
    let env : ℕ → M := Function.update (Function.update (Function.update (Function.update (fun _ => F) 1 F) 2 s) 3 β) 4 v
    have hr : ∀ k : M, Formula.Realize pF (Function.update env 0 k) ↔
        ∀ fn : M, PairInZ F k fn → ∀ x y α α' : M, MemZ x v → PairInZ fn x y →
          IsRankZ s β x α → PairInZ fn α α' → IsRankZ s β y α' := fun k => by
      simp only [pF, realize_allJ, Formula.realize_imp, realize_onBoundedFormula_formula,
        r_pairIn (f := 1) (a := 0) (b := 20) _ (by omega)
          ⟨by omega, by omega, by omega, by omega⟩ ⟨by omega, by omega, by omega⟩,
        r_isRankExactF (f := 20) (s := 2) (β := 3) (u := 4) _
          (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega)), env]
      simp
    intro n fn x y α α' hnw hfn
    refine (hr n).mp (omega_indJ hM hw pF hSafe env
      (fun e he => (hr e).mpr fun g hg x' y' α1 α1' hx'v hxy hrx hα1 => by
        rw [hFuniq e g f₀ (emp_uniq hM he he₀ ▸ he₀w) hg (hFzero e he)] at hxy hα1
        rw [hf₀_val x' y' hx'v hxy, hf₀_val α1 α1' (ord_mem_vat hM hs (Or.inr rfl) hv α1 hrx.1) hα1]
        simpa [hjs, hjβ] using (j_rank hM s β x' α1).mp hrx)
      (fun k sk hkw hsk ih => (hr sk).mpr fun g hg => by
        obtain ⟨fk, hfk, _⟩ := hFtot k hkw
        rw [hFstep k sk fk g hkw hsk hfk hg]
        simpa [hjs, hjβ, hjv] using j_rankExact hM ((hr k).mp ih fk hfk)) n hnw) fn hfn x y α α'
  have hF_singPres : ∀ n fn sg a sg' a' : M, MemZ n w → PairInZ F n fn → MemZ sg v → MemZ a v →
      PairInZ fn sg sg' → PairInZ fn a a' → IsSingZ sg a → IsSingZ sg' a' := by
    let pF : SFormulaJ := allJ 20 (incl.onBoundedFormula (pairIn 1 0 20) ⟹ incl.onBoundedFormula (isSingPresF 20 2))
    have hSafe : SafeJ pF :=
      bandJ_allJ (bandJ_imp (bandJ_of_band (band_pairIn (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega))))
        (bandJ_of_band (band_isSingPresF (Or.inl (by omega)) (Or.inl (by omega)))))
    let env : ℕ → M := Function.update (Function.update (fun _ => F) 1 F) 2 v
    have hr : ∀ k : M, Formula.Realize pF (Function.update env 0 k) ↔
        ∀ fn : M, PairInZ F k fn → ∀ sg a sg' a' : M, MemZ sg v → MemZ a v →
          PairInZ fn sg sg' → PairInZ fn a a' → IsSingZ sg a → IsSingZ sg' a' := fun k => by
      simp only [pF, realize_allJ, Formula.realize_imp, realize_onBoundedFormula_formula,
        r_pairIn (f := 1) (a := 0) (b := 20) _ (by omega)
          ⟨by omega, by omega, by omega, by omega⟩ ⟨by omega, by omega, by omega⟩,
        r_isSingPresF (f := 20) (u := 2) _ (Or.inl (by omega)) (Or.inl (by omega)), env]
      simp
    intro n fn sg a sg' a' hnw hfn
    refine (hr n).mp (omega_indJ hM hw pF hSafe env
      (fun e he => (hr e).mpr fun g hg s1 a1 s1' a1' hs1 ha1 h1 h2 hsg => by
        rw [hFuniq e g f₀ (emp_uniq hM he he₀ ▸ he₀w) hg (hFzero e he)] at h1 h2
        rw [hf₀_val s1 s1' hs1 h1, hf₀_val a1 a1' ha1 h2]; exact j_sing hM hsg)
      (fun k sk hkw hsk ih => (hr sk).mpr fun g hg => by
        obtain ⟨fk, hfk, _⟩ := hFtot k hkw
        rw [hFstep k sk fk g hkw hsk hfk hg]
        simpa [hjv] using j_singPres hM ((hr k).mp ih fk hfk)) n hnw) fn hfn sg a sg' a'
  have hF_dblPres : ∀ n fn db a b db' a' b' : M, MemZ n w → PairInZ F n fn → MemZ db v → MemZ a v → MemZ b v →
      PairInZ fn db db' → PairInZ fn a a' → PairInZ fn b b' → IsDblZ db a b → IsDblZ db' a' b' := by
    let pF : SFormulaJ := allJ 20 (incl.onBoundedFormula (pairIn 1 0 20) ⟹ incl.onBoundedFormula (isDblPresF 20 2))
    have hSafe : SafeJ pF :=
      bandJ_allJ (bandJ_imp (bandJ_of_band (band_pairIn (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega))))
        (bandJ_of_band (band_isDblPresF (Or.inl (by omega)) (Or.inl (by omega)))))
    let env : ℕ → M := Function.update (Function.update (fun _ => F) 1 F) 2 v
    have hr : ∀ k : M, Formula.Realize pF (Function.update env 0 k) ↔
        ∀ fn : M, PairInZ F k fn → ∀ db a b db' a' b' : M, MemZ db v → MemZ a v → MemZ b v →
          PairInZ fn db db' → PairInZ fn a a' → PairInZ fn b b' → IsDblZ db a b → IsDblZ db' a' b' := fun k => by
      simp only [pF, realize_allJ, Formula.realize_imp, realize_onBoundedFormula_formula,
        r_pairIn (f := 1) (a := 0) (b := 20) _ (by omega)
          ⟨by omega, by omega, by omega, by omega⟩ ⟨by omega, by omega, by omega⟩,
        r_isDblPresF (f := 20) (u := 2) _ (Or.inl (by omega)) (Or.inl (by omega)), env]
      simp
    intro n fn db a b db' a' b' hnw hfn
    refine (hr n).mp (omega_indJ hM hw pF hSafe env
      (fun e he => (hr e).mpr fun g hg d1 a1 b1 d1' a1' b1' hd1 ha1 hb1 h1 h2 h3 hdb => by
        rw [hFuniq e g f₀ (emp_uniq hM he he₀ ▸ he₀w) hg (hFzero e he)] at h1 h2 h3
        rw [hf₀_val d1 d1' hd1 h1, hf₀_val a1 a1' ha1 h2, hf₀_val b1 b1' hb1 h3]; exact j_dbl hM hdb)
      (fun k sk hkw hsk ih => (hr sk).mpr fun g hg => by
        obtain ⟨fk, hfk, _⟩ := hFtot k hkw
        rw [hFstep k sk fk g hkw hsk hfk hg]
        simpa [hjv] using j_dblPres hM ((hr k).mp ih fk hfk)) n hnw) fn hfn db a b db' a' b'
  have hF_pairPres : ∀ n fn p a b p' a' b' : M, MemZ n w → PairInZ F n fn → MemZ p v → MemZ a v → MemZ b v →
      PairInZ fn p p' → PairInZ fn a a' → PairInZ fn b b' → IsPairZ p a b → IsPairZ p' a' b' := by
    let pF : SFormulaJ := allJ 20 (incl.onBoundedFormula (pairIn 1 0 20) ⟹ incl.onBoundedFormula (isPairPresF 20 2))
    have hSafe : SafeJ pF :=
      bandJ_allJ (bandJ_imp (bandJ_of_band (band_pairIn (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega))))
        (bandJ_of_band (band_isPairPresF (Or.inl (by omega)) (Or.inl (by omega)))))
    let env : ℕ → M := Function.update (Function.update (fun _ => F) 1 F) 2 v
    have hr : ∀ k : M, Formula.Realize pF (Function.update env 0 k) ↔
        ∀ fn : M, PairInZ F k fn → ∀ p a b p' a' b' : M, MemZ p v → MemZ a v → MemZ b v →
          PairInZ fn p p' → PairInZ fn a a' → PairInZ fn b b' → IsPairZ p a b → IsPairZ p' a' b' := fun k => by
      simp only [pF, realize_allJ, Formula.realize_imp, realize_onBoundedFormula_formula,
        r_pairIn (f := 1) (a := 0) (b := 20) _ (by omega)
          ⟨by omega, by omega, by omega, by omega⟩ ⟨by omega, by omega, by omega⟩,
        r_isPairPresF (f := 20) (u := 2) _ (Or.inl (by omega)) (Or.inl (by omega)), env]
      simp
    intro n fn p a b p' a' b' hnw hfn
    refine (hr n).mp (omega_indJ hM hw pF hSafe env
      (fun e he => (hr e).mpr fun g hg p1 a1 b1 p1' a1' b1' hp1 ha1 hb1 h1 h2 h3 hp => by
        rw [hFuniq e g f₀ (emp_uniq hM he he₀ ▸ he₀w) hg (hFzero e he)] at h1 h2 h3
        rw [hf₀_val p1 p1' hp1 h1, hf₀_val a1 a1' ha1 h2, hf₀_val b1 b1' hb1 h3]
        exact (j_isPair hM p1 a1 b1).mp hp)
      (fun k sk hkw hsk ih => (hr sk).mpr fun g hg => by
        obtain ⟨fk, hfk, _⟩ := hFtot k hkw
        rw [hFstep k sk fk g hkw hsk hfk hg]
        simpa [hjv] using j_pairPres hM ((hr k).mp ih fk hfk)) n hnw) fn hfn p a b p' a' b'
  have hF_pairInPres : ∀ n fn g a b g' a' b' : M, MemZ n w → PairInZ F n fn → MemZ g v → MemZ a v → MemZ b v →
      PairInZ fn g g' → PairInZ fn a a' → PairInZ fn b b' → PairInZ g a b → PairInZ g' a' b' := by
    let pF : SFormulaJ := allJ 20 (incl.onBoundedFormula (pairIn 1 0 20) ⟹ incl.onBoundedFormula (isPairInPresF 20 2))
    have hSafe : SafeJ pF :=
      bandJ_allJ (bandJ_imp (bandJ_of_band (band_pairIn (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega))))
        (bandJ_of_band (band_isPairInPresF (Or.inl (by omega)) (Or.inl (by omega)))))
    let env : ℕ → M := Function.update (Function.update (fun _ => F) 1 F) 2 v
    have hr : ∀ k : M, Formula.Realize pF (Function.update env 0 k) ↔
        ∀ fn : M, PairInZ F k fn → ∀ g a b g' a' b' : M, MemZ g v → MemZ a v → MemZ b v →
          PairInZ fn g g' → PairInZ fn a a' → PairInZ fn b b' → PairInZ g a b → PairInZ g' a' b' := fun k => by
      simp only [pF, realize_allJ, Formula.realize_imp, realize_onBoundedFormula_formula,
        r_pairIn (f := 1) (a := 0) (b := 20) _ (by omega)
          ⟨by omega, by omega, by omega, by omega⟩ ⟨by omega, by omega, by omega⟩,
        r_isPairInPresF (f := 20) (u := 2) _ (Or.inl (by omega)) (Or.inl (by omega)), env]
      simp
    intro n fn g a b g' a' b' hnw hfn
    refine (hr n).mp (omega_indJ hM hw pF hSafe env
      (fun e he => (hr e).mpr fun g0 hg g1 a1 b1 g1' a1' b1' hg1 ha1 hb1 h1 h2 h3 hp => by
        rw [hFuniq e g0 f₀ (emp_uniq hM he he₀ ▸ he₀w) hg (hFzero e he)] at h1 h2 h3
        rw [hf₀_val g1 g1' hg1 h1, hf₀_val a1 a1' ha1 h2, hf₀_val b1 b1' hb1 h3]
        exact (j_pairIn hM g1 a1 b1).mp hp)
      (fun k sk hkw hsk ih => (hr sk).mpr fun g0 hg => by
        obtain ⟨fk, hfk, _⟩ := hFtot k hkw
        rw [hFstep k sk fk g0 hkw hsk hfk hg]
        simpa [hjv] using j_pairInPres hM ((hr k).mp ih fk hfk)) n hnw) fn hfn g a b g' a' b'
  have hF_hasValPres : ∀ n fn g x B g' x' B' : M, MemZ n w → PairInZ F n fn → MemZ g v → MemZ x v → MemZ B v →
      PairInZ fn g g' → PairInZ fn x x' → PairInZ fn B B' →
      ((∃ y : M, MemZ y B ∧ PairInZ g x y) ↔ (∃ y' : M, MemZ y' B' ∧ PairInZ g' x' y')) := by
    let pF : SFormulaJ := allJ 20 (incl.onBoundedFormula (pairIn 1 0 20) ⟹ incl.onBoundedFormula (isHasValPresF 20 2))
    have hSafe : SafeJ pF :=
      bandJ_allJ (bandJ_imp (bandJ_of_band (band_pairIn (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega))))
        (bandJ_of_band (band_isHasValPresF (Or.inl (by omega)) (Or.inl (by omega)))))
    let env : ℕ → M := Function.update (Function.update (fun _ => F) 1 F) 2 v
    have hr : ∀ k : M, Formula.Realize pF (Function.update env 0 k) ↔
        ∀ fn : M, PairInZ F k fn → ∀ g x B g' x' B' : M, MemZ g v → MemZ x v → MemZ B v →
          PairInZ fn g g' → PairInZ fn x x' → PairInZ fn B B' →
          ((∃ y : M, MemZ y B ∧ PairInZ g x y) ↔ (∃ y' : M, MemZ y' B' ∧ PairInZ g' x' y')) := fun k => by
      simp only [pF, realize_allJ, Formula.realize_imp, realize_onBoundedFormula_formula,
        r_pairIn (f := 1) (a := 0) (b := 20) _ (by omega)
          ⟨by omega, by omega, by omega, by omega⟩ ⟨by omega, by omega, by omega⟩,
        r_isHasValPresF (f := 20) (u := 2) _ (Or.inl (by omega)) (Or.inl (by omega)), env]
      simp
    intro n fn g x B g' x' B' hnw hfn
    refine (hr n).mp (omega_indJ hM hw pF hSafe env
      (fun e he => (hr e).mpr fun g0 hg g1 x1 B1 g1' x1' B1' hg1 hx1 hB1 h1 h2 h3 => by
        rw [hFuniq e g0 f₀ (emp_uniq hM he he₀ ▸ he₀w) hg (hFzero e he)] at h1 h2 h3
        rw [hf₀_val g1 g1' hg1 h1, hf₀_val x1 x1' hx1 h2, hf₀_val B1 B1' hB1 h3]
        let exValF : SFormula := ex 20 (mem 20 2 ⊓ pairIn 0 1 20)
        let ev : ℕ → M := Function.update (Function.update (Function.update (fun _ => g1) 0 g1) 1 x1) 2 B1
        have hev := ax_elem hM exValF ev
        simp only [exValF, realize_ex, Formula.realize_inf, realize_mem,
          r_pairIn (f := 0) (a := 1) (b := 20) _ (by omega)
            ⟨by omega, by omega, by omega, by omega⟩ ⟨by omega, by omega, by omega⟩, ev] at hev
        simpa using hev)
      (fun k sk hkw hsk ih => (hr sk).mpr fun g0 hg => by
        obtain ⟨fk, hfk, _⟩ := hFtot k hkw
        rw [hFstep k sk fk g0 hkw hsk hfk hg]
        simpa [hjv] using j_hasValPres hM ((hr k).mp ih fk hfk)) n hnw) fn hfn g x B g' x' B'
  have hF_ordPres : ∀ n fn α α' : M, MemZ n w → PairInZ F n fn → MemZ α v → PairInZ fn α α' →
      IsOrdZ α → IsOrdZ α' := by
    let pF : SFormulaJ := allJ 20 (incl.onBoundedFormula (pairIn 1 0 20) ⟹ incl.onBoundedFormula (isOrdPresF 20 2))
    have hSafe : SafeJ pF :=
      bandJ_allJ (bandJ_imp (bandJ_of_band (band_pairIn (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega))))
        (bandJ_of_band (band_isOrdPresF (Or.inl (by omega)) (Or.inl (by omega)))))
    let env : ℕ → M := Function.update (Function.update (fun _ => F) 1 F) 2 v
    have hr : ∀ k : M, Formula.Realize pF (Function.update env 0 k) ↔
        ∀ fn : M, PairInZ F k fn → ∀ α α' : M, MemZ α v → PairInZ fn α α' → IsOrdZ α → IsOrdZ α' := fun k => by
      simp only [pF, realize_allJ, Formula.realize_imp, realize_onBoundedFormula_formula,
        r_pairIn (f := 1) (a := 0) (b := 20) _ (by omega)
          ⟨by omega, by omega, by omega, by omega⟩ ⟨by omega, by omega, by omega⟩,
        r_isOrdPresF (f := 20) (u := 2) _ (Or.inl (by omega)) (Or.inl (by omega)), env]
      simp
    intro n fn α α' hnw hfn
    refine (hr n).mp (omega_indJ hM hw pF hSafe env
      (fun e he => (hr e).mpr fun g hg α1 α1' hα1 h1 hOrd => by
        rw [hFuniq e g f₀ (emp_uniq hM he he₀ ▸ he₀w) hg (hFzero e he)] at h1
        rw [hf₀_val α1 α1' hα1 h1]; exact (j_ord hM α1).mp hOrd)
      (fun k sk hkw hsk ih => (hr sk).mpr fun g hg => by
        obtain ⟨fk, hfk, _⟩ := hFtot k hkw
        rw [hFstep k sk fk g hkw hsk hfk hg]
        simpa [hjv] using j_ordPres hM ((hr k).mp ih fk hfk)) n hnw) fn hfn α α'
  have hF_funPres : ∀ n fn g A B g' A' B' : M, MemZ n w → PairInZ F n fn → MemZ g v → MemZ A v → MemZ B v →
      PairInZ fn g g' → PairInZ fn A A' → PairInZ fn B B' → IsFunZ g A B → IsFunZ g' A' B' := by
    let pF : SFormulaJ := allJ 20 (incl.onBoundedFormula (pairIn 1 0 20) ⟹ incl.onBoundedFormula (isFunPresF 20 2))
    have hSafe : SafeJ pF :=
      bandJ_allJ (bandJ_imp (bandJ_of_band (band_pairIn (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega))))
        (bandJ_of_band (band_isFunPresF (Or.inl (by omega)) (Or.inl (by omega)))))
    let env : ℕ → M := Function.update (Function.update (fun _ => F) 1 F) 2 v
    have hr : ∀ k : M, Formula.Realize pF (Function.update env 0 k) ↔
        ∀ fn : M, PairInZ F k fn → ∀ g A B g' A' B' : M, MemZ g v → MemZ A v → MemZ B v →
          PairInZ fn g g' → PairInZ fn A A' → PairInZ fn B B' → IsFunZ g A B → IsFunZ g' A' B' := fun k => by
      simp only [pF, realize_allJ, Formula.realize_imp, realize_onBoundedFormula_formula,
        r_pairIn (f := 1) (a := 0) (b := 20) _ (by omega)
          ⟨by omega, by omega, by omega, by omega⟩ ⟨by omega, by omega, by omega⟩,
        r_isFunPresF (f := 20) (u := 2) _ (Or.inl (by omega)) (Or.inl (by omega)), env]
      simp
    intro n fn g A B g' A' B' hnw hfn
    refine (hr n).mp (omega_indJ hM hw pF hSafe env
      (fun e he => (hr e).mpr fun g0 hg g1 A1 B1 g1' A1' B1' hg1 hA1 hB1 h1 h2 h3 hfun => by
        rw [hFuniq e g0 f₀ (emp_uniq hM he he₀ ▸ he₀w) hg (hFzero e he)] at h1 h2 h3
        rw [hf₀_val g1 g1' hg1 h1, hf₀_val A1 A1' hA1 h2, hf₀_val B1 B1' hB1 h3]
        exact j_fun hM hfun)
      (fun k sk hkw hsk ih => (hr sk).mpr fun g0 hg => by
        obtain ⟨fk, hfk, _⟩ := hFtot k hkw
        rw [hFstep k sk fk g0 hkw hsk hfk hg]
        simpa [hjv] using j_funPres hM ((hr k).mp ih fk hfk)) n hnw) fn hfn g A B g' A' B'
  exact ⟨hjw, hjs, hjv,
    ⟨fun n hnw => let ⟨fn, hfn, _⟩ := hFtot n hnw; ⟨fn, hfn, hF_hom_all n fn hnw hfn⟩, hFuniq⟩,
    hF_ordLe, hF_rankExact, hF_singPres, hF_dblPres, hF_pairPres, hF_pairInPres, hF_hasValPres,
    hF_ordPres, hF_funPres⟩

private lemma iterPath_0_j {w v f₀ F e d sd x y : M}
    (hw : IsOmegaZ w) (hF : IsHomSys w F v) (he : IsEmpZ e) (hFzero : PairInZ F e f₀)
    (hf₀ : ∀ z : M, MemZ z v → PairInZ f₀ z (jApp z))
    (hFstep : ∀ n s_n fn fnext : M, MemZ n w → IsSuccZ s_n n →
      PairInZ F n fn → PairInZ F s_n fnext → fnext = jApp fn)
    (hdw : MemZ d w) (hsd : IsSuccZ sd d) (hxv : MemZ x v) (hp : IsIterPathZ w F e d x y) :
    IsIterPathZ w F e sd x (jApp y) := by
  let stF : SFormulaJ := allJ 20 (allJ 21 (allJ 22
    ((incl.onBoundedFormula (isSucc 20 0) ⊓ incl.onBoundedFormula (isIterPathF 1 2 3 0 4 21) ⊓
      Term.equal (jTerm 21) (Term.var 22)) ⟹
      incl.onBoundedFormula (isIterPathF 1 2 3 20 4 22))))
  have hSafe : SafeJ stF :=
    bandJ_allJ (bandJ_allJ (bandJ_allJ (bandJ_imp (bandJ_inf (bandJ_inf
      (bandJ_of_band (band_isSucc (Or.inl (by omega)) (Or.inl (by omega))))
      (bandJ_of_band (band_isIterPathF (Or.inl (by omega)) (Or.inl (by omega))
        (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega)))))
      (bandJ_jEq (Or.inl (by omega)) (Or.inl (by omega))))
      (bandJ_of_band (band_isIterPathF (Or.inl (by omega)) (Or.inl (by omega))
        (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega)))))))
  let env : ℕ → M := Function.update (Function.update (Function.update
    (Function.update (fun _ => w) 1 w) 2 F) 3 e) 4 x
  have hr : ∀ k : M, Formula.Realize stF (Function.update env 0 k) ↔
      ∀ sk a : M, IsSuccZ sk k → IsIterPathZ w F e k x a → IsIterPathZ w F e sk x (jApp a) := fun k => by
    simp only [stF, realize_allJ, Formula.realize_imp, Formula.realize_inf, Formula.realize_equal,
      realize_jTerm, Term.realize_var, realize_onBoundedFormula_formula,
      r_isSucc (s := 20) (z := 0) _ (by omega) (by omega),
      r_isIterPathF (w := 1) (H := 2) (m := 3) (n := 0) (x := 4) (y := 21) _
        (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega))
        (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega)),
      r_isIterPathF (w := 1) (H := 2) (m := 3) (n := 20) (x := 4) (y := 22) _
        (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega))
        (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega)), env]
    simp only [Function.update_self, Function.update_of_ne (by omega : (0 : ℕ) ≠ 20),
      Function.update_of_ne (by omega : (0 : ℕ) ≠ 21), Function.update_of_ne (by omega : (0 : ℕ) ≠ 22),
      Function.update_of_ne (by omega : (1 : ℕ) ≠ 0), Function.update_of_ne (by omega : (1 : ℕ) ≠ 20),
      Function.update_of_ne (by omega : (1 : ℕ) ≠ 21), Function.update_of_ne (by omega : (1 : ℕ) ≠ 22),
      Function.update_of_ne (by omega : (2 : ℕ) ≠ 0), Function.update_of_ne (by omega : (2 : ℕ) ≠ 20),
      Function.update_of_ne (by omega : (2 : ℕ) ≠ 21), Function.update_of_ne (by omega : (2 : ℕ) ≠ 22),
      Function.update_of_ne (by omega : (3 : ℕ) ≠ 0), Function.update_of_ne (by omega : (3 : ℕ) ≠ 20),
      Function.update_of_ne (by omega : (3 : ℕ) ≠ 21), Function.update_of_ne (by omega : (3 : ℕ) ≠ 22),
      Function.update_of_ne (by omega : (4 : ℕ) ≠ 0), Function.update_of_ne (by omega : (4 : ℕ) ≠ 20),
      Function.update_of_ne (by omega : (4 : ℕ) ≠ 21), Function.update_of_ne (by omega : (4 : ℕ) ≠ 22),
      Function.update_of_ne (by omega : (20 : ℕ) ≠ 21), Function.update_of_ne (by omega : (20 : ℕ) ≠ 22),
      Function.update_of_ne (by omega : (21 : ℕ) ≠ 22)]
    constructor
    · intro h sk a hsk hpa; exact h sk a (jApp a) ⟨⟨hsk, hpa⟩, rfl⟩
    · intro h sk a b ⟨⟨hsk, hpa⟩, hjb⟩; exact hjb ▸ h sk a hsk hpa
  refine (hr d).mp (omega_indJ hM hw stF hSafe env ?_ ?_ d hdw) sd y hsd hp
  · intro e' he'
    have heq : e' = e := emp_uniq hM he' he
    subst heq
    refine (hr e').mpr fun se a hse hpa => ?_
    have hax : a = x := iterPath_uniq hM hw hF hxv hpa (iterPath_refl hM hw hpa.1)
    subst hax
    exact iterPath_step_right hM hw hF (iterPath_refl hM hw hpa.1) hse hFzero (hf₀ a hxv)
  · intro k sk hkw hsk ih
    refine (hr sk).mpr fun ssk a hssk hpa => ?_
    obtain ⟨b, hbv, hpb⟩ := iterPath_ex hM hw hF hpa.1 hkw (ord_zero_le hM he (ord_mem (omega_ord hM hw) hkw)) hxv
    have hpbj : IsIterPathZ w F e sk x (jApp b) := (hr k).mp ih sk b hsk hpb
    have hajb : a = jApp b := iterPath_uniq hM hw hF hxv hpa hpbj
    obtain ⟨fk, hfk, hfkhom⟩ := hF.1 k hkw
    obtain ⟨fsk, hfsk, _⟩ := hF.1 sk hpa.2.1
    obtain ⟨c, _, hbc⟩ := hfkhom.1.1.1 b hbv
    have hca : c = a := iterPath_uniq hM hw hF hxv (iterPath_step_right hM hw hF hpb hsk hfk hbc) hpa
    have hba : PairInZ fk b a := hca ▸ hbc
    have hstepj : PairInZ fsk a (jApp a) := by
      rw [hFstep k sk fk fsk hkw hsk hfk hfsk, hajb]
      exact (j_pairIn hM fk b (jApp b)).mp (hajb ▸ hba)
    exact iterPath_step_right hM hw hF hpa hssk hfsk hstepj

private lemma iterPath_0_shift_j {w F v f₀ e d x y : M}
    (hw : IsOmegaZ w) (hF : IsHomSys w F v) (he : IsEmpZ e) (hFzero : PairInZ F e f₀)
    (hf₀ : ∀ z : M, MemZ z v → PairInZ f₀ z (jApp z))
    (hFstep : ∀ n s_n fn fnext : M, MemZ n w → IsSuccZ s_n n →
      PairInZ F n fn → PairInZ F s_n fnext → fnext = jApp fn)
    (hdw : MemZ d w) (hxv : MemZ x v) (hjxv : MemZ (jApp x) v) (hp : IsIterPathZ w F e d x y) :
    IsIterPathZ w F e d (jApp x) (jApp y) := by
  let shF : SFormulaJ := allJ 20 (allJ 21
    ((incl.onBoundedFormula (isIterPathF 1 2 3 0 4 20) ⊓ Term.equal (jTerm 20) (Term.var 21)) ⟹
      incl.onBoundedFormula (isIterPathF 1 2 3 0 5 21)))
  have hSafe : SafeJ shF :=
    bandJ_allJ (bandJ_allJ (bandJ_imp (bandJ_inf
      (bandJ_of_band (band_isIterPathF (Or.inl (by omega)) (Or.inl (by omega))
        (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega))))
      (bandJ_jEq (Or.inl (by omega)) (Or.inl (by omega))))
      (bandJ_of_band (band_isIterPathF (Or.inl (by omega)) (Or.inl (by omega))
        (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega))))))
  let env : ℕ → M := Function.update (Function.update (Function.update
    (Function.update (Function.update (fun _ => w) 1 w) 2 F) 3 e) 4 x) 5 (jApp x)
  have hr : ∀ k : M, Formula.Realize shF (Function.update env 0 k) ↔
      ∀ a : M, IsIterPathZ w F e k x a → IsIterPathZ w F e k (jApp x) (jApp a) := fun k => by
    simp only [shF, realize_allJ, Formula.realize_imp, Formula.realize_inf, Formula.realize_equal,
      realize_jTerm, Term.realize_var, realize_onBoundedFormula_formula,
      r_isIterPathF (w := 1) (H := 2) (m := 3) (n := 0) (x := 4) (y := 20) _
        (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega))
        (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega)),
      r_isIterPathF (w := 1) (H := 2) (m := 3) (n := 0) (x := 5) (y := 21) _
        (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega))
        (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega)), env]
    simp only [Function.update_self, Function.update_of_ne (by omega : (0 : ℕ) ≠ 20),
      Function.update_of_ne (by omega : (0 : ℕ) ≠ 21), Function.update_of_ne (by omega : (1 : ℕ) ≠ 0),
      Function.update_of_ne (by omega : (1 : ℕ) ≠ 20), Function.update_of_ne (by omega : (1 : ℕ) ≠ 21),
      Function.update_of_ne (by omega : (2 : ℕ) ≠ 0), Function.update_of_ne (by omega : (2 : ℕ) ≠ 20),
      Function.update_of_ne (by omega : (2 : ℕ) ≠ 21), Function.update_of_ne (by omega : (3 : ℕ) ≠ 0),
      Function.update_of_ne (by omega : (3 : ℕ) ≠ 20), Function.update_of_ne (by omega : (3 : ℕ) ≠ 21),
      Function.update_of_ne (by omega : (4 : ℕ) ≠ 0), Function.update_of_ne (by omega : (4 : ℕ) ≠ 20),
      Function.update_of_ne (by omega : (4 : ℕ) ≠ 21), Function.update_of_ne (by omega : (5 : ℕ) ≠ 0),
      Function.update_of_ne (by omega : (5 : ℕ) ≠ 20), Function.update_of_ne (by omega : (5 : ℕ) ≠ 21),
      Function.update_of_ne (by omega : (20 : ℕ) ≠ 21)]
    constructor
    · intro h a hpa; exact h a (jApp a) ⟨hpa, rfl⟩
    · intro h a b ⟨hpa, hjb⟩; exact hjb ▸ h a hpa
  refine (hr d).mp (omega_indJ hM hw shF hSafe env ?_ ?_ d hdw) y hp
  · intro e' he'
    have heq : e' = e := emp_uniq hM he' he
    subst heq
    refine (hr e').mpr fun a hpa => ?_
    rw [iterPath_uniq hM hw hF hxv hpa (iterPath_refl hM hw hpa.1)]
    exact iterPath_refl hM hw hpa.1
  · intro k sk hkw hsk ih
    refine (hr sk).mpr fun a hpa => ?_
    obtain ⟨b, _, hpb⟩ := iterPath_ex hM hw hF hpa.1 hkw (ord_zero_le hM he (ord_mem (omega_ord hM hw) hkw)) hxv
    have hajb : a = jApp b := iterPath_uniq hM hw hF hxv hpa
      (iterPath_0_j hM hw hF he hFzero hf₀ hFstep hkw hsk hxv hpb)
    rw [hajb]
    exact iterPath_0_j hM hw hF he hFzero hf₀ hFstep hkw hsk hjxv ((hr k).mp ih b hpb)

private lemma exists_FS_props {w β s v f₀ F : M}
    (hβ : IsLimOrdZ β) (hjβ : jApp β = β) (hs : IsVSeqZ s β) (hv : PairInZ s β v)
    (hIter : IsIterSeqZ w F f₀ v s β)
    (hf₀ : ∀ x : M, MemZ x v → PairInZ f₀ x (jApp x))
    (hFstep : ∀ n s_n fn fnext : M, MemZ n w → IsSuccZ s_n n →
      PairInZ F n fn → PairInZ F s_n fnext → fnext = jApp fn) :
    ∃ FS : M,
      (∀ r : M, MemZ r w → ∃ fs : M, PairInZ FS r fs) ∧
      (∀ r fs₁ fs₂ : M, MemZ r w → PairInZ FS r fs₁ → PairInZ FS r fs₂ → fs₁ = fs₂) ∧
      (∀ e : M, IsEmpZ e → PairInZ FS e F) ∧
      (∀ r sr fs fs' : M, MemZ r w → IsSuccZ sr r → PairInZ FS r fs → PairInZ FS sr fs' → fs' = jApp fs) ∧
      (∀ r fs d sd h h' : M, MemZ r w → PairInZ FS r fs → MemZ d w → IsSuccZ sd d →
        PairInZ fs d h → PairInZ fs sd h' → h' = jApp h) ∧
      (∀ r fs e y : M, MemZ r w → PairInZ FS r fs → IsEmpZ e → (PairInZ fs e y ↔ PairInZ F r y)) ∧
      (∀ r fs : M, MemZ r w → PairInZ FS r fs → IsHomSys w fs v) ∧
      (∀ r fs A_r : M, MemZ r w → PairInZ FS r fs →
        (∀ d : M, MemZ d w → ∃ y : M, MemZ y w ∧ PairInZ A_r d y) →
        (∀ d y₁ y₂ : M, MemZ d w → PairInZ A_r d y₁ → PairInZ A_r d y₂ → y₁ = y₂) →
        (∀ e : M, IsEmpZ e → PairInZ A_r e r) →
        (∀ d sd y sy : M, MemZ d w → IsSuccZ sd d → PairInZ A_r d y → PairInZ A_r sd sy → IsSuccZ sy y) →
        ∀ d rd y : M, MemZ d w → PairInZ A_r d rd → (PairInZ fs d y ↔ PairInZ F rd y)) := by
  have hw : IsOmegaZ w := hIter.1
  have ⟨hjw, _, hjv, hFhom, _⟩ := iterSeq_props hM hβ hjβ hs hv hIter hf₀ hFstep
  obtain ⟨e₀, he₀, he₀w⟩ := hw.1.1
  let stepF : SFormulaJ := Term.equal (jTerm 23) (Term.var 24)
  have hStepSafe : StepSafeJ stepF := bandJ_jEq (Or.inl (by omega)) (Or.inl (by omega))
  have hStepFv : ∀ k : ℕ, k ∈ stepF.freeVarFinset → k = 23 ∨ k = 24 := fun k hk => mem_freeVarFinset_jEq hk
  have hstep_r : ∀ (env : ℕ → M) (y₁ y₂ : M),
      Formula.Realize stepF (Function.update (Function.update env 23 y₁) 24 y₂) ↔ y₂ = jApp y₁ := fun env y₁ y₂ => by
    simp [stepF, Formula.realize_equal, realize_jTerm, Term.realize_var, eq_comm]
  obtain ⟨FS, hFStot, hFSuniq, hFSzero, hFSstep⟩ :=
    omega_recJ hM hw stepF hStepSafe hStepFv jApp hstep_r F
  have hFS_hom : ∀ r fs : M, MemZ r w → PairInZ FS r fs → IsHomSys w fs v := by
    let homSysF : SFormulaJ := allJ 20 (incl.onBoundedFormula (pairIn 1 0 20) ⟹
      (allJ 21 (memJ 21 2 ⟹ exJ 22 (incl.onBoundedFormula (pairIn 20 21 22) ⊓
        incl.onBoundedFormula (isMemHomF 22 3 3))) ⊓
       allJ 21 (allJ 22 (allJ 23 ((memJ 21 2 ⊓ incl.onBoundedFormula (pairIn 20 21 22) ⊓
        incl.onBoundedFormula (pairIn 20 21 23)) ⟹ eqJ 22 23)))))
    have hSafe : SafeJ homSysF :=
      bandJ_allJ (bandJ_imp (bandJ_of_band (band_pairIn (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega))))
        (bandJ_inf
          (bandJ_allJ (bandJ_imp (bandJ_memJ (Or.inl (by omega)) (Or.inl (by omega)))
            (bandJ_exJ (bandJ_inf
              (bandJ_of_band (band_pairIn (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega))))
              (bandJ_of_band (band_isMemHomF (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega))))))))
          (bandJ_allJ (bandJ_allJ (bandJ_allJ (bandJ_imp (bandJ_inf (bandJ_inf
            (bandJ_memJ (Or.inl (by omega)) (Or.inl (by omega)))
            (bandJ_of_band (band_pairIn (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega)))))
            (bandJ_of_band (band_pairIn (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega)))))
            (bandJ_eqJ (Or.inl (by omega)) (Or.inl (by omega)))))))))
    let env : ℕ → M := Function.update (Function.update (Function.update (fun _ => FS) 1 FS) 2 w) 3 v
    have hr : ∀ k : M, Formula.Realize homSysF (Function.update env 0 k) ↔
        ∀ fs : M, PairInZ FS k fs → IsHomSys w fs v := fun k => by
      simp only [homSysF, IsHomSys, realize_allJ, realize_exJ, Formula.realize_imp, Formula.realize_inf,
        realize_memJ, realize_eqJ, realize_onBoundedFormula_formula,
        r_pairIn (f := 1) (a := 0) (b := 20) _ (by omega)
          ⟨by omega, by omega, by omega, by omega⟩ ⟨by omega, by omega, by omega⟩,
        r_pairIn (f := 20) (a := 21) (b := 22) _ (by omega)
          ⟨by omega, by omega, by omega, by omega⟩ ⟨by omega, by omega, by omega⟩,
        r_pairIn (f := 20) (a := 21) (b := 23) _ (by omega)
          ⟨by omega, by omega, by omega, by omega⟩ ⟨by omega, by omega, by omega⟩,
        r_isMemHomF (h := 22) (A := 3) (B := 3) _ (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega)), env]
      simp [and_imp]
    intro r fs hrw hfs
    refine (hr r).mp (omega_indJ hM hw homSysF hSafe env
      (fun e he => (hr e).mpr fun fs' hfs' => hFSuniq e fs' F (emp_uniq hM he he₀ ▸ he₀w) hfs' (hFSzero e he) ▸ hFhom)
      (fun k sk hkw hsk ih => (hr sk).mpr fun fs' hfs' => by
        obtain ⟨fk, hfk⟩ := hFStot k hkw
        rw [hFSstep k sk fk fs' hkw hsk hfk hfs']
        have hih := (hr k).mp ih fk hfk
        refine ⟨fun d hdw => ?_, fun d h₁ h₂ hdw hp1 hp2 => ?_⟩
        · obtain ⟨hd, hhd, hdhom⟩ := hih.1 d hdw
          exact ⟨jApp hd, j_fixes_omega hM hw d hdw ▸ (j_pairIn hM fk d hd).mp hhd, hjv ▸ j_memHom hM hdhom⟩
        · obtain ⟨hd, hhd, _⟩ := hih.1 d hdw
          have huniq_d : ∀ y : M, PairInZ fk d y ↔ y = hd := fun y =>
            ⟨fun hy => hih.2 d y hd hdw hy hhd, fun hy => hy ▸ hhd⟩
          have huniq_j := j_pairIn_unique hM huniq_d
          rw [j_fixes_omega hM hw d hdw] at huniq_j
          exact ((huniq_j h₁).mp hp1).trans ((huniq_j h₂).mp hp2).symm) r hrw) fs hfs
  have hFS_dstep : ∀ r fs d sd h h' : M, MemZ r w → PairInZ FS r fs → MemZ d w → IsSuccZ sd d →
      PairInZ fs d h → PairInZ fs sd h' → h' = jApp h := by
    let dsF : SFormulaJ := allJ 20 (incl.onBoundedFormula (pairIn 1 0 20) ⟹
      allJ 21 (allJ 22 (allJ 23 (allJ 24
        ((memJ 21 2 ⊓ incl.onBoundedFormula (isSucc 22 21) ⊓
          incl.onBoundedFormula (pairIn 20 21 23) ⊓ incl.onBoundedFormula (pairIn 20 22 24)) ⟹
          Term.equal (jTerm 23) (Term.var 24))))))
    have hSafe : SafeJ dsF :=
      bandJ_allJ (bandJ_imp (bandJ_of_band (band_pairIn (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega))))
        (bandJ_allJ (bandJ_allJ (bandJ_allJ (bandJ_allJ (bandJ_imp (bandJ_inf (bandJ_inf (bandJ_inf
          (bandJ_memJ (Or.inl (by omega)) (Or.inl (by omega)))
          (bandJ_of_band (band_isSucc (Or.inl (by omega)) (Or.inl (by omega)))))
          (bandJ_of_band (band_pairIn (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega)))))
          (bandJ_of_band (band_pairIn (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega)))))
          (bandJ_jEq (Or.inl (by omega)) (Or.inl (by omega)))))))))
    let env : ℕ → M := Function.update (Function.update (fun _ => FS) 1 FS) 2 w
    have hr : ∀ k : M, Formula.Realize dsF (Function.update env 0 k) ↔
        ∀ fs : M, PairInZ FS k fs → ∀ d sd h h' : M, MemZ d w → IsSuccZ sd d →
          PairInZ fs d h → PairInZ fs sd h' → h' = jApp h := fun k => by
      simp only [dsF, realize_allJ, Formula.realize_imp, Formula.realize_inf, Formula.realize_equal,
        realize_jTerm, Term.realize_var, realize_memJ, realize_onBoundedFormula_formula,
        r_pairIn (f := 1) (a := 0) (b := 20) _ (by omega)
          ⟨by omega, by omega, by omega, by omega⟩ ⟨by omega, by omega, by omega⟩,
        r_isSucc (s := 22) (z := 21) _ (by omega) (by omega),
        r_pairIn (f := 20) (a := 21) (b := 23) _ (by omega)
          ⟨by omega, by omega, by omega, by omega⟩ ⟨by omega, by omega, by omega⟩,
        r_pairIn (f := 20) (a := 22) (b := 24) _ (by omega)
          ⟨by omega, by omega, by omega, by omega⟩ ⟨by omega, by omega, by omega⟩, env]
      simp [and_imp, eq_comm]
    intro r fs d sd h h' hrw hfs
    refine (hr r).mp (omega_indJ hM hw dsF hSafe env
      (fun e he => (hr e).mpr fun fs' hfs' d' sd' h1 h2 => by
        rw [hFSuniq e fs' F (emp_uniq hM he he₀ ▸ he₀w) hfs' (hFSzero e he)]
        exact hFstep d' sd' h1 h2)
      (fun k sk hkw hsk ih => (hr sk).mpr fun fs' hfs' d' sd' h1 h2 hd' hsd' hp1 hp2 => by
        obtain ⟨fk, hfk⟩ := hFStot k hkw
        rw [hFSstep k sk fk fs' hkw hsk hfk hfs'] at hp1 hp2
        have hfk_hom := hFS_hom k fk hkw hfk
        obtain ⟨z1, hz1, _⟩ := hfk_hom.1 d' hd'
        have hsd'w : MemZ sd' w := by
          obtain ⟨s', hs', hs'w⟩ := hw.1.2 d' hd'; exact succ_uniq hM hsd' hs' ▸ hs'w
        obtain ⟨z2, hz2, _⟩ := hfk_hom.1 sd' hsd'w
        have h1eq : h1 = jApp z1 := by
          have hu := j_pairIn_unique hM (fun y => ⟨fun hy => hfk_hom.2 d' y z1 hd' hy hz1, fun hy => hy ▸ hz1⟩)
          rw [j_fixes_omega hM hw d' hd'] at hu; exact (hu h1).mp hp1
        have h2eq : h2 = jApp z2 := by
          have hu := j_pairIn_unique hM (fun y => ⟨fun hy => hfk_hom.2 sd' y z2 hsd'w hy hz2, fun hy => hy ▸ hz2⟩)
          rw [j_fixes_omega hM hw sd' hsd'w] at hu; exact (hu h2).mp hp2
        rw [h1eq, h2eq, (hr k).mp ih fk hfk d' sd' z1 z2 hd' hsd' hz1 hz2]) r hrw) fs hfs d sd h h'
  have hFS_e : ∀ r fs e y : M, MemZ r w → PairInZ FS r fs → IsEmpZ e → (PairInZ fs e y ↔ PairInZ F r y) := by
    let eF : SFormulaJ := allJ 20 (incl.onBoundedFormula (pairIn 1 0 20) ⟹
      allJ 21 (incl.onBoundedFormula (pairIn 20 2 21) ⇔ incl.onBoundedFormula (pairIn 3 0 21)))
    have hSafe : SafeJ eF :=
      bandJ_allJ (bandJ_imp (bandJ_of_band (band_pairIn (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega))))
        (bandJ_allJ (bandJ_iff
          (bandJ_of_band (band_pairIn (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega))))
          (bandJ_of_band (band_pairIn (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega)))))))
    let env : ℕ → M := Function.update (Function.update (Function.update (fun _ => FS) 1 FS) 2 e₀) 3 F
    have hr : ∀ k : M, Formula.Realize eF (Function.update env 0 k) ↔
        ∀ fs : M, PairInZ FS k fs → ∀ y : M, PairInZ fs e₀ y ↔ PairInZ F k y := fun k => by
      simp only [eF, realize_allJ, Formula.realize_imp, Formula.realize_iff, realize_onBoundedFormula_formula,
        r_pairIn (f := 1) (a := 0) (b := 20) _ (by omega)
          ⟨by omega, by omega, by omega, by omega⟩ ⟨by omega, by omega, by omega⟩,
        r_pairIn (f := 20) (a := 2) (b := 21) _ (by omega)
          ⟨by omega, by omega, by omega, by omega⟩ ⟨by omega, by omega, by omega⟩,
        r_pairIn (f := 3) (a := 0) (b := 21) _ (by omega)
          ⟨by omega, by omega, by omega, by omega⟩ ⟨by omega, by omega, by omega⟩, env]
      simp
    intro r fs e y hrw hfs he
    rw [emp_uniq hM he he₀]
    refine (hr r).mp (omega_indJ hM hw eF hSafe env
      (fun e' he' => (hr e').mpr fun fs' hfs' y' => by
        rw [hFSuniq e' fs' F (emp_uniq hM he' he₀ ▸ he₀w) hfs' (hFSzero e' he'), emp_uniq hM he' he₀])
      (fun k sk hkw hsk ih => (hr sk).mpr fun fs' hfs' y' => by
        obtain ⟨fk, hfk⟩ := hFStot k hkw
        rw [hFSstep k sk fk fs' hkw hsk hfk hfs']
        obtain ⟨zk, hzk, _⟩ := hFhom.1 k hkw
        have hskw : MemZ sk w := by obtain ⟨s', hs', hs'w⟩ := hw.1.2 k hkw; exact succ_uniq hM hsk hs' ▸ hs'w
        obtain ⟨zsk, hzsk, _⟩ := hFhom.1 sk hskw
        have huniq_fk : ∀ z : M, PairInZ fk e₀ z ↔ z = zk := fun z => by
          rw [(hr k).mp ih fk hfk z]; exact ⟨fun hz => hFhom.2 k z zk hkw hz hzk, fun hz => hz ▸ hzk⟩
        have hu := j_pairIn_unique hM huniq_fk
        rw [j_emp hM he₀] at hu
        rw [hu y', ← hFstep k sk zk zsk hkw hsk hzk hzsk]
        exact ⟨fun h => h ▸ hzsk, fun h => hFhom.2 sk y' zsk hskw h hzsk⟩) r hrw) fs hfs y
  refine ⟨FS, hFStot, hFSuniq, hFSzero, hFSstep, hFS_dstep, hFS_e, hFS_hom, ?_⟩
  intro r fs A_r hrw hfs hAtot hAuniq hA0 hAstep d rd y hdw hard
  let matchF : SFormulaJ := allJ 20 (allJ 21
    (incl.onBoundedFormula (pairIn 1 0 20) ⟹
      (incl.onBoundedFormula (pairIn 2 0 21) ⇔ incl.onBoundedFormula (pairIn 3 20 21))))
  have hSafe : SafeJ matchF :=
    bandJ_allJ (bandJ_allJ (bandJ_imp
      (bandJ_of_band (band_pairIn (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega))))
      (bandJ_iff
        (bandJ_of_band (band_pairIn (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega))))
        (bandJ_of_band (band_pairIn (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega)))))))
  let env : ℕ → M := Function.update (Function.update (Function.update (fun _ => A_r) 1 A_r) 2 fs) 3 F
  have hr : ∀ k : M, Formula.Realize matchF (Function.update env 0 k) ↔
      ∀ rk z : M, PairInZ A_r k rk → (PairInZ fs k z ↔ PairInZ F rk z) := fun k => by
    simp only [matchF, realize_allJ, Formula.realize_imp, Formula.realize_iff, realize_onBoundedFormula_formula,
      r_pairIn (f := 1) (a := 0) (b := 20) _ (by omega)
        ⟨by omega, by omega, by omega, by omega⟩ ⟨by omega, by omega, by omega⟩,
      r_pairIn (f := 2) (a := 0) (b := 21) _ (by omega)
        ⟨by omega, by omega, by omega, by omega⟩ ⟨by omega, by omega, by omega⟩,
      r_pairIn (f := 3) (a := 20) (b := 21) _ (by omega)
        ⟨by omega, by omega, by omega, by omega⟩ ⟨by omega, by omega, by omega⟩, env]
    simp
  have hfsHom := hFS_hom r fs hrw hfs
  refine (hr d).mp (omega_indJ hM hw matchF hSafe env ?_ ?_ d hdw) rd y hard
  · intro e he
    refine (hr e).mpr fun rk z herk => ?_
    rw [hAuniq e rk r (emp_uniq hM he he₀ ▸ he₀w) herk (hA0 e he)]
    exact hFS_e r fs e z hrw hfs he
  · intro k sk hkw hsk ih
    refine (hr sk).mpr fun rsk z hskrsk => ?_
    obtain ⟨rk, hrkw, hkrk⟩ := hAtot k hkw
    have hsucc_rk : IsSuccZ rsk rk := hAstep k sk rk rsk hkw hsk hkrk hskrsk
    have hrskw : MemZ rsk w := by
      obtain ⟨s', hs', hs'w⟩ := hw.1.2 rk hrkw; exact succ_uniq hM hsucc_rk hs' ▸ hs'w
    obtain ⟨h_k, hh_k, _⟩ := hfsHom.1 k hkw
    have hskw : MemZ sk w := by
      obtain ⟨s', hs', hs'w⟩ := hw.1.2 k hkw; exact succ_uniq hM hsk hs' ▸ hs'w
    obtain ⟨h_sk, hh_sk, _⟩ := hfsHom.1 sk hskw
    have hF_rk : PairInZ F rk h_k := ((hr k).mp ih rk h_k hkrk).mp hh_k
    obtain ⟨hF_rsk, hhF_rsk, _⟩ := hFhom.1 rsk hrskw
    have heq_maps : h_sk = hF_rsk :=
      (hFS_dstep r fs k sk h_k h_sk hrw hfs hkw hsk hh_k hh_sk).trans
        (hFstep rk rsk h_k hF_rsk hrkw hsucc_rk hF_rk hhF_rsk).symm
    constructor
    · intro h1; rw [hfsHom.2 sk z h_sk hskw h1 hh_sk, heq_maps]; exact hhF_rsk
    · intro h2; rw [hFhom.2 rsk z hF_rsk hrskw h2 hhF_rsk, ← heq_maps]; exact hh_sk

private lemma iterPath_fs_iff {w F v fs A_r : M} (hw : IsOmegaZ w) (hF : IsHomSys w F v) (hfs : IsHomSys w fs v)
    (hAtot : ∀ d : M, MemZ d w → ∃ y : M, MemZ y w ∧ PairInZ A_r d y)
    (hAstep : ∀ d sd y sy : M, MemZ d w → IsSuccZ sd d → PairInZ A_r d y → PairInZ A_r sd sy → IsSuccZ sy y)
    (hAord : ∀ d₁ d₂ y₁ y₂ : M, MemZ d₁ w → MemZ d₂ w → PairInZ A_r d₁ y₁ → PairInZ A_r d₂ y₂ →
      (MemZ d₁ d₂ ↔ MemZ y₁ y₂) ∧ (d₁ = d₂ ↔ y₁ = y₂))
    (hmatch : ∀ d rd y : M, MemZ d w → PairInZ A_r d rd → (PairInZ fs d y ↔ PairInZ F rd y))
    {m n rm rn x y : M} (hmw : MemZ m w) (hnw : MemZ n w)
    (hrm : PairInZ A_r m rm) (hrn : PairInZ A_r n rn) (hxv : MemZ x v) :
    IsIterPathZ w fs m n x y ↔ IsIterPathZ w F rm rn x y := by
  let eqF : SFormulaJ := allJ 20 (allJ 21
    (incl.onBoundedFormula (pairIn 1 0 20) ⟹
      (incl.onBoundedFormula (isIterPathF 2 3 4 0 6 21) ⇔
        incl.onBoundedFormula (isIterPathF 2 5 7 20 6 21))))
  have hSafe : SafeJ eqF :=
    bandJ_allJ (bandJ_allJ (bandJ_imp
      (bandJ_of_band (band_pairIn (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega))))
      (bandJ_iff
        (bandJ_of_band (band_isIterPathF (Or.inl (by omega)) (Or.inl (by omega))
          (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega))))
        (bandJ_of_band (band_isIterPathF (Or.inl (by omega)) (Or.inl (by omega))
          (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega)))))))
  let env : ℕ → M := Function.update (Function.update (Function.update (Function.update
    (Function.update (Function.update (Function.update (fun _ => A_r) 1 A_r) 2 w) 3 fs) 4 m) 5 F) 6 x) 7 rm
  have hr : ∀ k : M, Formula.Realize eqF (Function.update env 0 k) ↔
      ∀ rk z : M, PairInZ A_r k rk → (IsIterPathZ w fs m k x z ↔ IsIterPathZ w F rm rk x z) := fun k => by
    simp only [eqF, realize_allJ, Formula.realize_imp, Formula.realize_iff, realize_onBoundedFormula_formula,
      r_pairIn (f := 1) (a := 0) (b := 20) _ (by omega)
        ⟨by omega, by omega, by omega, by omega⟩ ⟨by omega, by omega, by omega⟩,
      r_isIterPathF (w := 2) (H := 3) (m := 4) (n := 0) (x := 6) (y := 21) _
        (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega))
        (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega)),
      r_isIterPathF (w := 2) (H := 5) (m := 7) (n := 20) (x := 6) (y := 21) _
        (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega))
        (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega)), env]
    simp
  have hrmw : MemZ rm w := by
    obtain ⟨rm', hrm'w, hrm'⟩ := hAtot m hmw
    have : rm = rm' := by
      have h := (hAord m m rm rm' hmw hmw hrm hrm').2.mp rfl; exact h
    exact this ▸ hrm'w
  refine (hr n).mp (omega_indJ hM hw eqF hSafe env ?_ ?_ n hnw) rn y hrn
  · intro e he
    refine (hr e).mpr fun re z here => ?_
    obtain ⟨e₀, he₀, he₀w⟩ := hw.1.1
    have hew : MemZ e w := emp_uniq hM he he₀ ▸ he₀w
    have hrew : MemZ re w := by
      obtain ⟨re', hre'w, hre'⟩ := hAtot e hew
      exact ((hAord e e re re' hew hew here hre').2.mp rfl) ▸ hre'w
    constructor
    · intro hp
      have hme : m = e := by rcases hp.2.2.1 with h | h; exact absurd h (he m); exact h
      subst hme
      have hz : z = x := iterPath_uniq hM hw hfs hxv hp (iterPath_refl hM hw hmw)
      have hrmre : rm = re := (hAord m m rm re hmw hmw hrm here).2.mp rfl
      rw [hz, hrmre]; exact iterPath_refl hM hw hrew
    · intro hp
      have hme : m = e := by
        rcases hp.2.2.1 with h | h
        · exact absurd ((hAord m e rm re hmw hew hrm here).1.mpr h) (he m)
        · exact (hAord m e rm re hmw hew hrm here).2.mpr h
      subst hme
      have hrmre : rm = re := (hAord m m rm re hmw hmw hrm here).2.mp rfl
      have hz : z = x := iterPath_uniq hM hw hF hxv hp (hrmre ▸ iterPath_refl hM hw hrmw)
      rw [hz]; exact iterPath_refl hM hw hmw
  · intro k sk hkw hsk ih
    refine (hr sk).mpr fun rsk z hskrsk => ?_
    have hskw : MemZ sk w := by obtain ⟨s', hs', hs'w⟩ := hw.1.2 k hkw; exact succ_uniq hM hsk hs' ▸ hs'w
    obtain ⟨rk, hrkw, hkrk⟩ := hAtot k hkw
    have hsrk : IsSuccZ rsk rk := hAstep k sk rk rsk hkw hsk hkrk hskrsk
    have hrskw : MemZ rsk w := by obtain ⟨s', hs', hs'w⟩ := hw.1.2 rk hrkw; exact succ_uniq hM hsrk hs' ▸ hs'w
    have hle_iff : (MemZ m sk ∨ m = sk) ↔ (MemZ rm rsk ∨ rm = rsk) := by
      have h := hAord m sk rm rsk hmw hskw hrm hskrsk; exact ⟨fun a => a.imp h.1.mp h.2.mp, fun a => a.imp h.1.mpr h.2.mpr⟩
    constructor
    · intro hp
      rcases hp.2.2.1 with hmsk | rfl
      · have hmkle : MemZ m k ∨ m = k := (hsk m).mp hmsk
        obtain ⟨b, hbv, hpb⟩ := iterPath_ex hM hw hfs hmw hkw hmkle hxv
        obtain ⟨hk, hhk, hkhom⟩ := hfs.1 k hkw
        obtain ⟨c, _, hbc⟩ := hkhom.1.1.1 b hbv
        have hzc : z = c := iterPath_uniq hM hw hfs hxv hp (iterPath_step_right hM hw hfs hpb hsk hhk hbc)
        have hpbF : IsIterPathZ w F rm rk x b := ((hr k).mp ih rk b hkrk).mp hpb
        have hhkF : PairInZ F rk hk := (hmatch k rk hk hkw hkrk).mp hhk
        exact hzc ▸ iterPath_step_right hM hw hF hpbF hsrk hhkF hbc
      · have hrmeq : rm = rsk := (hAord m m rm rsk hmw hmw hrm hskrsk).2.mp rfl
        have hz : z = x := iterPath_uniq hM hw hfs hxv hp (iterPath_refl hM hw hmw)
        rw [hz, hrmeq]; exact iterPath_refl hM hw hrskw
    · intro hp
      rcases hp.2.2.1 with hrmlt | hrmeq
      · have hrmle : MemZ rm rk ∨ rm = rk := (hsrk rm).mp hrmlt
        obtain ⟨b, hbv, hpbF⟩ := iterPath_ex hM hw hF hrmw hrkw hrmle hxv
        obtain ⟨hk, hhkF, hkhom⟩ := hF.1 rk hrkw
        obtain ⟨c, _, hbc⟩ := hkhom.1.1.1 b hbv
        have hzc : z = c := iterPath_uniq hM hw hF hxv hp (iterPath_step_right hM hw hF hpbF hsrk hhkF hbc)
        have hpb : IsIterPathZ w fs m k x b := ((hr k).mp ih rk b hkrk).mpr hpbF
        have hhk : PairInZ fs k hk := (hmatch k rk hk hkw hkrk).mpr hhkF
        exact hzc ▸ iterPath_step_right hM hw hfs hpb hsk hhk hbc
      · have hmeq : m = sk := (hAord m sk rm rsk hmw hskw hrm hskrsk).2.mpr hrmeq
        subst hmeq
        have hrmrsk : rm = rsk := hrmeq
        subst hrmrsk
        have hz : z = x := iterPath_uniq hM hw hF hxv hp (iterPath_refl hM hw hrskw)
        rw [hz]; exact iterPath_refl hM hw hmw

private lemma iterPath_comm_F {w β s v f₀ F : M}
    (hβ : IsLimOrdZ β) (hjβ : jApp β = β) (hs : IsVSeqZ s β) (hv : PairInZ s β v)
    (hIter : IsIterSeqZ w F f₀ v s β)
    (hf₀ : ∀ x : M, MemZ x v → PairInZ f₀ x (jApp x))
    (hFstep : ∀ n s_n fn fnext : M, MemZ n w → IsSuccZ s_n n →
      PairInZ F n fn → PairInZ F s_n fnext → fnext = jApp fn) :
    ∀ m n fm fn x y x' z : M, MemZ m w → MemZ n w → MemZ x v →
      PairInZ F m fm → PairInZ F n fn →
      IsIterPathZ w F m n x y → PairInZ fm x x' →
      IsIterPathZ w F m n x' z → PairInZ fn y z := by
  have hw : IsOmegaZ w := hIter.1
  have ⟨hjw, _, hjv, hFhom, _⟩ := iterSeq_props hM hβ hjβ hs hv hIter hf₀ hFstep
  obtain ⟨e₀, he₀, he₀w⟩ := hw.1.1
  have hFzero : PairInZ F e₀ f₀ := hIter.2.2.2.2.2.2.1 e₀ he₀
  have hcomm0 : ∀ d x h0 hd y x' z : M, MemZ d w → MemZ x v →
      PairInZ F e₀ h0 → PairInZ F d hd →
      IsIterPathZ w F e₀ d x y → PairInZ h0 x x' →
      IsIterPathZ w F e₀ d x' z → PairInZ hd y z := by
    intro d x h0 hd y x' z hdw hxv hh0 hhd hxy hxx' hx'z
    have hh0eq : h0 = f₀ := hFhom.2 e₀ h0 f₀ he₀w hh0 hFzero
    subst hh0eq
    obtain ⟨f0hom⟩ : Nonempty (IsMemHomZ h0 v v) :=
      let ⟨g, hg, ghom⟩ := hFhom.1 e₀ he₀w; ⟨hFhom.2 e₀ g h0 he₀w hg hh0 ▸ ghom⟩
    have hx'eq : x' = jApp x := f0hom.1.1.2 x x' (jApp x) hxv hxx' (hf₀ x hxv)
    have hx'v : MemZ x' v := by
      obtain ⟨q, hq, hq0⟩ := hxx'; obtain ⟨_, _, _, hv', hq'⟩ := f0hom.1.2 q hq0
      rwa [(kpair_inj hM hq hq').2]
    have hzeq : z = jApp y :=
      iterPath_uniq hM hw hFhom hx'v hx'z
        (hx'eq ▸ iterPath_0_shift_j hM hw hFhom he₀ hFzero hf₀ hFstep hdw hxv (hx'eq ▸ hx'v) hxy)
    obtain ⟨sd, hsd, hsdw⟩ := hw.1.2 d hdw
    have hyv : MemZ y v := iterPath_mem_v hM hw hFhom hxv hxy
    obtain ⟨hdhom⟩ : Nonempty (IsMemHomZ hd v v) :=
      let ⟨g, hg, ghom⟩ := hFhom.1 d hdw; ⟨hFhom.2 d g hd hdw hg hhd ▸ ghom⟩
    obtain ⟨w', _, hyw'⟩ := hdhom.1.1.1 y hyv
    have hw'eq : w' = jApp y :=
      iterPath_uniq hM hw hFhom hxv
        (iterPath_step_right hM hw hFhom hxy hsd hhd hyw')
        (iterPath_0_j hM hw hFhom he₀ hFzero hf₀ hFstep hdw hsd hxv hxy)
    rw [hzeq, ← hw'eq]; exact hyw'
  obtain ⟨FS, hFStot, hFSuniq, hFSzero, hFSstep, _, _, hFShom, hFSmatch⟩ :=
    exists_FS_props hM hβ hjβ hs hv hIter hf₀ hFstep
  have hcommFS : ∀ r fs : M, MemZ r w → PairInZ FS r fs →
      ∀ d x h0 hd y x' z : M, MemZ d w → MemZ x v →
        PairInZ fs e₀ h0 → PairInZ fs d hd →
        IsIterPathZ w fs e₀ d x y → PairInZ h0 x x' →
        IsIterPathZ w fs e₀ d x' z → PairInZ hd y z := by
    let cF : SFormulaJ := allJ 20 (incl.onBoundedFormula (pairIn 1 0 20) ⟹
      incl.onBoundedFormula (isPathComm0F 2 20 3 4))
    have hSafe : SafeJ cF :=
      bandJ_allJ (bandJ_imp (bandJ_of_band (band_pairIn (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega))))
        (bandJ_of_band (band_isPathComm0F (Or.inl (by omega)) (Or.inl (by omega))
          (Or.inl (by omega)) (Or.inl (by omega)))))
    let env : ℕ → M := Function.update (Function.update (Function.update
      (Function.update (fun _ => FS) 1 FS) 2 w) 3 v) 4 e₀
    have hr : ∀ k : M, Formula.Realize cF (Function.update env 0 k) ↔
        ∀ fs : M, PairInZ FS k fs → ∀ d x h0 hd y x' z : M, MemZ d w → MemZ x v →
          PairInZ fs e₀ h0 → PairInZ fs d hd →
          IsIterPathZ w fs e₀ d x y → PairInZ h0 x x' →
          IsIterPathZ w fs e₀ d x' z → PairInZ hd y z := fun k => by
      simp only [cF, realize_allJ, Formula.realize_imp, realize_onBoundedFormula_formula,
        r_pairIn (f := 1) (a := 0) (b := 20) _ (by omega)
          ⟨by omega, by omega, by omega, by omega⟩ ⟨by omega, by omega, by omega⟩,
        r_isPathComm0F (w := 2) (H := 20) (u := 3) (e := 4) _
          (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega)), env]
      simp
    intro r fs hrw hfs
    refine (hr r).mp (omega_indJ hM hw cF hSafe env
      (fun e he => (hr e).mpr fun fs' hfs' =>
        hFSuniq e fs' F (emp_uniq hM he he₀ ▸ he₀w) hfs' (hFSzero e he) ▸ hcomm0)
      (fun k sk hkw hsk ih => (hr sk).mpr fun fs' hfs' => by
        obtain ⟨fk, hfk⟩ := hFStot k hkw
        rw [hFSstep k sk fk fs' hkw hsk hfk hfs']
        simpa [hjw, hjv, j_emp hM he₀] using j_pathComm0 hM ((hr k).mp ih fk hfk)) r hrw) fs hfs
  intro m n fm fn x y x' z hmw hnw hxv hfm hfn hxy hxx' hx'z
  obtain ⟨fs, hfs⟩ := hFStot m hmw
  obtain ⟨A_m, hAtot, hAuniq, hA0, hAstep, hAord, hAsurj⟩ := omega_add_seq hM hw hmw
  obtain ⟨d, hdw, hdm⟩ := hAsurj n hnw hxy.2.2.1
  have hmatch := hFSmatch m fs A_m hmw hfs hAtot hAuniq hA0 hAstep
  have hfshom := hFShom m fs hmw hfs
  have hAm0 : PairInZ A_m e₀ m := hA0 e₀ he₀
  have hfm_fs : PairInZ fs e₀ fm := (hmatch e₀ m fm he₀w hAm0).mpr hfm
  have hfn_fs : PairInZ fs d fn := (hmatch d n fn hdw hdm).mpr hfn
  have hxy_fs : IsIterPathZ w fs e₀ d x y :=
    (iterPath_fs_iff hM hw hFhom hfshom hAtot hAstep hAord hmatch he₀w hdw hAm0 hdm hxv).mpr hxy
  have hx'v : MemZ x' v := by
    obtain ⟨g, hg, ghom⟩ := hFhom.1 m hmw
    rw [hFhom.2 m g fm hmw hg hfm] at ghom
    obtain ⟨q, hq, hqm⟩ := hxx'; obtain ⟨_, _, _, hv', hq'⟩ := ghom.1.2 q hqm
    rwa [(kpair_inj hM hq hq').2]
  have hx'z_fs : IsIterPathZ w fs e₀ d x' z :=
    (iterPath_fs_iff hM hw hFhom hfshom hAtot hAstep hAord hmatch he₀w hdw hAm0 hdm hx'v).mpr hx'z
  exact hcommFS m fs hmw hfs d x fm fn y x' z hdw hxv hfm_fs hfn_fs hxy_fs hxx' hx'z_fs

private lemma iterPath_ord_le {w β s v F m n α y : M}
    (hw : IsOmegaZ w) (hβ : IsLimOrdZ β) (hs : IsVSeqZ s β) (hv : PairInZ s β v)
    (hF : IsHomSys w F v)
    (hF_ordLe : ∀ k fk ξ η : M, MemZ k w → PairInZ F k fk → MemZ ξ β → PairInZ fk ξ η → MemZ η β ∧ (MemZ ξ η ∨ ξ = η))
    (hαβ : MemZ α β) (hp : IsIterPathZ w F m n α y) :
    MemZ y β ∧ (MemZ α y ∨ α = y) := by
  let pF : SFormulaJ := allJ 20 (incl.onBoundedFormula (isIterPathF 1 2 3 0 4 20) ⟹
    (memJ 20 5 ⊓ (memJ 4 20 ⊔ eqJ 4 20)))
  have hSafe : SafeJ pF :=
    bandJ_allJ (bandJ_imp (bandJ_of_band (band_isIterPathF (Or.inl (by omega)) (Or.inl (by omega))
      (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega))))
      (bandJ_inf (bandJ_memJ (Or.inl (by omega)) (Or.inl (by omega)))
        (bandJ_sup (bandJ_memJ (Or.inl (by omega)) (Or.inl (by omega)))
          (bandJ_eqJ (Or.inl (by omega)) (Or.inl (by omega))))))
  let env : ℕ → M := Function.update (Function.update (Function.update
    (Function.update (Function.update (fun _ => w) 1 w) 2 F) 3 m) 4 α) 5 β
  have hr : ∀ k : M, Formula.Realize pF (Function.update env 0 k) ↔
      ∀ a : M, IsIterPathZ w F m k α a → MemZ a β ∧ (MemZ α a ∨ α = a) := fun k => by
    simp only [pF, realize_allJ, Formula.realize_imp, Formula.realize_inf, Formula.realize_sup,
      realize_memJ, realize_eqJ, realize_onBoundedFormula_formula,
      r_isIterPathF (w := 1) (H := 2) (m := 3) (n := 0) (x := 4) (y := 20) _
        (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega))
        (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega)), env]
    simp
  have hαv : MemZ α v := ord_mem_vat hM hs (Or.inr rfl) hv α hαβ
  refine (hr n).mp (omega_indJ hM hw pF hSafe env ?_ ?_ n hp.2.1) y hp
  · intro e he
    refine (hr e).mpr fun a ha => ?_
    have hme : m = e := by rcases ha.2.2.1 with h | h; exact absurd h (he m); exact h
    subst hme
    rw [iterPath_uniq hM hw hF hαv ha (iterPath_refl hM hw ha.1)]
    exact ⟨hαβ, Or.inr rfl⟩
  · intro k sk hkw hsk ih
    refine (hr sk).mpr fun a ha => ?_
    rcases ha.2.2.1 with hmk | rfl
    · obtain ⟨b, hbv, hpb⟩ := iterPath_ex hM hw hF ha.1 hkw ((hsk m).mp hmk) hαv
      obtain ⟨hbβ, hαb⟩ := (hr k).mp ih b hpb
      obtain ⟨fk, hfk, hfkhom⟩ := hF.1 k hkw
      obtain ⟨c, _, hbc⟩ := hfkhom.1.1.1 b hbv
      have hac : a = c := iterPath_uniq hM hw hF hαv ha (iterPath_step_right hM hw hF hpb hsk hfk hbc)
      obtain ⟨hcβ, hbc_le⟩ := hF_ordLe k fk b c hkw hfk hbβ hbc
      rw [hac]
      refine ⟨hcβ, ?_⟩
      rcases hαb with h1 | rfl
      · rcases hbc_le with h2 | rfl
        · exact Or.inl ((ord_mem hβ.1 hcβ).1 b h2 α h1)
        · exact Or.inl h1
      · exact hbc_le
    · rw [iterPath_uniq hM hw hF hαv ha (iterPath_refl hM hw ha.1)]
      exact ⟨hαβ, Or.inr rfl⟩

private lemma iterPath_rank {w β s v F m n x y α γ : M}
    (hw : IsOmegaZ w) (hβ : IsLimOrdZ β) (hs : IsVSeqZ s β) (hv : PairInZ s β v)
    (hF : IsHomSys w F v)
    (hF_rankExact : ∀ k fk a b ξ η : M, MemZ k w → PairInZ F k fk → MemZ a v → PairInZ fk a b →
      IsRankZ s β a ξ → PairInZ fk ξ η → IsRankZ s β b η)
    (hxv : MemZ x v) (hp : IsIterPathZ w F m n x y)
    (hrx : IsRankZ s β x α) (hry : IsRankZ s β y γ) :
    IsIterPathZ w F m n α γ := by
  let rF : SFormulaJ := allJ 20 (allJ 21
    ((incl.onBoundedFormula (isIterPathF 1 2 3 0 4 20) ⊓ incl.onBoundedFormula (isRankF 5 6 20 21)) ⟹
      incl.onBoundedFormula (isIterPathF 1 2 3 0 7 21)))
  have hSafe : SafeJ rF :=
    bandJ_allJ (bandJ_allJ (bandJ_imp (bandJ_inf
      (bandJ_of_band (band_isIterPathF (Or.inl (by omega)) (Or.inl (by omega))
        (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega))))
      (bandJ_of_band (band_isRankF (Or.inl (by omega)) (Or.inl (by omega))
        (Or.inl (by omega)) (Or.inl (by omega)))))
      (bandJ_of_band (band_isIterPathF (Or.inl (by omega)) (Or.inl (by omega))
        (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega))))))
  let env : ℕ → M := Function.update (Function.update (Function.update (Function.update
    (Function.update (Function.update (Function.update (fun _ => w) 1 w) 2 F) 3 m) 4 x) 5 s) 6 β) 7 α
  have hr : ∀ k : M, Formula.Realize rF (Function.update env 0 k) ↔
      ∀ y' γ' : M, IsIterPathZ w F m k x y' → IsRankZ s β y' γ' → IsIterPathZ w F m k α γ' := fun k => by
    simp only [rF, realize_allJ, Formula.realize_imp, Formula.realize_inf, realize_onBoundedFormula_formula,
      r_isIterPathF (w := 1) (H := 2) (m := 3) (n := 0) (x := 4) (y := 20) _
        (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega))
        (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega)),
      r_isRankF (s := 5) (β := 6) (x := 20) (α := 21) _
        (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega)),
      r_isIterPathF (w := 1) (H := 2) (m := 3) (n := 0) (x := 7) (y := 21) _
        (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega))
        (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega)), env]
    simp [and_imp]
  refine (hr n).mp (omega_indJ hM hw rF hSafe env ?_ ?_ n hp.2.1) y γ hp hry
  · intro e he
    refine (hr e).mpr fun y' γ' hy' hr' => ?_
    have hme : m = e := by rcases hy'.2.2.1 with h | h; exact absurd h (he m); exact h
    subst hme
    have hyx : y' = x := iterPath_uniq hM hw hF hxv hy' (iterPath_refl hM hw hy'.1)
    have hγeq : γ' = α := rank_uniq hM hβ.1 (hyx ▸ hr') hrx
    rw [hγeq]
    exact iterPath_refl hM hw hy'.1
  · intro k sk hkw hsk ih
    refine (hr sk).mpr fun y' γ' hy' hr' => ?_
    rcases hy'.2.2.1 with hmk | rfl
    · obtain ⟨b, hbv, hpb⟩ := iterPath_ex hM hw hF hy'.1 hkw ((hsk m).mp hmk) hxv
      obtain ⟨δ, hrδ⟩ := exists_rank hM hβ hs hv hbv
      have hpαδ : IsIterPathZ w F m k α δ := (hr k).mp ih b δ hpb hrδ
      obtain ⟨fk, hfk, hfkhom⟩ := hF.1 k hkw
      obtain ⟨c, _, hbc⟩ := hfkhom.1.1.1 b hbv
      have hy'c : y' = c := iterPath_uniq hM hw hF hxv hy' (iterPath_step_right hM hw hF hpb hsk hfk hbc)
      obtain ⟨δ', _, hδδ'⟩ := hfkhom.1.1.1 δ (ord_mem_vat hM hs (Or.inr rfl) hv δ hrδ.1)
      have hrδ' : IsRankZ s β y' δ' := hy'c ▸ hF_rankExact k fk b c δ δ' hkw hfk hbv hbc hrδ hδδ'
      have hγeq : γ' = δ' := rank_uniq hM hβ.1 hr' hrδ'
      rw [hγeq]
      exact iterPath_step_right hM hw hF hpαδ hsk hfk hδδ'
    · have hyx : y' = x := iterPath_uniq hM hw hF hxv hy' (iterPath_refl hM hw hy'.1)
      have hγeq : γ' = α := rank_uniq hM hβ.1 (hyx ▸ hr') hrx
      rw [hγeq]
      exact iterPath_refl hM hw hy'.1

/-! #### Construction and uniqueness of `IsOmegaIterateZ w F v N I jw` (Lemma 3.3 at `α = ω`) -/

private lemma exists_omegaIterate {w β s v f₀ F : M}
    (hβ : IsLimOrdZ β) (hjβ : jApp β = β) (hs : IsVSeqZ s β) (hv : PairInZ s β v)
    (hIter : IsIterSeqZ w F f₀ v s β)
    (hf₀ : ∀ x : M, MemZ x v → PairInZ f₀ x (jApp x))
    (hFstep : ∀ n s_n fn fnext : M, MemZ n w → IsSuccZ s_n n →
      PairInZ F n fn → PairInZ F s_n fnext → fnext = jApp fn) :
    ∃ N I jw : M, IsOmegaIterateZ w F v N I jw := by
  have hw : IsOmegaZ w := hIter.1
  have ⟨hjw, hjs, hjv, hFhom, hF_ordLe, hF_rankExact, _⟩ := iterSeq_props hM hβ hjβ hs hv hIter hf₀ hFstep
  obtain ⟨e₀, he₀, he₀w⟩ := hw.1.1
  have hFzero : PairInZ F e₀ f₀ := hIter.2.2.2.2.2.2.1 e₀ he₀
  have hvTrans : IsTransZ v := vat_trans hM ⟨hβ.1, s, hs, hv⟩
  -- 1. Build quotient `Q = {[⟨m, x⟩] | ⟨m, x⟩ ∈ w × v}` and relation `E_Q ⊆ Q × Q`
  obtain ⟨P, hP_mem, hP_pair⟩ := exists_cart hM w v
  let clsF : SFormulaJ := allJ 20 (memJ 20 1 ⇔
    (memJ 20 2 ⊓ exJ 21 (exJ 22 (exJ 23 (exJ 24
      (incl.onBoundedFormula (isPair 0 21 22) ⊓ incl.onBoundedFormula (isPair 20 23 24) ⊓
        incl.onBoundedFormula (simRelF 3 4 21 22 23 24)))))))
  have hStepCls : StepSafeJ clsF :=
    bandJ_allJ (bandJ_iff (bandJ_memJ (Or.inl (by omega)) (Or.inl (by omega)))
      (bandJ_inf (bandJ_memJ (Or.inl (by omega)) (Or.inl (by omega)))
        (bandJ_exJ (bandJ_exJ (bandJ_exJ (bandJ_exJ (bandJ_inf (bandJ_inf
          (bandJ_of_band (band_isPair (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega))))
          (bandJ_of_band (band_isPair (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega)))))
          (bandJ_of_band (band_simRelF (Or.inl (by omega)) (Or.inl (by omega))
            (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega)))))))))))
  let envCls : ℕ → M := Function.update (Function.update (Function.update (fun _ => P) 2 P) 3 w) 4 F
  have hcls_r : ∀ q c : M, Formula.Realize clsF (Function.update (Function.update envCls 0 q) 1 c) ↔
      ∀ q' : M, MemZ q' c ↔ MemZ q' P ∧
        ∃ m x m' x' : M, IsPairZ q m x ∧ IsPairZ q' m' x' ∧ SimRelZ w F m x m' x' := fun q c => by
    simp only [clsF, realize_allJ, Formula.realize_iff, Formula.realize_inf, realize_exJ, realize_memJ,
      realize_onBoundedFormula_formula,
      r_isPair (z := 0) (a := 21) (b := 22) _ (by omega) ⟨by omega, by omega, by omega⟩ ⟨by omega, by omega⟩,
      r_isPair (z := 20) (a := 23) (b := 24) _ (by omega) ⟨by omega, by omega, by omega⟩ ⟨by omega, by omega⟩,
      r_simRelF (w := 3) (H := 4) (m := 21) (x := 22) (n := 23) (y := 24) _
        (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega))
        (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega)), envCls]
    simp [and_assoc]
  have hcls_ex : ∀ q : M, MemZ q P → ∃ c : M,
      ∀ q' : M, MemZ q' c ↔ MemZ q' P ∧
        ∃ m x m' x' : M, IsPairZ q m x ∧ IsPairZ q' m' x' ∧ SimRelZ w F m x m' x' := by
    intro q _
    let memCF : SFormulaJ := exJ 21 (exJ 22 (exJ 23 (exJ 24
      (incl.onBoundedFormula (isPair 1 21 22) ⊓ incl.onBoundedFormula (isPair 0 23 24) ⊓
        incl.onBoundedFormula (simRelF 2 3 21 22 23 24)))))
    have hSafeC : SafeJ memCF :=
      bandJ_exJ (bandJ_exJ (bandJ_exJ (bandJ_exJ (bandJ_inf (bandJ_inf
        (bandJ_of_band (band_isPair (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega))))
        (bandJ_of_band (band_isPair (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega)))))
        (bandJ_of_band (band_simRelF (Or.inl (by omega)) (Or.inl (by omega))
          (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega))))))))
    let envC : ℕ → M := Function.update (Function.update (Function.update (fun _ => q) 1 q) 2 w) 3 F
    obtain ⟨c, hc⟩ := ax_sepJ hM memCF 0 (by omega) hSafeC P envC
    refine ⟨c, fun q' => ?_⟩
    rw [hc q']; refine and_congr_right fun _ => ?_
    simp [memCF, realize_exJ, Formula.realize_inf, realize_onBoundedFormula_formula,
      r_isPair (z := 1) (a := 21) (b := 22) _ (by omega) ⟨by omega, by omega, by omega⟩ ⟨by omega, by omega⟩,
      r_isPair (z := 0) (a := 23) (b := 24) _ (by omega) ⟨by omega, by omega, by omega⟩ ⟨by omega, by omega⟩,
      r_simRelF (w := 2) (H := 3) (m := 21) (x := 22) (n := 23) (y := 24) _
        (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega))
        (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega)), envC, and_assoc]
  obtain ⟨Q, hQ⟩ := ax_repl_exactJ hM clsF hStepCls P envCls (fun q hqP => by
    obtain ⟨c, hc⟩ := hcls_ex q hqP
    exact ⟨c, (hcls_r q c).mpr hc, fun c' hc' => ax_ext hM c' c fun q' => ((hcls_r q c').mp hc' q').trans (hc q').symm⟩)
  have hQ_cls : ∀ c : M, MemZ c Q ↔ ∃ m x : M, MemZ m w ∧ MemZ x v ∧
      (∀ q' : M, MemZ q' c ↔ ∃ m' x' : M, MemZ m' w ∧ MemZ x' v ∧ IsPairZ q' m' x' ∧ SimRelZ w F m x m' x') := by
    intro c; rw [hQ c]
    constructor
    · rintro ⟨q, hqP, hqc⟩
      obtain ⟨m, x, hmw, hxv, hq⟩ := (hP_mem q).mp hqP
      refine ⟨m, x, hmw, hxv, fun q' => ?_⟩
      rw [(hcls_r q c).mp hqc q']
      constructor
      · rintro ⟨hq'P, m1, x1, m', x', hq1, hq', hsim⟩
        obtain ⟨rfl, rfl⟩ := kpair_inj hM hq hq1
        obtain ⟨m2, x2, hm2, hx2, hq2⟩ := (hP_mem q').mp hq'P
        obtain ⟨rfl, rfl⟩ := kpair_inj hM hq' hq2
        exact ⟨m', x', hm2, hx2, hq', hsim⟩
      · rintro ⟨m', x', hm', hx', hq', hsim⟩
        exact ⟨(hP_mem q').mpr ⟨m', x', hm', hx', hq'⟩, m, x, m', x', hq, hq', hsim⟩
    · rintro ⟨m, x, hmw, hxv, hc⟩
      obtain ⟨q, hq⟩ := exists_kpair hM m x
      refine ⟨q, (hP_mem q).mpr ⟨m, x, hmw, hxv, hq⟩, (hcls_r q c).mpr fun q' => ?_⟩
      rw [hc q']
      constructor
      · rintro ⟨m', x', hm', hx', hq', hsim⟩
        exact ⟨(hP_mem q').mpr ⟨m', x', hm', hx', hq'⟩, m, x, m', x', hq, hq', hsim⟩
      · rintro ⟨hq'P, m1, x1, m', x', hq1, hq', hsim⟩
        obtain ⟨rfl, rfl⟩ := kpair_inj hM hq hq1
        obtain ⟨m2, x2, hm2, hx2, hq2⟩ := (hP_mem q').mp hq'P
        obtain ⟨rfl, rfl⟩ := kpair_inj hM hq' hq2
        exact ⟨m', x', hm2, hx2, hq', hsim⟩
  have hQ_pair_mem : ∀ c m x : M, MemZ c Q → PairInZ c m x → MemZ m w ∧ MemZ x v := by
    intro c m x hcQ ⟨q, hq, hqc⟩
    obtain ⟨_, _, _, _, hc⟩ := (hQ_cls c).mp hcQ
    obtain ⟨m', x', hm', hx', hq', _⟩ := (hc q).mp hqc
    obtain ⟨rfl, rfl⟩ := kpair_inj hM hq hq'
    exact ⟨hm', hx'⟩
  have hQ_pair_eq : ∀ c₁ c₂ m₁ x₁ m₂ x₂ : M, MemZ c₁ Q → MemZ c₂ Q →
      PairInZ c₁ m₁ x₁ → PairInZ c₂ m₂ x₂ → (c₁ = c₂ ↔ SimRelZ w F m₁ x₁ m₂ x₂) := by
    intro c₁ c₂ m₁ x₁ m₂ x₂ hc₁ hc₂ h1 h2
    obtain ⟨hm₁, hx₁⟩ := hQ_pair_mem c₁ m₁ x₁ hc₁ h1
    obtain ⟨hm₂, hx₂⟩ := hQ_pair_mem c₂ m₂ x₂ hc₂ h2
    obtain ⟨a₁, b₁, ha₁, hb₁, hspec₁⟩ := (hQ_cls c₁).mp hc₁
    obtain ⟨a₂, b₂, ha₂, hb₂, hspec₂⟩ := (hQ_cls c₂).mp hc₂
    have hsim1 : SimRelZ w F a₁ b₁ m₁ x₁ := by
      obtain ⟨q, hq, hqc⟩ := h1; obtain ⟨m', x', _, _, hq', hs⟩ := (hspec₁ q).mp hqc
      obtain ⟨rfl, rfl⟩ := kpair_inj hM hq hq'; exact hs
    have hsim2 : SimRelZ w F a₂ b₂ m₂ x₂ := by
      obtain ⟨q, hq, hqc⟩ := h2; obtain ⟨m', x', _, _, hq', hs⟩ := (hspec₂ q).mp hqc
      obtain ⟨rfl, rfl⟩ := kpair_inj hM hq hq'; exact hs
    constructor
    · rintro rfl
      obtain ⟨q, hq, hqc⟩ := h2; obtain ⟨m', x', _, _, hq', hs⟩ := (hspec₁ q).mp hqc
      obtain ⟨rfl, rfl⟩ := kpair_inj hM hq hq'
      exact simRel_trans hM hw hFhom hm₁ ha₁ hm₂ hx₁ hb₁ hx₂ (simRel_symm hsim1) hs
    · intro h12
      apply ax_ext hM c₁ c₂
      intro q; rw [hspec₁ q, hspec₂ q]
      constructor
      · rintro ⟨m', x', hm', hx', hq', hs⟩
        exact ⟨m', x', hm', hx', hq', simRel_trans hM hw hFhom ha₂ hm₂ hm' hb₂ hx₂ hx' hsim2
          (simRel_trans hM hw hFhom hm₂ hm₁ hm' hx₂ hx₁ hx' (simRel_symm h12)
            (simRel_trans hM hw hFhom hm₁ ha₁ hm' hx₁ hb₁ hx' (simRel_symm hsim1) hs))⟩
      · rintro ⟨m', x', hm', hx', hq', hs⟩
        exact ⟨m', x', hm', hx', hq', simRel_trans hM hw hFhom ha₁ hm₁ hm' hb₁ hx₁ hx' hsim1
          (simRel_trans hM hw hFhom hm₁ hm₂ hm' hx₁ hx₂ hx' h12
            (simRel_trans hM hw hFhom hm₂ ha₂ hm' hx₂ hb₂ hx' (simRel_symm hsim2) hs))⟩
  have hQ_ex_cls : ∀ m x : M, MemZ m w → MemZ x v → ∃ c : M, MemZ c Q ∧ PairInZ c m x := by
    intro m x hmw hxv
    obtain ⟨q, hq⟩ := exists_kpair hM m x
    obtain ⟨c, hc⟩ := hcls_ex q ((hP_mem q).mpr ⟨m, x, hmw, hxv, hq⟩)
    refine ⟨c, (hQ c).mpr ⟨q, (hP_mem q).mpr ⟨m, x, hmw, hxv, hq⟩, (hcls_r q c).mpr hc⟩,
      q, hq, (hc q).mpr ⟨(hP_mem q).mpr ⟨m, x, hmw, hxv, hq⟩, m, x, m, x, hq, hq,
        m, x, hmw, Or.inr rfl, Or.inr rfl, iterPath_refl hM hw hmw, iterPath_refl hM hw hmw⟩⟩
  -- 2. Build `EQ ⊆ Q × Q`
  obtain ⟨QQ, hQQ_mem, _⟩ := exists_cart hM Q Q
  let eqRelF : SFormulaJ := exJ 20 (exJ 21 (exJ 22 (exJ 23 (exJ 24 (exJ 25
    (incl.onBoundedFormula (isPair 0 20 21) ⊓
      incl.onBoundedFormula (pairIn 20 22 23) ⊓ incl.onBoundedFormula (pairIn 21 24 25) ⊓
      incl.onBoundedFormula (memRelF 1 2 22 23 24 25)))))))
  have hSafeEQ : SafeJ eqRelF :=
    bandJ_exJ (bandJ_exJ (bandJ_exJ (bandJ_exJ (bandJ_exJ (bandJ_exJ (bandJ_inf (bandJ_inf (bandJ_inf
      (bandJ_of_band (band_isPair (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega))))
      (bandJ_of_band (band_pairIn (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega)))))
      (bandJ_of_band (band_pairIn (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega)))))
      (bandJ_of_band (band_memRelF (Or.inl (by omega)) (Or.inl (by omega))
        (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega))))))))))
  let envWF : ℕ → M := Function.update (Function.update (fun _ => w) 1 w) 2 F
  obtain ⟨EQ, hEQ⟩ := ax_sepJ hM eqRelF 0 (by omega) hSafeEQ QQ envWF
  have hEQ_pair : ∀ c₁ c₂ : M, MemZ c₁ Q → MemZ c₂ Q →
      (PairInZ EQ c₁ c₂ ↔ ∃ m₁ x₁ m₂ x₂ : M, PairInZ c₁ m₁ x₁ ∧ PairInZ c₂ m₂ x₂ ∧ MemRelZ w F m₁ x₁ m₂ x₂) := by
    intro c₁ c₂ hc₁ hc₂
    have hreal : ∀ q : M, IsPairZ q c₁ c₂ → (Formula.Realize eqRelF (Function.update envWF 0 q) ↔
        ∃ m₁ x₁ m₂ x₂ : M, PairInZ c₁ m₁ x₁ ∧ PairInZ c₂ m₂ x₂ ∧ MemRelZ w F m₁ x₁ m₂ x₂) := fun q hq => by
      simp only [eqRelF, realize_exJ, Formula.realize_inf, realize_onBoundedFormula_formula,
        r_isPair (z := 0) (a := 20) (b := 21) _ (by omega) ⟨by omega, by omega, by omega⟩ ⟨by omega, by omega⟩,
        r_pairIn (f := 20) (a := 22) (b := 23) _ (by omega)
          ⟨by omega, by omega, by omega, by omega⟩ ⟨by omega, by omega, by omega⟩,
        r_pairIn (f := 21) (a := 24) (b := 25) _ (by omega)
          ⟨by omega, by omega, by omega, by omega⟩ ⟨by omega, by omega, by omega⟩,
        r_memRelF (w := 1) (H := 2) (m := 22) (x := 23) (n := 24) (y := 25) _
          (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega))
          (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega)), envWF]
      simp only [Function.update_self, Function.update_of_ne (by omega : (0 : ℕ) ≠ 20),
        Function.update_of_ne (by omega : (0 : ℕ) ≠ 21), Function.update_of_ne (by omega : (0 : ℕ) ≠ 22),
        Function.update_of_ne (by omega : (0 : ℕ) ≠ 23), Function.update_of_ne (by omega : (0 : ℕ) ≠ 24),
        Function.update_of_ne (by omega : (0 : ℕ) ≠ 25), Function.update_of_ne (by omega : (1 : ℕ) ≠ 0),
        Function.update_of_ne (by omega : (1 : ℕ) ≠ 20), Function.update_of_ne (by omega : (1 : ℕ) ≠ 21),
        Function.update_of_ne (by omega : (1 : ℕ) ≠ 22), Function.update_of_ne (by omega : (1 : ℕ) ≠ 23),
        Function.update_of_ne (by omega : (1 : ℕ) ≠ 24), Function.update_of_ne (by omega : (1 : ℕ) ≠ 25),
        Function.update_of_ne (by omega : (2 : ℕ) ≠ 0), Function.update_of_ne (by omega : (2 : ℕ) ≠ 20),
        Function.update_of_ne (by omega : (2 : ℕ) ≠ 21), Function.update_of_ne (by omega : (2 : ℕ) ≠ 22),
        Function.update_of_ne (by omega : (2 : ℕ) ≠ 23), Function.update_of_ne (by omega : (2 : ℕ) ≠ 24),
        Function.update_of_ne (by omega : (2 : ℕ) ≠ 25), Function.update_of_ne (by omega : (20 : ℕ) ≠ 21),
        Function.update_of_ne (by omega : (20 : ℕ) ≠ 22), Function.update_of_ne (by omega : (20 : ℕ) ≠ 23),
        Function.update_of_ne (by omega : (20 : ℕ) ≠ 24), Function.update_of_ne (by omega : (20 : ℕ) ≠ 25),
        Function.update_of_ne (by omega : (21 : ℕ) ≠ 22), Function.update_of_ne (by omega : (21 : ℕ) ≠ 23),
        Function.update_of_ne (by omega : (21 : ℕ) ≠ 24), Function.update_of_ne (by omega : (21 : ℕ) ≠ 25),
        Function.update_of_ne (by omega : (22 : ℕ) ≠ 23), Function.update_of_ne (by omega : (22 : ℕ) ≠ 24),
        Function.update_of_ne (by omega : (22 : ℕ) ≠ 25), Function.update_of_ne (by omega : (23 : ℕ) ≠ 24),
        Function.update_of_ne (by omega : (23 : ℕ) ≠ 25), Function.update_of_ne (by omega : (24 : ℕ) ≠ 25)]
      constructor
      · rintro ⟨a, b, m1, x1, m2, x2, ⟨⟨⟨hq', h1⟩, h2⟩, hmem⟩⟩
        obtain ⟨rfl, rfl⟩ := kpair_inj hM hq hq'
        exact ⟨m1, x1, m2, x2, h1, h2, hmem⟩
      · rintro ⟨m1, x1, m2, x2, h1, h2, hmem⟩
        exact ⟨c₁, c₂, m1, x1, m2, x2, ⟨⟨⟨hq, h1⟩, h2⟩, hmem⟩⟩
    constructor
    · rintro ⟨q, hq, hqEQ⟩; exact (hreal q hq).mp ((hEQ q).mp hqEQ).2
    · rintro h'
      obtain ⟨q, hq⟩ := exists_kpair hM c₁ c₂
      exact ⟨q, hq, (hEQ q).mpr ⟨(hQQ_mem q).mpr ⟨c₁, c₂, hc₁, hc₂, hq⟩, (hreal q hq).mpr h'⟩⟩
  have hEQ_iff : ∀ c₁ c₂ m₁ x₁ m₂ x₂ : M, MemZ c₁ Q → MemZ c₂ Q →
      PairInZ c₁ m₁ x₁ → PairInZ c₂ m₂ x₂ → (PairInZ EQ c₁ c₂ ↔ MemRelZ w F m₁ x₁ m₂ x₂) := by
    intro c₁ c₂ m₁ x₁ m₂ x₂ hc₁ hc₂ h1 h2
    rw [hEQ_pair c₁ c₂ hc₁ hc₂]
    constructor
    · rintro ⟨m₁', x₁', m₂', x₂', h1', h2', hmem⟩
      obtain ⟨hm₁, hx₁⟩ := hQ_pair_mem c₁ m₁ x₁ hc₁ h1
      obtain ⟨hm₂, hx₂⟩ := hQ_pair_mem c₂ m₂ x₂ hc₂ h2
      obtain ⟨hm₁', hx₁'⟩ := hQ_pair_mem c₁ m₁' x₁' hc₁ h1'
      obtain ⟨hm₂', hx₂'⟩ := hQ_pair_mem c₂ m₂' x₂' hc₂ h2'
      exact memRel_congr hM hw hFhom hm₁' hm₁ hm₂' hm₂ hx₁' hx₁ hx₂' hx₂
        ((hQ_pair_eq c₁ c₁ m₁' x₁' m₁ x₁ hc₁ hc₁ h1' h1).mp rfl)
        ((hQ_pair_eq c₂ c₂ m₂' x₂' m₂ x₂ hc₂ hc₂ h2' h2).mp rfl) hmem
    · intro hmem; exact ⟨m₁, x₁, m₂, x₂, h1, h2, hmem⟩
  -- 3. Extensionality of `(Q, EQ)`
  have hQ_ext : ∀ c₁ c₂ : M, MemZ c₁ Q → MemZ c₂ Q →
      (∀ c : M, MemZ c Q → (PairInZ EQ c c₁ ↔ PairInZ EQ c c₂)) → c₁ = c₂ := by
    intro c₁ c₂ hc₁ hc₂ hext
    obtain ⟨m₁, x₁, hm₁, hx₁, hspec₁⟩ := (hQ_cls c₁).mp hc₁
    obtain ⟨m₂, x₂, hm₂, hx₂, hspec₂⟩ := (hQ_cls c₂).mp hc₂
    obtain ⟨q₁, hq₁⟩ := exists_kpair hM m₁ x₁
    have h1 : PairInZ c₁ m₁ x₁ := ⟨q₁, hq₁, (hspec₁ q₁).mpr ⟨m₁, x₁, hm₁, hx₁, hq₁,
      m₁, x₁, hm₁, Or.inr rfl, Or.inr rfl, iterPath_refl hM hw hm₁, iterPath_refl hM hw hm₁⟩⟩
    obtain ⟨q₂, hq₂⟩ := exists_kpair hM m₂ x₂
    have h2 : PairInZ c₂ m₂ x₂ := ⟨q₂, hq₂, (hspec₂ q₂).mpr ⟨m₂, x₂, hm₂, hx₂, hq₂,
      m₂, x₂, hm₂, Or.inr rfl, Or.inr rfl, iterPath_refl hM hw hm₂, iterPath_refl hM hw hm₂⟩⟩
    obtain ⟨k, hkw, hm₁k, hm₂k⟩ := max_omega hM hw hm₁ hm₂
    obtain ⟨y₁, hy₁v, hy₁⟩ := iterPath_ex hM hw hFhom hm₁ hkw hm₁k hx₁
    obtain ⟨y₂, hy₂v, hy₂⟩ := iterPath_ex hM hw hFhom hm₂ hkw hm₂k hx₂
    have hy12 : y₁ = y₂ := by
      apply ax_ext hM y₁ y₂
      intro z
      constructor
      · intro hzy1
        have hzv : MemZ z v := hvTrans y₁ hy₁v z hzy1
        obtain ⟨cz, hczQ, hcz⟩ := hQ_ex_cls k z hkw hzv
        have hcz1 : PairInZ EQ cz c₁ := (hEQ_iff cz c₁ k z m₁ x₁ hczQ hc₁ hcz h1).mpr
          ((memRel_iff_of_path hM hw hFhom hzv hx₁ hkw (Or.inr rfl) hm₁k (iterPath_refl hM hw hkw) hy₁).mpr hzy1)
        have hcz2 : PairInZ EQ cz c₂ := (hext cz hczQ).mp hcz1
        exact (memRel_iff_of_path hM hw hFhom hzv hx₂ hkw (Or.inr rfl) hm₂k (iterPath_refl hM hw hkw) hy₂).mp
          ((hEQ_iff cz c₂ k z m₂ x₂ hczQ hc₂ hcz h2).mp hcz2)
      · intro hzy2
        have hzv : MemZ z v := hvTrans y₂ hy₂v z hzy2
        obtain ⟨cz, hczQ, hcz⟩ := hQ_ex_cls k z hkw hzv
        have hcz2 : PairInZ EQ cz c₂ := (hEQ_iff cz c₂ k z m₂ x₂ hczQ hc₂ hcz h2).mpr
          ((memRel_iff_of_path hM hw hFhom hzv hx₂ hkw (Or.inr rfl) hm₂k (iterPath_refl hM hw hkw) hy₂).mpr hzy2)
        have hcz1 : PairInZ EQ cz c₁ := (hext cz hczQ).mpr hcz2
        exact (memRel_iff_of_path hM hw hFhom hzv hx₁ hkw (Or.inr rfl) hm₁k (iterPath_refl hM hw hkw) hy₁).mp
          ((hEQ_iff cz c₁ k z m₁ x₁ hczQ hc₁ hcz h1).mp hcz1)
    exact (hQ_pair_eq c₁ c₂ m₁ x₁ m₂ x₂ hc₁ hc₂ h1 h2).mpr
      ((simRel_iff_of_path hM hw hFhom hx₁ hx₂ hkw hm₁k hm₂k hy₁ hy₂).mpr hy12)
  -- 4. Well-foundedness `IsWFRel Q EQ` (Schlutzenberg Lemma 3.3 at `α = ω`)
  have hQ_wf : IsWFRel Q EQ := by
    refine ⟨fun c hcQ hcc => ?_, fun T hTQ ⟨c₀, hc₀T⟩ => ?_⟩
    · obtain ⟨m, x, hm, hx, hspec⟩ := (hQ_cls c).mp hcQ
      obtain ⟨q, hq⟩ := exists_kpair hM m x
      have hcm : PairInZ c m x := ⟨q, hq, (hspec q).mpr ⟨m, x, hm, hx, hq,
        m, x, hm, Or.inr rfl, Or.inr rfl, iterPath_refl hM hw hm, iterPath_refl hM hw hm⟩⟩
      exact mem_irrefl hM x ((memRel_iff_of_path hM hw hFhom hx hx hm (Or.inr rfl) (Or.inr rfl)
        (iterPath_refl hM hw hm) (iterPath_refl hM hw hm)).mp ((hEQ_iff c c m x m x hcQ hcQ hcm hcm).mp hcc))
    · by_contra hnoMin
      have hdesc : ∀ c : M, MemZ c T → ∃ c' : M, MemZ c' T ∧ PairInZ EQ c' c := by
        intro c hcT; by_contra hno; apply hnoMin
        exact ⟨c, hcT, fun c' hc'T hEQ' => hno ⟨c', hc'T, hEQ'⟩⟩
      -- Map `T` to ranks `S₀ ⊆ w × β`
      obtain ⟨WB, hWB_mem, hWB_pair⟩ := exists_cart hM w β
      let rkSetF : SFormulaJ := exJ 20 (exJ 21 (exJ 22 (exJ 23
        (incl.onBoundedFormula (isPair 0 20 21) ⊓ memJ 22 1 ⊓
          incl.onBoundedFormula (pairIn 22 20 23) ⊓ incl.onBoundedFormula (isRankF 2 3 23 21)))))
      have hSafeS0 : SafeJ rkSetF :=
        bandJ_exJ (bandJ_exJ (bandJ_exJ (bandJ_exJ (bandJ_inf (bandJ_inf (bandJ_inf
          (bandJ_of_band (band_isPair (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega))))
          (bandJ_memJ (Or.inl (by omega)) (Or.inl (by omega))))
          (bandJ_of_band (band_pairIn (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega)))))
          (bandJ_of_band (band_isRankF (Or.inl (by omega)) (Or.inl (by omega))
            (Or.inl (by omega)) (Or.inl (by omega))))))))
      let envS0 : ℕ → M := Function.update (Function.update (Function.update (fun _ => T) 1 T) 2 s) 3 β
      obtain ⟨S₀, hS₀⟩ := ax_sepJ hM rkSetF 0 (by omega) hSafeS0 WB envS0
      have hS₀_pair : ∀ m α : M, PairInZ S₀ m α ↔
          MemZ m w ∧ MemZ α β ∧ ∃ c x : M, MemZ c T ∧ PairInZ c m x ∧ IsRankZ s β x α := by
        intro m α
        have hreal : ∀ q : M, IsPairZ q m α → (Formula.Realize rkSetF (Function.update envS0 0 q) ↔
            ∃ c x : M, MemZ c T ∧ PairInZ c m x ∧ IsRankZ s β x α) := fun q hq => by
          simp only [rkSetF, realize_exJ, Formula.realize_inf, realize_memJ, realize_onBoundedFormula_formula,
            r_isPair (z := 0) (a := 20) (b := 21) _ (by omega) ⟨by omega, by omega, by omega⟩ ⟨by omega, by omega⟩,
            r_pairIn (f := 22) (a := 20) (b := 23) _ (by omega)
              ⟨by omega, by omega, by omega, by omega⟩ ⟨by omega, by omega, by omega⟩,
            r_isRankF (s := 2) (β := 3) (x := 23) (α := 21) _
              (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega)), envS0]
          simp only [Function.update_self, Function.update_of_ne (by omega : (0 : ℕ) ≠ 20),
            Function.update_of_ne (by omega : (0 : ℕ) ≠ 21), Function.update_of_ne (by omega : (0 : ℕ) ≠ 22),
            Function.update_of_ne (by omega : (0 : ℕ) ≠ 23), Function.update_of_ne (by omega : (1 : ℕ) ≠ 0),
            Function.update_of_ne (by omega : (1 : ℕ) ≠ 20), Function.update_of_ne (by omega : (1 : ℕ) ≠ 21),
            Function.update_of_ne (by omega : (1 : ℕ) ≠ 22), Function.update_of_ne (by omega : (1 : ℕ) ≠ 23),
            Function.update_of_ne (by omega : (2 : ℕ) ≠ 0), Function.update_of_ne (by omega : (2 : ℕ) ≠ 20),
            Function.update_of_ne (by omega : (2 : ℕ) ≠ 21), Function.update_of_ne (by omega : (2 : ℕ) ≠ 22),
            Function.update_of_ne (by omega : (2 : ℕ) ≠ 23), Function.update_of_ne (by omega : (3 : ℕ) ≠ 0),
            Function.update_of_ne (by omega : (3 : ℕ) ≠ 20), Function.update_of_ne (by omega : (3 : ℕ) ≠ 21),
            Function.update_of_ne (by omega : (3 : ℕ) ≠ 22), Function.update_of_ne (by omega : (3 : ℕ) ≠ 23),
            Function.update_of_ne (by omega : (20 : ℕ) ≠ 21), Function.update_of_ne (by omega : (20 : ℕ) ≠ 22),
            Function.update_of_ne (by omega : (20 : ℕ) ≠ 23), Function.update_of_ne (by omega : (21 : ℕ) ≠ 22),
            Function.update_of_ne (by omega : (21 : ℕ) ≠ 23), Function.update_of_ne (by omega : (22 : ℕ) ≠ 23)]
          constructor
          · rintro ⟨m', α', c, x, ⟨⟨⟨hq', hcT⟩, hcm⟩, hrk⟩⟩
            obtain ⟨rfl, rfl⟩ := kpair_inj hM hq hq'
            exact ⟨c, x, hcT, hcm, hrk⟩
          · rintro ⟨c, x, hcT, hcm, hrk⟩
            exact ⟨m, α, c, x, ⟨⟨⟨hq, hcT⟩, hcm⟩, hrk⟩⟩
        constructor
        · rintro ⟨q, hq, hqS⟩
          obtain ⟨hqWB, hr⟩ := (hS₀ q).mp hqS
          obtain ⟨hm, hα⟩ := (hWB_pair m α).mp ⟨q, hq, hqWB⟩
          exact ⟨hm, hα, (hreal q hq).mp hr⟩
        · rintro ⟨hm, hα, hex⟩
          obtain ⟨q, hq⟩ := exists_kpair hM m α
          exact ⟨q, hq, (hS₀ q).mpr ⟨(hWB_mem q).mpr ⟨m, α, hm, hα, hq⟩, (hreal q hq).mpr hex⟩⟩
      have hS₀_desc : ∀ m α : M, PairInZ S₀ m α → ∃ n γ : M, PairInZ S₀ n γ ∧ MemRelZ w F n γ m α := by
        intro m α hma
        obtain ⟨hmw, _, c, x, hcT, hcmx, hrx⟩ := (hS₀_pair m α).mp hma
        have hcQ : MemZ c Q := hTQ c hcT
        have hxv : MemZ x v := (hQ_pair_mem c m x hcQ hcmx).2
        obtain ⟨c', hc'T, hEQ'⟩ := hdesc c hcT
        have hc'Q : MemZ c' Q := hTQ c' hc'T
        obtain ⟨n, y, hnw, hyv, hspec'⟩ := (hQ_cls c').mp hc'Q
        obtain ⟨q', hq'⟩ := exists_kpair hM n y
        have hc'ny : PairInZ c' n y := ⟨q', hq', (hspec' q').mpr ⟨n, y, hnw, hyv, hq',
          n, y, hnw, Or.inr rfl, Or.inr rfl, iterPath_refl hM hw hnw, iterPath_refl hM hw hnw⟩⟩
        obtain ⟨γ, hry⟩ := exists_rank hM hβ hs hv hyv
        have hmem_xy : MemRelZ w F n y m x := (hEQ_iff c' c n y m x hc'Q hcQ hc'ny hcmx).mp hEQ'
        obtain ⟨k, z₁, z₂, hkw, hnk, hmk, hny, hmx, hz12⟩ := hmem_xy
        have hz1v : MemZ z₁ v := iterPath_mem_v hM hw hFhom hyv hny
        have hz2v : MemZ z₂ v := iterPath_mem_v hM hw hFhom hxv hmx
        obtain ⟨ρ₁, hρ₁⟩ := exists_rank hM hβ hs hv hz1v
        obtain ⟨ρ₂, hρ₂⟩ := exists_rank hM hβ hs hv hz2v
        refine ⟨n, γ, (hS₀_pair n γ).mpr ⟨hnw, hry.1, c', y, hc'T, hc'ny, hry⟩,
          k, ρ₁, ρ₂, hkw, hnk, hmk,
          iterPath_rank hM hw hβ hs hv hFhom hF_rankExact hyv hny hry hρ₁,
          iterPath_rank hM hw hβ hs hv hFhom hF_rankExact hxv hmx hrx hρ₂,
          rank_mono hM hβ.1 hs hz12 hρ₁ hρ₂⟩
      -- Prepend `⟨e₀, succ α₀⟩` to get `IsIllFndAtZ w F β e₀ (succ α₀)`
      obtain ⟨m₀, x₀, hm₀, hx₀, hspec₀⟩ := (hQ_cls c₀).mp (hTQ c₀ hc₀T)
      obtain ⟨q₀, hq₀⟩ := exists_kpair hM m₀ x₀
      have hc₀m : PairInZ c₀ m₀ x₀ := ⟨q₀, hq₀, (hspec₀ q₀).mpr ⟨m₀, x₀, hm₀, hx₀, hq₀,
        m₀, x₀, hm₀, Or.inr rfl, Or.inr rfl, iterPath_refl hM hw hm₀, iterPath_refl hM hw hm₀⟩⟩
      obtain ⟨α₀, hrα₀⟩ := exists_rank hM hβ hs hv hx₀
      obtain ⟨α₁, hα₁, hα₁β⟩ := hβ.2.2 α₀ hrα₀.1
      have hill₁ : IsIllFndAtZ w F β e₀ α₁ := by
        obtain ⟨q1, hq1⟩ := exists_kpair hM e₀ α₁
        obtain ⟨sq1, hsq1⟩ := exists_sing hM q1
        obtain ⟨S1, hS1⟩ := exists_bunion hM S₀ sq1
        have hS1_pair : ∀ m ξ : M, PairInZ S1 m ξ ↔ PairInZ S₀ m ξ ∨ (m = e₀ ∧ ξ = α₁) := fun m ξ => by
          constructor
          · rintro ⟨q, hq, hq1'⟩
            rcases (hS1 q).mp hq1' with h | h
            · exact Or.inl ⟨q, hq, h⟩
            · rw [(hsq1 q).mp h] at hq; exact Or.inr (kpair_inj hM hq hq1)
          · rintro (⟨q, hq, h⟩ | ⟨rfl, rfl⟩)
            · exact ⟨q, hq, (hS1 q).mpr (Or.inl h)⟩
            · exact ⟨q1, hq1, (hS1 q1).mpr (Or.inr ((hsq1 q1).mpr rfl))⟩
        refine ⟨S1, ?_, (hS1_pair e₀ α₁).mpr (Or.inr ⟨rfl, rfl⟩), ?_⟩
        · intro q hqS1
          rcases (hS1 q).mp hqS1 with hqS0 | hqsq
          · exact (hWB_mem q).mp ((hS₀ q).mp hqS0).1
          · rw [(hsq1 q).mp hqsq]; exact ⟨e₀, α₁, he₀w, hα₁β, hq1⟩
        · intro m ξ hmξ
          rcases (hS1_pair m ξ).mp hmξ with h0 | ⟨rfl, rfl⟩
          · obtain ⟨n, η, hnη, hmem⟩ := hS₀_desc m ξ h0
            exact ⟨n, η, (hS1_pair n η).mpr (Or.inl hnη), hmem⟩
          · obtain ⟨δ, _, hpδ⟩ := iterPath_ex hM hw hFhom he₀w hm₀
              (ord_zero_le hM he₀ (ord_mem (omega_ord hM hw) hm₀)) (ord_mem_vat hM hs (Or.inr rfl) hv ξ hα₁β)
            obtain ⟨hδβ, hα₁leδ⟩ := iterPath_ord_le hM hw hβ hs hv hFhom hF_ordLe hα₁β hpδ
            have hα₀ltδ : MemZ α₀ δ := by
              rcases hα₁leδ with h | rfl
              · exact (ord_mem hβ.1 hδβ).1 ξ h α₀ ((hα₁ α₀).mpr (Or.inr rfl))
              · exact (hα₁ α₀).mpr (Or.inr rfl)
            exact ⟨m₀, α₀, (hS1_pair m₀ α₀).mpr (Or.inl ((hS₀_pair m₀ α₀).mpr ⟨hm₀, hrα₀.1, c₀, x₀, hc₀T, hc₀m, hrα₀⟩)),
              m₀, α₀, δ, hm₀, Or.inr rfl, ord_zero_le hM he₀ (ord_mem (omega_ord hM hw) hm₀),
              iterPath_refl hM hw hm₀, hpδ, hα₀ltδ⟩
      -- Select least `α* < β` with `IsIllFndAtZ w F β e₀ α*`
      let illF : SFormulaJ := incl.onBoundedFormula (isIllFndAtF 1 2 3 4 0)
      have hSafeIll : SafeJ illF :=
        bandJ_of_band (band_isIllFndAtF (Or.inl (by omega)) (Or.inl (by omega))
          (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega)))
      let envIll : ℕ → M := Function.update (Function.update (Function.update
        (Function.update (fun _ => w) 1 w) 2 F) 3 β) 4 e₀
      obtain ⟨B, hB⟩ := ax_sepJ hM illF 0 (by omega) hSafeIll β envIll
      have hBspec : ∀ α : M, MemZ α B ↔ MemZ α β ∧ IsIllFndAtZ w F β e₀ α := fun α => by
        rw [hB α]; refine and_congr_right fun _ => ?_
        simp [illF, realize_onBoundedFormula_formula,
          r_isIllFndAtF (w := 1) (H := 2) (β := 3) (e := 4) (α := 0) _
            (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega))
            (Or.inl (by omega)) (Or.inl (by omega)), envIll]
      obtain ⟨αstar, hαsB, hαsmin⟩ := ax_found hM B ⟨α₁, (hBspec α₁).mpr ⟨hα₁β, hill₁⟩⟩
      obtain ⟨hαsβ, hillstar⟩ := (hBspec αstar).mp hαsB
      have hleast0 : IsLeastIllFndZ w F β e₀ αstar :=
        ⟨hαsβ, hillstar, fun γ hγ h => hαsmin γ hγ ((hBspec γ).mpr ⟨hβ.1.1 αstar hαsβ γ hγ, h⟩)⟩
      -- Lift `IsLeastIllFndZ` along `FS` via `omega_indJ` + `j_leastIllFnd`
      obtain ⟨FS, hFStot, hFSuniq, hFSzero, hFSstep, _, _, hFShom, hFSmatch⟩ :=
        exists_FS_props hM hβ hjβ hs hv hIter hf₀ hFstep
      have hleastFS : ∀ r fs αr : M, MemZ r w → PairInZ FS r fs →
          IsIterPathZ w F e₀ r αstar αr → IsLeastIllFndZ w fs β e₀ αr := by
        let lF : SFormulaJ := allJ 20 (allJ 21
          ((incl.onBoundedFormula (pairIn 1 0 20) ⊓ incl.onBoundedFormula (isIterPathF 2 3 4 0 5 21)) ⟹
            incl.onBoundedFormula (isLeastIllFndF 2 20 6 4 21)))
        have hSafeL : SafeJ lF :=
          bandJ_allJ (bandJ_allJ (bandJ_imp (bandJ_inf
            (bandJ_of_band (band_pairIn (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega))))
            (bandJ_of_band (band_isIterPathF (Or.inl (by omega)) (Or.inl (by omega))
              (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega)))))
            (bandJ_of_band (band_isLeastIllFndF (Or.inl (by omega)) (Or.inl (by omega))
              (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega))))))
        let envL : ℕ → M := Function.update (Function.update (Function.update (Function.update
          (Function.update (Function.update (fun _ => FS) 1 FS) 2 w) 3 F) 4 e₀) 5 αstar) 6 β
        have hr : ∀ k : M, Formula.Realize lF (Function.update envL 0 k) ↔
            ∀ fs αk : M, PairInZ FS k fs → IsIterPathZ w F e₀ k αstar αk → IsLeastIllFndZ w fs β e₀ αk := fun k => by
          simp only [lF, realize_allJ, Formula.realize_imp, Formula.realize_inf, realize_onBoundedFormula_formula,
            r_pairIn (f := 1) (a := 0) (b := 20) _ (by omega)
              ⟨by omega, by omega, by omega, by omega⟩ ⟨by omega, by omega, by omega⟩,
            r_isIterPathF (w := 2) (H := 3) (m := 4) (n := 0) (x := 5) (y := 21) _
              (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega))
              (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega)),
            r_isLeastIllFndF (w := 2) (H := 20) (β := 6) (e := 4) (α := 21) _
              (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega))
              (Or.inl (by omega)) (Or.inl (by omega)), envL]
          simp [and_imp]
        have hαsv : MemZ αstar v := ord_mem_vat hM hs (Or.inr rfl) hv αstar hαsβ
        intro r fs αr hrw hfs hpαr
        refine (hr r).mp (omega_indJ hM hw lF hSafeL envL ?_ ?_ r hrw) fs αr hfs hpαr
        · intro e he
          have heq : e = e₀ := emp_uniq hM he he₀
          subst heq
          refine (hr e).mpr fun fs' αe hfs' hpe => ?_
          rw [hFSuniq e fs' F he₀w hfs' (hFSzero e he),
            iterPath_uniq hM hw hFhom hαsv hpe (iterPath_refl hM hw he₀w)]
          exact hleast0
        · intro k sk hkw hsk ih
          refine (hr sk).mpr fun fs' αsk hfs' hpsk => ?_
          obtain ⟨fk, hfk⟩ := hFStot k hkw
          obtain ⟨αk, _, hpαk⟩ := iterPath_ex hM hw hFhom he₀w hkw
            (ord_zero_le hM he₀ (ord_mem (omega_ord hM hw) hkw)) hαsv
          have hαskeq : αsk = jApp αk :=
            iterPath_uniq hM hw hFhom hαsv hpsk
              (iterPath_0_j hM hw hFhom he₀ hFzero hf₀ hFstep hkw hsk hαsv hpαk)
          rw [hFSstep k sk fk fs' hkw hsk hfk hfs', hαskeq]
          simpa [hjw, hjβ, j_emp hM he₀] using j_leastIllFnd hM ((hr k).mp ih fk αk hfk hpαk)
      -- Unpack `S` witnessing `IsIllFndAtZ w F β e₀ αstar`, pick `⟨r, γ⟩ ∈ S` below `⟨e₀, αstar⟩`
      obtain ⟨S, hS_wb, hSe, hS_desc⟩ := hillstar
      obtain ⟨r, γ, hSrγ, hmem_rγ⟩ := hS_desc e₀ αstar hSe
      have hrγ_wb : MemZ r w ∧ MemZ γ β := by
        obtain ⟨q, hq, hqS⟩ := hSrγ; obtain ⟨r', γ', hr', hγ', hq'⟩ := hS_wb q hqS
        obtain ⟨rfl, rfl⟩ := kpair_inj hM hq hq'; exact ⟨hr', hγ'⟩
      obtain ⟨hrw, hγβ⟩ := hrγ_wb
      obtain ⟨fs, hfs⟩ := hFStot r hrw
      have hfshom := hFShom r fs hrw hfs
      have hαsv : MemZ αstar v := ord_mem_vat hM hs (Or.inr rfl) hv αstar hαsβ
      obtain ⟨αr, _, hpαr⟩ := iterPath_ex hM hw hFhom he₀w hrw
        (ord_zero_le hM he₀ (ord_mem (omega_ord hM hw) hrw)) hαsv
      have hleast_r : IsLeastIllFndZ w fs β e₀ αr := hleastFS r fs αr hrw hfs hpαr
      have hγltαr : MemZ γ αr := by
        obtain ⟨k, z₁, z₂, hkw, hrk, hek, hγk, hαsk, hz12⟩ := hmem_rγ
        have hγv : MemZ γ v := ord_mem_vat hM hs (Or.inr rfl) hv γ hγβ
        have hαrv : MemZ αr v := iterPath_mem_v hM hw hFhom hαsv hpαr
        obtain ⟨z₂', _, hαrk⟩ := iterPath_ex hM hw hFhom hrw hkw hrk hαrv
        have hz2eq : z₂' = z₂ := iterPath_uniq hM hw hFhom hαsv (iterPath_comp hM hw hFhom hαsv hpαr hαrk) hαsk
        exact (iterPath_hom hM hw hFhom hγv hαrv hγk hαrk).1.mpr (hz2eq.symm ▸ hz12)
      -- Apply `lift_r` to `S` to construct `S'` witnessing `IsIllFndAtZ w fs β e₀ γ`
      obtain ⟨A_r, hAtot, hAuniq, hA0, hAstep, hAord, hAsurj⟩ := omega_add_seq hM hw hrw
      have hmatch := hFSmatch r fs A_r hrw hfs hAtot hAuniq hA0 hAstep
      let liftF : SFormulaJ := exJ 20 (exJ 21
        (incl.onBoundedFormula (isPair 0 20 21) ⊓
          ((memJ 20 2 ⊓ exJ 22 (incl.onBoundedFormula (isIterPathF 3 4 20 2 21 22) ⊓
              incl.onBoundedFormula (isPair 1 5 22))) ⊔
           ((memJ 2 20 ⊔ eqJ 2 20) ⊓ exJ 23 (memJ 23 3 ⊓ incl.onBoundedFormula (pairIn 6 23 20) ⊓
              incl.onBoundedFormula (isPair 1 23 21))))))
      have hStepLift : StepSafeJ liftF :=
        bandJ_exJ (bandJ_exJ (bandJ_inf
          (bandJ_of_band (band_isPair (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega))))
          (bandJ_sup
            (bandJ_inf (bandJ_memJ (Or.inl (by omega)) (Or.inl (by omega)))
              (bandJ_exJ (bandJ_inf
                (bandJ_of_band (band_isIterPathF (Or.inl (by omega)) (Or.inl (by omega))
                  (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega))))
                (bandJ_of_band (band_isPair (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega)))))))
            (bandJ_inf (bandJ_sup (bandJ_memJ (Or.inl (by omega)) (Or.inl (by omega)))
                (bandJ_eqJ (Or.inl (by omega)) (Or.inl (by omega))))
              (bandJ_exJ (bandJ_inf (bandJ_inf (bandJ_memJ (Or.inl (by omega)) (Or.inl (by omega)))
                (bandJ_of_band (band_pairIn (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega)))))
                (bandJ_of_band (band_isPair (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega))))))))))
      let envLift : ℕ → M := Function.update (Function.update (Function.update (Function.update
        (Function.update (fun _ => r) 2 r) 3 w) 4 F) 5 e₀) 6 A_r
      have hlift_r : ∀ q q' : M, Formula.Realize liftF (Function.update (Function.update envLift 0 q) 1 q') ↔
          ∃ m ξ : M, IsPairZ q m ξ ∧
            ((MemZ m r ∧ ∃ η : M, IsIterPathZ w F m r ξ η ∧ IsPairZ q' e₀ η) ∨
             ((MemZ r m ∨ r = m) ∧ ∃ d : M, MemZ d w ∧ PairInZ A_r d m ∧ IsPairZ q' d ξ)) := fun q q' => by
        simp only [liftF, realize_exJ, Formula.realize_inf, Formula.realize_sup, realize_memJ,
          realize_eqJ, realize_onBoundedFormula_formula,
          r_isPair (z := 0) (a := 20) (b := 21) _ (by omega) ⟨by omega, by omega, by omega⟩ ⟨by omega, by omega⟩,
          r_isPair (z := 1) (a := 5) (b := 22) _ (by omega) ⟨by omega, by omega, by omega⟩ ⟨by omega, by omega⟩,
          r_isPair (z := 1) (a := 23) (b := 21) _ (by omega) ⟨by omega, by omega, by omega⟩ ⟨by omega, by omega⟩,
          r_isIterPathF (w := 3) (H := 4) (m := 20) (n := 2) (x := 21) (y := 22) _
            (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega))
            (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega)),
          r_pairIn (f := 6) (a := 23) (b := 20) _ (by omega)
            ⟨by omega, by omega, by omega, by omega⟩ ⟨by omega, by omega, by omega⟩, envLift]
        simp [and_assoc]
      obtain ⟨S', hS'⟩ := ax_repl_exactJ hM liftF hStepLift S envLift (fun q hqS => by
        obtain ⟨m, ξ, hmw, hξβ, hq⟩ := hS_wb q hqS
        have hξv : MemZ ξ v := ord_mem_vat hM hs (Or.inr rfl) hv ξ hξβ
        rcases ord_trichotomy hM (ord_mem (omega_ord hM hw) hmw) (ord_mem (omega_ord hM hw) hrw) with hmr | rfl | hrm
        · obtain ⟨η, _, hpη⟩ := iterPath_ex hM hw hFhom hmw hrw (Or.inl hmr) hξv
          obtain ⟨q', hq'⟩ := exists_kpair hM e₀ η
          refine ⟨q', (hlift_r q q').mpr ⟨m, ξ, hq, Or.inl ⟨hmr, η, hpη, hq'⟩⟩, fun q2 hq2 => ?_⟩
          obtain ⟨m2, ξ2, hq2p, hcase⟩ := (hlift_r q q2).mp hq2
          obtain ⟨rfl, rfl⟩ := kpair_inj hM hq hq2p
          rcases hcase with ⟨_, η2, hpη2, hq2'⟩ | ⟨hge, _⟩
          · rw [iterPath_uniq hM hw hFhom hξv hpη2 hpη] at hq2'; exact kpair_uniq hM hq2' hq'
          · rcases hge with h | rfl
            · exact absurd h (fun h' => mem_asymm hM hmr h')
            · exact absurd hmr (mem_irrefl hM r)
        · obtain ⟨q', hq'⟩ := exists_kpair hM e₀ ξ
          refine ⟨q', (hlift_r q q').mpr ⟨m, ξ, hq, Or.inr ⟨Or.inr rfl, e₀, he₀w, hA0 e₀ he₀, hq'⟩⟩, fun q2 hq2 => ?_⟩
          obtain ⟨m2, ξ2, hq2p, hcase⟩ := (hlift_r q q2).mp hq2
          obtain ⟨rfl, rfl⟩ := kpair_inj hM hq hq2p
          rcases hcase with ⟨hlt, _⟩ | ⟨_, d2, hd2w, hd2m, hq2'⟩
          · exact absurd hlt (mem_irrefl hM m)
          · have hd2e : d2 = e₀ := (hAord d2 e₀ m m hd2w he₀w hd2m (hA0 e₀ he₀)).2.mpr rfl
            exact kpair_uniq hM (hd2e ▸ hq2') hq'
        · obtain ⟨d, hdw, hdm⟩ := hAsurj m hmw (Or.inl hrm)
          obtain ⟨q', hq'⟩ := exists_kpair hM d ξ
          refine ⟨q', (hlift_r q q').mpr ⟨m, ξ, hq, Or.inr ⟨Or.inl hrm, d, hdw, hdm, hq'⟩⟩, fun q2 hq2 => ?_⟩
          obtain ⟨m2, ξ2, hq2p, hcase⟩ := (hlift_r q q2).mp hq2
          obtain ⟨rfl, rfl⟩ := kpair_inj hM hq hq2p
          rcases hcase with ⟨hlt, _⟩ | ⟨_, d2, hd2w, hd2m, hq2'⟩
          · exact absurd hlt (fun h' => mem_asymm hM hrm h')
          · have hd2d : d2 = d := (hAord d2 d m m hd2w hdw hd2m hdm).2.mpr rfl
            exact kpair_uniq hM (hd2d ▸ hq2') hq')
      have hS'_inv : ∀ a η : M, PairInZ S' a η →
          ∃ m ξ ra : M, PairInZ S m ξ ∧ MemZ a w ∧ MemZ η β ∧ PairInZ A_r a ra ∧ MemZ ra w ∧
            SimRelZ w F ra η m ξ := by
        rintro a η ⟨q', hq', hq'S'⟩
        obtain ⟨q, hqS, hlift⟩ := (hS' q').mp hq'S'
        obtain ⟨m, ξ, hmw, hξβ, hq⟩ := hS_wb q hqS
        obtain ⟨m2, ξ2, hq2, hcase⟩ := (hlift_r q q').mp hlift
        obtain ⟨rfl, rfl⟩ := kpair_inj hM hq hq2
        rcases hcase with ⟨hmr, η2, hpη2, hq2'⟩ | ⟨hrm, d, hdw, hdm, hq2'⟩
        · obtain ⟨rfl, rfl⟩ := kpair_inj hM hq' hq2'
          obtain ⟨hηβ, _⟩ := iterPath_ord_le hM hw hβ hs hv hFhom hF_ordLe hξβ hpη2
          exact ⟨m, ξ, r, ⟨q, hq, hqS⟩, he₀w, hηβ, hA0 a he₀, hrw,
            r, η, hrw, Or.inr rfl, Or.inl hmr, iterPath_refl hM hw hrw, hpη2⟩
        · obtain ⟨rfl, rfl⟩ := kpair_inj hM hq' hq2'
          exact ⟨m, η, m, ⟨q, hq, hqS⟩, hdw, hξβ, hdm, hmw,
            m, η, hmw, Or.inr rfl, Or.inr rfl, iterPath_refl hM hw hmw, iterPath_refl hM hw hmw⟩
      have hill_γ : IsIllFndAtZ w fs β e₀ γ := by
        refine ⟨S', ?_, ?_, ?_⟩
        · intro q' hq'S'
          obtain ⟨q, hqS, hlift⟩ := (hS' q').mp hq'S'
          obtain ⟨m, ξ, _, hξβ, hq⟩ := hS_wb q hqS
          obtain ⟨m2, ξ2, hq2, hcase⟩ := (hlift_r q q').mp hlift
          obtain ⟨rfl, rfl⟩ := kpair_inj hM hq hq2
          rcases hcase with ⟨_, η2, hpη2, hq2'⟩ | ⟨_, d, hdw, _, hq2'⟩
          · exact ⟨e₀, η2, he₀w, (iterPath_ord_le hM hw hβ hs hv hFhom hF_ordLe hξβ hpη2).1, hq2'⟩
          · exact ⟨d, ξ, hdw, hξβ, hq2'⟩
        · obtain ⟨qr, hqr, hqrS⟩ := hSrγ
          obtain ⟨q', hq'⟩ := exists_kpair hM e₀ γ
          exact ⟨q', hq', (hS' q').mpr ⟨qr, hqrS,
            (hlift_r qr q').mpr ⟨r, γ, hqr, Or.inr ⟨Or.inr rfl, e₀, he₀w, hA0 e₀ he₀, hq'⟩⟩⟩⟩
        · intro a η haη
          obtain ⟨m, ξ, ra, hSmξ, haw, hηβ, hara, hraw, hsim1⟩ := hS'_inv a η haη
          obtain ⟨m', ξ', hSm'ξ', hmem_m⟩ := hS_desc m ξ hSmξ
          obtain ⟨q', hq', hq'S⟩ := hSm'ξ'
          obtain ⟨m'2, ξ'2, hm'w, hξ'β, hq'2⟩ := hS_wb q' hq'S
          obtain ⟨rfl, rfl⟩ := kpair_inj hM hq' hq'2
          -- Lift `⟨m', ξ'⟩` into `S'` with exact invariant `SimRelZ w F ra' η' m' ξ'`
          have hlift_m'_exact : ∃ a' η' ra' : M, PairInZ S' a' η' ∧ MemZ a' w ∧ MemZ η' β ∧
              PairInZ A_r a' ra' ∧ MemZ ra' w ∧ SimRelZ w F ra' η' m' ξ' := by
            have hξ'v : MemZ ξ' v := ord_mem_vat hM hs (Or.inr rfl) hv ξ' hξ'β
            rcases ord_trichotomy hM (ord_mem (omega_ord hM hw) hm'w) (ord_mem (omega_ord hM hw) hrw) with hlt | rfl | hgt
            · obtain ⟨η', _, hpη'⟩ := iterPath_ex hM hw hFhom hm'w hrw (Or.inl hlt) hξ'v
              obtain ⟨p', hp'⟩ := exists_kpair hM e₀ η'
              exact ⟨e₀, η', r, ⟨p', hp', (hS' p').mpr ⟨q', hq'S, (hlift_r q' p').mpr ⟨m', ξ', hq', Or.inl ⟨hlt, η', hpη', hp'⟩⟩⟩⟩,
                he₀w, (iterPath_ord_le hM hw hβ hs hv hFhom hF_ordLe hξ'β hpη').1, hA0 e₀ he₀, hrw,
                r, η', hrw, Or.inr rfl, Or.inl hlt, iterPath_refl hM hw hrw, hpη'⟩
            · obtain ⟨p', hp'⟩ := exists_kpair hM e₀ ξ'
              exact ⟨e₀, ξ', m', ⟨p', hp', (hS' p').mpr ⟨q', hq'S, (hlift_r q' p').mpr ⟨m', ξ', hq', Or.inr ⟨Or.inr rfl, e₀, he₀w, hA0 e₀ he₀, hp'⟩⟩⟩⟩,
                he₀w, hξ'β, hA0 e₀ he₀, hrw, m', ξ', hm'w, Or.inr rfl, Or.inr rfl, iterPath_refl hM hw hm'w, iterPath_refl hM hw hm'w⟩
            · obtain ⟨d', hd'w, hd'm'⟩ := hAsurj m' hm'w (Or.inl hgt)
              obtain ⟨p', hp'⟩ := exists_kpair hM d' ξ'
              exact ⟨d', ξ', m', ⟨p', hp', (hS' p').mpr ⟨q', hq'S, (hlift_r q' p').mpr ⟨m', ξ', hq', Or.inr ⟨Or.inl hgt, d', hd'w, hd'm', hp'⟩⟩⟩⟩,
                hd'w, hξ'β, hd'm', hm'w, m', ξ', hm'w, Or.inr rfl, Or.inr rfl, iterPath_refl hM hw hm'w, iterPath_refl hM hw hm'w⟩
          obtain ⟨a', η', ra', hS'a', ha'w, hη'β, hara', hra'w, hsim2⟩ := hlift_m'_exact
          have hmξ_wb : MemZ m w ∧ MemZ ξ β := by
            obtain ⟨q1, hq1, hq1S⟩ := hSmξ; obtain ⟨m1, ξ1, hm1, hξ1, hq1'⟩ := hS_wb q1 hq1S
            obtain ⟨rfl, rfl⟩ := kpair_inj hM hq1 hq1'; exact ⟨hm1, hξ1⟩
          have hmem_ra : MemRelZ w F ra' η' ra η :=
            memRel_congr hM hw hFhom hm'w hra'w hmξ_wb.1 hraw
              (ord_mem_vat hM hs (Or.inr rfl) hv ξ' hξ'β) (ord_mem_vat hM hs (Or.inr rfl) hv η' hη'β)
              (ord_mem_vat hM hs (Or.inr rfl) hv ξ hmξ_wb.2) (ord_mem_vat hM hs (Or.inr rfl) hv η hηβ)
              (simRel_symm hsim2) (simRel_symm hsim1) hmem_m
          obtain ⟨dmax, hdmaxw, ha'd, had⟩ := max_omega hM hw ha'w haw
          obtain ⟨rk, hrkw, hdmaxrk⟩ := hAtot dmax hdmaxw
          have hra'rk : MemZ ra' rk ∨ ra' = rk := by
            have h := hAord a' dmax ra' rk ha'w hdmaxw hara' hdmaxrk
            exact ha'd.imp h.1.mp h.2.mp
          have hrark : MemZ ra rk ∨ ra = rk := by
            have h := hAord a dmax ra rk haw hdmaxw hara hdmaxrk
            exact had.imp h.1.mp h.2.mp
          have hη'v : MemZ η' v := ord_mem_vat hM hs (Or.inr rfl) hv η' hη'β
          have hηv : MemZ η v := ord_mem_vat hM hs (Or.inr rfl) hv η hηβ
          obtain ⟨z₁, _, hz₁F⟩ := iterPath_ex hM hw hFhom hra'w hrkw hra'rk hη'v
          obtain ⟨z₂, _, hz₂F⟩ := iterPath_ex hM hw hFhom hraw hrkw hrark hηv
          have hz12 : MemZ z₁ z₂ :=
            (memRel_iff_of_path hM hw hFhom hη'v hηv hrkw hra'rk hrark hz₁F hz₂F).mp hmem_ra
          have hz₁fs : IsIterPathZ w fs a' dmax η' z₁ :=
            (iterPath_fs_iff hM hw hFhom hfshom hAtot hAstep hAord hmatch ha'w hdmaxw hara' hdmaxrk hη'v).mpr hz₁F
          have hz₂fs : IsIterPathZ w fs a dmax η z₂ :=
            (iterPath_fs_iff hM hw hFhom hfshom hAtot hAstep hAord hmatch haw hdmaxw hara hdmaxrk hηv).mpr hz₂F
          exact ⟨a', η', hS'a', dmax, z₁, z₂, hdmaxw, ha'd, had, hz₁fs, hz₂fs, hz12⟩
      exact hleast_r.2.2 γ hγltαr hill_γ
  -- 5. Collapse `(Q, EQ)` via `wf_collapse_ext` to `(π, N)` and build `I` and `jw`
  obtain ⟨π, N, hNtrans, hπGraph, hNspec, hπHom⟩ := wf_collapse_ext hM hQ_wf hQ_ext
  have hIm_ex : ∀ m : M, MemZ m w → ∃ im : M, IsMemHomZ im v N ∧
      ∀ x y : M, MemZ x v → (PairInZ im x y ↔ ∃ c : M, MemZ c Q ∧ PairInZ c m x ∧ PairInZ π c y) := by
    intro m hmw
    let imF : SFormulaJ := exJ 20 (memJ 20 2 ⊓ incl.onBoundedFormula (pairIn 20 3 0) ⊓
      incl.onBoundedFormula (pairIn 4 20 1))
    have hStepIm : StepSafeJ imF :=
      bandJ_exJ (bandJ_inf (bandJ_inf (bandJ_memJ (Or.inl (by omega)) (Or.inl (by omega)))
        (bandJ_of_band (band_pairIn (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega)))))
        (bandJ_of_band (band_pairIn (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega)))))
    let envIm : ℕ → M := Function.update (Function.update (Function.update (fun _ => Q) 2 Q) 3 m) 4 π
    have him_r : ∀ x y : M, Formula.Realize imF (Function.update (Function.update envIm 0 x) 1 y) ↔
        ∃ c : M, MemZ c Q ∧ PairInZ c m x ∧ PairInZ π c y := fun x y => by
      simp [imF, realize_exJ, Formula.realize_inf, realize_memJ, realize_onBoundedFormula_formula,
        r_pairIn (f := 20) (a := 3) (b := 0) _ (by omega)
          ⟨by omega, by omega, by omega, by omega⟩ ⟨by omega, by omega, by omega⟩,
        r_pairIn (f := 4) (a := 20) (b := 1) _ (by omega)
          ⟨by omega, by omega, by omega, by omega⟩ ⟨by omega, by omega, by omega⟩, envIm, and_assoc]
    obtain ⟨im, him_mem, him_pair⟩ := ax_graphJ hM imF hStepIm v envIm (fun x hxv => by
      obtain ⟨c, hcQ, hcmx⟩ := hQ_ex_cls m x hmw hxv
      obtain ⟨y, _, hπcy⟩ := hπGraph.1.1 c hcQ
      refine ⟨y, (him_r x y).mpr ⟨c, hcQ, hcmx, hπcy⟩, fun y' hy' => ?_⟩
      obtain ⟨c', hc'Q, hc'mx, hπc'y'⟩ := (him_r x y').mp hy'
      have hcc' : c' = c := (hQ_pair_eq c' c m x m x hc'Q hcQ hc'mx hcmx).mpr
        ⟨m, x, hmw, Or.inr rfl, Or.inr rfl, iterPath_refl hM hw hmw, iterPath_refl hM hw hmw⟩
      exact hπGraph.1.2 c y' y hcQ (hcc' ▸ hπc'y') hπcy)
    refine ⟨im, ⟨⟨⟨fun x hxv => ?_, fun x y₁ y₂ hxv h1 h2 => ?_⟩, fun p hp => ?_⟩,
      fun x y hx hy hxv hyv h1 h2 => ?_⟩, fun x y hxv => by rw [him_pair x y, him_r x y]; simp [hxv]⟩
    · obtain ⟨c, hcQ, hcmx⟩ := hQ_ex_cls m x hmw hxv
      obtain ⟨y, hyN, hπcy⟩ := hπGraph.1.1 c hcQ
      exact ⟨y, hyN, (him_pair x y).mpr ⟨hxv, (him_r x y).mpr ⟨c, hcQ, hcmx, hπcy⟩⟩⟩
    · obtain ⟨c₁, hc₁Q, h1c, h1π⟩ := (him_r x y₁).mp ((him_pair x y₁).mp h1).2
      obtain ⟨c₂, hc₂Q, h2c, h2π⟩ := (him_r x y₂).mp ((him_pair x y₂).mp h2).2
      have hcc : c₁ = c₂ := (hQ_pair_eq c₁ c₂ m x m x hc₁Q hc₂Q h1c h2c).mpr
        ⟨m, x, hmw, Or.inr rfl, Or.inr rfl, iterPath_refl hM hw hmw, iterPath_refl hM hw hmw⟩
      exact hπGraph.1.2 c₂ y₁ y₂ hc₂Q (hcc ▸ h1π) h2π
    · obtain ⟨x, y, hxv, hp', hr⟩ := (him_mem p).mp hp
      obtain ⟨c, hcQ, _, hπcy⟩ := (him_r x y).mp hr
      exact ⟨x, y, hxv, (hNspec y).mpr ⟨c, hcQ, hπcy⟩, hp'⟩
    · obtain ⟨c₁, hc₁Q, h1c, h1π⟩ := (him_r x hx).mp ((him_pair x hx).mp h1).2
      obtain ⟨c₂, hc₂Q, h2c, h2π⟩ := (him_r y hy).mp ((him_pair y hy).mp h2).2
      have hh := hπHom c₁ c₂ hx hy hc₁Q hc₂Q h1π h2π
      rw [← hh.1, ← hh.2, hEQ_iff c₁ c₂ m x m y hc₁Q hc₂Q h1c h2c, hQ_pair_eq c₁ c₂ m x m y hc₁Q hc₂Q h1c h2c,
        memRel_iff_of_path hM hw hFhom hxv hyv hmw (Or.inr rfl) (Or.inr rfl) (iterPath_refl hM hw hmw) (iterPath_refl hM hw hmw),
        simRel_iff_of_path hM hw hFhom hxv hyv hmw (Or.inr rfl) (Or.inr rfl) (iterPath_refl hM hw hmw) (iterPath_refl hM hw hmw)]
      exact ⟨Iff.rfl, Iff.rfl⟩
  -- Bundle `I = {⟨m, im⟩ | m ∈ w}` via `ax_graphJ`
  let iSpecF : SFormulaJ :=
    incl.onBoundedFormula (isGraphFunF 1 2 3) ⊓
    allJ 20 (allJ 21 (memJ 20 2 ⟹ (incl.onBoundedFormula (pairIn 1 20 21) ⇔
      exJ 22 (memJ 22 4 ⊓ incl.onBoundedFormula (pairIn 22 0 20) ⊓ incl.onBoundedFormula (pairIn 5 22 21)))))
  have hStepI : StepSafeJ iSpecF :=
    bandJ_inf (bandJ_of_band (band_isGraphFunF (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega))))
      (bandJ_allJ (bandJ_allJ (bandJ_imp (bandJ_memJ (Or.inl (by omega)) (Or.inl (by omega)))
        (bandJ_iff (bandJ_of_band (band_pairIn (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega))))
          (bandJ_exJ (bandJ_inf (bandJ_inf (bandJ_memJ (Or.inl (by omega)) (Or.inl (by omega)))
            (bandJ_of_band (band_pairIn (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega)))))
            (bandJ_of_band (band_pairIn (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega))))))))))
  let envI : ℕ → M := Function.update (Function.update (Function.update
    (Function.update (fun _ => v) 2 v) 3 N) 4 Q) 5 π
  have hI_r : ∀ m im : M, Formula.Realize iSpecF (Function.update (Function.update envI 0 m) 1 im) ↔
      IsGraphFunZ im v N ∧ ∀ x y : M, MemZ x v →
        (PairInZ im x y ↔ ∃ c : M, MemZ c Q ∧ PairInZ c m x ∧ PairInZ π c y) := fun m im => by
    simp only [iSpecF, Formula.realize_inf, realize_allJ, Formula.realize_imp, Formula.realize_iff,
      realize_exJ, realize_memJ, realize_onBoundedFormula_formula,
      r_isGraphFunF (f := 1) (A := 2) (B := 3) _ (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega)),
      r_pairIn (f := 1) (a := 20) (b := 21) _ (by omega)
        ⟨by omega, by omega, by omega, by omega⟩ ⟨by omega, by omega, by omega⟩,
      r_pairIn (f := 22) (a := 0) (b := 20) _ (by omega)
        ⟨by omega, by omega, by omega, by omega⟩ ⟨by omega, by omega, by omega⟩,
      r_pairIn (f := 5) (a := 22) (b := 21) _ (by omega)
        ⟨by omega, by omega, by omega, by omega⟩ ⟨by omega, by omega, by omega⟩, envI]
    simp [and_assoc]
  obtain ⟨I, _, hI_pair⟩ := ax_graphJ hM iSpecF hStepI w envI (fun m hmw => by
    obtain ⟨im, himHom, himSpec⟩ := hIm_ex m hmw
    refine ⟨im, (hI_r m im).mpr ⟨himHom.1, himSpec⟩, fun im' him' => ?_⟩
    obtain ⟨hgf', hspec'⟩ := (hI_r m im').mp him'
    apply ax_ext hM im' im
    intro p
    constructor
    · intro hp'
      obtain ⟨x, y, hxv, _, hp⟩ := hgf'.2 p hp'
      obtain ⟨p2, hp2, hp2im⟩ := (himSpec x y hxv).mpr ((hspec' x y hxv).mp ⟨p, hp, hp'⟩)
      exact kpair_uniq hM hp hp2 ▸ hp2im
    · intro hpim
      obtain ⟨x, y, hxv, _, hp⟩ := himHom.1.2 p hpim
      obtain ⟨p2, hp2, hp2im'⟩ := (hspec' x y hxv).mpr ((himSpec x y hxv).mp ⟨p, hp, hpim⟩)
      exact kpair_uniq hM hp hp2 ▸ hp2im')
  have hI_spec : ∀ m im : M, MemZ m w → PairInZ I m im →
      IsMemHomZ im v N ∧ ∀ x y : M, MemZ x v →
        (PairInZ im x y ↔ ∃ c : M, MemZ c Q ∧ PairInZ c m x ∧ PairInZ π c y) := by
    intro m im hmw him
    obtain ⟨im₀, him₀Hom, him₀Spec⟩ := hIm_ex m hmw
    obtain ⟨hgf, hspec⟩ := (hI_r m im).mp ((hI_pair m im).mp him).2
    have heq : im = im₀ := by
      apply ax_ext hM im im₀; intro p
      constructor
      · intro hp; obtain ⟨x, y, hxv, _, hq⟩ := hgf.2 p hp
        obtain ⟨q2, hq2, hq2'⟩ := (him₀Spec x y hxv).mpr ((hspec x y hxv).mp ⟨p, hq, hp⟩)
        exact kpair_uniq hM hq hq2 ▸ hq2'
      · intro hp; obtain ⟨x, y, hxv, _, hq⟩ := him₀Hom.1.2 p hp
        obtain ⟨q2, hq2, hq2'⟩ := (hspec x y hxv).mpr ((him₀Spec x y hxv).mp ⟨p, hq, hp⟩)
        exact kpair_uniq hM hq hq2 ▸ hq2'
    exact heq ▸ ⟨him₀Hom, him₀Spec⟩
  -- Build `jw : N → N` via `ax_graphJ`
  have hcomm_F := iterPath_comm_F hM hβ hjβ hs hv hIter hf₀ hFstep
  let jwF : SFormulaJ := exJ 20 (exJ 21 (exJ 22 (exJ 23 (exJ 24
    (memJ 20 2 ⊓ incl.onBoundedFormula (pairIn 3 20 21) ⊓ incl.onBoundedFormula (pairIn 4 20 22) ⊓
      memJ 23 5 ⊓ incl.onBoundedFormula (pairIn 21 23 24) ⊓
      incl.onBoundedFormula (pairIn 22 23 0) ⊓ incl.onBoundedFormula (pairIn 22 24 1))))))
  have hStepJw : StepSafeJ jwF :=
    bandJ_exJ (bandJ_exJ (bandJ_exJ (bandJ_exJ (bandJ_exJ (bandJ_inf (bandJ_inf (bandJ_inf
      (bandJ_inf (bandJ_inf (bandJ_inf
        (bandJ_memJ (Or.inl (by omega)) (Or.inl (by omega)))
        (bandJ_of_band (band_pairIn (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega)))))
        (bandJ_of_band (band_pairIn (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega)))))
        (bandJ_memJ (Or.inl (by omega)) (Or.inl (by omega))))
        (bandJ_of_band (band_pairIn (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega)))))
        (bandJ_of_band (band_pairIn (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega)))))
        (bandJ_of_band (band_pairIn (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega)))))))))
  let envJw : ℕ → M := Function.update (Function.update (Function.update
    (Function.update (fun _ => w) 2 w) 3 F) 4 I) 5 v
  have hjw_r : ∀ y z : M, Formula.Realize jwF (Function.update (Function.update envJw 0 y) 1 z) ↔
      ∃ m fm im x fx : M, MemZ m w ∧ PairInZ F m fm ∧ PairInZ I m im ∧ MemZ x v ∧
        PairInZ fm x fx ∧ PairInZ im x y ∧ PairInZ im fx z := fun y z => by
    simp only [jwF, realize_exJ, Formula.realize_inf, realize_memJ, realize_onBoundedFormula_formula,
      r_pairIn (f := 3) (a := 20) (b := 21) _ (by omega)
        ⟨by omega, by omega, by omega, by omega⟩ ⟨by omega, by omega, by omega⟩,
      r_pairIn (f := 4) (a := 20) (b := 22) _ (by omega)
        ⟨by omega, by omega, by omega, by omega⟩ ⟨by omega, by omega, by omega⟩,
      r_pairIn (f := 21) (a := 23) (b := 24) _ (by omega)
        ⟨by omega, by omega, by omega, by omega⟩ ⟨by omega, by omega, by omega⟩,
      r_pairIn (f := 22) (a := 23) (b := 0) _ (by omega)
        ⟨by omega, by omega, by omega, by omega⟩ ⟨by omega, by omega, by omega⟩,
      r_pairIn (f := 22) (a := 24) (b := 1) _ (by omega)
        ⟨by omega, by omega, by omega, by omega⟩ ⟨by omega, by omega, by omega⟩, envJw]
    simp [and_assoc]
  have hjw_fun : ∀ y : M, MemZ y N →
      ∃ z : M, (MemZ z N ∧ ∃ m fm im x fx : M, MemZ m w ∧ PairInZ F m fm ∧ PairInZ I m im ∧ MemZ x v ∧
        PairInZ fm x fx ∧ PairInZ im x y ∧ PairInZ im fx z) ∧
      ∀ z' : M, (∃ m fm im x fx : M, MemZ m w ∧ PairInZ F m fm ∧ PairInZ I m im ∧ MemZ x v ∧
        PairInZ fm x fx ∧ PairInZ im x y ∧ PairInZ im fx z') → z' = z := by
    intro y hyN
    obtain ⟨c, hcQ, hπcy⟩ := (hNspec y).mp hyN
    obtain ⟨m, x, hmw, hxv, hspec⟩ := (hQ_cls c).mp hcQ
    obtain ⟨q, hq⟩ := exists_kpair hM m x
    have hcm : PairInZ c m x := ⟨q, hq, (hspec q).mpr ⟨m, x, hmw, hxv, hq,
      m, x, hmw, Or.inr rfl, Or.inr rfl, iterPath_refl hM hw hmw, iterPath_refl hM hw hmw⟩⟩
    obtain ⟨im₀, him₀Hom, him₀Spec⟩ := hIm_ex m hmw
    have hIm₀ : PairInZ I m im₀ := (hI_pair m im₀).mpr ⟨hmw, (hI_r m im₀).mpr ⟨him₀Hom.1, him₀Spec⟩⟩
    have himx : PairInZ im₀ x y := (him₀Spec x y hxv).mpr ⟨c, hcQ, hcm, hπcy⟩
    obtain ⟨fm, hfm, hfmHom⟩ := hFhom.1 m hmw
    obtain ⟨fx, hfxv, hxfx⟩ := hfmHom.1.1.1 x hxv
    obtain ⟨z, hzN, himfx⟩ := him₀Hom.1.1.1 fx hfxv
    refine ⟨z, ⟨hzN, m, fm, im₀, x, fx, hmw, hfm, hIm₀, hxv, hxfx, himx, himfx⟩, ?_⟩
    rintro z' ⟨m', fm', im', x', fx', hm'w, hfm', hIm', hx'v, hx'fx', him'x', him'fx'⟩
    obtain ⟨him'Hom, him'Spec⟩ := hI_spec m' im' hm'w hIm'
    obtain ⟨c', hc'Q, hc'm', hπc'y⟩ := (him'Spec x' y hx'v).mp him'x'
    have hcc' : c = c' := (hπHom c c' y y hcQ hc'Q hπcy hπc'y).2.mpr rfl
    have hsimx : SimRelZ w F m x m' x' := (hQ_pair_eq c c' m x m' x' hcQ hc'Q hcm hc'm').mp hcc'
    obtain ⟨k, hkw, hmk, hm'k⟩ := max_omega hM hw hmw hm'w
    obtain ⟨u, huv, hmu⟩ := iterPath_ex hM hw hFhom hmw hkw hmk hxv
    obtain ⟨u', _, hm'u'⟩ := iterPath_ex hM hw hFhom hm'w hkw hm'k hx'v
    have huu' : u = u' := (simRel_iff_of_path hM hw hFhom hxv hx'v hkw hmk hm'k hmu hm'u').mp hsimx
    have hfx'v : MemZ fx' v := by
      obtain ⟨g, hg, ghom⟩ := hFhom.1 m' hm'w
      rw [hFhom.2 m' g fm' hm'w hg hfm'] at ghom
      obtain ⟨p, hp, hp'⟩ := hx'fx'; obtain ⟨_, _, _, hv', hp2⟩ := ghom.1.2 p hp'
      rwa [(kpair_inj hM hp hp2).2]
    obtain ⟨fk, hfk, hfkhom⟩ := hFhom.1 k hkw
    obtain ⟨w1, _, hmw1⟩ := iterPath_ex hM hw hFhom hmw hkw hmk hfxv
    obtain ⟨w2, _, hm'w2⟩ := iterPath_ex hM hw hFhom hm'w hkw hm'k hfx'v
    have hfw1 : PairInZ fk u w1 := hcomm_F m k fm fk x u fx w1 hmw hkw hxv hfm hfk hmu hxfx hmw1
    have hfw2 : PairInZ fk u w2 := hcomm_F m' k fm' fk x' u fx' w2 hm'w hkw hx'v hfm' hfk (huu' ▸ hm'u') hx'fx' hm'w2
    have hw12 : w1 = w2 := hfkhom.1.1.2 u w1 w2 huv hfw1 hfw2
    have hsimfx : SimRelZ w F m fx m' fx' :=
      (simRel_iff_of_path hM hw hFhom hfxv hfx'v hkw hmk hm'k hmw1 hm'w2).mpr hw12
    obtain ⟨cz, hczQ, hczm, hπcz⟩ := (him₀Spec fx z hfxv).mp himfx
    obtain ⟨cz', hcz'Q, hcz'm', hπcz'⟩ := (him'Spec fx' z' hfx'v).mp him'fx'
    have hczEq : cz' = cz := (hQ_pair_eq cz' cz m' fx' m fx hcz'Q hczQ hcz'm' hczm).mpr (simRel_symm hsimfx)
    exact hπGraph.1.2 cz z' z hczQ (hczEq ▸ hπcz') hπcz
  obtain ⟨jw, hjw_mem, hjw_pair⟩ := ax_graphJ hM jwF hStepJw N envJw (fun y hyN => by
    obtain ⟨z, ⟨_, hwit⟩, huniq⟩ := hjw_fun y hyN
    exact ⟨z, (hjw_r y z).mpr hwit, fun z' hz' => huniq z' ((hjw_r y z').mp hz')⟩)
  -- Assemble all 7 clauses of `IsOmegaIterateZ w F v N I jw`
  refine ⟨N, I, jw, hNtrans, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro m hmw
    obtain ⟨im, himHom, himSpec⟩ := hIm_ex m hmw
    exact ⟨im, (hI_pair m im).mpr ⟨hmw, (hI_r m im).mpr ⟨himHom.1, himSpec⟩⟩, himHom⟩
  · intro m i₁ i₂ hmw h1 h2
    obtain ⟨h1Hom, h1Spec⟩ := hI_spec m i₁ hmw h1
    obtain ⟨h2Hom, h2Spec⟩ := hI_spec m i₂ hmw h2
    apply ax_ext hM i₁ i₂; intro p
    constructor
    · intro hp; obtain ⟨x, y, hxv, _, hq⟩ := h1Hom.1.2 p hp
      obtain ⟨q2, hq2, hq2'⟩ := (h2Spec x y hxv).mpr ((h1Spec x y hxv).mp ⟨p, hq, hp⟩)
      exact kpair_uniq hM hq hq2 ▸ hq2'
    · intro hp; obtain ⟨x, y, hxv, _, hq⟩ := h2Hom.1.2 p hp
      obtain ⟨q2, hq2, hq2'⟩ := (h1Spec x y hxv).mpr ((h2Spec x y hxv).mp ⟨p, hq, hp⟩)
      exact kpair_uniq hM hq hq2 ▸ hq2'
  · intro y hyN
    obtain ⟨c, hcQ, hπcy⟩ := (hNspec y).mp hyN
    obtain ⟨m, x, hmw, hxv, hspec⟩ := (hQ_cls c).mp hcQ
    obtain ⟨q, hq⟩ := exists_kpair hM m x
    have hcm : PairInZ c m x := ⟨q, hq, (hspec q).mpr ⟨m, x, hmw, hxv, hq,
      m, x, hmw, Or.inr rfl, Or.inr rfl, iterPath_refl hM hw hmw, iterPath_refl hM hw hmw⟩⟩
    obtain ⟨im, himHom, himSpec⟩ := hIm_ex m hmw
    exact ⟨m, im, x, hmw, (hI_pair m im).mpr ⟨hmw, (hI_r m im).mpr ⟨himHom.1, himSpec⟩⟩, hxv,
      (himSpec x y hxv).mpr ⟨c, hcQ, hcm, hπcy⟩⟩
  · intro m sm fm im ism x fx y hmw hsm hfm him hism hxv hxfx himxy
    have hsmw : MemZ sm w := by obtain ⟨s', hs', hs'w⟩ := hw.1.2 m hmw; exact succ_uniq hM hsm hs' ▸ hs'w
    obtain ⟨_, himSpec⟩ := hI_spec m im hmw him
    obtain ⟨_, hismSpec⟩ := hI_spec sm ism hsmw hism
    obtain ⟨c, hcQ, hcmx, hπcy⟩ := (himSpec x y hxv).mp himxy
    have hfxv : MemZ fx v := by
      obtain ⟨g, hg, ghom⟩ := hFhom.1 m hmw; rw [hFhom.2 m g fm hmw hg hfm] at ghom
      obtain ⟨p, hp, hp'⟩ := hxfx; obtain ⟨_, _, _, hv', hp2⟩ := ghom.1.2 p hp'
      rwa [(kpair_inj hM hp hp2).2]
    obtain ⟨c', hc'Q, hc'sm⟩ := hQ_ex_cls sm fx hsmw hfxv
    have hcc' : c' = c := (hQ_pair_eq c' c sm fx m x hc'Q hcQ hc'sm hcmx).mpr
      ⟨sm, fx, hsmw, Or.inr rfl, Or.inl ((hsm m).mpr (Or.inr rfl)),
        iterPath_refl hM hw hsmw, iterPath_step_right hM hw hFhom (iterPath_refl hM hw hmw) hsm hfm hxfx⟩
    exact (hismSpec fx y hfxv).mpr ⟨c', hc'Q, hc'sm, hcc' ▸ hπcy⟩
  · refine ⟨⟨⟨fun y hyN => ?_, fun y z₁ z₂ hyN h1 h2 => ?_⟩, fun p hp => ?_⟩,
      fun y₁ y₂ z₁ z₂ hy₁ hy₂ h1 h2 => ?_⟩
    · obtain ⟨z, ⟨hzN, hwit⟩, _⟩ := hjw_fun y hyN
      exact ⟨z, hzN, (hjw_pair y z).mpr ⟨hyN, (hjw_r y z).mpr hwit⟩⟩
    · obtain ⟨z, _, huniq⟩ := hjw_fun y hyN
      exact (huniq z₁ ((hjw_r y z₁).mp ((hjw_pair y z₁).mp h1).2)).trans
        (huniq z₂ ((hjw_r y z₂).mp ((hjw_pair y z₂).mp h2).2)).symm
    · obtain ⟨y, z, hyN, hq, hrz⟩ := (hjw_mem p).mp hp
      obtain ⟨z₀, ⟨hz₀N, _⟩, huniq⟩ := hjw_fun y hyN
      exact ⟨y, z, hyN, (huniq z ((hjw_r y z).mp hrz)) ▸ hz₀N, hq⟩
    · obtain ⟨m₁, fm₁, im₁, x₁, fx₁, hm₁, hfm₁, hIm₁, hx₁, hxfx₁, himx₁, himfx₁⟩ :=
        (hjw_r y₁ z₁).mp ((hjw_pair y₁ z₁).mp h1).2
      obtain ⟨m₂, fm₂, im₂, x₂, fx₂, hm₂, hfm₂, hIm₂, hx₂, hxfx₂, himx₂, himfx₂⟩ :=
        (hjw_r y₂ z₂).mp ((hjw_pair y₂ z₂).mp h2).2
      obtain ⟨k, hkw, hm₁k, hm₂k⟩ := max_omega hM hw hm₁ hm₂
      obtain ⟨fk, hfk, hfkhom⟩ := hFhom.1 k hkw
      obtain ⟨ik, hikHom, hikSpec⟩ := hIm_ex k hkw
      obtain ⟨u₁, hu₁v, hmu₁⟩ := iterPath_ex hM hw hFhom hm₁ hkw hm₁k hx₁
      obtain ⟨u₂, hu₂v, hmu₂⟩ := iterPath_ex hM hw hFhom hm₂ hkw hm₂k hx₂
      obtain ⟨fu₁, hfu₁v, hufu₁⟩ := hfkhom.1.1.1 u₁ hu₁v
      obtain ⟨fu₂, hfu₂v, hufu₂⟩ := hfkhom.1.1.1 u₂ hu₂v
      -- Show `ik(u₁) = y₁`, `ik(u₂) = y₂`, `ik(fu₁) = z₁`, `ik(fu₂) = z₂`
      have hfx₁v : MemZ fx₁ v := by
        obtain ⟨g, hg, ghom⟩ := hFhom.1 m₁ hm₁; rw [hFhom.2 m₁ g fm₁ hm₁ hg hfm₁] at ghom
        obtain ⟨p, hp, hp'⟩ := hxfx₁; obtain ⟨_, _, _, hv', hp2⟩ := ghom.1.2 p hp'; rwa [(kpair_inj hM hp hp2).2]
      have hfx₂v : MemZ fx₂ v := by
        obtain ⟨g, hg, ghom⟩ := hFhom.1 m₂ hm₂; rw [hFhom.2 m₂ g fm₂ hm₂ hg hfm₂] at ghom
        obtain ⟨p, hp, hp'⟩ := hxfx₂; obtain ⟨_, _, _, hv', hp2⟩ := ghom.1.2 p hp'; rwa [(kpair_inj hM hp hp2).2]
      obtain ⟨w₁, _, hmw₁⟩ := iterPath_ex hM hw hFhom hm₁ hkw hm₁k hfx₁v
      obtain ⟨w₂, _, hmw₂⟩ := iterPath_ex hM hw hFhom hm₂ hkw hm₂k hfx₂v
      have hw₁eq : w₁ = fu₁ := hfkhom.1.1.2 u₁ w₁ fu₁ hu₁v (hcomm_F m₁ k fm₁ fk x₁ u₁ fx₁ w₁ hm₁ hkw hx₁ hfm₁ hfk hmu₁ hxfx₁ hmw₁) hufu₁
      have hw₂eq : w₂ = fu₂ := hfkhom.1.1.2 u₂ w₂ fu₂ hu₂v (hcomm_F m₂ k fm₂ fk x₂ u₂ fx₂ w₂ hm₂ hkw hx₂ hfm₂ hfk hmu₂ hxfx₂ hmw₂) hufu₂
      have hlift_i : ∀ {m im a b u : M}, MemZ m w → PairInZ I m im → MemZ a v →
          PairInZ im a b → (MemZ m k ∨ m = k) → IsIterPathZ w F m k a u → PairInZ ik u b := by
        intro m im a b u hmw hIm hav himab hmk hmu
        obtain ⟨_, himSpec⟩ := hI_spec m im hmw hIm
        obtain ⟨c, hcQ, hcma, hπcb⟩ := (himSpec a b hav).mp himab
        have huv : MemZ u v := iterPath_mem_v hM hw hFhom hav hmu
        obtain ⟨c', hc'Q, hc'ku⟩ := hQ_ex_cls k u hkw huv
        have hcc' : c' = c := (hQ_pair_eq c' c k u m a hc'Q hcQ hc'ku hcma).mpr
          ⟨k, u, hkw, Or.inr rfl, hmk, iterPath_refl hM hw hkw, hmu⟩
        exact (hikSpec u b huv).mpr ⟨c', hc'Q, hc'ku, hcc' ▸ hπcb⟩
      have hiku1 : PairInZ ik u₁ y₁ := hlift_i hm₁ hIm₁ hx₁ himx₁ hm₁k hmu₁
      have hiku2 : PairInZ ik u₂ y₂ := hlift_i hm₂ hIm₂ hx₂ himx₂ hm₂k hmu₂
      have hikfu1 : PairInZ ik fu₁ z₁ := hlift_i hm₁ hIm₁ hfx₁v himfx₁ hm₁k (hw₁eq ▸ hmw₁)
      have hikfu2 : PairInZ ik fu₂ z₂ := hlift_i hm₂ hIm₂ hfx₂v himfx₂ hm₂k (hw₂eq ▸ hmw₂)
      have h1_u := hikHom.2 u₁ u₂ y₁ y₂ hu₁v hu₂v hiku1 hiku2
      have h2_f := hfkhom.2 u₁ u₂ fu₁ fu₂ hu₁v hu₂v hufu₁ hufu₂
      have h3_z := hikHom.2 fu₁ fu₂ z₁ z₂ hfu₁v hfu₂v hikfu1 hikfu2
      exact ⟨h1_u.1.symm.trans (h2_f.1.trans h3_z.1), h1_u.2.symm.trans (h2_f.2.trans h3_z.2)⟩
  · intro m fm im x fx y z hmw hfm hIm hxv hxfx himxy himfxz
    have hyN : MemZ y N := by
      obtain ⟨himHom, _⟩ := hI_spec m im hmw hIm
      obtain ⟨p, hp, hp'⟩ := himxy; obtain ⟨_, _, _, hyN', hp2⟩ := himHom.1.2 p hp'
      rwa [(kpair_inj hM hp hp2).2]
    exact (hjw_pair y z).mpr ⟨hyN, (hjw_r y z).mpr ⟨m, fm, im, x, fx, hmw, hfm, hIm, hxv, hxfx, himxy, himfxz⟩⟩

private lemma iterPath_omegaIterate {w H v N I jw m n im in_map x y z : M}
    (hw : IsOmegaZ w) (hH : IsHomSys w H v) (hOm : IsOmegaIterateZ w H v N I jw)
    (hxv : MemZ x v) (hp : IsIterPathZ w H m n x y)
    (him : PairInZ I m im) (hin : PairInZ I n in_map) (hxz : PairInZ im x z) :
    PairInZ in_map y z := by
  let pF : SFormulaJ := allJ 20 (allJ 21
    ((incl.onBoundedFormula (isIterPathF 1 2 3 0 4 20) ⊓ incl.onBoundedFormula (pairIn 5 0 21)) ⟹
      incl.onBoundedFormula (pairIn 21 20 6)))
  have hSafe : SafeJ pF :=
    bandJ_allJ (bandJ_allJ (bandJ_imp (bandJ_inf
      (bandJ_of_band (band_isIterPathF (Or.inl (by omega)) (Or.inl (by omega))
        (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega))))
      (bandJ_of_band (band_pairIn (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega)))))
      (bandJ_of_band (band_pairIn (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega))))))
  let env : ℕ → M := Function.update (Function.update (Function.update (Function.update
    (Function.update (Function.update (fun _ => w) 1 w) 2 H) 3 m) 4 x) 5 I) 6 z
  have hr : ∀ k : M, Formula.Realize pF (Function.update env 0 k) ↔
      ∀ y' ik : M, IsIterPathZ w H m k x y' → PairInZ I k ik → PairInZ ik y' z := fun k => by
    simp only [pF, realize_allJ, Formula.realize_imp, Formula.realize_inf, realize_onBoundedFormula_formula,
      r_isIterPathF (w := 1) (H := 2) (m := 3) (n := 0) (x := 4) (y := 20) _
        (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega))
        (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega)),
      r_pairIn (f := 5) (a := 0) (b := 21) _ (by omega)
        ⟨by omega, by omega, by omega, by omega⟩ ⟨by omega, by omega, by omega⟩,
      r_pairIn (f := 21) (a := 20) (b := 6) _ (by omega)
        ⟨by omega, by omega, by omega, by omega⟩ ⟨by omega, by omega, by omega⟩, env]
    simp [and_imp]
  refine (hr n).mp (omega_indJ hM hw pF hSafe env ?_ ?_ n hp.2.1) y in_map hp hin
  · intro e he
    refine (hr e).mpr fun y' ie hy' hie => ?_
    have hme : m = e := by rcases hy'.2.2.1 with h | h; exact absurd h (he m); exact h
    subst hme
    rw [iterPath_uniq hM hw hH hxv hy' (iterPath_refl hM hw hy'.1), hOm.2.2.1 m ie im hy'.1 hie him]
    exact hxz
  · intro k sk hkw hsk ih
    refine (hr sk).mpr fun y' isk hy' hisk => ?_
    rcases hy'.2.2.1 with hmk | rfl
    · obtain ⟨b, hbv, hpb⟩ := iterPath_ex hM hw hH hy'.1 hkw ((hsk m).mp hmk) hxv
      obtain ⟨ik, hik, _⟩ := hOm.2.1 k hkw
      have hikbz : PairInZ ik b z := (hr k).mp ih b ik hpb hik
      obtain ⟨hk, hhk, hkhom⟩ := hH.1 k hkw
      obtain ⟨c, _, hbc⟩ := hkhom.1.1.1 b hbv
      have hy'c : y' = c := iterPath_uniq hM hw hH hxv hy' (iterPath_step_right hM hw hH hpb hsk hhk hbc)
      exact hy'c ▸ hOm.2.2.2.2.1 k sk hk ik isk b c z hkw hsk hhk hik hisk hbv hbc hikbz
    · rw [iterPath_uniq hM hw hH hxv hy' (iterPath_refl hM hw hy'.1), hOm.2.2.1 m isk im hy'.1 hisk him]
      exact hxz

private lemma omegaIterate_uniq {w H v N₁ I₁ jw₁ N₂ I₂ jw₂ : M}
    (hw : IsOmegaZ w) (hH : IsHomSys w H v)
    (h1 : IsOmegaIterateZ w H v N₁ I₁ jw₁) (h2 : IsOmegaIterateZ w H v N₂ I₂ jw₂) :
    N₁ = N₂ ∧ jw₁ = jw₂ ∧ ∀ m i₁ i₂ : M, MemZ m w → PairInZ I₁ m i₁ → PairInZ I₂ m i₂ → i₁ = i₂ := by
  have hrel_hom : ∀ m₁ m₂ i₁a i₁b i₂a i₂b x₁ x₂ y₁ y₂ z₁ z₂ : M,
      MemZ m₁ w → MemZ m₂ w → MemZ x₁ v → MemZ x₂ v →
      PairInZ I₁ m₁ i₁a → PairInZ I₁ m₂ i₁b → PairInZ I₂ m₁ i₂a → PairInZ I₂ m₂ i₂b →
      PairInZ i₁a x₁ y₁ → PairInZ i₁b x₂ y₂ → PairInZ i₂a x₁ z₁ → PairInZ i₂b x₂ z₂ →
      (MemZ y₁ y₂ ↔ MemZ z₁ z₂) ∧ (y₁ = y₂ ↔ z₁ = z₂) := by
    intro m₁ m₂ i₁a i₁b i₂a i₂b x₁ x₂ y₁ y₂ z₁ z₂ hm₁ hm₂ hx₁ hx₂ hi1a hi1b hi2a hi2b h1x h2x h1z h2z
    obtain ⟨k, hkw, hm1k, hm2k⟩ := max_omega hM hw hm₁ hm₂
    obtain ⟨u₁, hu₁v, hmu₁⟩ := iterPath_ex hM hw hH hm₁ hkw hm1k hx₁
    obtain ⟨u₂, hu₂v, hmu₂⟩ := iterPath_ex hM hw hH hm₂ hkw hm2k hx₂
    obtain ⟨ik₁, hik₁, hik₁Hom⟩ := h1.2.1 k hkw
    obtain ⟨ik₂, hik₂, hik₂Hom⟩ := h2.2.1 k hkw
    have hy1 := iterPath_omegaIterate hM hw hH h1 hx₁ hmu₁ hi1a hik₁ h1x
    have hy2 := iterPath_omegaIterate hM hw hH h1 hx₂ hmu₂ hi1b hik₁ h2x
    have hz1 := iterPath_omegaIterate hM hw hH h2 hx₁ hmu₁ hi2a hik₂ h1z
    have hz2 := iterPath_omegaIterate hM hw hH h2 hx₂ hmu₂ hi2b hik₂ h2z
    have ha := hik₁Hom.2 u₁ u₂ y₁ y₂ hu₁v hu₂v hy1 hy2
    have hb := hik₂Hom.2 u₁ u₂ z₁ z₂ hu₁v hu₂v hz1 hz2
    exact ⟨ha.1.symm.trans hb.1, ha.2.symm.trans hb.2⟩
  have hfix : ∀ y₁ : M, MemZ y₁ N₁ → ∀ m i₁ i₂ x y₂ : M, MemZ m w → MemZ x v →
      PairInZ I₁ m i₁ → PairInZ I₂ m i₂ → PairInZ i₁ x y₁ → PairInZ i₂ x y₂ → y₁ = y₂ := by
    let badF : SFormulaJ := exJ 20 (exJ 21 (exJ 22 (exJ 23 (exJ 24
      (memJ 20 1 ⊓ memJ 23 2 ⊓ incl.onBoundedFormula (pairIn 3 20 21) ⊓
        incl.onBoundedFormula (pairIn 4 20 22) ⊓ incl.onBoundedFormula (pairIn 21 23 0) ⊓
        incl.onBoundedFormula (pairIn 22 23 24) ⊓ ∼(eqJ 0 24))))))
    have hSafe : SafeJ badF :=
      bandJ_exJ (bandJ_exJ (bandJ_exJ (bandJ_exJ (bandJ_exJ (bandJ_inf (bandJ_inf (bandJ_inf
        (bandJ_inf (bandJ_inf (bandJ_inf
          (bandJ_memJ (Or.inl (by omega)) (Or.inl (by omega)))
          (bandJ_memJ (Or.inl (by omega)) (Or.inl (by omega))))
          (bandJ_of_band (band_pairIn (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega)))))
          (bandJ_of_band (band_pairIn (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega)))))
          (bandJ_of_band (band_pairIn (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega)))))
          (bandJ_of_band (band_pairIn (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega)))))
          (bandJ_not (bandJ_eqJ (Or.inl (by omega)) (Or.inl (by omega)))))))))
    let env : ℕ → M := Function.update (Function.update (Function.update
      (Function.update (fun _ => w) 1 w) 2 v) 3 I₁) 4 I₂
    obtain ⟨D, hD⟩ := ax_sepJ hM badF 0 (by omega) hSafe N₁ env
    have hDspec : ∀ y₁ : M, MemZ y₁ D ↔ MemZ y₁ N₁ ∧
        ∃ m i₁ i₂ x y₂ : M, MemZ m w ∧ MemZ x v ∧ PairInZ I₁ m i₁ ∧ PairInZ I₂ m i₂ ∧
          PairInZ i₁ x y₁ ∧ PairInZ i₂ x y₂ ∧ y₁ ≠ y₂ := fun y₁ => by
      rw [hD y₁]; refine and_congr_right fun _ => ?_
      simp [badF, realize_exJ, Formula.realize_inf, Formula.realize_not, realize_memJ, realize_eqJ,
        realize_onBoundedFormula_formula,
        r_pairIn (f := 3) (a := 20) (b := 21) _ (by omega)
          ⟨by omega, by omega, by omega, by omega⟩ ⟨by omega, by omega, by omega⟩,
        r_pairIn (f := 4) (a := 20) (b := 22) _ (by omega)
          ⟨by omega, by omega, by omega, by omega⟩ ⟨by omega, by omega, by omega⟩,
        r_pairIn (f := 21) (a := 23) (b := 0) _ (by omega)
          ⟨by omega, by omega, by omega, by omega⟩ ⟨by omega, by omega, by omega⟩,
        r_pairIn (f := 22) (a := 23) (b := 24) _ (by omega)
          ⟨by omega, by omega, by omega, by omega⟩ ⟨by omega, by omega, by omega⟩, env, and_assoc]
    intro y₁₀ hy₁₀ m₀ i₁₀ i₂₀ x₀ y₂₀ hm₀ hx₀ hi1₀ hi2₀ h1₀ h2₀
    by_contra hne₀
    obtain ⟨y₁, hy₁D, hmin⟩ := ax_found hM D ⟨y₁₀, (hDspec y₁₀).mpr ⟨hy₁₀, m₀, i₁₀, i₂₀, x₀, y₂₀, hm₀, hx₀, hi1₀, hi2₀, h1₀, h2₀, hne₀⟩⟩
    obtain ⟨hy₁N₁, m, i₁, i₂, x, y₂, hmw, hxv, hi1, hi2, h1x, h2x, hne⟩ := (hDspec y₁).mp hy₁D
    have hy₂N₂ : MemZ y₂ N₂ := by
      obtain ⟨g, hg, ghom⟩ := h2.2.1 m hmw; rw [h2.2.2.1 m g i₂ hmw hg hi2] at ghom
      obtain ⟨p, hp, hp'⟩ := h2x; obtain ⟨_, _, _, hy2', hp2⟩ := ghom.1.2 p hp'; rwa [(kpair_inj hM hp hp2).2]
    refine hne (ax_ext hM y₁ y₂ fun z => ⟨fun hzy1 => ?_, fun hzy2 => ?_⟩)
    · have hzN₁ : MemZ z N₁ := h1.1 y₁ hy₁N₁ z hzy1
      obtain ⟨n, in1, a, hnw, hin1, hav, ha1⟩ := h1.2.2.2.1 z hzN₁
      obtain ⟨in2, hin2, in2Hom⟩ := h2.2.1 n hnw
      obtain ⟨z', _, ha2⟩ := in2Hom.1.1.1 a hav
      have hzz' : z = z' := by
        by_contra hzne
        exact hmin z hzy1 ((hDspec z).mpr ⟨hzN₁, n, in1, in2, a, z', hnw, hav, hin1, hin2, ha1, ha2, hzne⟩)
      exact hzz' ▸ (hrel_hom n m in1 i₁ in2 i₂ a x z y₁ z' y₂ hnw hmw hav hxv hin1 hi1 hin2 hi2 ha1 h1x ha2 h2x).1.mp hzy1
    · have hzN₂ : MemZ z N₂ := h2.1 y₂ hy₂N₂ z hzy2
      obtain ⟨n, in2, a, hnw, hin2, hav, ha2⟩ := h2.2.2.2.1 z hzN₂
      obtain ⟨in1, hin1, in1Hom⟩ := h1.2.1 n hnw
      obtain ⟨z', hz'N₁, ha1⟩ := in1Hom.1.1.1 a hav
      have hz'y1 : MemZ z' y₁ :=
        (hrel_hom n m in1 i₁ in2 i₂ a x z' y₁ z y₂ hnw hmw hav hxv hin1 hi1 hin2 hi2 ha1 h1x ha2 h2x).1.mpr hzy2
      have hz'z : z' = z := by
        by_contra hzne
        exact hmin z' hz'y1 ((hDspec z').mpr ⟨hz'N₁, n, in1, in2, a, z, hnw, hav, hin1, hin2, ha1, ha2, hzne⟩)
      exact hz'z ▸ hz'y1
  have hNeq : N₁ = N₂ := by
    apply ax_ext hM N₁ N₂; intro y
    constructor
    · intro hy1
      obtain ⟨m, i₁, x, hmw, hi1, hxv, h1x⟩ := h1.2.2.2.1 y hy1
      obtain ⟨i₂, hi2, i2Hom⟩ := h2.2.1 m hmw
      obtain ⟨y', hy'2, h2x⟩ := i2Hom.1.1.1 x hxv
      rwa [hfix y hy1 m i₁ i₂ x y' hmw hxv hi1 hi2 h1x h2x]
    · intro hy2
      obtain ⟨m, i₂, x, hmw, hi2, hxv, h2x⟩ := h2.2.2.2.1 y hy2
      obtain ⟨i₁, hi1, i1Hom⟩ := h1.2.1 m hmw
      obtain ⟨y', hy'1, h1x⟩ := i1Hom.1.1.1 x hxv
      rwa [← hfix y' hy'1 m i₁ i₂ x y hmw hxv hi1 hi2 h1x h2x]
  have hIeq : ∀ m i₁ i₂ : M, MemZ m w → PairInZ I₁ m i₁ → PairInZ I₂ m i₂ → i₁ = i₂ := by
    intro m i₁ i₂ hmw hi1 hi2
    obtain ⟨g1, hg1, g1Hom⟩ := h1.2.1 m hmw; rw [h1.2.2.1 m g1 i₁ hmw hg1 hi1] at g1Hom
    obtain ⟨g2, hg2, g2Hom⟩ := h2.2.1 m hmw; rw [h2.2.2.1 m g2 i₂ hmw hg2 hi2] at g2Hom
    apply ax_ext hM i₁ i₂; intro p
    constructor
    · intro hp1
      obtain ⟨x, y, hxv, hy1, hp⟩ := g1Hom.1.2 p hp1
      obtain ⟨y', _, p2, hp2, hp2i2⟩ := g2Hom.1.1.1 x hxv
      have hyy' : y = y' := hfix y hy1 m i₁ i₂ x y' hmw hxv hi1 hi2 ⟨p, hp, hp1⟩ ⟨p2, hp2, hp2i2⟩
      exact kpair_uniq hM hp (hyy' ▸ hp2) ▸ hp2i2
    · intro hp2
      obtain ⟨x, y, hxv, hy2, hp⟩ := g2Hom.1.2 p hp2
      obtain ⟨y', hy'1, p1, hp1, hp1i1⟩ := g1Hom.1.1.1 x hxv
      have hy'y : y' = y := hfix y' hy'1 m i₁ i₂ x y hmw hxv hi1 hi2 ⟨p1, hp1, hp1i1⟩ ⟨p, hp, hp2⟩
      exact kpair_uniq hM hp (hy'y ▸ hp1) ▸ hp1i1
  refine ⟨hNeq, ?_, hIeq⟩
  apply ax_ext hM jw₁ jw₂; intro p
  constructor
  · intro hp1
    obtain ⟨y, z, hy1, _, hp⟩ := h1.2.2.2.2.2.1.1.2 p hp1
    obtain ⟨m, i₁, x, hmw, hi1, hxv, h1x⟩ := h1.2.2.2.1 y hy1
    obtain ⟨i₂, hi2, _⟩ := h2.2.1 m hmw
    have hi12 : i₁ = i₂ := hIeq m i₁ i₂ hmw hi1 hi2
    obtain ⟨hm, hhm, hmHom⟩ := hH.1 m hmw
    obtain ⟨fx, hfxv, hxfx⟩ := hmHom.1.1.1 x hxv
    obtain ⟨g1, hg1, g1Hom⟩ := h1.2.1 m hmw; rw [h1.2.2.1 m g1 i₁ hmw hg1 hi1] at g1Hom
    obtain ⟨z', _, h1fx⟩ := g1Hom.1.1.1 fx hfxv
    have hzz' : z = z' := h1.2.2.2.2.2.1.1.1.2 y z z' hy1 ⟨p, hp, hp1⟩
      (h1.2.2.2.2.2.2 m hm i₁ x fx y z' hmw hhm hi1 hxv hxfx h1x h1fx)
    have h2jw : PairInZ jw₂ y z := hzz' ▸ h2.2.2.2.2.2.2 m hm i₂ x fx y z' hmw hhm hi2 hxv hxfx (hi12 ▸ h1x) (hi12 ▸ h1fx)
    obtain ⟨p2, hp2, hp2jw⟩ := h2jw
    exact kpair_uniq hM hp hp2 ▸ hp2jw
  · intro hp2
    obtain ⟨y, z, hy2, _, hp⟩ := h2.2.2.2.2.2.1.1.2 p hp2
    obtain ⟨m, i₂, x, hmw, hi2, hxv, h2x⟩ := h2.2.2.2.1 y hy2
    obtain ⟨i₁, hi1, _⟩ := h1.2.1 m hmw
    have hi12 : i₁ = i₂ := hIeq m i₁ i₂ hmw hi1 hi2
    obtain ⟨hm, hhm, hmHom⟩ := hH.1 m hmw
    obtain ⟨fx, hfxv, hxfx⟩ := hmHom.1.1.1 x hxv
    obtain ⟨g2, hg2, g2Hom⟩ := h2.2.1 m hmw; rw [h2.2.2.1 m g2 i₂ hmw hg2 hi2] at g2Hom
    obtain ⟨z', _, h2fx⟩ := g2Hom.1.1.1 fx hfxv
    have hzz' : z = z' := h2.2.2.2.2.2.1.1.1.2 y z z' hy2 ⟨p, hp, hp2⟩
      (h2.2.2.2.2.2.2 m hm i₂ x fx y z' hmw hhm hi2 hxv hxfx h2x h2fx)
    have h1jw : PairInZ jw₁ y z := hzz' ▸ h1.2.2.2.2.2.2 m hm i₁ x fx y z' hmw hhm hi1 hxv hxfx (hi12.symm ▸ h2x) (hi12.symm ▸ h2fx)
    obtain ⟨p1, hp1, hp1jw⟩ := h1jw
    exact kpair_uniq hM hp hp1 ▸ hp1jw

end DirectLimit

/-! ### Part 4: `j`-invariance, `N_ω`-Berkeley stabilization, `(λ⁺)^{N_ω} < λ⁺`, and non-representability -/

section OmegaIterateStructure

variable {M : Type u} [setLangJ.Structure M]
local instance : ContinuumHypothesis.setLang.Structure M := incl.reduct M
variable (hM : M ⊨ reinhardtTheory)

include hM

private lemma omegaIterate_j_invariance {w β s v f₀ F N I jw : M}
    (hβ : IsLimOrdZ β) (hjβ : jApp β = β) (hs : IsVSeqZ s β) (hv : PairInZ s β v)
    (hIter : IsIterSeqZ w F f₀ v s β)
    (hf₀ : ∀ x : M, MemZ x v → PairInZ f₀ x (jApp x))
    (hFstep : ∀ n s_n fn fnext : M, MemZ n w → IsSuccZ s_n n →
      PairInZ F n fn → PairInZ F s_n fnext → fnext = jApp fn)
    (hOm : IsOmegaIterateZ w F v N I jw) :
    jApp N = N ∧ jApp jw = jw ∧
    ∀ m sm im ism : M, MemZ m w → IsSuccZ sm m → PairInZ I m im → PairInZ I sm ism → jApp im = ism := by
  have hw : IsOmegaZ w := hIter.1
  have ⟨hjw, _, hjv, hFhom, _⟩ := iterSeq_props hM hβ hjβ hs hv hIter hf₀ hFstep
  have hjF_iff : ∀ m sm y : M, MemZ m w → IsSuccZ sm m → (PairInZ (jApp F) m y ↔ PairInZ F sm y) := by
    intro m sm y hmw hsm
    have hsmw : MemZ sm w := by obtain ⟨s', hs', hs'w⟩ := hw.1.2 m hmw; exact succ_uniq hM hsm hs' ▸ hs'w
    obtain ⟨fm, hfm, _⟩ := hFhom.1 m hmw
    obtain ⟨fsm, hfsm, _⟩ := hFhom.1 sm hsmw
    have hu := j_pairIn_unique hM (fun z => ⟨fun hz => hFhom.2 m z fm hmw hz hfm, fun hz => hz ▸ hfm⟩)
    rw [j_fixes_omega hM hw m hmw] at hu
    rw [hu y, ← hFstep m sm fm fsm hmw hsm hfm hfsm]
    exact ⟨fun h => h ▸ hfsm, fun h => hFhom.2 sm y fsm hsmw h hfsm⟩
  have hjF_hom : IsHomSys w (jApp F) v := by
    refine ⟨fun m hmw => ?_, fun m h₁ h₂ hmw hp1 hp2 => ?_⟩
    · obtain ⟨sm, hsm, hsmw⟩ := hw.1.2 m hmw
      obtain ⟨fsm, hfsm, hfsmHom⟩ := hFhom.1 sm hsmw
      exact ⟨fsm, (hjF_iff m sm fsm hmw hsm).mpr hfsm, hfsmHom⟩
    · obtain ⟨sm, hsm, hsmw⟩ := hw.1.2 m hmw
      exact hFhom.2 sm h₁ h₂ hsmw ((hjF_iff m sm h₁ hmw hsm).mp hp1) ((hjF_iff m sm h₂ hmw hsm).mp hp2)
  -- Build shifted family `I_shift(m) = I(succ m)`
  let shF : SFormulaJ := exJ 20 (incl.onBoundedFormula (isSucc 20 0) ⊓ incl.onBoundedFormula (pairIn 2 20 1))
  have hStepSh : StepSafeJ shF :=
    bandJ_exJ (bandJ_inf (bandJ_of_band (band_isSucc (Or.inl (by omega)) (Or.inl (by omega))))
      (bandJ_of_band (band_pairIn (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega)))))
  let envSh : ℕ → M := Function.update (fun _ => I) 2 I
  have hsh_r : ∀ m im : M, Formula.Realize shF (Function.update (Function.update envSh 0 m) 1 im) ↔
      ∃ sm : M, IsSuccZ sm m ∧ PairInZ I sm im := fun m im => by
    simp [shF, realize_exJ, Formula.realize_inf, realize_onBoundedFormula_formula,
      r_isSucc (s := 20) (z := 0) _ (by omega) (by omega),
      r_pairIn (f := 2) (a := 20) (b := 1) _ (by omega)
        ⟨by omega, by omega, by omega, by omega⟩ ⟨by omega, by omega, by omega⟩, envSh]
  obtain ⟨I_sh, _, hIsh_pair⟩ := ax_graphJ hM shF hStepSh w envSh (fun m hmw => by
    obtain ⟨sm, hsm, hsmw⟩ := hw.1.2 m hmw
    obtain ⟨ism, hism, _⟩ := hOm.2.1 sm hsmw
    refine ⟨ism, (hsh_r m ism).mpr ⟨sm, hsm, hism⟩, fun im' him' => ?_⟩
    obtain ⟨sm', hsm', hism'⟩ := (hsh_r m im').mp him'
    exact hOm.2.2.1 sm im' ism hsmw (succ_uniq hM hsm' hsm ▸ hism') hism)
  have hIsh_iff : ∀ m sm im : M, MemZ m w → IsSuccZ sm m → (PairInZ I_sh m im ↔ PairInZ I sm im) := by
    intro m sm im hmw hsm
    rw [hIsh_pair m im, hsh_r m im]
    exact ⟨fun ⟨_, sm', hsm', hism'⟩ => succ_uniq hM hsm' hsm ▸ hism', fun h => ⟨hmw, sm, hsm, h⟩⟩
  have hOm_sh : IsOmegaIterateZ w (jApp F) v N I_sh jw := by
    refine ⟨hOm.1, ?_, ?_, ?_, ?_, hOm.2.2.2.2.2.1, ?_⟩
    · intro m hmw
      obtain ⟨sm, hsm, hsmw⟩ := hw.1.2 m hmw
      obtain ⟨ism, hism, hismHom⟩ := hOm.2.1 sm hsmw
      exact ⟨ism, (hIsh_iff m sm ism hmw hsm).mpr hism, hismHom⟩
    · intro m i₁ i₂ hmw h1 h2
      obtain ⟨sm, hsm, hsmw⟩ := hw.1.2 m hmw
      exact hOm.2.2.1 sm i₁ i₂ hsmw ((hIsh_iff m sm i₁ hmw hsm).mp h1) ((hIsh_iff m sm i₂ hmw hsm).mp h2)
    · intro y hyN
      obtain ⟨m, im, x, hmw, him, hxv, himxy⟩ := hOm.2.2.2.1 y hyN
      obtain ⟨sm, hsm, hsmw⟩ := hw.1.2 m hmw
      obtain ⟨fm, hfm, hfmHom⟩ := hFhom.1 m hmw
      obtain ⟨fx, hfxv, hxfx⟩ := hfmHom.1.1.1 x hxv
      obtain ⟨ism, hism, _⟩ := hOm.2.1 sm hsmw
      exact ⟨m, ism, fx, hmw, (hIsh_iff m sm ism hmw hsm).mpr hism, hfxv,
        hOm.2.2.2.2.1 m sm fm im ism x fx y hmw hsm hfm him hism hxv hxfx himxy⟩
    · intro m sm fm im ism x fx y hmw hsm hfm him hism hxv hxfx himxy
      have hsmw : MemZ sm w := by obtain ⟨s', hs', hs'w⟩ := hw.1.2 m hmw; exact succ_uniq hM hsm hs' ▸ hs'w
      obtain ⟨ssm, hssm, _⟩ := hw.1.2 sm hsmw
      exact hOm.2.2.2.2.1 sm ssm fm im ism x fx y hsmw hssm
        ((hjF_iff m sm fm hmw hsm).mp hfm) ((hIsh_iff m sm im hmw hsm).mp him)
        ((hIsh_iff sm ssm ism hsmw hssm).mp hism) hxv hxfx himxy
    · intro m fm im x fx y z hmw hfm him hxv hxfx himxy himfxz
      obtain ⟨sm, hsm, hsmw⟩ := hw.1.2 m hmw
      exact hOm.2.2.2.2.2.2 sm fm im x fx y z hsmw
        ((hjF_iff m sm fm hmw hsm).mp hfm) ((hIsh_iff m sm im hmw hsm).mp him) hxv hxfx himxy himfxz
  have hOm_j : IsOmegaIterateZ w (jApp F) v (jApp N) (jApp I) (jApp jw) := by
    simpa [hjw, hjv] using j_omegaIterate hM hOm
  obtain ⟨hNeq, hjweq, hIeq⟩ := omegaIterate_uniq hM hw hjF_hom hOm_j hOm_sh
  refine ⟨hNeq, hjweq, fun m sm im ism hmw hsm him hism => ?_⟩
  have hjI : PairInZ (jApp I) m (jApp im) := j_fixes_omega hM hw m hmw ▸ (j_pairIn hM I m im).mp him
  exact hIeq m (jApp im) ism hmw hjI ((hIsh_iff m sm ism hmw hsm).mpr hism)

private lemma inacc_limOrd {s β κ : M} (hs : IsVSeqZ s β) (hκβ : MemZ κ β) (hInacc : IsInaccessibleZ κ) :
    IsLimOrdZ κ := by
  obtain ⟨hκOrd, ⟨w, hw, hwκ⟩, hbound⟩ := hInacc
  refine ⟨hκOrd, ⟨w, hwκ⟩, fun α hακ => ?_⟩
  obtain ⟨sα, hsα⟩ := exists_succ hM α
  refine ⟨sα, hsα, ?_⟩
  rcases ord_succ_le_of_lt hM (ord_mem hκOrd hακ) hκOrd hακ hsα with hlt | heq
  · exact hlt
  · exfalso
    obtain ⟨e, he, hew⟩ := hw.1.1
    obtain ⟨se, hse, hsew⟩ := hw.1.2 e hew
    have hseκ : MemZ se κ := hκOrd.1 w hwκ se hsew
    have hseβ : MemZ se β := hs.1.1 κ hκβ se hseκ
    have ⟨_, a, ha, _, hs_d, _, _⟩ := hs
    obtain ⟨u, hseu⟩ := hs_d se ((ha se).mpr (Or.inl hseβ))
    have heu : MemZ e u := ord_mem_vat hM hs (Or.inl hseβ) hseu e ((hse e).mpr (Or.inr rfl))
    let cF : SFormulaJ := eqJ 1 2
    have hStepC : StepSafeJ cF := bandJ_eqJ (Or.inl (by omega)) (Or.inl (by omega))
    let envC : ℕ → M := Function.update (fun _ => α) 2 α
    obtain ⟨f, _, hf_pair⟩ := ax_graphJ hM cF hStepC u envC (fun x _ => ⟨α, by simp [cF, realize_eqJ, envC],
      fun y hy => by simpa [cF, realize_eqJ, envC] using hy⟩)
    have hfFun : IsFunZ f u κ :=
      ⟨fun x hxu => ⟨α, hακ, (hf_pair x α).mpr ⟨hxu, by simp [cF, realize_eqJ, envC]⟩⟩,
       fun x y₁ y₂ _ h1 h2 => by
         have e1 : y₁ = α := by simpa [cF, realize_eqJ, envC] using ((hf_pair x y₁).mp h1).2
         have e2 : y₂ = α := by simpa [cF, realize_eqJ, envC] using ((hf_pair x y₂).mp h2).2
         exact e1.trans e2.symm⟩
    obtain ⟨γ, hγκ, hγb⟩ := hbound se u f hseκ (vat_of_vseq hM hs (Or.inl hseβ) hseu) hfFun
    have hαγ : MemZ α γ := hγb e α heu ((hf_pair e α).mpr ⟨heu, by simp [cF, realize_eqJ, envC]⟩)
    rw [← heq] at hγκ
    rcases (hsα γ).mp hγκ with hγα | rfl
    · exact mem_asymm hM hαγ hγα
    · exact mem_irrefl hM γ hαγ

private lemma iterPath_struct_pres {w β s v f₀ F : M}
    (hβ : IsLimOrdZ β) (hjβ : jApp β = β) (hs : IsVSeqZ s β) (hv : PairInZ s β v)
    (hIter : IsIterSeqZ w F f₀ v s β)
    (hf₀ : ∀ x : M, MemZ x v → PairInZ f₀ x (jApp x))
    (hFstep : ∀ n s_n fn fnext : M, MemZ n w → IsSuccZ s_n n →
      PairInZ F n fn → PairInZ F s_n fnext → fnext = jApp fn) :
    (∀ m n sg a sg' a' : M, MemZ sg v → MemZ a v →
      IsIterPathZ w F m n sg sg' → IsIterPathZ w F m n a a' → IsSingZ sg a → IsSingZ sg' a') ∧
    (∀ m n db a b db' a' b' : M, MemZ db v → MemZ a v → MemZ b v →
      IsIterPathZ w F m n db db' → IsIterPathZ w F m n a a' → IsIterPathZ w F m n b b' →
      IsDblZ db a b → IsDblZ db' a' b') ∧
    (∀ m n p a b p' a' b' : M, MemZ p v → MemZ a v → MemZ b v →
      IsIterPathZ w F m n p p' → IsIterPathZ w F m n a a' → IsIterPathZ w F m n b b' →
      IsPairZ p a b → IsPairZ p' a' b') ∧
    (∀ m n g a b g' a' b' : M, MemZ g v → MemZ a v → MemZ b v →
      IsIterPathZ w F m n g g' → IsIterPathZ w F m n a a' → IsIterPathZ w F m n b b' →
      PairInZ g a b → PairInZ g' a' b') ∧
    (∀ m n g x B g' x' B' : M, MemZ g v → MemZ x v → MemZ B v →
      IsIterPathZ w F m n g g' → IsIterPathZ w F m n x x' → IsIterPathZ w F m n B B' →
      ((∃ y : M, MemZ y B ∧ PairInZ g x y) ↔ (∃ y' : M, MemZ y' B' ∧ PairInZ g' x' y'))) ∧
    (∀ m n α α' : M, MemZ α v → IsIterPathZ w F m n α α' → IsOrdZ α → IsOrdZ α') ∧
    (∀ m n g A B g' A' B' : M, MemZ g v → MemZ A v → MemZ B v →
      IsIterPathZ w F m n g g' → IsIterPathZ w F m n A A' → IsIterPathZ w F m n B B' →
      IsFunZ g A B → IsFunZ g' A' B') := by
  have hw : IsOmegaZ w := hIter.1
  have ⟨_, _, _, hFhom, _, _, hSing, hDbl, hPair, hPairIn, hHasVal, hOrd, hFun⟩ :=
    iterSeq_props hM hβ hjβ hs hv hIter hf₀ hFstep
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro m n sg a sg' a' hsg ha hp1 hp2 hS
    let pF : SFormulaJ := allJ 20 (allJ 21
      ((incl.onBoundedFormula (isIterPathF 1 2 3 0 4 20) ⊓ incl.onBoundedFormula (isIterPathF 1 2 3 0 5 21)) ⟹
        incl.onBoundedFormula (isSingleton 20 21)))
    have hSafe : SafeJ pF :=
      bandJ_allJ (bandJ_allJ (bandJ_imp (bandJ_inf
        (bandJ_of_band (band_isIterPathF (Or.inl (by omega)) (Or.inl (by omega))
          (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega))))
        (bandJ_of_band (band_isIterPathF (Or.inl (by omega)) (Or.inl (by omega))
          (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega)))))
        (bandJ_of_band (band_isSingleton (Or.inl (by omega)) (Or.inl (by omega))))))
    let env : ℕ → M := Function.update (Function.update (Function.update
      (Function.update (Function.update (fun _ => w) 1 w) 2 F) 3 m) 4 sg) 5 a
    have hr : ∀ k : M, Formula.Realize pF (Function.update env 0 k) ↔
        ∀ x1 x2 : M, IsIterPathZ w F m k sg x1 → IsIterPathZ w F m k a x2 → IsSingZ x1 x2 := fun k => by
      simp only [pF, realize_allJ, Formula.realize_imp, Formula.realize_inf, realize_onBoundedFormula_formula,
        r_isIterPathF (w := 1) (H := 2) (m := 3) (n := 0) (x := 4) (y := 20) _
          (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega))
          (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega)),
        r_isIterPathF (w := 1) (H := 2) (m := 3) (n := 0) (x := 5) (y := 21) _
          (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega))
          (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega)),
        r_isSingleton (t := 20) (a := 21) _ (by omega) (by omega), env]
      simp [and_imp]
    refine (hr n).mp (omega_indJ hM hw pF hSafe env
      (fun e he => (hr e).mpr fun x1 x2 hx1 hx2 => by
        have hme : m = e := by rcases hx1.2.2.1 with h | h; exact absurd h (he m); exact h
        subst hme
        rw [iterPath_uniq hM hw hFhom hsg hx1 (iterPath_refl hM hw hx1.1),
          iterPath_uniq hM hw hFhom ha hx2 (iterPath_refl hM hw hx2.1)]; exact hS)
      (fun k sk hkw hsk ih => (hr sk).mpr fun x1 x2 hx1 hx2 => by
        rcases hx1.2.2.1 with hmk | rfl
        · obtain ⟨b1, hb1v, hpb1⟩ := iterPath_ex hM hw hFhom hx1.1 hkw ((hsk m).mp hmk) hsg
          obtain ⟨b2, hb2v, hpb2⟩ := iterPath_ex hM hw hFhom hx1.1 hkw ((hsk m).mp hmk) ha
          obtain ⟨fk, hfk, hfkhom⟩ := hFhom.1 k hkw
          obtain ⟨c1, _, hc1⟩ := hfkhom.1.1.1 b1 hb1v
          obtain ⟨c2, _, hc2⟩ := hfkhom.1.1.1 b2 hb2v
          rw [iterPath_uniq hM hw hFhom hsg hx1 (iterPath_step_right hM hw hFhom hpb1 hsk hfk hc1),
            iterPath_uniq hM hw hFhom ha hx2 (iterPath_step_right hM hw hFhom hpb2 hsk hfk hc2)]
          exact hSing k fk b1 b2 c1 c2 hkw hfk hb1v hb2v hc1 hc2 ((hr k).mp ih b1 b2 hpb1 hpb2)
        · rw [iterPath_uniq hM hw hFhom hsg hx1 (iterPath_refl hM hw hx1.1),
            iterPath_uniq hM hw hFhom ha hx2 (iterPath_refl hM hw hx2.1)]; exact hS) n hp1.2.1) sg' a' hp1 hp2
  · intro m n db a b db' a' b' hdb ha hb hp1 hp2 hp3 hD
    let pF : SFormulaJ := allJ 20 (allJ 21 (allJ 22
      ((incl.onBoundedFormula (isIterPathF 1 2 3 0 4 20) ⊓ incl.onBoundedFormula (isIterPathF 1 2 3 0 5 21) ⊓
        incl.onBoundedFormula (isIterPathF 1 2 3 0 6 22)) ⟹
        incl.onBoundedFormula (isDoubleton 20 21 22))))
    have hSafe : SafeJ pF :=
      bandJ_allJ (bandJ_allJ (bandJ_allJ (bandJ_imp (bandJ_inf (bandJ_inf
        (bandJ_of_band (band_isIterPathF (Or.inl (by omega)) (Or.inl (by omega))
          (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega))))
        (bandJ_of_band (band_isIterPathF (Or.inl (by omega)) (Or.inl (by omega))
          (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega)))))
        (bandJ_of_band (band_isIterPathF (Or.inl (by omega)) (Or.inl (by omega))
          (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega)))))
        (bandJ_of_band (band_isDoubleton (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega)))))))
    let env : ℕ → M := Function.update (Function.update (Function.update (Function.update
      (Function.update (Function.update (fun _ => w) 1 w) 2 F) 3 m) 4 db) 5 a) 6 b
    have hr : ∀ k : M, Formula.Realize pF (Function.update env 0 k) ↔
        ∀ x1 x2 x3 : M, IsIterPathZ w F m k db x1 → IsIterPathZ w F m k a x2 →
          IsIterPathZ w F m k b x3 → IsDblZ x1 x2 x3 := fun k => by
      simp only [pF, realize_allJ, Formula.realize_imp, Formula.realize_inf, realize_onBoundedFormula_formula,
        r_isIterPathF (w := 1) (H := 2) (m := 3) (n := 0) (x := 4) (y := 20) _
          (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega))
          (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega)),
        r_isIterPathF (w := 1) (H := 2) (m := 3) (n := 0) (x := 5) (y := 21) _
          (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega))
          (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega)),
        r_isIterPathF (w := 1) (H := 2) (m := 3) (n := 0) (x := 6) (y := 22) _
          (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega))
          (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega)),
        r_isDoubleton (t := 20) (a := 21) (b := 22) _ (by omega) (by omega) (by omega), env]
      simp [and_imp]
    refine (hr n).mp (omega_indJ hM hw pF hSafe env
      (fun e he => (hr e).mpr fun x1 x2 x3 hx1 hx2 hx3 => by
        have hme : m = e := by rcases hx1.2.2.1 with h | h; exact absurd h (he m); exact h
        subst hme
        rw [iterPath_uniq hM hw hFhom hdb hx1 (iterPath_refl hM hw hx1.1),
          iterPath_uniq hM hw hFhom ha hx2 (iterPath_refl hM hw hx2.1),
          iterPath_uniq hM hw hFhom hb hx3 (iterPath_refl hM hw hx3.1)]; exact hD)
      (fun k sk hkw hsk ih => (hr sk).mpr fun x1 x2 x3 hx1 hx2 hx3 => by
        rcases hx1.2.2.1 with hmk | rfl
        · obtain ⟨b1, hb1v, hpb1⟩ := iterPath_ex hM hw hFhom hx1.1 hkw ((hsk m).mp hmk) hdb
          obtain ⟨b2, hb2v, hpb2⟩ := iterPath_ex hM hw hFhom hx1.1 hkw ((hsk m).mp hmk) ha
          obtain ⟨b3, hb3v, hpb3⟩ := iterPath_ex hM hw hFhom hx1.1 hkw ((hsk m).mp hmk) hb
          obtain ⟨fk, hfk, hfkhom⟩ := hFhom.1 k hkw
          obtain ⟨c1, _, hc1⟩ := hfkhom.1.1.1 b1 hb1v
          obtain ⟨c2, _, hc2⟩ := hfkhom.1.1.1 b2 hb2v
          obtain ⟨c3, _, hc3⟩ := hfkhom.1.1.1 b3 hb3v
          rw [iterPath_uniq hM hw hFhom hdb hx1 (iterPath_step_right hM hw hFhom hpb1 hsk hfk hc1),
            iterPath_uniq hM hw hFhom ha hx2 (iterPath_step_right hM hw hFhom hpb2 hsk hfk hc2),
            iterPath_uniq hM hw hFhom hb hx3 (iterPath_step_right hM hw hFhom hpb3 hsk hfk hc3)]
          exact hDbl k fk b1 b2 b3 c1 c2 c3 hkw hfk hb1v hb2v hb3v hc1 hc2 hc3 ((hr k).mp ih b1 b2 b3 hpb1 hpb2 hpb3)
        · rw [iterPath_uniq hM hw hFhom hdb hx1 (iterPath_refl hM hw hx1.1),
            iterPath_uniq hM hw hFhom ha hx2 (iterPath_refl hM hw hx2.1),
            iterPath_uniq hM hw hFhom hb hx3 (iterPath_refl hM hw hx3.1)]; exact hD) n hp1.2.1) db' a' b' hp1 hp2 hp3
  · intro m n p a b p' a' b' hp ha hb hp1 hp2 hp3 hP
    let pF : SFormulaJ := allJ 20 (allJ 21 (allJ 22
      ((incl.onBoundedFormula (isIterPathF 1 2 3 0 4 20) ⊓ incl.onBoundedFormula (isIterPathF 1 2 3 0 5 21) ⊓
        incl.onBoundedFormula (isIterPathF 1 2 3 0 6 22)) ⟹
        incl.onBoundedFormula (isPair 20 21 22))))
    have hSafe : SafeJ pF :=
      bandJ_allJ (bandJ_allJ (bandJ_allJ (bandJ_imp (bandJ_inf (bandJ_inf
        (bandJ_of_band (band_isIterPathF (Or.inl (by omega)) (Or.inl (by omega))
          (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega))))
        (bandJ_of_band (band_isIterPathF (Or.inl (by omega)) (Or.inl (by omega))
          (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega)))))
        (bandJ_of_band (band_isIterPathF (Or.inl (by omega)) (Or.inl (by omega))
          (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega)))))
        (bandJ_of_band (band_isPair (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega)))))))
    let env : ℕ → M := Function.update (Function.update (Function.update (Function.update
      (Function.update (Function.update (fun _ => w) 1 w) 2 F) 3 m) 4 p) 5 a) 6 b
    have hr : ∀ k : M, Formula.Realize pF (Function.update env 0 k) ↔
        ∀ x1 x2 x3 : M, IsIterPathZ w F m k p x1 → IsIterPathZ w F m k a x2 →
          IsIterPathZ w F m k b x3 → IsPairZ x1 x2 x3 := fun k => by
      simp only [pF, realize_allJ, Formula.realize_imp, Formula.realize_inf, realize_onBoundedFormula_formula,
        r_isIterPathF (w := 1) (H := 2) (m := 3) (n := 0) (x := 4) (y := 20) _
          (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega))
          (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega)),
        r_isIterPathF (w := 1) (H := 2) (m := 3) (n := 0) (x := 5) (y := 21) _
          (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega))
          (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega)),
        r_isIterPathF (w := 1) (H := 2) (m := 3) (n := 0) (x := 6) (y := 22) _
          (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega))
          (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega)),
        r_isPair (z := 20) (a := 21) (b := 22) _ (by omega) ⟨by omega, by omega, by omega⟩ ⟨by omega, by omega⟩, env]
      simp [and_imp]
    refine (hr n).mp (omega_indJ hM hw pF hSafe env
      (fun e he => (hr e).mpr fun x1 x2 x3 hx1 hx2 hx3 => by
        have hme : m = e := by rcases hx1.2.2.1 with h | h; exact absurd h (he m); exact h
        subst hme
        rw [iterPath_uniq hM hw hFhom hp hx1 (iterPath_refl hM hw hx1.1),
          iterPath_uniq hM hw hFhom ha hx2 (iterPath_refl hM hw hx2.1),
          iterPath_uniq hM hw hFhom hb hx3 (iterPath_refl hM hw hx3.1)]; exact hP)
      (fun k sk hkw hsk ih => (hr sk).mpr fun x1 x2 x3 hx1 hx2 hx3 => by
        rcases hx1.2.2.1 with hmk | rfl
        · obtain ⟨b1, hb1v, hpb1⟩ := iterPath_ex hM hw hFhom hx1.1 hkw ((hsk m).mp hmk) hp
          obtain ⟨b2, hb2v, hpb2⟩ := iterPath_ex hM hw hFhom hx1.1 hkw ((hsk m).mp hmk) ha
          obtain ⟨b3, hb3v, hpb3⟩ := iterPath_ex hM hw hFhom hx1.1 hkw ((hsk m).mp hmk) hb
          obtain ⟨fk, hfk, hfkhom⟩ := hFhom.1 k hkw
          obtain ⟨c1, _, hc1⟩ := hfkhom.1.1.1 b1 hb1v
          obtain ⟨c2, _, hc2⟩ := hfkhom.1.1.1 b2 hb2v
          obtain ⟨c3, _, hc3⟩ := hfkhom.1.1.1 b3 hb3v
          rw [iterPath_uniq hM hw hFhom hp hx1 (iterPath_step_right hM hw hFhom hpb1 hsk hfk hc1),
            iterPath_uniq hM hw hFhom ha hx2 (iterPath_step_right hM hw hFhom hpb2 hsk hfk hc2),
            iterPath_uniq hM hw hFhom hb hx3 (iterPath_step_right hM hw hFhom hpb3 hsk hfk hc3)]
          exact hPair k fk b1 b2 b3 c1 c2 c3 hkw hfk hb1v hb2v hb3v hc1 hc2 hc3 ((hr k).mp ih b1 b2 b3 hpb1 hpb2 hpb3)
        · rw [iterPath_uniq hM hw hFhom hp hx1 (iterPath_refl hM hw hx1.1),
            iterPath_uniq hM hw hFhom ha hx2 (iterPath_refl hM hw hx2.1),
            iterPath_uniq hM hw hFhom hb hx3 (iterPath_refl hM hw hx3.1)]; exact hP) n hp1.2.1) p' a' b' hp1 hp2 hp3
  · intro m n g a b g' a' b' hg ha hb hp1 hp2 hp3 hPI
    let pF : SFormulaJ := allJ 20 (allJ 21 (allJ 22
      ((incl.onBoundedFormula (isIterPathF 1 2 3 0 4 20) ⊓ incl.onBoundedFormula (isIterPathF 1 2 3 0 5 21) ⊓
        incl.onBoundedFormula (isIterPathF 1 2 3 0 6 22)) ⟹
        incl.onBoundedFormula (pairIn 20 21 22))))
    have hSafe : SafeJ pF :=
      bandJ_allJ (bandJ_allJ (bandJ_allJ (bandJ_imp (bandJ_inf (bandJ_inf
        (bandJ_of_band (band_isIterPathF (Or.inl (by omega)) (Or.inl (by omega))
          (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega))))
        (bandJ_of_band (band_isIterPathF (Or.inl (by omega)) (Or.inl (by omega))
          (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega)))))
        (bandJ_of_band (band_isIterPathF (Or.inl (by omega)) (Or.inl (by omega))
          (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega)))))
        (bandJ_of_band (band_pairIn (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega)))))))
    let env : ℕ → M := Function.update (Function.update (Function.update (Function.update
      (Function.update (Function.update (fun _ => w) 1 w) 2 F) 3 m) 4 g) 5 a) 6 b
    have hr : ∀ k : M, Formula.Realize pF (Function.update env 0 k) ↔
        ∀ x1 x2 x3 : M, IsIterPathZ w F m k g x1 → IsIterPathZ w F m k a x2 →
          IsIterPathZ w F m k b x3 → PairInZ x1 x2 x3 := fun k => by
      simp only [pF, realize_allJ, Formula.realize_imp, Formula.realize_inf, realize_onBoundedFormula_formula,
        r_isIterPathF (w := 1) (H := 2) (m := 3) (n := 0) (x := 4) (y := 20) _
          (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega))
          (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega)),
        r_isIterPathF (w := 1) (H := 2) (m := 3) (n := 0) (x := 5) (y := 21) _
          (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega))
          (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega)),
        r_isIterPathF (w := 1) (H := 2) (m := 3) (n := 0) (x := 6) (y := 22) _
          (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega))
          (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega)),
        r_pairIn (f := 20) (a := 21) (b := 22) _ (by omega)
          ⟨by omega, by omega, by omega, by omega⟩ ⟨by omega, by omega, by omega⟩, env]
      simp [and_imp]
    refine (hr n).mp (omega_indJ hM hw pF hSafe env
      (fun e he => (hr e).mpr fun x1 x2 x3 hx1 hx2 hx3 => by
        have hme : m = e := by rcases hx1.2.2.1 with h | h; exact absurd h (he m); exact h
        subst hme
        rw [iterPath_uniq hM hw hFhom hg hx1 (iterPath_refl hM hw hx1.1),
          iterPath_uniq hM hw hFhom ha hx2 (iterPath_refl hM hw hx2.1),
          iterPath_uniq hM hw hFhom hb hx3 (iterPath_refl hM hw hx3.1)]; exact hPI)
      (fun k sk hkw hsk ih => (hr sk).mpr fun x1 x2 x3 hx1 hx2 hx3 => by
        rcases hx1.2.2.1 with hmk | rfl
        · obtain ⟨b1, hb1v, hpb1⟩ := iterPath_ex hM hw hFhom hx1.1 hkw ((hsk m).mp hmk) hg
          obtain ⟨b2, hb2v, hpb2⟩ := iterPath_ex hM hw hFhom hx1.1 hkw ((hsk m).mp hmk) ha
          obtain ⟨b3, hb3v, hpb3⟩ := iterPath_ex hM hw hFhom hx1.1 hkw ((hsk m).mp hmk) hb
          obtain ⟨fk, hfk, hfkhom⟩ := hFhom.1 k hkw
          obtain ⟨c1, _, hc1⟩ := hfkhom.1.1.1 b1 hb1v
          obtain ⟨c2, _, hc2⟩ := hfkhom.1.1.1 b2 hb2v
          obtain ⟨c3, _, hc3⟩ := hfkhom.1.1.1 b3 hb3v
          rw [iterPath_uniq hM hw hFhom hg hx1 (iterPath_step_right hM hw hFhom hpb1 hsk hfk hc1),
            iterPath_uniq hM hw hFhom ha hx2 (iterPath_step_right hM hw hFhom hpb2 hsk hfk hc2),
            iterPath_uniq hM hw hFhom hb hx3 (iterPath_step_right hM hw hFhom hpb3 hsk hfk hc3)]
          exact hPairIn k fk b1 b2 b3 c1 c2 c3 hkw hfk hb1v hb2v hb3v hc1 hc2 hc3 ((hr k).mp ih b1 b2 b3 hpb1 hpb2 hpb3)
        · rw [iterPath_uniq hM hw hFhom hg hx1 (iterPath_refl hM hw hx1.1),
            iterPath_uniq hM hw hFhom ha hx2 (iterPath_refl hM hw hx2.1),
            iterPath_uniq hM hw hFhom hb hx3 (iterPath_refl hM hw hx3.1)]; exact hPI) n hp1.2.1) g' a' b' hp1 hp2 hp3
  · intro m n g x B g' x' B' hg hx hB hp1 hp2 hp3
    let pF : SFormulaJ := allJ 20 (allJ 21 (allJ 22
      ((incl.onBoundedFormula (isIterPathF 1 2 3 0 4 20) ⊓ incl.onBoundedFormula (isIterPathF 1 2 3 0 5 21) ⊓
        incl.onBoundedFormula (isIterPathF 1 2 3 0 6 22)) ⟹
        (exJ 23 (memJ 23 6 ⊓ incl.onBoundedFormula (pairIn 4 5 23)) ⇔
          exJ 24 (memJ 24 22 ⊓ incl.onBoundedFormula (pairIn 20 21 24))))))
    have hSafe : SafeJ pF :=
      bandJ_allJ (bandJ_allJ (bandJ_allJ (bandJ_imp (bandJ_inf (bandJ_inf
        (bandJ_of_band (band_isIterPathF (Or.inl (by omega)) (Or.inl (by omega))
          (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega))))
        (bandJ_of_band (band_isIterPathF (Or.inl (by omega)) (Or.inl (by omega))
          (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega)))))
        (bandJ_of_band (band_isIterPathF (Or.inl (by omega)) (Or.inl (by omega))
          (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega)))))
        (bandJ_iff
          (bandJ_exJ (bandJ_inf (bandJ_memJ (Or.inl (by omega)) (Or.inl (by omega)))
            (bandJ_of_band (band_pairIn (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega))))))
          (bandJ_exJ (bandJ_inf (bandJ_memJ (Or.inl (by omega)) (Or.inl (by omega)))
            (bandJ_of_band (band_pairIn (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega))))))))))
    let env : ℕ → M := Function.update (Function.update (Function.update (Function.update
      (Function.update (Function.update (fun _ => w) 1 w) 2 F) 3 m) 4 g) 5 x) 6 B
    have hr : ∀ k : M, Formula.Realize pF (Function.update env 0 k) ↔
        ∀ x1 x2 x3 : M, IsIterPathZ w F m k g x1 → IsIterPathZ w F m k x x2 →
          IsIterPathZ w F m k B x3 →
          ((∃ y : M, MemZ y B ∧ PairInZ g x y) ↔ (∃ y' : M, MemZ y' x3 ∧ PairInZ x1 x2 y')) := fun k => by
      simp only [pF, realize_allJ, realize_exJ, Formula.realize_imp, Formula.realize_inf, Formula.realize_iff,
        realize_memJ, realize_onBoundedFormula_formula,
        r_isIterPathF (w := 1) (H := 2) (m := 3) (n := 0) (x := 4) (y := 20) _
          (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega))
          (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega)),
        r_isIterPathF (w := 1) (H := 2) (m := 3) (n := 0) (x := 5) (y := 21) _
          (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega))
          (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega)),
        r_isIterPathF (w := 1) (H := 2) (m := 3) (n := 0) (x := 6) (y := 22) _
          (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega))
          (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega)),
        r_pairIn (f := 4) (a := 5) (b := 23) _ (by omega)
          ⟨by omega, by omega, by omega, by omega⟩ ⟨by omega, by omega, by omega⟩,
        r_pairIn (f := 20) (a := 21) (b := 24) _ (by omega)
          ⟨by omega, by omega, by omega, by omega⟩ ⟨by omega, by omega, by omega⟩, env]
      simp [and_imp]
    refine (hr n).mp (omega_indJ hM hw pF hSafe env
      (fun e he => (hr e).mpr fun x1 x2 x3 hx1 hx2 hx3 => by
        have hme : m = e := by rcases hx1.2.2.1 with h | h; exact absurd h (he m); exact h
        subst hme
        rw [iterPath_uniq hM hw hFhom hg hx1 (iterPath_refl hM hw hx1.1),
          iterPath_uniq hM hw hFhom hx hx2 (iterPath_refl hM hw hx2.1),
          iterPath_uniq hM hw hFhom hB hx3 (iterPath_refl hM hw hx3.1)])
      (fun k sk hkw hsk ih => (hr sk).mpr fun x1 x2 x3 hx1 hx2 hx3 => by
        rcases hx1.2.2.1 with hmk | rfl
        · obtain ⟨b1, hb1v, hpb1⟩ := iterPath_ex hM hw hFhom hx1.1 hkw ((hsk m).mp hmk) hg
          obtain ⟨b2, hb2v, hpb2⟩ := iterPath_ex hM hw hFhom hx1.1 hkw ((hsk m).mp hmk) hx
          obtain ⟨b3, hb3v, hpb3⟩ := iterPath_ex hM hw hFhom hx1.1 hkw ((hsk m).mp hmk) hB
          obtain ⟨fk, hfk, hfkhom⟩ := hFhom.1 k hkw
          obtain ⟨c1, _, hc1⟩ := hfkhom.1.1.1 b1 hb1v
          obtain ⟨c2, _, hc2⟩ := hfkhom.1.1.1 b2 hb2v
          obtain ⟨c3, _, hc3⟩ := hfkhom.1.1.1 b3 hb3v
          rw [iterPath_uniq hM hw hFhom hg hx1 (iterPath_step_right hM hw hFhom hpb1 hsk hfk hc1),
            iterPath_uniq hM hw hFhom hx hx2 (iterPath_step_right hM hw hFhom hpb2 hsk hfk hc2),
            iterPath_uniq hM hw hFhom hB hx3 (iterPath_step_right hM hw hFhom hpb3 hsk hfk hc3)]
          exact ((hr k).mp ih b1 b2 b3 hpb1 hpb2 hpb3).trans
            (hHasVal k fk b1 b2 b3 c1 c2 c3 hkw hfk hb1v hb2v hb3v hc1 hc2 hc3)
        · rw [iterPath_uniq hM hw hFhom hg hx1 (iterPath_refl hM hw hx1.1),
            iterPath_uniq hM hw hFhom hx hx2 (iterPath_refl hM hw hx2.1),
            iterPath_uniq hM hw hFhom hB hx3 (iterPath_refl hM hw hx3.1)]) n hp1.2.1) g' x' B' hp1 hp2 hp3
  · intro m n α α' hα hp1 hO
    let pF : SFormulaJ := allJ 20 (incl.onBoundedFormula (isIterPathF 1 2 3 0 4 20) ⟹ incl.onBoundedFormula (isOrdF 20))
    have hSafe : SafeJ pF :=
      bandJ_allJ (bandJ_imp (bandJ_of_band (band_isIterPathF (Or.inl (by omega)) (Or.inl (by omega))
        (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega))))
        (bandJ_of_band (band_isOrdF (Or.inl (by omega)))))
    let env : ℕ → M := Function.update (Function.update (Function.update (Function.update (fun _ => w) 1 w) 2 F) 3 m) 4 α
    have hr : ∀ k : M, Formula.Realize pF (Function.update env 0 k) ↔
        ∀ x1 : M, IsIterPathZ w F m k α x1 → IsOrdZ x1 := fun k => by
      simp only [pF, realize_allJ, Formula.realize_imp, realize_onBoundedFormula_formula,
        r_isIterPathF (w := 1) (H := 2) (m := 3) (n := 0) (x := 4) (y := 20) _
          (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega))
          (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega)),
        r_isOrdF (α := 20) _ (Or.inl (by omega)), env]
      simp
    refine (hr n).mp (omega_indJ hM hw pF hSafe env
      (fun e he => (hr e).mpr fun x1 hx1 => by
        have hme : m = e := by rcases hx1.2.2.1 with h | h; exact absurd h (he m); exact h
        subst hme; rw [iterPath_uniq hM hw hFhom hα hx1 (iterPath_refl hM hw hx1.1)]; exact hO)
      (fun k sk hkw hsk ih => (hr sk).mpr fun x1 hx1 => by
        rcases hx1.2.2.1 with hmk | rfl
        · obtain ⟨b1, hb1v, hpb1⟩ := iterPath_ex hM hw hFhom hx1.1 hkw ((hsk m).mp hmk) hα
          obtain ⟨fk, hfk, hfkhom⟩ := hFhom.1 k hkw
          obtain ⟨c1, _, hc1⟩ := hfkhom.1.1.1 b1 hb1v
          rw [iterPath_uniq hM hw hFhom hα hx1 (iterPath_step_right hM hw hFhom hpb1 hsk hfk hc1)]
          exact hOrd k fk b1 c1 hkw hfk hb1v hc1 ((hr k).mp ih b1 hpb1)
        · rw [iterPath_uniq hM hw hFhom hα hx1 (iterPath_refl hM hw hx1.1)]; exact hO) n hp1.2.1) α' hp1
  · intro m n g A B g' A' B' hg hA hB hp1 hp2 hp3 hFn
    let pF : SFormulaJ := allJ 20 (allJ 21 (allJ 22
      ((incl.onBoundedFormula (isIterPathF 1 2 3 0 4 20) ⊓ incl.onBoundedFormula (isIterPathF 1 2 3 0 5 21) ⊓
        incl.onBoundedFormula (isIterPathF 1 2 3 0 6 22)) ⟹
        incl.onBoundedFormula (isFunF 20 21 22))))
    have hSafe : SafeJ pF :=
      bandJ_allJ (bandJ_allJ (bandJ_allJ (bandJ_imp (bandJ_inf (bandJ_inf
        (bandJ_of_band (band_isIterPathF (Or.inl (by omega)) (Or.inl (by omega))
          (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega))))
        (bandJ_of_band (band_isIterPathF (Or.inl (by omega)) (Or.inl (by omega))
          (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega)))))
        (bandJ_of_band (band_isIterPathF (Or.inl (by omega)) (Or.inl (by omega))
          (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega)))))
        (bandJ_of_band (band_isFunF (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega)))))))
    let env : ℕ → M := Function.update (Function.update (Function.update (Function.update
      (Function.update (Function.update (fun _ => w) 1 w) 2 F) 3 m) 4 g) 5 A) 6 B
    have hr : ∀ k : M, Formula.Realize pF (Function.update env 0 k) ↔
        ∀ x1 x2 x3 : M, IsIterPathZ w F m k g x1 → IsIterPathZ w F m k A x2 →
          IsIterPathZ w F m k B x3 → IsFunZ x1 x2 x3 := fun k => by
      simp only [pF, realize_allJ, Formula.realize_imp, Formula.realize_inf, realize_onBoundedFormula_formula,
        r_isIterPathF (w := 1) (H := 2) (m := 3) (n := 0) (x := 4) (y := 20) _
          (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega))
          (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega)),
        r_isIterPathF (w := 1) (H := 2) (m := 3) (n := 0) (x := 5) (y := 21) _
          (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega))
          (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega)),
        r_isIterPathF (w := 1) (H := 2) (m := 3) (n := 0) (x := 6) (y := 22) _
          (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega))
          (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega)),
        r_isFunF (f := 20) (A := 21) (B := 22) _ (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega)), env]
      simp [and_imp]
    refine (hr n).mp (omega_indJ hM hw pF hSafe env
      (fun e he => (hr e).mpr fun x1 x2 x3 hx1 hx2 hx3 => by
        have hme : m = e := by rcases hx1.2.2.1 with h | h; exact absurd h (he m); exact h
        subst hme
        rw [iterPath_uniq hM hw hFhom hg hx1 (iterPath_refl hM hw hx1.1),
          iterPath_uniq hM hw hFhom hA hx2 (iterPath_refl hM hw hx2.1),
          iterPath_uniq hM hw hFhom hB hx3 (iterPath_refl hM hw hx3.1)]; exact hFn)
      (fun k sk hkw hsk ih => (hr sk).mpr fun x1 x2 x3 hx1 hx2 hx3 => by
        rcases hx1.2.2.1 with hmk | rfl
        · obtain ⟨b1, hb1v, hpb1⟩ := iterPath_ex hM hw hFhom hx1.1 hkw ((hsk m).mp hmk) hg
          obtain ⟨b2, hb2v, hpb2⟩ := iterPath_ex hM hw hFhom hx1.1 hkw ((hsk m).mp hmk) hA
          obtain ⟨b3, hb3v, hpb3⟩ := iterPath_ex hM hw hFhom hx1.1 hkw ((hsk m).mp hmk) hB
          obtain ⟨fk, hfk, hfkhom⟩ := hFhom.1 k hkw
          obtain ⟨c1, _, hc1⟩ := hfkhom.1.1.1 b1 hb1v
          obtain ⟨c2, _, hc2⟩ := hfkhom.1.1.1 b2 hb2v
          obtain ⟨c3, _, hc3⟩ := hfkhom.1.1.1 b3 hb3v
          rw [iterPath_uniq hM hw hFhom hg hx1 (iterPath_step_right hM hw hFhom hpb1 hsk hfk hc1),
            iterPath_uniq hM hw hFhom hA hx2 (iterPath_step_right hM hw hFhom hpb2 hsk hfk hc2),
            iterPath_uniq hM hw hFhom hB hx3 (iterPath_step_right hM hw hFhom hpb3 hsk hfk hc3)]
          exact hFun k fk b1 b2 b3 c1 c2 c3 hkw hfk hb1v hb2v hb3v hc1 hc2 hc3 ((hr k).mp ih b1 b2 b3 hpb1 hpb2 hpb3)
        · rw [iterPath_uniq hM hw hFhom hg hx1 (iterPath_refl hM hw hx1.1),
            iterPath_uniq hM hw hFhom hA hx2 (iterPath_refl hM hw hx2.1),
            iterPath_uniq hM hw hFhom hB hx3 (iterPath_refl hM hw hx3.1)]; exact hFn) n hp1.2.1) g' A' B' hp1 hp2 hp3

private lemma iterPath_injPres {w β s v f₀ F : M}
    (hβ : IsLimOrdZ β) (hjβ : jApp β = β) (hs : IsVSeqZ s β) (hv : PairInZ s β v)
    (hIter : IsIterSeqZ w F f₀ v s β)
    (hf₀ : ∀ x : M, MemZ x v → PairInZ f₀ x (jApp x))
    (hFstep : ∀ n s_n fn fnext : M, MemZ n w → IsSuccZ s_n n →
      PairInZ F n fn → PairInZ F s_n fnext → fnext = jApp fn) :
    ∀ m n g A B g' A' B' : M, MemZ g v → MemZ A v → MemZ B v →
      IsIterPathZ w F m n g g' → IsIterPathZ w F m n A A' → IsIterPathZ w F m n B B' →
      IsInjZ g A B → IsInjZ g' A' B' := by
  have hw : IsOmegaZ w := hIter.1
  obtain ⟨e₀, he₀, he₀w⟩ := hw.1.1
  have hFzero : PairInZ F e₀ f₀ := hIter.2.2.2.2.2.2.1 e₀ he₀
  have ⟨_, _, hjv, hFhom, _⟩ := iterSeq_props hM hβ hjβ hs hv hIter hf₀ hFstep
  have hf₀_val : ∀ x y : M, MemZ x v → PairInZ f₀ x y → y = jApp x := fun x y hx hxy => by
    obtain ⟨g, hg, ghom⟩ := hFhom.1 e₀ he₀w
    rw [hFhom.2 e₀ g f₀ he₀w hg hFzero] at ghom
    exact ghom.1.1.2 x y (jApp x) hx hxy (hf₀ x hx)
  have hF_injPres : ∀ n fn g A B g' A' B' : M, MemZ n w → PairInZ F n fn → MemZ g v → MemZ A v → MemZ B v →
      PairInZ fn g g' → PairInZ fn A A' → PairInZ fn B B' → IsInjZ g A B → IsInjZ g' A' B' := by
    let pF : SFormulaJ := allJ 20 (incl.onBoundedFormula (pairIn 1 0 20) ⟹ incl.onBoundedFormula (isInjPresF 20 2))
    have hSafe : SafeJ pF :=
      bandJ_allJ (bandJ_imp (bandJ_of_band (band_pairIn (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega))))
        (bandJ_of_band (band_isInjPresF (Or.inl (by omega)) (Or.inl (by omega)))))
    let env : ℕ → M := Function.update (Function.update (fun _ => F) 1 F) 2 v
    have hr : ∀ k : M, Formula.Realize pF (Function.update env 0 k) ↔
        ∀ fn : M, PairInZ F k fn → ∀ g A B g' A' B' : M, MemZ g v → MemZ A v → MemZ B v →
          PairInZ fn g g' → PairInZ fn A A' → PairInZ fn B B' → IsInjZ g A B → IsInjZ g' A' B' := fun k => by
      simp only [pF, realize_allJ, Formula.realize_imp, realize_onBoundedFormula_formula,
        r_pairIn (f := 1) (a := 0) (b := 20) _ (by omega)
          ⟨by omega, by omega, by omega, by omega⟩ ⟨by omega, by omega, by omega⟩,
        r_isInjPresF (f := 20) (u := 2) _ (Or.inl (by omega)) (Or.inl (by omega)), env]
      simp
    intro n fn g A B g' A' B' hnw hfn
    refine (hr n).mp (omega_indJ hM hw pF hSafe env
      (fun e he => (hr e).mpr fun g0 hg g1 A1 B1 g1' A1' B1' hg1 hA1 hB1 h1 h2 h3 hinj => by
        rw [hFhom.2 e g0 f₀ (emp_uniq hM he he₀ ▸ he₀w) hg (hIter.2.2.2.2.2.2.1 e he)] at h1 h2 h3
        rw [hf₀_val g1 g1' hg1 h1, hf₀_val A1 A1' hA1 h2, hf₀_val B1 B1' hB1 h3]
        exact j_injFun hM hinj)
      (fun k sk hkw hsk ih => (hr sk).mpr fun g0 hg => by
        obtain ⟨fk, hfk, _⟩ := hFhom.1 k hkw
        rw [hFstep k sk fk g0 hkw hsk hfk hg]
        simpa [hjv] using j_injPres hM ((hr k).mp ih fk hfk)) n hnw) fn hfn g A B g' A' B'
  intro m n g A B g' A' B' hg hA hB hp1 hp2 hp3 hInj
  let pF : SFormulaJ := allJ 20 (allJ 21 (allJ 22
    ((incl.onBoundedFormula (isIterPathF 1 2 3 0 4 20) ⊓ incl.onBoundedFormula (isIterPathF 1 2 3 0 5 21) ⊓
      incl.onBoundedFormula (isIterPathF 1 2 3 0 6 22)) ⟹
      incl.onBoundedFormula (isInjection 20 21 22))))
  have hSafe : SafeJ pF :=
    bandJ_allJ (bandJ_allJ (bandJ_allJ (bandJ_imp (bandJ_inf (bandJ_inf
      (bandJ_of_band (band_isIterPathF (Or.inl (by omega)) (Or.inl (by omega))
        (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega))))
      (bandJ_of_band (band_isIterPathF (Or.inl (by omega)) (Or.inl (by omega))
        (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega)))))
      (bandJ_of_band (band_isIterPathF (Or.inl (by omega)) (Or.inl (by omega))
        (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega)))))
      (bandJ_of_band (band_isInjection (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega)))))))
  let env : ℕ → M := Function.update (Function.update (Function.update (Function.update
    (Function.update (Function.update (fun _ => w) 1 w) 2 F) 3 m) 4 g) 5 A) 6 B
  have hr : ∀ k : M, Formula.Realize pF (Function.update env 0 k) ↔
      ∀ x1 x2 x3 : M, IsIterPathZ w F m k g x1 → IsIterPathZ w F m k A x2 →
        IsIterPathZ w F m k B x3 → IsInjZ x1 x2 x3 := fun k => by
    simp only [pF, realize_allJ, Formula.realize_imp, Formula.realize_inf, realize_onBoundedFormula_formula,
      r_isIterPathF (w := 1) (H := 2) (m := 3) (n := 0) (x := 4) (y := 20) _
        (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega))
        (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega)),
      r_isIterPathF (w := 1) (H := 2) (m := 3) (n := 0) (x := 5) (y := 21) _
        (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega))
        (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega)),
      r_isIterPathF (w := 1) (H := 2) (m := 3) (n := 0) (x := 6) (y := 22) _
        (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega))
        (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega)),
      r_isInjection (f := 20) (x := 21) (y := 22) _ (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega)), env]
    simp [and_imp]
  refine (hr n).mp (omega_indJ hM hw pF hSafe env
    (fun e he => (hr e).mpr fun x1 x2 x3 hx1 hx2 hx3 => by
      have hme : m = e := by rcases hx1.2.2.1 with h | h; exact absurd h (he m); exact h
      subst hme
      rw [iterPath_uniq hM hw hFhom hg hx1 (iterPath_refl hM hw hx1.1),
        iterPath_uniq hM hw hFhom hA hx2 (iterPath_refl hM hw hx2.1),
        iterPath_uniq hM hw hFhom hB hx3 (iterPath_refl hM hw hx3.1)]; exact hInj)
    (fun k sk hkw hsk ih => (hr sk).mpr fun x1 x2 x3 hx1 hx2 hx3 => by
      rcases hx1.2.2.1 with hmk | rfl
      · obtain ⟨b1, hb1v, hpb1⟩ := iterPath_ex hM hw hFhom hx1.1 hkw ((hsk m).mp hmk) hg
        obtain ⟨b2, hb2v, hpb2⟩ := iterPath_ex hM hw hFhom hx1.1 hkw ((hsk m).mp hmk) hA
        obtain ⟨b3, hb3v, hpb3⟩ := iterPath_ex hM hw hFhom hx1.1 hkw ((hsk m).mp hmk) hB
        obtain ⟨fk, hfk, hfkhom⟩ := hFhom.1 k hkw
        obtain ⟨c1, _, hc1⟩ := hfkhom.1.1.1 b1 hb1v
        obtain ⟨c2, _, hc2⟩ := hfkhom.1.1.1 b2 hb2v
        obtain ⟨c3, _, hc3⟩ := hfkhom.1.1.1 b3 hb3v
        rw [iterPath_uniq hM hw hFhom hg hx1 (iterPath_step_right hM hw hFhom hpb1 hsk hfk hc1),
          iterPath_uniq hM hw hFhom hA hx2 (iterPath_step_right hM hw hFhom hpb2 hsk hfk hc2),
          iterPath_uniq hM hw hFhom hB hx3 (iterPath_step_right hM hw hFhom hpb3 hsk hfk hc3)]
        exact hF_injPres k fk b1 b2 b3 c1 c2 c3 hkw hfk hb1v hb2v hb3v hc1 hc2 hc3 ((hr k).mp ih b1 b2 b3 hpb1 hpb2 hpb3)
      · rw [iterPath_uniq hM hw hFhom hg hx1 (iterPath_refl hM hw hx1.1),
          iterPath_uniq hM hw hFhom hA hx2 (iterPath_refl hM hw hx2.1),
          iterPath_uniq hM hw hFhom hB hx3 (iterPath_refl hM hw hx3.1)]; exact hInj) n hp1.2.1) g' A' B' hp1 hp2 hp3

private lemma omega_le_trans {w p q k : M} (hw : IsOmegaZ w) (hkw : MemZ k w)
    (hpq : MemZ p q ∨ p = q) (hqk : MemZ q k ∨ q = k) : MemZ p k ∨ p = k := by
  rcases hpq with h1 | rfl
  · rcases hqk with h2 | rfl
    · exact Or.inl ((ord_mem (omega_ord hM hw) hkw).1 _ h2 _ h1)
    · exact Or.inl h1
  · exact hqk

private lemma omegaIterate_ir_struct {w β s v f₀ F N I jw : M}
    (hβ : IsLimOrdZ β) (hjβ : jApp β = β) (hs : IsVSeqZ s β) (hv : PairInZ s β v)
    (hIter : IsIterSeqZ w F f₀ v s β)
    (hf₀ : ∀ x : M, MemZ x v → PairInZ f₀ x (jApp x))
    (hFstep : ∀ n s_n fn fnext : M, MemZ n w → IsSuccZ s_n n →
      PairInZ F n fn → PairInZ F s_n fnext → fnext = jApp fn)
    (hOm : IsOmegaIterateZ w F v N I jw) :
    (∀ r ir sg a sg' a' : M, MemZ r w → PairInZ I r ir → MemZ sg v → MemZ a v →
      PairInZ ir sg sg' → PairInZ ir a a' → IsSingZ sg a → IsSingZ sg' a') ∧
    (∀ r ir db a b db' a' b' : M, MemZ r w → PairInZ I r ir → MemZ db v → MemZ a v → MemZ b v →
      PairInZ ir db db' → PairInZ ir a a' → PairInZ ir b b' → IsDblZ db a b → IsDblZ db' a' b') ∧
    (∀ r ir p a b p' a' b' : M, MemZ r w → PairInZ I r ir → MemZ p v → MemZ a v → MemZ b v →
      PairInZ ir p p' → PairInZ ir a a' → PairInZ ir b b' → (IsPairZ p a b ↔ IsPairZ p' a' b')) ∧
    (∀ r ir g a b g' a' b' : M, MemZ r w → PairInZ I r ir → MemZ g v → MemZ a v → MemZ b v →
      PairInZ ir g g' → PairInZ ir a a' → PairInZ ir b b' → (PairInZ g a b ↔ PairInZ g' a' b')) ∧
    (∀ r ir α α' : M, MemZ r w → PairInZ I r ir → MemZ α v → PairInZ ir α α' →
      IsOrdZ α → IsOrdZ α') ∧
    (∀ r ir h A B h' A' B' : M, MemZ r w → PairInZ I r ir →
      MemZ h v → MemZ A v → MemZ B v → PairInZ ir h h' → PairInZ ir A A' → PairInZ ir B B' →
      (IsInjZ h A B ↔ IsInjZ h' A' B')) := by
  have hw : IsOmegaZ w := hIter.1
  have ⟨_, _, _, hFhom, _⟩ := iterSeq_props hM hβ hjβ hs hv hIter hf₀ hFstep
  have hvAt : IsVAtZ v β := ⟨hβ.1, s, hs, hv⟩
  have hvTrans : IsTransZ v := vat_trans hM hvAt
  have ⟨hP_sing, hP_dbl, hP_pair, _, hP_hasVal, hP_ord, hP_fun⟩ :=
    iterPath_struct_pres hM hβ hjβ hs hv hIter hf₀ hFstep
  have hP_inj := iterPath_injPres hM hβ hjβ hs hv hIter hf₀ hFstep
  have hir_sing : ∀ r ir sg a sg' a' : M, MemZ r w → PairInZ I r ir → MemZ sg v → MemZ a v →
      PairInZ ir sg sg' → PairInZ ir a a' → IsSingZ sg a → IsSingZ sg' a' := by
    intro r ir sg a sg' a' hrw hir hsg ha h1 h2 hS z
    obtain ⟨g, hg, gHom⟩ := hOm.2.1 r hrw; rw [hOm.2.2.1 r g ir hrw hg hir] at gHom
    have hsg'N : MemZ sg' N := by
      obtain ⟨p, hp, hp'⟩ := h1; obtain ⟨_, _, _, hN', hp2⟩ := gHom.1.2 p hp'; rwa [(kpair_inj hM hp hp2).2]
    constructor
    · intro hz
      obtain ⟨m, im, x, hmw, him, hxv, hxz⟩ := hOm.2.2.2.1 z (hOm.1 sg' hsg'N z hz)
      obtain ⟨k, hkw, hmk, hrk⟩ := max_omega hM hw hmw hrw
      obtain ⟨ik, hik, hikHom⟩ := hOm.2.1 k hkw
      obtain ⟨x', hx'v, hmx'⟩ := iterPath_ex hM hw hFhom hmw hkw hmk hxv
      obtain ⟨sgk, hsgkv, hrsgk⟩ := iterPath_ex hM hw hFhom hrw hkw hrk hsg
      obtain ⟨ak, hakv, hrak⟩ := iterPath_ex hM hw hFhom hrw hkw hrk ha
      have hkx'z := iterPath_omegaIterate hM hw hFhom hOm hxv hmx' him hik hxz
      have hksgk := iterPath_omegaIterate hM hw hFhom hOm hsg hrsgk hir hik h1
      have hkak := iterPath_omegaIterate hM hw hFhom hOm ha hrak hir hik h2
      have hx'sgk : MemZ x' sgk := (hikHom.2 x' sgk z sg' hx'v hsgkv hkx'z hksgk).1.mpr hz
      have hx'ak : x' = ak := (hP_sing r k sg a sgk ak hsg ha hrsgk hrak hS x').mp hx'sgk
      exact (hikHom.2 x' ak z a' hx'v hakv hkx'z hkak).2.mp hx'ak
    · rintro rfl; exact (gHom.2 a sg z sg' ha hsg h2 h1).1.mp ((hS a).mpr rfl)
  have hir_dbl : ∀ r ir db a b db' a' b' : M, MemZ r w → PairInZ I r ir → MemZ db v → MemZ a v → MemZ b v →
      PairInZ ir db db' → PairInZ ir a a' → PairInZ ir b b' → IsDblZ db a b → IsDblZ db' a' b' := by
    intro r ir db a b db' a' b' hrw hir hdb ha hb h1 h2 h3 hD z
    obtain ⟨g, hg, gHom⟩ := hOm.2.1 r hrw; rw [hOm.2.2.1 r g ir hrw hg hir] at gHom
    have hdb'N : MemZ db' N := by
      obtain ⟨p, hp, hp'⟩ := h1; obtain ⟨_, _, _, hN', hp2⟩ := gHom.1.2 p hp'; rwa [(kpair_inj hM hp hp2).2]
    constructor
    · intro hz
      obtain ⟨m, im, x, hmw, him, hxv, hxz⟩ := hOm.2.2.2.1 z (hOm.1 db' hdb'N z hz)
      obtain ⟨k, hkw, hmk, hrk⟩ := max_omega hM hw hmw hrw
      obtain ⟨ik, hik, hikHom⟩ := hOm.2.1 k hkw
      obtain ⟨x', hx'v, hmx'⟩ := iterPath_ex hM hw hFhom hmw hkw hmk hxv
      obtain ⟨dbk, hdbkv, hrdbk⟩ := iterPath_ex hM hw hFhom hrw hkw hrk hdb
      obtain ⟨ak, hakv, hrak⟩ := iterPath_ex hM hw hFhom hrw hkw hrk ha
      obtain ⟨bk, hbkv, hrbk⟩ := iterPath_ex hM hw hFhom hrw hkw hrk hb
      have hkx'z := iterPath_omegaIterate hM hw hFhom hOm hxv hmx' him hik hxz
      have hkdbk := iterPath_omegaIterate hM hw hFhom hOm hdb hrdbk hir hik h1
      have hkak := iterPath_omegaIterate hM hw hFhom hOm ha hrak hir hik h2
      have hkbk := iterPath_omegaIterate hM hw hFhom hOm hb hrbk hir hik h3
      have hx'dbk : MemZ x' dbk := (hikHom.2 x' dbk z db' hx'v hdbkv hkx'z hkdbk).1.mpr hz
      rcases (hP_dbl r k db a b dbk ak bk hdb ha hb hrdbk hrak hrbk hD x').mp hx'dbk with h | h
      · exact Or.inl ((hikHom.2 x' ak z a' hx'v hakv hkx'z hkak).2.mp h)
      · exact Or.inr ((hikHom.2 x' bk z b' hx'v hbkv hkx'z hkbk).2.mp h)
    · rintro (rfl | rfl)
      · exact (gHom.2 a db z db' ha hdb h2 h1).1.mp ((hD a).mpr (Or.inl rfl))
      · exact (gHom.2 b db z db' hb hdb h3 h1).1.mp ((hD b).mpr (Or.inr rfl))
  have hir_pair : ∀ r ir p a b p' a' b' : M, MemZ r w → PairInZ I r ir → MemZ p v → MemZ a v → MemZ b v →
      PairInZ ir p p' → PairInZ ir a a' → PairInZ ir b b' → (IsPairZ p a b ↔ IsPairZ p' a' b') := by
    intro r ir p a b p' a' b' hrw hir hp ha hb h1 h2 h3
    obtain ⟨g, hg, gHom⟩ := hOm.2.1 r hrw; rw [hOm.2.2.1 r g ir hrw hg hir] at gHom
    have hfwd : ∀ p1 p1' : M, MemZ p1 v → PairInZ ir p1 p1' → IsPairZ p1 a b → IsPairZ p1' a' b' := by
      intro p1 p1' hp1 h1' hP z
      have hp1'N : MemZ p1' N := by
        obtain ⟨q, hq, hq'⟩ := h1'; obtain ⟨_, _, _, hN', hq2⟩ := gHom.1.2 q hq'; rwa [(kpair_inj hM hq hq2).2]
      constructor
      · intro hz
        obtain ⟨m, im, x, hmw, him, hxv, hxz⟩ := hOm.2.2.2.1 z (hOm.1 p1' hp1'N z hz)
        obtain ⟨k, hkw, hmk, hrk⟩ := max_omega hM hw hmw hrw
        obtain ⟨ik, hik, hikHom⟩ := hOm.2.1 k hkw
        obtain ⟨x', hx'v, hmx'⟩ := iterPath_ex hM hw hFhom hmw hkw hmk hxv
        obtain ⟨pk, hpkv, hrpk⟩ := iterPath_ex hM hw hFhom hrw hkw hrk hp1
        obtain ⟨ak, hakv, hrak⟩ := iterPath_ex hM hw hFhom hrw hkw hrk ha
        obtain ⟨bk, hbkv, hrbk⟩ := iterPath_ex hM hw hFhom hrw hkw hrk hb
        have hkx'z := iterPath_omegaIterate hM hw hFhom hOm hxv hmx' him hik hxz
        have hkpk := iterPath_omegaIterate hM hw hFhom hOm hp1 hrpk hir hik h1'
        have hkak := iterPath_omegaIterate hM hw hFhom hOm ha hrak hir hik h2
        have hkbk := iterPath_omegaIterate hM hw hFhom hOm hb hrbk hir hik h3
        have hx'pk : MemZ x' pk := (hikHom.2 x' pk z p1' hx'v hpkv hkx'z hkpk).1.mpr hz
        rcases (hP_pair r k p1 a b pk ak bk hp1 ha hb hrpk hrak hrbk hP x').mp hx'pk with hS | hD
        · exact Or.inl (hir_sing k ik x' ak z a' hkw hik hx'v hakv hkx'z hkak hS)
        · exact Or.inr (hir_dbl k ik x' ak bk z a' b' hkw hik hx'v hakv hbkv hkx'z hkak hkbk hD)
      · rintro (hS | hD)
        · obtain ⟨sg, hsg⟩ := exists_sing hM a
          have hsgv : MemZ sg v := (vat_sing_dbl_mem_lim hM hβ hs hv ha hb).1 sg hsg
          obtain ⟨sg', _, hsg'⟩ := gHom.1.1.1 sg hsgv
          have hsg'S : IsSingZ sg' a' := hir_sing r ir sg a sg' a' hrw hir hsgv ha hsg' h2 hsg
          have hzeq : z = sg' := ax_ext hM z sg' fun t => (hS t).trans (hsg'S t).symm
          exact hzeq ▸ (gHom.2 sg p1 sg' p1' hsgv hp1 hsg' h1').1.mp ((hP sg).mpr (Or.inl hsg))
        · obtain ⟨db, hdb⟩ := ax_pair hM a b
          have hdbv : MemZ db v := (vat_sing_dbl_mem_lim hM hβ hs hv ha hb).2 db hdb
          obtain ⟨db', _, hdb'⟩ := gHom.1.1.1 db hdbv
          have hdb'D : IsDblZ db' a' b' := hir_dbl r ir db a b db' a' b' hrw hir hdbv ha hb hdb' h2 h3 hdb
          have hzeq : z = db' := ax_ext hM z db' fun t => (hD t).trans (hdb'D t).symm
          exact hzeq ▸ (gHom.2 db p1 db' p1' hdbv hp1 hdb' h1').1.mp ((hP db).mpr (Or.inr hdb))
    refine ⟨hfwd p p' hp h1, fun hP' => ?_⟩
    obtain ⟨p₀, hp₀⟩ := exists_kpair hM a b
    have hp₀v : MemZ p₀ v := vat_kpair_mem_lim hM hβ hs hv ha hb hp₀
    obtain ⟨p₀', _, hp₀'⟩ := gHom.1.1.1 p₀ hp₀v
    have hP₀' : IsPairZ p₀' a' b' := hfwd p₀ p₀' hp₀v hp₀' hp₀
    have hp'eq : p' = p₀' := kpair_uniq hM hP' hP₀'
    have hpeq : p = p₀ := (gHom.2 p p₀ p' p₀' hp hp₀v h1 hp₀').2.mpr hp'eq
    exact hpeq ▸ hp₀
  have hir_pairIn : ∀ r ir g a b g' a' b' : M, MemZ r w → PairInZ I r ir → MemZ g v → MemZ a v → MemZ b v →
      PairInZ ir g g' → PairInZ ir a a' → PairInZ ir b b' → (PairInZ g a b ↔ PairInZ g' a' b') := by
    intro r ir g a b g' a' b' hrw hir hg ha hb h1 h2 h3
    obtain ⟨u, hu, uHom⟩ := hOm.2.1 r hrw; rw [hOm.2.2.1 r u ir hrw hu hir] at uHom
    obtain ⟨p₀, hp₀⟩ := exists_kpair hM a b
    have hp₀v : MemZ p₀ v := vat_kpair_mem_lim hM hβ hs hv ha hb hp₀
    obtain ⟨p₀', _, hp₀'⟩ := uHom.1.1.1 p₀ hp₀v
    have hp₀'P : IsPairZ p₀' a' b' := (hir_pair r ir p₀ a b p₀' a' b' hrw hir hp₀v ha hb hp₀' h2 h3).mp hp₀
    constructor
    · rintro ⟨p, hp, hpg⟩
      have hpeq : p = p₀ := kpair_uniq hM hp hp₀
      exact ⟨p₀', hp₀'P, (uHom.2 p₀ g p₀' g' hp₀v hg hp₀' h1).1.mp (hpeq ▸ hpg)⟩
    · rintro ⟨p', hp', hp'g'⟩
      have hp'eq : p' = p₀' := kpair_uniq hM hp' hp₀'P
      exact ⟨p₀, hp₀, (uHom.2 p₀ g p₀' g' hp₀v hg hp₀' h1).1.mpr (hp'eq ▸ hp'g')⟩
  have hir_ord : ∀ r ir α α' : M, MemZ r w → PairInZ I r ir → MemZ α v → PairInZ ir α α' →
      IsOrdZ α → IsOrdZ α' := by
    intro r ir α α' hrw hir hα h1 hOrd
    obtain ⟨u, hu, uHom⟩ := hOm.2.1 r hrw; rw [hOm.2.2.1 r u ir hrw hu hir] at uHom
    have hα'N : MemZ α' N := by
      obtain ⟨p, hp, hp'⟩ := h1; obtain ⟨_, _, _, hN', hp2⟩ := uHom.1.2 p hp'; rwa [(kpair_inj hM hp hp2).2]
    refine ⟨fun x hx z hzx => ?_, fun x hx y hy z hzy => ?_⟩
    · have hxN : MemZ x N := hOm.1 α' hα'N x hx
      have hzN : MemZ z N := hOm.1 x hxN z hzx
      obtain ⟨m₁, im₁, a₁, hm₁, him₁, ha₁, h1'⟩ := hOm.2.2.2.1 x hxN
      obtain ⟨m₂, im₂, a₂, hm₂, him₂, ha₂, h2'⟩ := hOm.2.2.2.1 z hzN
      obtain ⟨k₁, hk₁, hm1k, hm2k⟩ := max_omega hM hw hm₁ hm₂
      obtain ⟨k, hkw, hk1k, hrk⟩ := max_omega hM hw hk₁ hrw
      obtain ⟨ik, hik, hikHom⟩ := hOm.2.1 k hkw
      obtain ⟨b₁, hb₁, hpb₁⟩ := iterPath_ex hM hw hFhom hm₁ hkw (omega_le_trans hM hw hkw hm1k hk1k) ha₁
      obtain ⟨b₂, hb₂, hpb₂⟩ := iterPath_ex hM hw hFhom hm₂ hkw (omega_le_trans hM hw hkw hm2k hk1k) ha₂
      obtain ⟨αk, hαk, hpαk⟩ := iterPath_ex hM hw hFhom hrw hkw hrk hα
      have hkb1 := iterPath_omegaIterate hM hw hFhom hOm ha₁ hpb₁ him₁ hik h1'
      have hkb2 := iterPath_omegaIterate hM hw hFhom hOm ha₂ hpb₂ him₂ hik h2'
      have hkαk := iterPath_omegaIterate hM hw hFhom hOm hα hpαk hir hik h1
      have hOrd_k : IsOrdZ αk := hP_ord r k α αk hα hpαk hOrd
      exact (hikHom.2 b₂ αk z α' hb₂ hαk hkb2 hkαk).1.mp
        (hOrd_k.1 b₁ ((hikHom.2 b₁ αk x α' hb₁ hαk hkb1 hkαk).1.mpr hx) b₂
          ((hikHom.2 b₂ b₁ z x hb₂ hb₁ hkb2 hkb1).1.mpr hzx))
    · have hxN : MemZ x N := hOm.1 α' hα'N x hx
      have hyN : MemZ y N := hOm.1 x hxN y hy
      have hzN : MemZ z N := hOm.1 y hyN z hzy
      obtain ⟨m₁, im₁, a₁, hm₁, him₁, ha₁, h1'⟩ := hOm.2.2.2.1 x hxN
      obtain ⟨m₂, im₂, a₂, hm₂, him₂, ha₂, h2'⟩ := hOm.2.2.2.1 y hyN
      obtain ⟨m₃, im₃, a₃, hm₃, him₃, ha₃, h3'⟩ := hOm.2.2.2.1 z hzN
      obtain ⟨k₁, hk₁, hm1k, hm2k⟩ := max_omega hM hw hm₁ hm₂
      obtain ⟨k₂, hk₂, hm3k, hrk2⟩ := max_omega hM hw hm₃ hrw
      obtain ⟨k, hkw, hk1k, hk2k⟩ := max_omega hM hw hk₁ hk₂
      obtain ⟨ik, hik, hikHom⟩ := hOm.2.1 k hkw
      obtain ⟨b₁, hb₁, hpb₁⟩ := iterPath_ex hM hw hFhom hm₁ hkw (omega_le_trans hM hw hkw hm1k hk1k) ha₁
      obtain ⟨b₂, hb₂, hpb₂⟩ := iterPath_ex hM hw hFhom hm₂ hkw (omega_le_trans hM hw hkw hm2k hk1k) ha₂
      obtain ⟨b₃, hb₃, hpb₃⟩ := iterPath_ex hM hw hFhom hm₃ hkw (omega_le_trans hM hw hkw hm3k hk2k) ha₃
      obtain ⟨αk, hαk, hpαk⟩ := iterPath_ex hM hw hFhom hrw hkw (omega_le_trans hM hw hkw hrk2 hk2k) hα
      have hkb1 := iterPath_omegaIterate hM hw hFhom hOm ha₁ hpb₁ him₁ hik h1'
      have hkb2 := iterPath_omegaIterate hM hw hFhom hOm ha₂ hpb₂ him₂ hik h2'
      have hkb3 := iterPath_omegaIterate hM hw hFhom hOm ha₃ hpb₃ him₃ hik h3'
      have hkαk := iterPath_omegaIterate hM hw hFhom hOm hα hpαk hir hik h1
      have hOrd_k : IsOrdZ αk := hP_ord r k α αk hα hpαk hOrd
      exact (hikHom.2 b₃ b₁ z x hb₃ hb₁ hkb3 hkb1).1.mp
        (hOrd_k.2 b₁ ((hikHom.2 b₁ αk x α' hb₁ hαk hkb1 hkαk).1.mpr hx)
          b₂ ((hikHom.2 b₂ b₁ y x hb₂ hb₁ hkb2 hkb1).1.mpr hy)
          b₃ ((hikHom.2 b₃ b₂ z y hb₃ hb₂ hkb3 hkb2).1.mpr hzy))
  have hir_inj_iff : ∀ r ir h A B h' A' B' : M, MemZ r w → PairInZ I r ir →
      MemZ h v → MemZ A v → MemZ B v → PairInZ ir h h' → PairInZ ir A A' → PairInZ ir B B' →
      (IsInjZ h A B ↔ IsInjZ h' A' B') := by
    intro r ir h A B h' A' B' hrw hir hh hA hB h1 h2 h3
    obtain ⟨u, hu, uHom⟩ := hOm.2.1 r hrw; rw [hOm.2.2.1 r u ir hrw hu hir] at uHom
    have hA'N : MemZ A' N := by
      obtain ⟨p, hp, hp'⟩ := h2; obtain ⟨_, _, _, hN', hp2⟩ := uHom.1.2 p hp'; rwa [(kpair_inj hM hp hp2).2]
    have hB'N : MemZ B' N := by
      obtain ⟨p, hp, hp'⟩ := h3; obtain ⟨_, _, _, hN', hp2⟩ := uHom.1.2 p hp'; rwa [(kpair_inj hM hp hp2).2]
    constructor
    · intro hInj
      refine ⟨⟨fun a' ha' => ?_, fun a' b₁' b₂' ha' hb1 hb2 => ?_⟩, fun a₁' a₂' b' ha1' ha2' h1' h2' => ?_⟩
      · obtain ⟨m, im, x, hmw, him, hxv, hxa'⟩ := hOm.2.2.2.1 a' (hOm.1 A' hA'N a' ha')
        obtain ⟨k, hkw, hmk, hrk⟩ := max_omega hM hw hmw hrw
        obtain ⟨ik, hik, hikHom⟩ := hOm.2.1 k hkw
        obtain ⟨xk, hxkv, hmxk⟩ := iterPath_ex hM hw hFhom hmw hkw hmk hxv
        obtain ⟨hk, hhkv, hrhk⟩ := iterPath_ex hM hw hFhom hrw hkw hrk hh
        obtain ⟨Ak, hAkv, hrAk⟩ := iterPath_ex hM hw hFhom hrw hkw hrk hA
        obtain ⟨Bk, hBkv, hrBk⟩ := iterPath_ex hM hw hFhom hrw hkw hrk hB
        have hkxk := iterPath_omegaIterate hM hw hFhom hOm hxv hmxk him hik hxa'
        have hkhk := iterPath_omegaIterate hM hw hFhom hOm hh hrhk hir hik h1
        have hkAk := iterPath_omegaIterate hM hw hFhom hOm hA hrAk hir hik h2
        have hkBk := iterPath_omegaIterate hM hw hFhom hOm hB hrBk hir hik h3
        have hxkAk : MemZ xk Ak := (hikHom.2 xk Ak a' A' hxkv hAkv hkxk hkAk).1.mpr ha'
        obtain ⟨yk, hykBk, hyk⟩ := (hP_fun r k h A B hk Ak Bk hh hA hB hrhk hrAk hrBk hInj.1).1 xk hxkAk
        have hykv : MemZ yk v := hvTrans Bk hBkv yk hykBk
        obtain ⟨b', _, hkyk⟩ := hikHom.1.1.1 yk hykv
        exact ⟨b', (hikHom.2 yk Bk b' B' hykv hBkv hkyk hkBk).1.mp hykBk,
          (hir_pairIn k ik hk xk yk h' a' b' hkw hik hhkv hxkv hykv hkhk hkxk hkyk).mp hyk⟩
      · have hN_el : ∀ {z : M}, MemZ z N → ∃ m im x : M, MemZ m w ∧ PairInZ I m im ∧ MemZ x v ∧ PairInZ im x z :=
          fun hz => hOm.2.2.2.1 _ hz
        have hh'N : MemZ h' N := by
          obtain ⟨p, hp, hp'⟩ := h1; obtain ⟨_, _, _, hN', hp2⟩ := uHom.1.2 p hp'; rwa [(kpair_inj hM hp hp2).2]
        have hb1N : MemZ b₁' N := by
          obtain ⟨p, hp, hph'⟩ := hb1; obtain ⟨d, hd⟩ := ax_pair hM a' b₁'
          exact hOm.1 d (hOm.1 p (hOm.1 h' hh'N p hph') d ((hp d).mpr (Or.inr hd))) b₁' ((hd b₁').mpr (Or.inr rfl))
        have hb2N : MemZ b₂' N := by
          obtain ⟨p, hp, hph'⟩ := hb2; obtain ⟨d, hd⟩ := ax_pair hM a' b₂'
          exact hOm.1 d (hOm.1 p (hOm.1 h' hh'N p hph') d ((hp d).mpr (Or.inr hd))) b₂' ((hd b₂').mpr (Or.inr rfl))
        obtain ⟨m₁, im₁, x₁, hm₁, him₁, hx₁, ha1⟩ := hN_el (hOm.1 A' hA'N a' ha')
        obtain ⟨m₂, im₂, x₂, hm₂, him₂, hx₂, h2b⟩ := hN_el hb1N
        obtain ⟨m₃, im₃, x₃, hm₃, him₃, hx₃, h3b⟩ := hN_el hb2N
        obtain ⟨k₁, hk₁, c1, c2⟩ := max_omega hM hw hm₁ hm₂
        obtain ⟨k₂, hk₂, c3, cr⟩ := max_omega hM hw hm₃ hrw
        obtain ⟨k, hkw, d1, d2⟩ := max_omega hM hw hk₁ hk₂
        obtain ⟨ik, hik, hikHom⟩ := hOm.2.1 k hkw
        obtain ⟨xk, hxkv, hmx⟩ := iterPath_ex hM hw hFhom hm₁ hkw (omega_le_trans hM hw hkw c1 d1) hx₁
        obtain ⟨y1k, hy1v, hmy1⟩ := iterPath_ex hM hw hFhom hm₂ hkw (omega_le_trans hM hw hkw c2 d1) hx₂
        obtain ⟨y2k, hy2v, hmy2⟩ := iterPath_ex hM hw hFhom hm₃ hkw (omega_le_trans hM hw hkw c3 d2) hx₃
        obtain ⟨hk, hhkv, hrhk⟩ := iterPath_ex hM hw hFhom hrw hkw (omega_le_trans hM hw hkw cr d2) hh
        obtain ⟨Ak, hAkv, hrAk⟩ := iterPath_ex hM hw hFhom hrw hkw (omega_le_trans hM hw hkw cr d2) hA
        obtain ⟨Bk, _, hrBk⟩ := iterPath_ex hM hw hFhom hrw hkw (omega_le_trans hM hw hkw cr d2) hB
        have hkxk := iterPath_omegaIterate hM hw hFhom hOm hx₁ hmx him₁ hik ha1
        have hky1 := iterPath_omegaIterate hM hw hFhom hOm hx₂ hmy1 him₂ hik h2b
        have hky2 := iterPath_omegaIterate hM hw hFhom hOm hx₃ hmy2 him₃ hik h3b
        have hkhk := iterPath_omegaIterate hM hw hFhom hOm hh hrhk hir hik h1
        have hkAk := iterPath_omegaIterate hM hw hFhom hOm hA hrAk hir hik h2
        have hxkAk : MemZ xk Ak := (hikHom.2 xk Ak a' A' hxkv hAkv hkxk hkAk).1.mpr ha'
        have hp1 := (hir_pairIn k ik hk xk y1k h' a' b₁' hkw hik hhkv hxkv hy1v hkhk hkxk hky1).mpr hb1
        have hp2 := (hir_pairIn k ik hk xk y2k h' a' b₂' hkw hik hhkv hxkv hy2v hkhk hkxk hky2).mpr hb2
        have hy12 : y1k = y2k := (hP_fun r k h A B hk Ak Bk hh hA hB hrhk hrAk hrBk hInj.1).2 xk y1k y2k hxkAk hp1 hp2
        exact (hikHom.2 y1k y2k b₁' b₂' hy1v hy2v hky1 hky2).2.mp hy12
      · have hh'N : MemZ h' N := by
          obtain ⟨p, hp, hp'⟩ := h1; obtain ⟨_, _, _, hN', hp2⟩ := uHom.1.2 p hp'; rwa [(kpair_inj hM hp hp2).2]
        have hb'N : MemZ b' N := by
          obtain ⟨p, hp, hph'⟩ := h1'; obtain ⟨d, hd⟩ := ax_pair hM a₁' b'
          exact hOm.1 d (hOm.1 p (hOm.1 h' hh'N p hph') d ((hp d).mpr (Or.inr hd))) b' ((hd b').mpr (Or.inr rfl))
        obtain ⟨m₁, im₁, x₁, hm₁, him₁, hx₁, ha1⟩ := hOm.2.2.2.1 a₁' (hOm.1 A' hA'N a₁' ha1')
        obtain ⟨m₂, im₂, x₂, hm₂, him₂, hx₂, ha2⟩ := hOm.2.2.2.1 a₂' (hOm.1 A' hA'N a₂' ha2')
        obtain ⟨m₃, im₃, x₃, hm₃, him₃, hx₃, hb3⟩ := hOm.2.2.2.1 b' hb'N
        obtain ⟨k₁, hk₁, c1, c2⟩ := max_omega hM hw hm₁ hm₂
        obtain ⟨k₂, hk₂, c3, cr⟩ := max_omega hM hw hm₃ hrw
        obtain ⟨k, hkw, d1, d2⟩ := max_omega hM hw hk₁ hk₂
        obtain ⟨ik, hik, hikHom⟩ := hOm.2.1 k hkw
        obtain ⟨x1k, hx1v, hmx1⟩ := iterPath_ex hM hw hFhom hm₁ hkw (omega_le_trans hM hw hkw c1 d1) hx₁
        obtain ⟨x2k, hx2v, hmx2⟩ := iterPath_ex hM hw hFhom hm₂ hkw (omega_le_trans hM hw hkw c2 d1) hx₂
        obtain ⟨yk, hyv, hmy⟩ := iterPath_ex hM hw hFhom hm₃ hkw (omega_le_trans hM hw hkw c3 d2) hx₃
        obtain ⟨hk, hhkv, hrhk⟩ := iterPath_ex hM hw hFhom hrw hkw (omega_le_trans hM hw hkw cr d2) hh
        obtain ⟨Ak, hAkv, hrAk⟩ := iterPath_ex hM hw hFhom hrw hkw (omega_le_trans hM hw hkw cr d2) hA
        have hkx1 := iterPath_omegaIterate hM hw hFhom hOm hx₁ hmx1 him₁ hik ha1
        have hkx2 := iterPath_omegaIterate hM hw hFhom hOm hx₂ hmx2 him₂ hik ha2
        have hky := iterPath_omegaIterate hM hw hFhom hOm hx₃ hmy him₃ hik hb3
        have hkhk := iterPath_omegaIterate hM hw hFhom hOm hh hrhk hir hik h1
        have hkAk := iterPath_omegaIterate hM hw hFhom hOm hA hrAk hir hik h2
        have hx1A : MemZ x1k Ak := (hikHom.2 x1k Ak a₁' A' hx1v hAkv hkx1 hkAk).1.mpr ha1'
        have hx2A : MemZ x2k Ak := (hikHom.2 x2k Ak a₂' A' hx2v hAkv hkx2 hkAk).1.mpr ha2'
        have hp1 := (hir_pairIn k ik hk x1k yk h' a₁' b' hkw hik hhkv hx1v hyv hkhk hkx1 hky).mpr h1'
        have hp2 := (hir_pairIn k ik hk x2k yk h' a₂' b' hkw hik hhkv hx2v hyv hkhk hkx2 hky).mpr h2'
        obtain ⟨Bk, _, hrBk⟩ := iterPath_ex hM hw hFhom hrw hkw (omega_le_trans hM hw hkw cr d2) hB
        have hx12 : x1k = x2k :=
          (hP_inj r k h A B hk Ak Bk hh hA hB hrhk hrAk hrBk hInj).2 x1k x2k yk hx1A hx2A hp1 hp2
        exact (hikHom.2 x1k x2k a₁' a₂' hx1v hx2v hkx1 hkx2).2.mp hx12
    · intro hInj'
      refine ⟨⟨fun a ha => ?_, fun a b₁ b₂ ha h1' h2' => ?_⟩, fun a₁ a₂ b ha1 ha2 h1' h2' => ?_⟩
      · have hav : MemZ a v := hvTrans A hA a ha
        obtain ⟨a', _, haa'⟩ := uHom.1.1.1 a hav
        have ha'A' : MemZ a' A' := (uHom.2 a A a' A' hav hA haa' h2).1.mp ha
        obtain ⟨b', hb'B', hpa'b'⟩ := hInj'.1.1 a' ha'A'
        obtain ⟨m, im, y, hmw, him, hyv, hyb'⟩ := hOm.2.2.2.1 b' (hOm.1 B' hB'N b' hb'B')
        obtain ⟨k, hkw, hmk, hrk⟩ := max_omega hM hw hmw hrw
        obtain ⟨ik, hik, hikHom⟩ := hOm.2.1 k hkw
        obtain ⟨yk, hykv, hmyk⟩ := iterPath_ex hM hw hFhom hmw hkw hmk hyv
        obtain ⟨hk, hhkv, hrhk⟩ := iterPath_ex hM hw hFhom hrw hkw hrk hh
        obtain ⟨ak, hakv, hrak⟩ := iterPath_ex hM hw hFhom hrw hkw hrk hav
        obtain ⟨Bk, hBkv, hrBk⟩ := iterPath_ex hM hw hFhom hrw hkw hrk hB
        have hkyk := iterPath_omegaIterate hM hw hFhom hOm hyv hmyk him hik hyb'
        have hkhk := iterPath_omegaIterate hM hw hFhom hOm hh hrhk hir hik h1
        have hkak := iterPath_omegaIterate hM hw hFhom hOm hav hrak hir hik haa'
        have hkBk := iterPath_omegaIterate hM hw hFhom hOm hB hrBk hir hik h3
        have hykBk : MemZ yk Bk := (hikHom.2 yk Bk b' B' hykv hBkv hkyk hkBk).1.mpr hb'B'
        have hpyk : PairInZ hk ak yk :=
          (hir_pairIn k ik hk ak yk h' a' b' hkw hik hhkv hakv hykv hkhk hkak hkyk).mpr hpa'b'
        exact (hP_hasVal r k h a B hk ak Bk hh hav hB hrhk hrak hrBk).mpr ⟨yk, hykBk, hpyk⟩
      · have hav : MemZ a v := hvTrans A hA a ha
        have hb1v : MemZ b₁ v := by
          obtain ⟨p, hp, hph⟩ := h1'; obtain ⟨d, hd⟩ := ax_pair hM a b₁
          exact hvTrans d (hvTrans p (hvTrans h hh p hph) d ((hp d).mpr (Or.inr hd))) b₁ ((hd b₁).mpr (Or.inr rfl))
        have hb2v : MemZ b₂ v := by
          obtain ⟨p, hp, hph⟩ := h2'; obtain ⟨d, hd⟩ := ax_pair hM a b₂
          exact hvTrans d (hvTrans p (hvTrans h hh p hph) d ((hp d).mpr (Or.inr hd))) b₂ ((hd b₂).mpr (Or.inr rfl))
        obtain ⟨a', _, haa'⟩ := uHom.1.1.1 a hav
        obtain ⟨b₁', _, hb1'⟩ := uHom.1.1.1 b₁ hb1v
        obtain ⟨b₂', _, hb2'⟩ := uHom.1.1.1 b₂ hb2v
        have ha'A' : MemZ a' A' := (uHom.2 a A a' A' hav hA haa' h2).1.mp ha
        have hp1' := (hir_pairIn r ir h a b₁ h' a' b₁' hrw hir hh hav hb1v h1 haa' hb1').mp h1'
        have hp2' := (hir_pairIn r ir h a b₂ h' a' b₂' hrw hir hh hav hb2v h1 haa' hb2').mp h2'
        exact (uHom.2 b₁ b₂ b₁' b₂' hb1v hb2v hb1' hb2').2.mpr (hInj'.1.2 a' b₁' b₂' ha'A' hp1' hp2')
      · have ha1v : MemZ a₁ v := hvTrans A hA a₁ ha1
        have ha2v : MemZ a₂ v := hvTrans A hA a₂ ha2
        have hbv : MemZ b v := by
          obtain ⟨p, hp, hph⟩ := h1'; obtain ⟨d, hd⟩ := ax_pair hM a₁ b
          exact hvTrans d (hvTrans p (hvTrans h hh p hph) d ((hp d).mpr (Or.inr hd))) b ((hd b).mpr (Or.inr rfl))
        obtain ⟨a₁', _, ha1'⟩ := uHom.1.1.1 a₁ ha1v
        obtain ⟨a₂', _, ha2'⟩ := uHom.1.1.1 a₂ ha2v
        obtain ⟨b', _, hb'⟩ := uHom.1.1.1 b hbv
        have ha1'A' : MemZ a₁' A' := (uHom.2 a₁ A a₁' A' ha1v hA ha1' h2).1.mp ha1
        have ha2'A' : MemZ a₂' A' := (uHom.2 a₂ A a₂' A' ha2v hA ha2' h2).1.mp ha2
        have hp1' := (hir_pairIn r ir h a₁ b h' a₁' b' hrw hir hh ha1v hbv h1 ha1' hb').mp h1'
        have hp2' := (hir_pairIn r ir h a₂ b h' a₂' b' hrw hir hh ha2v hbv h1 ha2' hb').mp h2'
        exact (uHom.2 a₁ a₂ a₁' a₂' ha1v ha2v ha1' ha2').2.mpr (hInj'.2 a₁' a₂' b' ha1'A' ha2'A' hp1' hp2')
  exact ⟨hir_sing, hir_dbl, hir_pair, hir_pairIn, hir_ord, hir_inj_iff⟩

private lemma omegaIterate_rel_hartogs {w seq κ₀ lam β s v f₀ F N I jw e₀ i₀ : M}
    (hCrit : IsCritSeqJ w seq κ₀ lam)
    (hβ : IsLimOrdZ β) (hlamβ : SubZ lam β)
    (hs : IsVSeqZ s β) (hv : PairInZ s β v)
    (hIter : IsIterSeqZ w F f₀ v s β)
    (hf₀ : ∀ x : M, MemZ x v → PairInZ f₀ x (jApp x))
    (hFstep : ∀ n s_n fn fnext : M, MemZ n w → IsSuccZ s_n n →
      PairInZ F n fn → PairInZ F s_n fnext → fnext = jApp fn)
    (hOm : IsOmegaIterateZ w F v N I jw) (hFhom : IsHomSys w F v)
    (he₀ : IsEmpZ e₀) (he₀w : MemZ e₀ w) (hi₀ : PairInZ I e₀ i₀)
    (hκ₀lt' : MemZ κ₀ (jApp κ₀)) (hκ₀v : MemZ κ₀ v)
    (hseqProps : ∀ n y : M, MemZ n w → PairInZ seq n y →
      IsRegularCardZ y ∧ IsInaccessibleZ y ∧ IsMeasurableZ y)
    (hseq_lt_lam : ∀ n κn : M, MemZ n w → PairInZ seq n κn → MemZ κn lam)
    (hseqInc : ∀ n sn y₁ y₂ : M, MemZ n w → IsSuccZ sn n → PairInZ seq n y₁ → PairInZ seq sn y₂ → MemZ y₁ y₂)
    (hseq_path : ∀ n κn : M, MemZ n w → PairInZ seq n κn → IsIterPathZ w F e₀ n κ₀ κn)
    (hI0_κ₀ : ∀ e i₀' : M, IsEmpZ e → PairInZ I e i₀' → PairInZ i₀' κ₀ lam)
    (hir_ord : ∀ r ir α α' : M, MemZ r w → PairInZ I r ir → MemZ α v → PairInZ ir α α' → IsOrdZ α → IsOrdZ α')
    (hir_inj_iff : ∀ r ir h A B h' A' B' : M, MemZ r w → PairInZ I r ir →
      MemZ h v → MemZ A v → MemZ B v → PairInZ ir h h' → PairInZ ir A A' → PairInZ ir B B' →
      (IsInjZ h A B ↔ IsInjZ h' A' B')) :
    ∃ μ₀ μ : M,
      IsHartogsZ μ₀ κ₀ ∧ MemZ μ₀ v ∧ MemZ μ N ∧ PairInZ i₀ μ₀ μ ∧
      (∀ r sr μr κr κsr : M, MemZ r w → IsSuccZ sr r →
        IsIterPathZ w F e₀ r μ₀ μr → PairInZ seq r κr → PairInZ seq sr κsr →
        IsHartogsZ μr κr ∧ MemZ μr κsr) ∧
      IsRelHartogsZ μ lam N := by
  have hw : IsOmegaZ w := hIter.1
  have hFzero : PairInZ F e₀ f₀ := hIter.2.2.2.2.2.2.1 e₀ he₀
  have hvAt : IsVAtZ v β := ⟨hβ.1, s, hs, hv⟩
  obtain ⟨μ₀, hμ₀⟩ := exists_hartogs hM κ₀
  obtain ⟨e1, he1, he1w⟩ := hw.1.2 e₀ he₀w
  obtain ⟨κ₁, _, hκ₁⟩ := hCrit.2.2.1.1 e1 he1w
  have hκ₁eq : κ₁ = jApp κ₀ := hCrit.2.2.2.2.1 e₀ e1 κ₀ κ₁ he₀w he1 (hCrit.2.2.2.1 e₀ he₀) hκ₁
  have hκ₁Inacc : IsInaccessibleZ κ₁ := (hseqProps e1 κ₁ he1w hκ₁).2.1
  have hκ₁β : MemZ κ₁ β := hlamβ κ₁ (hseq_lt_lam e1 κ₁ he1w hκ₁)
  have hκ₁Lim : IsLimOrdZ κ₁ := inacc_limOrd hM hs hκ₁β hκ₁Inacc
  have hκ₀κ₁ : MemZ κ₀ κ₁ := hκ₁eq ▸ hκ₀lt'
  have hμ₀_lt_κ₁ : MemZ μ₀ κ₁ := by
    obtain ⟨c1, hc1, hc1κ⟩ := hκ₁Lim.2.2 κ₀ hκ₀κ₁
    obtain ⟨c2, hc2, hc2κ⟩ := hκ₁Lim.2.2 c1 hc1κ
    obtain ⟨c3, hc3, hc3κ⟩ := hκ₁Lim.2.2 c2 hc2κ
    obtain ⟨c4, hc4, hc4κ⟩ := hκ₁Lim.2.2 c3 hc3κ
    obtain ⟨c5, hc5, hc5κ⟩ := hκ₁Lim.2.2 c4 hc4κ
    have ⟨_, a', ha', _, hs_d, _, _⟩ := hs
    obtain ⟨u0, hu0⟩ := hs_d κ₀ ((ha' κ₀).mpr (Or.inl (hβ.1.1 κ₁ hκ₁β κ₀ hκ₀κ₁)))
    obtain ⟨u1, hu1⟩ := hs_d c1 ((ha' c1).mpr (Or.inl (hβ.1.1 κ₁ hκ₁β c1 hc1κ)))
    obtain ⟨u2, hu2⟩ := hs_d c2 ((ha' c2).mpr (Or.inl (hβ.1.1 κ₁ hκ₁β c2 hc2κ)))
    obtain ⟨u3, hu3⟩ := hs_d c3 ((ha' c3).mpr (Or.inl (hβ.1.1 κ₁ hκ₁β c3 hc3κ)))
    obtain ⟨u4, hu4⟩ := hs_d c4 ((ha' c4).mpr (Or.inl (hβ.1.1 κ₁ hκ₁β c4 hc4κ)))
    obtain ⟨u5, hu5⟩ := hs_d c5 ((ha' c5).mpr (Or.inl (hβ.1.1 κ₁ hκ₁β c5 hc5κ)))
    have hV0 := vat_of_vseq hM hs (Or.inl (hβ.1.1 κ₁ hκ₁β κ₀ hκ₀κ₁)) hu0
    have hV1 := vat_of_vseq hM hs (Or.inl (hβ.1.1 κ₁ hκ₁β c1 hc1κ)) hu1
    have hV2 := vat_of_vseq hM hs (Or.inl (hβ.1.1 κ₁ hκ₁β c2 hc2κ)) hu2
    have hV3 := vat_of_vseq hM hs (Or.inl (hβ.1.1 κ₁ hκ₁β c3 hc3κ)) hu3
    have hV4 := vat_of_vseq hM hs (Or.inl (hβ.1.1 κ₁ hκ₁β c4 hc4κ)) hu4
    have hV5 := vat_of_vseq hM hs (Or.inl (hβ.1.1 κ₁ hκ₁β c5 hc5κ)) hu5
    let bndF : SFormulaJ :=
      (exJ 20 (exJ 21 (incl.onBoundedFormula (isPair 0 20 21) ⊓ incl.onBoundedFormula (subset 20 2) ⊓
        incl.onBoundedFormula (isWOF 20 21) ⊓ incl.onBoundedFormula (isIsoOrdF 1 20 21) ⊓ memJ 1 3))) ⊔
      (∼(exJ 20 (exJ 21 (exJ 22 (incl.onBoundedFormula (isPair 0 20 21) ⊓ incl.onBoundedFormula (subset 20 2) ⊓
        incl.onBoundedFormula (isWOF 20 21) ⊓ incl.onBoundedFormula (isIsoOrdF 22 20 21) ⊓ memJ 22 3)))) ⊓
        eqJ 1 4)
    have hStepBnd : StepSafeJ bndF :=
      bandJ_sup
        (bandJ_exJ (bandJ_exJ (bandJ_inf (bandJ_inf (bandJ_inf (bandJ_inf
          (bandJ_of_band (band_isPair (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega))))
          (bandJ_of_band (band_subset (Or.inl (by omega)) (Or.inl (by omega)))))
          (bandJ_of_band (band_isWOF (Or.inl (by omega)) (Or.inl (by omega)))))
          (bandJ_of_band (band_isIsoOrdF (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega)))))
          (bandJ_memJ (Or.inl (by omega)) (Or.inl (by omega))))))
        (bandJ_inf (bandJ_not (bandJ_exJ (bandJ_exJ (bandJ_exJ (bandJ_inf (bandJ_inf (bandJ_inf (bandJ_inf
          (bandJ_of_band (band_isPair (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega))))
          (bandJ_of_band (band_subset (Or.inl (by omega)) (Or.inl (by omega)))))
          (bandJ_of_band (band_isWOF (Or.inl (by omega)) (Or.inl (by omega)))))
          (bandJ_of_band (band_isIsoOrdF (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega)))))
          (bandJ_memJ (Or.inl (by omega)) (Or.inl (by omega))))))))
          (bandJ_eqJ (Or.inl (by omega)) (Or.inl (by omega))))
    let envBnd : ℕ → M := Function.update (Function.update (Function.update (fun _ => κ₀) 2 κ₀) 3 κ₁) 4 e₀
    have hbnd_r : ∀ q θ : M, Formula.Realize bndF (Function.update (Function.update envBnd 0 q) 1 θ) ↔
        (∃ A R : M, IsPairZ q A R ∧ SubZ A κ₀ ∧ IsWO A R ∧ IsIsoOrd θ A R ∧ MemZ θ κ₁) ∨
        (¬ (∃ A R θ' : M, IsPairZ q A R ∧ SubZ A κ₀ ∧ IsWO A R ∧ IsIsoOrd θ' A R ∧ MemZ θ' κ₁) ∧ θ = e₀) := fun q θ => by
      simp only [bndF, Formula.realize_sup, Formula.realize_inf, Formula.realize_not, realize_exJ,
        realize_memJ, realize_eqJ, realize_onBoundedFormula_formula,
        r_isPair (z := 0) (a := 20) (b := 21) _ (by omega) ⟨by omega, by omega, by omega⟩ ⟨by omega, by omega⟩,
        r_subset (x := 20) (y := 2) _ (by omega) (by omega),
        r_isWOF (A := 20) (R := 21) _ (Or.inl (by omega)) (Or.inl (by omega)),
        r_isIsoOrdF (θ := 1) (A := 20) (R := 21) _ (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega)),
        r_isIsoOrdF (θ := 22) (A := 20) (R := 21) _ (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega)), envBnd]
      simp [and_assoc]
    have he₀κ₁ : MemZ e₀ κ₁ := by
      rcases ord_zero_le hM he₀ hκ₁Lim.1 with h | heq
      · exact h
      · exact absurd hκ₀κ₁ (heq ▸ he₀ κ₀)
    obtain ⟨fb, _, hfb_pair⟩ := ax_graphJ hM bndF hStepBnd u5 envBnd (fun q _ => by
      by_cases hex : ∃ A R θ : M, IsPairZ q A R ∧ SubZ A κ₀ ∧ IsWO A R ∧ IsIsoOrd θ A R ∧ MemZ θ κ₁
      · obtain ⟨A, R, θ, hq, hA, hWO, hIso, hθκ⟩ := hex
        refine ⟨θ, (hbnd_r q θ).mpr (Or.inl ⟨A, R, hq, hA, hWO, hIso, hθκ⟩), fun θ' hθ' => ?_⟩
        rcases (hbnd_r q θ').mp hθ' with ⟨A', R', hq', _, _, hIso', _⟩ | ⟨hno, _⟩
        · obtain ⟨rfl, rfl⟩ := kpair_inj hM hq hq'; exact isoOrd_uniq hM hIso' hIso
        · exact absurd ⟨A, R, θ, hq, hA, hWO, hIso, hθκ⟩ hno
      · refine ⟨e₀, (hbnd_r q e₀).mpr (Or.inr ⟨hex, rfl⟩), fun θ' hθ' => ?_⟩
        rcases (hbnd_r q θ').mp hθ' with ⟨A', R', hq', hA', hWO', hIso', hθ'κ⟩ | ⟨_, h⟩
        · exact absurd ⟨A', R', θ', hq', hA', hWO', hIso', hθ'κ⟩ hex
        · exact h)
    have hfbFun : IsFunZ fb u5 κ₁ :=
      ⟨fun q hq => by
         by_cases hex : ∃ A R θ : M, IsPairZ q A R ∧ SubZ A κ₀ ∧ IsWO A R ∧ IsIsoOrd θ A R ∧ MemZ θ κ₁
         · obtain ⟨A, R, θ, hp, hA, hWO, hIso, hθκ⟩ := hex
           exact ⟨θ, hθκ, (hfb_pair q θ).mpr ⟨hq, (hbnd_r q θ).mpr (Or.inl ⟨A, R, hp, hA, hWO, hIso, hθκ⟩)⟩⟩
         · exact ⟨e₀, he₀κ₁, (hfb_pair q e₀).mpr ⟨hq, (hbnd_r q e₀).mpr (Or.inr ⟨hex, rfl⟩)⟩⟩,
       fun q θ₁ θ₂ _ h1 h2 => by
         rcases (hbnd_r q θ₁).mp ((hfb_pair q θ₁).mp h1).2 with ⟨A1, R1, hq1, hA1, hWO1, hIso1, hθ1κ⟩ | ⟨hno1, rfl⟩
         · rcases (hbnd_r q θ₂).mp ((hfb_pair q θ₂).mp h2).2 with ⟨A2, R2, hq2, _, _, hIso2, _⟩ | ⟨hno2, _⟩
           · obtain ⟨rfl, rfl⟩ := kpair_inj hM hq1 hq2; exact isoOrd_uniq hM hIso1 hIso2
           · exact absurd ⟨A1, R1, θ₁, hq1, hA1, hWO1, hIso1, hθ1κ⟩ hno2
         · rcases (hbnd_r q θ₂).mp ((hfb_pair q θ₂).mp h2).2 with ⟨A2, R2, hq2, hA2, hWO2, hIso2, hθ2κ⟩ | ⟨_, rfl⟩
           · exact absurd ⟨A2, R2, θ₂, hq2, hA2, hWO2, hIso2, hθ2κ⟩ hno1
           · rfl⟩
    obtain ⟨γ, hγκ₁, hγbnd⟩ := hκ₁Inacc.2.2 c5 u5 fb hc5κ hV5 hfbFun
    rcases ord_trichotomy hM hμ₀.1 (ord_mem hκ₁Lim.1 hγκ₁) with hlt | rfl | hgt
    · exact hκ₁Lim.1.1 γ hγκ₁ μ₀ hlt
    · exact hγκ₁
    · exfalso
      obtain ⟨h, hInj⟩ := hμ₀.2.2 γ hgt
      let ranF : SFormulaJ := exJ 20 (memJ 20 1 ⊓ incl.onBoundedFormula (pairIn 2 20 0))
      have hSafeR : SafeJ ranF :=
        bandJ_exJ (bandJ_inf (bandJ_memJ (Or.inl (by omega)) (Or.inl (by omega)))
          (bandJ_of_band (band_pairIn (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega)))))
      let envH : ℕ → M := Function.update (Function.update (fun _ => γ) 1 γ) 2 h
      obtain ⟨A, hA⟩ := ax_sepJ hM ranF 0 (by omega) hSafeR κ₀ envH
      have hAspec : ∀ x : M, MemZ x A ↔ MemZ x κ₀ ∧ ∃ α : M, MemZ α γ ∧ PairInZ h α x := fun x => by
        rw [hA x]; refine and_congr_right fun _ => ?_
        simp [ranF, realize_exJ, Formula.realize_inf, realize_memJ, realize_onBoundedFormula_formula,
          r_pairIn (f := 2) (a := 20) (b := 0) _ (by omega)
            ⟨by omega, by omega, by omega, by omega⟩ ⟨by omega, by omega, by omega⟩, envH]
      obtain ⟨KK, hKK_mem, _⟩ := exists_cart hM κ₀ κ₀
      let relF : SFormulaJ := exJ 20 (exJ 21 (exJ 22 (exJ 23
        (memJ 20 1 ⊓ memJ 21 1 ⊓ memJ 20 21 ⊓
          incl.onBoundedFormula (pairIn 2 20 22) ⊓ incl.onBoundedFormula (pairIn 2 21 23) ⊓
          incl.onBoundedFormula (isPair 0 22 23)))))
      have hSafeRel : SafeJ relF :=
        bandJ_exJ (bandJ_exJ (bandJ_exJ (bandJ_exJ (bandJ_inf (bandJ_inf (bandJ_inf (bandJ_inf (bandJ_inf
          (bandJ_memJ (Or.inl (by omega)) (Or.inl (by omega)))
          (bandJ_memJ (Or.inl (by omega)) (Or.inl (by omega))))
          (bandJ_memJ (Or.inl (by omega)) (Or.inl (by omega))))
          (bandJ_of_band (band_pairIn (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega)))))
          (bandJ_of_band (band_pairIn (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega)))))
          (bandJ_of_band (band_isPair (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega))))))))
      obtain ⟨R, hR⟩ := ax_sepJ hM relF 0 (by omega) hSafeRel KK envH
      have hRpair : ∀ x y : M, MemZ x A → MemZ y A →
          (PairInZ R x y ↔ ∃ α δ : M, MemZ α γ ∧ MemZ δ γ ∧ MemZ α δ ∧ PairInZ h α x ∧ PairInZ h δ y) := by
        intro x y hxA hyA
        have hreal : ∀ p : M, IsPairZ p x y → (Formula.Realize relF (Function.update envH 0 p) ↔
            ∃ α δ : M, MemZ α γ ∧ MemZ δ γ ∧ MemZ α δ ∧ PairInZ h α x ∧ PairInZ h δ y) := fun p hp => by
          simp only [relF, realize_exJ, Formula.realize_inf, realize_memJ, realize_onBoundedFormula_formula,
            r_pairIn (f := 2) (a := 20) (b := 22) _ (by omega)
              ⟨by omega, by omega, by omega, by omega⟩ ⟨by omega, by omega, by omega⟩,
            r_pairIn (f := 2) (a := 21) (b := 23) _ (by omega)
              ⟨by omega, by omega, by omega, by omega⟩ ⟨by omega, by omega, by omega⟩,
            r_isPair (z := 0) (a := 22) (b := 23) _ (by omega) ⟨by omega, by omega, by omega⟩ ⟨by omega, by omega⟩, envH]
          simp only [Function.update_self, Function.update_of_ne (by omega : (0 : ℕ) ≠ 20),
            Function.update_of_ne (by omega : (0 : ℕ) ≠ 21), Function.update_of_ne (by omega : (0 : ℕ) ≠ 22),
            Function.update_of_ne (by omega : (0 : ℕ) ≠ 23), Function.update_of_ne (by omega : (1 : ℕ) ≠ 0),
            Function.update_of_ne (by omega : (1 : ℕ) ≠ 20), Function.update_of_ne (by omega : (1 : ℕ) ≠ 21),
            Function.update_of_ne (by omega : (1 : ℕ) ≠ 22), Function.update_of_ne (by omega : (1 : ℕ) ≠ 23),
            Function.update_of_ne (by omega : (2 : ℕ) ≠ 0), Function.update_of_ne (by omega : (2 : ℕ) ≠ 20),
            Function.update_of_ne (by omega : (2 : ℕ) ≠ 21), Function.update_of_ne (by omega : (2 : ℕ) ≠ 22),
            Function.update_of_ne (by omega : (2 : ℕ) ≠ 23), Function.update_of_ne (by omega : (20 : ℕ) ≠ 21),
            Function.update_of_ne (by omega : (20 : ℕ) ≠ 22), Function.update_of_ne (by omega : (20 : ℕ) ≠ 23),
            Function.update_of_ne (by omega : (21 : ℕ) ≠ 22), Function.update_of_ne (by omega : (21 : ℕ) ≠ 23),
            Function.update_of_ne (by omega : (22 : ℕ) ≠ 23)]
          constructor
          · rintro ⟨α, δ, x', y', ⟨⟨⟨⟨⟨hα, hδ⟩, hαδ⟩, h1⟩, h2⟩, hp'⟩⟩
            obtain ⟨rfl, rfl⟩ := kpair_inj hM hp hp'; exact ⟨α, δ, hα, hδ, hαδ, h1, h2⟩
          · rintro ⟨α, δ, hα, hδ, hαδ, h1, h2⟩; exact ⟨α, δ, x, y, ⟨⟨⟨⟨⟨hα, hδ⟩, hαδ⟩, h1⟩, h2⟩, hp⟩⟩
        constructor
        · rintro ⟨p, hp, hpR⟩; exact (hreal p hp).mp ((hR p).mp hpR).2
        · rintro h'
          obtain ⟨p, hp⟩ := exists_kpair hM x y
          exact ⟨p, hp, (hR p).mpr ⟨(hKK_mem p).mpr ⟨x, y, ((hAspec x).mp hxA).1, ((hAspec y).mp hyA).1, hp⟩, (hreal p hp).mpr h'⟩⟩
      let invF : SFormulaJ := memJ 1 2 ⊓ incl.onBoundedFormula (pairIn 3 1 0)
      have hStepInv : StepSafeJ invF :=
        bandJ_inf (bandJ_memJ (Or.inl (by omega)) (Or.inl (by omega)))
          (bandJ_of_band (band_pairIn (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega))))
      let envInv : ℕ → M := Function.update (Function.update (fun _ => γ) 2 γ) 3 h
      have hinv_r : ∀ x α : M, Formula.Realize invF (Function.update (Function.update envInv 0 x) 1 α) ↔
          MemZ α γ ∧ PairInZ h α x := fun x α => by
        simp [invF, Formula.realize_inf, realize_memJ, realize_onBoundedFormula_formula,
          r_pairIn (f := 3) (a := 1) (b := 0) _ (by omega)
            ⟨by omega, by omega, by omega, by omega⟩ ⟨by omega, by omega, by omega⟩, envInv]
      obtain ⟨e, _, he_pair⟩ := ax_graphJ hM invF hStepInv A envInv (fun x hxA => by
        obtain ⟨_, α, hαγ, hαx⟩ := (hAspec x).mp hxA
        exact ⟨α, (hinv_r x α).mpr ⟨hαγ, hαx⟩, fun α' hα' => by
          obtain ⟨hα'γ, hα'x⟩ := (hinv_r x α').mp hα'; exact hInj.2 α' α x hα'γ hαγ hα'x hαx⟩)
      have hγOrd : IsOrdZ γ := ord_mem hκ₁Lim.1 hγκ₁
      have hWO : IsWO A R := by
        refine ⟨?_, ?_, ?_, ?_⟩
        · intro x hxA hRxx
          obtain ⟨α, δ, hα, hδ, hαδ, h1, h2⟩ := (hRpair x x hxA hxA).mp hRxx
          rw [hInj.2 α δ x hα hδ h1 h2] at hαδ; exact mem_irrefl hM δ hαδ
        · intro x y z hx hy hz h1 h2
          obtain ⟨α, δ, hα, hδ, hαδ, hαx, hδy⟩ := (hRpair x y hx hy).mp h1
          obtain ⟨δ', η, hδ', hη, hδ'η, hδ'y, hηz⟩ := (hRpair y z hy hz).mp h2
          rw [hInj.2 δ' δ y hδ' hδ hδ'y hδy] at hδ'η
          exact (hRpair x z hx hz).mpr ⟨α, η, hα, hη, (ord_mem hγOrd hη).1 δ hδ'η α hαδ, hαx, hηz⟩
        · intro x y hx hy hne
          obtain ⟨_, α, hα, hαx⟩ := (hAspec x).mp hx; obtain ⟨_, δ, hδ, hδy⟩ := (hAspec y).mp hy
          rcases ord_trichotomy hM (ord_mem hγOrd hα) (ord_mem hγOrd hδ) with hlt | rfl | hgt'
          · exact Or.inl ((hRpair x y hx hy).mpr ⟨α, δ, hα, hδ, hlt, hαx, hδy⟩)
          · exact absurd (hInj.1.2 α x y hα hαx hδy) hne
          · exact Or.inr ((hRpair y x hy hx).mpr ⟨δ, α, hδ, hα, hgt', hδy, hαx⟩)
        · intro Y hYA ⟨y₀, hy₀Y⟩
          let preF : SFormulaJ := exJ 20 (memJ 20 1 ⊓ incl.onBoundedFormula (pairIn 2 0 20))
          have hSafePre : SafeJ preF :=
            bandJ_exJ (bandJ_inf (bandJ_memJ (Or.inl (by omega)) (Or.inl (by omega)))
              (bandJ_of_band (band_pairIn (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega)))))
          let envY : ℕ → M := Function.update (Function.update (fun _ => Y) 1 Y) 2 h
          obtain ⟨Z, hZ⟩ := ax_sepJ hM preF 0 (by omega) hSafePre γ envY
          have hZspec : ∀ α : M, MemZ α Z ↔ MemZ α γ ∧ ∃ y : M, MemZ y Y ∧ PairInZ h α y := fun α => by
            rw [hZ α]; refine and_congr_right fun _ => ?_
            simp [preF, realize_exJ, Formula.realize_inf, realize_memJ, realize_onBoundedFormula_formula,
              r_pairIn (f := 2) (a := 0) (b := 20) _ (by omega)
                ⟨by omega, by omega, by omega, by omega⟩ ⟨by omega, by omega, by omega⟩, envY]
          obtain ⟨_, α₀, hα₀γ, hα₀y₀⟩ := (hAspec y₀).mp (hYA y₀ hy₀Y)
          obtain ⟨α, hαZ, hmin⟩ := ax_found hM Z ⟨α₀, (hZspec α₀).mpr ⟨hα₀γ, y₀, hy₀Y, hα₀y₀⟩⟩
          obtain ⟨hαγ, m, hmY, hαm⟩ := (hZspec α).mp hαZ
          refine ⟨m, hmY, fun y hyY hRym => ?_⟩
          obtain ⟨δ, α', hδ, hα', hδα', hδy, hα'm⟩ := (hRpair y m (hYA y hyY) (hYA m hmY)).mp hRym
          rw [hInj.2 α' α m hα' hαγ hα'm hαm] at hδα'
          exact hmin δ hδα' ((hZspec δ).mpr ⟨hδ, y, hyY, hδy⟩)
      have hIso : IsIsoOrd γ A R := by
        refine ⟨hγOrd, e, ⟨⟨fun x hxA => ?_, fun x α₁ α₂ hxA h1 h2 => ?_⟩,
          fun x₁ x₂ α hx₁ hx₂ h1 h2 => ?_⟩, fun α hαγ => ?_, fun x y α δ hx hy h1 h2 => ?_⟩
        · obtain ⟨_, α, hαγ, hαx⟩ := (hAspec x).mp hxA
          exact ⟨α, hαγ, (he_pair x α).mpr ⟨hxA, (hinv_r x α).mpr ⟨hαγ, hαx⟩⟩⟩
        · obtain ⟨hα₁, h1'⟩ := (hinv_r x α₁).mp ((he_pair x α₁).mp h1).2
          obtain ⟨hα₂, h2'⟩ := (hinv_r x α₂).mp ((he_pair x α₂).mp h2).2
          exact hInj.2 α₁ α₂ x hα₁ hα₂ h1' h2'
        · obtain ⟨hα, h1'⟩ := (hinv_r x₁ α).mp ((he_pair x₁ α).mp h1).2
          obtain ⟨_, h2'⟩ := (hinv_r x₂ α).mp ((he_pair x₂ α).mp h2).2
          exact hInj.1.2 α x₁ x₂ hα h1' h2'
        · obtain ⟨x, hxκ, hαx⟩ := hInj.1.1 α hαγ
          have hxA : MemZ x A := (hAspec x).mpr ⟨hxκ, α, hαγ, hαx⟩
          exact ⟨x, hxA, (he_pair x α).mpr ⟨hxA, (hinv_r x α).mpr ⟨hαγ, hαx⟩⟩⟩
        · obtain ⟨hα, hαx⟩ := (hinv_r x α).mp ((he_pair x α).mp h1).2
          obtain ⟨hδ, hδy⟩ := (hinv_r y δ).mp ((he_pair y δ).mp h2).2
          rw [hRpair x y hx hy]
          constructor
          · rintro ⟨α', δ', hα', hδ', hlt, hα'x, hδ'y⟩
            rw [hInj.2 α' α x hα' hα hα'x hαx, hInj.2 δ' δ y hδ' hδ hδ'y hδy] at hlt; exact hlt
          · intro hlt; exact ⟨α, δ, hα, hδ, hlt, hαx, hδy⟩
      have hA_u3 : MemZ A u3 :=
        vat_mono hM (ord_succ hCrit.2.1.1 hc1) (ord_succ (ord_succ (ord_succ hCrit.2.1.1 hc1) hc2) hc3)
          (Or.inl ((ord_succ (ord_succ (ord_succ hCrit.2.1.1 hc1) hc2) hc3).1 c2 ((hc3 c2).mpr (Or.inr rfl)) c1 ((hc2 c1).mpr (Or.inr rfl))))
          hV1 hV3 A ((vat_step hM hCrit.2.1.1 hc1 hV0 hV1 A).mpr fun x hxA =>
            ord_mem_vat hM hs (Or.inl (hβ.1.1 κ₁ hκ₁β κ₀ hκ₀κ₁)) hu0 x ((hAspec x).mp hxA).1)
      have hR_u3 : MemZ R u3 :=
        (vat_step hM (ord_succ (ord_succ hCrit.2.1.1 hc1) hc2) hc3 hV2 hV3 R).mpr fun p hpR => by
          obtain ⟨x, y, hx, hy, hq⟩ := (hKK_mem p).mp ((hR p).mp hpR).1
          have hxu0 := ord_mem_vat hM hs (Or.inl (hβ.1.1 κ₁ hκ₁β κ₀ hκ₀κ₁)) hu0 x hx
          have hyu0 := ord_mem_vat hM hs (Or.inl (hβ.1.1 κ₁ hκ₁β κ₀ hκ₀κ₁)) hu0 y hy
          refine (vat_step hM (ord_succ hCrit.2.1.1 hc1) hc2 hV1 hV2 p).mpr fun t htp => ?_
          rcases (hq t).mp htp with hS | hD
          · exact (vat_step hM hCrit.2.1.1 hc1 hV0 hV1 t).mpr fun z hzt => (hS z).mp hzt ▸ hxu0
          · exact (vat_step hM hCrit.2.1.1 hc1 hV0 hV1 t).mpr fun z hzt => by rcases (hD z).mp hzt with rfl | rfl <;> assumption
      obtain ⟨qAR, hqAR⟩ := exists_kpair hM A R
      have hqAR_u5 : MemZ qAR u5 := by
        refine (vat_step hM (ord_succ (ord_succ (ord_succ (ord_succ hCrit.2.1.1 hc1) hc2) hc3) hc4) hc5 hV4 hV5 qAR).mpr fun t htq => ?_
        rcases (hqAR t).mp htq with hS | hD
        · exact (vat_step hM (ord_succ (ord_succ (ord_succ hCrit.2.1.1 hc1) hc2) hc3) hc4 hV3 hV4 t).mpr fun z hzt => (hS z).mp hzt ▸ hA_u3
        · exact (vat_step hM (ord_succ (ord_succ (ord_succ hCrit.2.1.1 hc1) hc2) hc3) hc4 hV3 hV4 t).mpr fun z hzt => by rcases (hD z).mp hzt with rfl | rfl <;> assumption
      have hγγ : MemZ γ γ := hγbnd qAR γ hqAR_u5
        ((hfb_pair qAR γ).mpr ⟨hqAR_u5, (hbnd_r qAR γ).mpr (Or.inl ⟨A, R, hqAR, fun x hx => ((hAspec x).mp hx).1, hWO, hIso, hγκ₁⟩)⟩)
      exact mem_irrefl hM γ hγγ
  have hμ₀β : MemZ μ₀ β := hβ.1.1 κ₁ hκ₁β μ₀ hμ₀_lt_κ₁
  have hμ₀v : MemZ μ₀ v := ord_mem_vat hM hs (Or.inr rfl) hv μ₀ hμ₀β
  obtain ⟨g₀, hg₀, hi₀Hom⟩ := hOm.2.1 e₀ he₀w; rw [hOm.2.2.1 e₀ g₀ i₀ he₀w hg₀ hi₀] at hi₀Hom
  obtain ⟨μ, hμN, hi₀μ⟩ := hi₀Hom.1.1.1 μ₀ hμ₀v
  have hμOrd : IsOrdZ μ := hir_ord e₀ i₀ μ₀ μ he₀w hi₀ hμ₀v hi₀μ hμ₀.1
  have hμr_props : ∀ r sr μr κr κsr : M, MemZ r w → IsSuccZ sr r →
      IsIterPathZ w F e₀ r μ₀ μr → PairInZ seq r κr → PairInZ seq sr κsr →
      IsHartogsZ μr κr ∧ MemZ μr κsr := by
    let pF : SFormulaJ := allJ 20 (allJ 21 (allJ 22 (allJ 23
      ((incl.onBoundedFormula (isSucc 20 0) ⊓ incl.onBoundedFormula (isIterPathF 1 2 3 0 4 21) ⊓
        incl.onBoundedFormula (pairIn 5 0 22) ⊓ incl.onBoundedFormula (pairIn 5 20 23)) ⟹
        (incl.onBoundedFormula (isHartogsF 21 22) ⊓ memJ 21 23)))))
    have hSafe : SafeJ pF :=
      bandJ_allJ (bandJ_allJ (bandJ_allJ (bandJ_allJ (bandJ_imp (bandJ_inf (bandJ_inf (bandJ_inf
        (bandJ_of_band (band_isSucc (Or.inl (by omega)) (Or.inl (by omega))))
        (bandJ_of_band (band_isIterPathF (Or.inl (by omega)) (Or.inl (by omega))
          (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega)))))
        (bandJ_of_band (band_pairIn (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega)))))
        (bandJ_of_band (band_pairIn (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega)))))
        (bandJ_inf (bandJ_of_band (band_isHartogsF (Or.inl (by omega)) (Or.inl (by omega))))
          (bandJ_memJ (Or.inl (by omega)) (Or.inl (by omega))))))))
    let env : ℕ → M := Function.update (Function.update (Function.update
      (Function.update (Function.update (fun _ => w) 1 w) 2 F) 3 e₀) 4 μ₀) 5 seq
    have hr : ∀ r : M, Formula.Realize pF (Function.update env 0 r) ↔
        ∀ sr μr κr κsr : M, IsSuccZ sr r → IsIterPathZ w F e₀ r μ₀ μr →
          PairInZ seq r κr → PairInZ seq sr κsr → IsHartogsZ μr κr ∧ MemZ μr κsr := fun r => by
      simp only [pF, realize_allJ, Formula.realize_imp, Formula.realize_inf, realize_memJ,
        realize_onBoundedFormula_formula,
        r_isSucc (s := 20) (z := 0) _ (by omega) (by omega),
        r_isIterPathF (w := 1) (H := 2) (m := 3) (n := 0) (x := 4) (y := 21) _
          (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega))
          (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega)),
        r_pairIn (f := 5) (a := 0) (b := 22) _ (by omega)
          ⟨by omega, by omega, by omega, by omega⟩ ⟨by omega, by omega, by omega⟩,
        r_pairIn (f := 5) (a := 20) (b := 23) _ (by omega)
          ⟨by omega, by omega, by omega, by omega⟩ ⟨by omega, by omega, by omega⟩,
        r_isHartogsF (μ := 21) (X := 22) _ (Or.inl (by omega)) (Or.inl (by omega)), env]
      simp [and_imp]
    intro r sr μr κr κsr hrw hsr hpμr hκr hκsr
    refine (hr r).mp (omega_indJ hM hw pF hSafe env
      (fun e he => (hr e).mpr fun se μe κe κse hse hpμe hκe hκse => by
        have heq : e = e₀ := emp_uniq hM he he₀; subst heq
        have hμeq : μe = μ₀ := iterPath_uniq hM hw hFhom hμ₀v hpμe (iterPath_refl hM hw he₀w)
        have hκeq : κe = κ₀ := hCrit.2.2.1.2 e κe κ₀ he₀w hκe (hCrit.2.2.2.1 e he)
        have hκseq : κse = κ₁ := hCrit.2.2.1.2 se κse κ₁ (succ_uniq hM hse he1 ▸ he1w) hκse (succ_uniq hM hse he1 ▸ hκ₁)
        rw [hμeq, hκeq, hκseq]; exact ⟨hμ₀, hμ₀_lt_κ₁⟩)
      (fun m sm hmw hsm ih => (hr sm).mpr fun ssm μsm κsm κssm hssm hpμsm hκsm hκssm => by
        obtain ⟨μm, _, hpμm⟩ := iterPath_ex hM hw hFhom he₀w hmw (ord_zero_le hM he₀ (ord_mem (omega_ord hM hw) hmw)) hμ₀v
        obtain ⟨κm, _, hκm⟩ := hCrit.2.2.1.1 m hmw
        have hsmw : MemZ sm w := by obtain ⟨s', hs', hs'w⟩ := hw.1.2 m hmw; exact succ_uniq hM hsm hs' ▸ hs'w
        have hμsmeq : μsm = jApp μm :=
          iterPath_uniq hM hw hFhom hμ₀v hpμsm (iterPath_0_j hM hw hFhom he₀ hFzero hf₀ hFstep hmw hsm hμ₀v hpμm)
        have hκsmeq : κsm = jApp κm := hCrit.2.2.2.2.1 m sm κm κsm hmw hsm hκm hκsm
        have hκssmeq : κssm = jApp κsm := hCrit.2.2.2.2.1 sm ssm κsm κssm hsmw hssm hκsm hκssm
        obtain ⟨hH, hlt⟩ := (hr m).mp ih sm μm κm κsm hsm hpμm hκm hκsm
        rw [hμsmeq, hκsmeq, hκssmeq]
        exact ⟨j_hartogs hM hH, (j_mem hM μm κsm).mp hlt⟩) r hrw) sr μr κr κsr hsr hpμr hκr hκsr
  have hRelH : IsRelHartogsZ μ lam N := by
    refine ⟨hμN, hμOrd, ?_, ?_⟩
    · rintro ⟨h, hhN, hInj⟩
      obtain ⟨r, ir, h', hrw, hir, hh'v, hh'h⟩ := hOm.2.2.2.1 h hhN
      obtain ⟨sr, hsr, hsrw⟩ := hw.1.2 r hrw
      obtain ⟨κr, _, hκr⟩ := hCrit.2.2.1.1 r hrw
      obtain ⟨κsr, _, hκsr⟩ := hCrit.2.2.1.1 sr hsrw
      obtain ⟨μr, hμrv, hpμr⟩ := iterPath_ex hM hw hFhom he₀w hrw (ord_zero_le hM he₀ (ord_mem (omega_ord hM hw) hrw)) hμ₀v
      have hκrv : MemZ κr v := ord_mem_vat hM hs (Or.inr rfl) hv κr (hlamβ κr (hseq_lt_lam r κr hrw hκr))
      have hirμ : PairInZ ir μr μ := iterPath_omegaIterate hM hw hFhom hOm hμ₀v hpμr hi₀ hir hi₀μ
      have hirκ : PairInZ ir κr lam := iterPath_omegaIterate hM hw hFhom hOm hκ₀v (hseq_path r κr hrw hκr) hi₀ hir (hI0_κ₀ e₀ i₀ he₀ hi₀)
      have hInj' : IsInjZ h' μr κr :=
        (hir_inj_iff r ir h' μr κr h μ lam hrw hir hh'v hμrv hκrv hh'h hirμ hirκ).mpr hInj
      exact (hμr_props r sr μr κr κsr hrw hsr hpμr hκr hκsr).1.2.1 ⟨h', hInj'⟩
    · intro γ hγμ
      obtain ⟨r, ir, γ', hrw, hir, hγ'v, hγ'γ⟩ := hOm.2.2.2.1 γ (hOm.1 μ hμN γ hγμ)
      obtain ⟨sr, hsr, hsrw⟩ := hw.1.2 r hrw
      obtain ⟨κr, _, hκr⟩ := hCrit.2.2.1.1 r hrw
      obtain ⟨κsr, _, hκsr⟩ := hCrit.2.2.1.1 sr hsrw
      obtain ⟨μr, hμrv, hpμr⟩ := iterPath_ex hM hw hFhom he₀w hrw (ord_zero_le hM he₀ (ord_mem (omega_ord hM hw) hrw)) hμ₀v
      have hκrv : MemZ κr v := ord_mem_vat hM hs (Or.inr rfl) hv κr (hlamβ κr (hseq_lt_lam r κr hrw hκr))
      have hirμ : PairInZ ir μr μ := iterPath_omegaIterate hM hw hFhom hOm hμ₀v hpμr hi₀ hir hi₀μ
      have hirκ : PairInZ ir κr lam := iterPath_omegaIterate hM hw hFhom hOm hκ₀v (hseq_path r κr hrw hκr) hi₀ hir (hI0_κ₀ e₀ i₀ he₀ hi₀)
      obtain ⟨gr, hgr, grHom⟩ := hOm.2.1 r hrw; rw [hOm.2.2.1 r gr ir hrw hgr hir] at grHom
      have hγ'μr : MemZ γ' μr := (grHom.2 γ' μr γ μ hγ'v hμrv hγ'γ hirμ).1.mpr hγμ
      obtain ⟨hHr, hμrlt⟩ := hμr_props r sr μr κr κsr hrw hsr hpμr hκr hκsr
      obtain ⟨h₀, h₀Inj⟩ := hHr.2.2 γ' hγ'μr
      let gF : SFormulaJ := memJ 1 2 ⊓ incl.onBoundedFormula (pairIn 3 0 1)
      have hStepG : StepSafeJ gF :=
        bandJ_inf (bandJ_memJ (Or.inl (by omega)) (Or.inl (by omega)))
          (bandJ_of_band (band_pairIn (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega))))
      let envG : ℕ → M := Function.update (Function.update (fun _ => κr) 2 κr) 3 h₀
      have hg_r : ∀ a b : M, Formula.Realize gF (Function.update (Function.update envG 0 a) 1 b) ↔
          MemZ b κr ∧ PairInZ h₀ a b := fun a b => by
        simp [gF, Formula.realize_inf, realize_memJ, realize_onBoundedFormula_formula,
          r_pairIn (f := 3) (a := 0) (b := 1) _ (by omega)
            ⟨by omega, by omega, by omega, by omega⟩ ⟨by omega, by omega, by omega⟩, envG]
      obtain ⟨h', hh'_mem, hh'_pair⟩ := ax_graphJ hM gF hStepG γ' envG (fun a ha => by
        obtain ⟨b, hb, hab⟩ := h₀Inj.1.1 a ha
        exact ⟨b, (hg_r a b).mpr ⟨hb, hab⟩, fun b' hb' => h₀Inj.1.2 a b' b ha ((hg_r a b').mp hb').2 hab⟩)
      have hh'Inj : IsInjZ h' γ' κr :=
        ⟨⟨fun a ha => let ⟨b, hb, hab⟩ := h₀Inj.1.1 a ha; ⟨b, hb, (hh'_pair a b).mpr ⟨ha, (hg_r a b).mpr ⟨hb, hab⟩⟩⟩,
          fun a b₁ b₂ ha h1 h2 => h₀Inj.1.2 a b₁ b₂ ha ((hg_r a b₁).mp ((hh'_pair a b₁).mp h1).2).2 ((hg_r a b₂).mp ((hh'_pair a b₂).mp h2).2).2⟩,
         fun a₁ a₂ b ha1 ha2 h1 h2 => h₀Inj.2 a₁ a₂ b ha1 ha2 ((hg_r a₁ b).mp ((hh'_pair a₁ b).mp h1).2).2 ((hg_r a₂ b).mp ((hh'_pair a₂ b).mp h2).2).2⟩
      have hκsrβ : MemZ κsr β := hlamβ κsr (hseq_lt_lam sr κsr hsrw hκsr)
      have hh'v : MemZ h' v := by
        obtain ⟨c1, hc1, hc1β⟩ := hβ.2.2 κsr hκsrβ
        obtain ⟨c2, hc2, hc2β⟩ := hβ.2.2 c1 hc1β
        obtain ⟨c3, hc3, hc3β⟩ := hβ.2.2 c2 hc2β
        have ⟨_, a', ha', _, hs_d, _, _⟩ := hs
        obtain ⟨u0, hu0⟩ := hs_d κsr ((ha' κsr).mpr (Or.inl hκsrβ))
        obtain ⟨u1, hu1⟩ := hs_d c1 ((ha' c1).mpr (Or.inl hc1β))
        obtain ⟨u2, hu2⟩ := hs_d c2 ((ha' c2).mpr (Or.inl hc2β))
        obtain ⟨u3, hu3⟩ := hs_d c3 ((ha' c3).mpr (Or.inl hc3β))
        have hV0 := vat_of_vseq hM hs (Or.inl hκsrβ) hu0
        have hV1 := vat_of_vseq hM hs (Or.inl hc1β) hu1
        have hV2 := vat_of_vseq hM hs (Or.inl hc2β) hu2
        have hV3 := vat_of_vseq hM hs (Or.inl hc3β) hu3
        have hκsrOrd : IsOrdZ κsr := ord_mem hβ.1 hκsrβ
        have hκrlt : MemZ κr κsr := hseqInc r sr κr κsr hrw hsr hκr hκsr
        have hsub2 : SubZ h' u2 := fun p hp => by
          obtain ⟨a, b, ha, hq, hr⟩ := (hh'_mem p).mp hp
          have haκsr : MemZ a κsr := hκsrOrd.1 μr hμrlt a (hHr.1.1 γ' hγ'μr a ha)
          have hbκsr : MemZ b κsr := hκsrOrd.1 κr hκrlt b ((hg_r a b).mp hr).1
          have hau0 := ord_mem_vat hM hs (Or.inl hκsrβ) hu0 a haκsr
          have hbu0 := ord_mem_vat hM hs (Or.inl hκsrβ) hu0 b hbκsr
          refine (vat_step hM (ord_succ hκsrOrd hc1) hc2 hV1 hV2 p).mpr fun t htp => ?_
          rcases (hq t).mp htp with hS | hD
          · exact (vat_step hM hκsrOrd hc1 hV0 hV1 t).mpr fun z hzt => (hS z).mp hzt ▸ hau0
          · exact (vat_step hM hκsrOrd hc1 hV0 hV1 t).mpr fun z hzt => by rcases (hD z).mp hzt with rfl | rfl <;> assumption
        exact vat_mono hM (ord_succ (ord_succ (ord_succ hκsrOrd hc1) hc2) hc3) hβ.1 (Or.inl hc3β) hV3 hvAt h'
          ((vat_step hM (ord_succ (ord_succ hκsrOrd hc1) hc2) hc3 hV2 hV3 h').mpr hsub2)
      obtain ⟨h, hhN, hh'h⟩ := grHom.1.1.1 h' hh'v
      exact ⟨h, hhN, (hir_inj_iff r ir h' γ' κr h γ lam hrw hir hh'v hγ'v hκrv hh'h hγ'γ hirκ).mp hh'Inj⟩
  exact ⟨μ₀, μ, hμ₀, hμ₀v, hμN, hi₀μ, hμr_props, hRelH⟩

private lemma omegaIterate_mu_injects_lam {w seq κ₀ lam β s v F N I jw e₀ i₀ μ₀ μ : M}
    (hCrit : IsCritSeqJ w seq κ₀ lam) (hw : IsOmegaZ w)
    (hlamβ : SubZ lam β) (hs : IsVSeqZ s β)
    (hOm : IsOmegaIterateZ w F v N I jw) (hFhom : IsHomSys w F v)
    (he₀ : IsEmpZ e₀) (he₀w : MemZ e₀ w) (hi₀ : PairInZ I e₀ i₀)
    (hμ₀ : IsHartogsZ μ₀ κ₀) (hμ₀v : MemZ μ₀ v) (hμN : MemZ μ N) (hi₀μ : PairInZ i₀ μ₀ μ)
    (hP_ord : ∀ m n α α' : M, MemZ α v → IsIterPathZ w F m n α α' → IsOrdZ α → IsOrdZ α')
    (hseqProps : ∀ n y : M, MemZ n w → PairInZ seq n y →
      IsRegularCardZ y ∧ IsInaccessibleZ y ∧ IsMeasurableZ y)
    (hseq_lt_lam : ∀ n κn : M, MemZ n w → PairInZ seq n κn → MemZ κn lam)
    (hseqInc : ∀ n sn y₁ y₂ : M, MemZ n w → IsSuccZ sn n → PairInZ seq n y₁ → PairInZ seq sn y₂ → MemZ y₁ y₂)
    (hseq_mono : ∀ m n κm κn : M, MemZ m w → MemZ n w → (MemZ m n ∨ m = n) →
      PairInZ seq m κm → PairInZ seq n κn → MemZ κm κn ∨ κm = κn)
    (hμr_props : ∀ r sr μr κr κsr : M, MemZ r w → IsSuccZ sr r →
      IsIterPathZ w F e₀ r μ₀ μr → PairInZ seq r κr → PairInZ seq sr κsr →
      IsHartogsZ μr κr ∧ MemZ μr κsr) :
    InjectsZ μ lam := by
  have hβOrd : IsOrdZ β := hs.1
  obtain ⟨WL, hWL_mem, hWL_pair⟩ := exists_cart hM w lam
  let aF : SFormulaJ := exJ 20 (exJ 21 (exJ 22
    (incl.onBoundedFormula (isPair 0 20 21) ⊓ incl.onBoundedFormula (isIterPathF 1 2 3 20 4 22) ⊓
      memJ 21 22)))
  have hSafeA : SafeJ aF :=
    bandJ_exJ (bandJ_exJ (bandJ_exJ (bandJ_inf (bandJ_inf
      (bandJ_of_band (band_isPair (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega))))
      (bandJ_of_band (band_isIterPathF (Or.inl (by omega)) (Or.inl (by omega))
        (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega)))))
      (bandJ_memJ (Or.inl (by omega)) (Or.inl (by omega))))))
  let envA : ℕ → M := Function.update (Function.update (Function.update
    (Function.update (fun _ => w) 1 w) 2 F) 3 e₀) 4 μ₀
  obtain ⟨A, hA⟩ := ax_sepJ hM aF 0 (by omega) hSafeA WL envA
  have hA_mem : ∀ q : M, MemZ q A ↔ ∃ n γb μn : M, MemZ n w ∧ IsIterPathZ w F e₀ n μ₀ μn ∧
      MemZ γb μn ∧ IsPairZ q n γb := by
    intro q; rw [hA q, hWL_mem q]
    have hreal : Formula.Realize aF (Function.update envA 0 q) ↔
        ∃ n γb μn : M, IsPairZ q n γb ∧ IsIterPathZ w F e₀ n μ₀ μn ∧ MemZ γb μn := by
      simp only [aF, realize_exJ, Formula.realize_inf, realize_memJ, realize_onBoundedFormula_formula,
        r_isPair (z := 0) (a := 20) (b := 21) _ (by omega) ⟨by omega, by omega, by omega⟩ ⟨by omega, by omega⟩,
        r_isIterPathF (w := 1) (H := 2) (m := 3) (n := 20) (x := 4) (y := 22) _
          (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega))
          (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega)), envA]
      simp [and_assoc]
    rw [hreal]
    constructor
    · rintro ⟨⟨n1, g1, hn1, _, hq1⟩, n2, g2, μn, hq2, hpμn, hg2⟩
      obtain ⟨rfl, rfl⟩ := kpair_inj hM hq1 hq2
      exact ⟨n1, g1, μn, hn1, hpμn, hg2, hq1⟩
    · rintro ⟨n, γb, μn, hnw, hpμn, hγb, hq⟩
      obtain ⟨sn, hsn, hsnw⟩ := hw.1.2 n hnw
      obtain ⟨κn, _, hκn⟩ := hCrit.2.2.1.1 n hnw
      obtain ⟨κsn, _, hκsn⟩ := hCrit.2.2.1.1 sn hsnw
      obtain ⟨_, hμnlt⟩ := hμr_props n sn μn κn κsn hnw hsn hpμn hκn hκsn
      have hγblam : MemZ γb lam :=
        (hCrit.2.2.2.2.2 γb).mpr ⟨sn, κsn, hsnw, hκsn, (hseqProps sn κsn hsnw hκsn).1.1.1.1 μn hμnlt γb hγb⟩
      exact ⟨⟨n, γb, hnw, hγblam, hq⟩, n, γb, μn, hq, hpμn, hγb⟩
  obtain ⟨AA, hAA_mem, _⟩ := exists_cart hM A A
  let lexF : SFormulaJ := exJ 20 (exJ 21 (exJ 22 (exJ 23 (exJ 24 (exJ 25
    (incl.onBoundedFormula (isPair 0 20 21) ⊓ incl.onBoundedFormula (isPair 20 22 23) ⊓
      incl.onBoundedFormula (isPair 21 24 25) ⊓ (memJ 22 24 ⊔ (eqJ 22 24 ⊓ memJ 23 25))))))))
  have hSafeR : SafeJ lexF :=
    bandJ_exJ (bandJ_exJ (bandJ_exJ (bandJ_exJ (bandJ_exJ (bandJ_exJ (bandJ_inf (bandJ_inf (bandJ_inf
      (bandJ_of_band (band_isPair (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega))))
      (bandJ_of_band (band_isPair (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega)))))
      (bandJ_of_band (band_isPair (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega)))))
      (bandJ_sup (bandJ_memJ (Or.inl (by omega)) (Or.inl (by omega)))
        (bandJ_inf (bandJ_eqJ (Or.inl (by omega)) (Or.inl (by omega)))
          (bandJ_memJ (Or.inl (by omega)) (Or.inl (by omega)))))))))))
  obtain ⟨R, hR⟩ := ax_sepJ hM lexF 0 (by omega) hSafeR AA (fun _ => A)
  have hR_pair : ∀ q₁ q₂ n₁ g₁ n₂ g₂ : M, MemZ q₁ A → MemZ q₂ A → IsPairZ q₁ n₁ g₁ → IsPairZ q₂ n₂ g₂ →
      (PairInZ R q₁ q₂ ↔ MemZ n₁ n₂ ∨ (n₁ = n₂ ∧ MemZ g₁ g₂)) := by
    intro q₁ q₂ n₁ g₁ n₂ g₂ hq1A hq2A hq1 hq2
    have hreal : ∀ p : M, IsPairZ p q₁ q₂ → (Formula.Realize lexF (Function.update (fun _ => A) 0 p) ↔
        MemZ n₁ n₂ ∨ (n₁ = n₂ ∧ MemZ g₁ g₂)) := fun p hp => by
      simp only [lexF, realize_exJ, Formula.realize_inf, Formula.realize_sup, realize_memJ, realize_eqJ,
        realize_onBoundedFormula_formula,
        r_isPair (z := 0) (a := 20) (b := 21) _ (by omega) ⟨by omega, by omega, by omega⟩ ⟨by omega, by omega⟩,
        r_isPair (z := 20) (a := 22) (b := 23) _ (by omega) ⟨by omega, by omega, by omega⟩ ⟨by omega, by omega⟩,
        r_isPair (z := 21) (a := 24) (b := 25) _ (by omega) ⟨by omega, by omega, by omega⟩ ⟨by omega, by omega⟩]
      simp only [Function.update_self, Function.update_of_ne (by omega : (0 : ℕ) ≠ 20),
        Function.update_of_ne (by omega : (0 : ℕ) ≠ 21), Function.update_of_ne (by omega : (0 : ℕ) ≠ 22),
        Function.update_of_ne (by omega : (0 : ℕ) ≠ 23), Function.update_of_ne (by omega : (0 : ℕ) ≠ 24),
        Function.update_of_ne (by omega : (0 : ℕ) ≠ 25), Function.update_of_ne (by omega : (20 : ℕ) ≠ 21),
        Function.update_of_ne (by omega : (20 : ℕ) ≠ 22), Function.update_of_ne (by omega : (20 : ℕ) ≠ 23),
        Function.update_of_ne (by omega : (20 : ℕ) ≠ 24), Function.update_of_ne (by omega : (20 : ℕ) ≠ 25),
        Function.update_of_ne (by omega : (21 : ℕ) ≠ 22), Function.update_of_ne (by omega : (21 : ℕ) ≠ 23),
        Function.update_of_ne (by omega : (21 : ℕ) ≠ 24), Function.update_of_ne (by omega : (21 : ℕ) ≠ 25),
        Function.update_of_ne (by omega : (22 : ℕ) ≠ 23), Function.update_of_ne (by omega : (22 : ℕ) ≠ 24),
        Function.update_of_ne (by omega : (22 : ℕ) ≠ 25), Function.update_of_ne (by omega : (23 : ℕ) ≠ 24),
        Function.update_of_ne (by omega : (23 : ℕ) ≠ 25), Function.update_of_ne (by omega : (24 : ℕ) ≠ 25)]
      constructor
      · rintro ⟨a1, a2, m1, b1, m2, b2, ⟨⟨⟨hp', ha1⟩, ha2⟩, hcmp⟩⟩
        obtain ⟨rfl, rfl⟩ := kpair_inj hM hp hp'
        obtain ⟨rfl, rfl⟩ := kpair_inj hM hq1 ha1
        obtain ⟨rfl, rfl⟩ := kpair_inj hM hq2 ha2
        exact hcmp
      · intro hcmp; exact ⟨q₁, q₂, n₁, g₁, n₂, g₂, ⟨⟨⟨hp, hq1⟩, hq2⟩, hcmp⟩⟩
    constructor
    · rintro ⟨p, hp, hpR⟩; exact (hreal p hp).mp ((hR p).mp hpR).2
    · intro hcmp; obtain ⟨p, hp⟩ := exists_kpair hM q₁ q₂
      exact ⟨p, hp, (hR p).mpr ⟨(hAA_mem p).mpr ⟨q₁, q₂, hq1A, hq2A, hp⟩, (hreal p hp).mpr hcmp⟩⟩
  have hWO_A : IsWO A R := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro q hqA hRqq
      obtain ⟨n, g, _, _, _, _, hq⟩ := (hA_mem q).mp hqA
      rcases (hR_pair q q n g n g hqA hqA hq hq).mp hRqq with h | ⟨_, h⟩
      · exact mem_irrefl hM n h
      · exact mem_irrefl hM g h
    · intro q₁ q₂ q₃ h1 h2 h3 h12 h23
      obtain ⟨n₁, g₁, μ1, hn₁, hp1, hg1, hq1⟩ := (hA_mem q₁).mp h1
      obtain ⟨n₂, g₂, μ2, hn₂, hp2, hg2, hq2⟩ := (hA_mem q₂).mp h2
      obtain ⟨n₃, g₃, μ3, hn₃, hp3, hg3, hq3⟩ := (hA_mem q₃).mp h3
      rw [hR_pair q₁ q₃ n₁ g₁ n₃ g₃ h1 h3 hq1 hq3]
      rcases (hR_pair q₁ q₂ n₁ g₁ n₂ g₂ h1 h2 hq1 hq2).mp h12 with hlt1 | ⟨heq1, hglt1⟩
      · rcases (hR_pair q₂ q₃ n₂ g₂ n₃ g₃ h2 h3 hq2 hq3).mp h23 with hlt2 | ⟨heq2, _⟩
        · exact Or.inl ((ord_mem (omega_ord hM hw) hn₃).1 n₂ hlt2 n₁ hlt1)
        · exact Or.inl (heq2 ▸ hlt1)
      · rcases (hR_pair q₂ q₃ n₂ g₂ n₃ g₃ h2 h3 hq2 hq3).mp h23 with hlt2 | ⟨heq2, hglt2⟩
        · exact Or.inl (heq1 ▸ hlt2)
        · have hμ3Ord : IsOrdZ μ3 := hP_ord e₀ n₃ μ₀ μ3 hμ₀v hp3 hμ₀.1
          exact Or.inr ⟨heq1.trans heq2, (ord_mem hμ3Ord hg3).1 g₂ hglt2 g₁ hglt1⟩
    · intro q₁ q₂ h1 h2 hne
      obtain ⟨n₁, g₁, μ1, hn₁, hp1, hg1, hq1⟩ := (hA_mem q₁).mp h1
      obtain ⟨n₂, g₂, μ2, hn₂, hp2, hg2, hq2⟩ := (hA_mem q₂).mp h2
      rcases ord_trichotomy hM (ord_mem (omega_ord hM hw) hn₁) (ord_mem (omega_ord hM hw) hn₂) with hlt | rfl | hgt
      · exact Or.inl ((hR_pair q₁ q₂ n₁ g₁ n₂ g₂ h1 h2 hq1 hq2).mpr (Or.inl hlt))
      · have hμeq : μ1 = μ2 := iterPath_uniq hM hw hFhom hμ₀v hp1 hp2
        subst hμeq
        have hμOrd' : IsOrdZ μ1 := hP_ord e₀ n₁ μ₀ μ1 hμ₀v hp1 hμ₀.1
        rcases ord_trichotomy hM (ord_mem hμOrd' hg1) (ord_mem hμOrd' hg2) with hglt | rfl | hggt
        · exact Or.inl ((hR_pair q₁ q₂ n₁ g₁ n₁ g₂ h1 h2 hq1 hq2).mpr (Or.inr ⟨rfl, hglt⟩))
        · exact absurd (kpair_uniq hM hq1 hq2) hne
        · exact Or.inr ((hR_pair q₂ q₁ n₁ g₂ n₁ g₁ h2 h1 hq2 hq1).mpr (Or.inr ⟨rfl, hggt⟩))
      · exact Or.inr ((hR_pair q₂ q₁ n₂ g₂ n₁ g₁ h2 h1 hq2 hq1).mpr (Or.inl hgt))
    · intro X hXA ⟨q₀, hq₀X⟩
      let fstF : SFormulaJ := exJ 20 (incl.onBoundedFormula (pairIn 1 0 20))
      have hSafeFst : SafeJ fstF :=
        bandJ_exJ (bandJ_of_band (band_pairIn (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega))))
      obtain ⟨Nset, hNset⟩ := ax_sepJ hM fstF 0 (by omega) hSafeFst w (Function.update (fun _ => X) 1 X)
      have hNspec : ∀ n : M, MemZ n Nset ↔ MemZ n w ∧ ∃ g : M, PairInZ X n g := fun n => by
        rw [hNset n]; refine and_congr_right fun _ => ?_
        simp [fstF, realize_exJ, realize_onBoundedFormula_formula,
          r_pairIn (f := 1) (a := 0) (b := 20) _ (by omega)
            ⟨by omega, by omega, by omega, by omega⟩ ⟨by omega, by omega, by omega⟩]
      obtain ⟨n₀, g₀, _, hn₀, _, _, hq₀⟩ := (hA_mem q₀).mp (hXA q₀ hq₀X)
      obtain ⟨nmin, hnmin, hminN⟩ := ax_found hM Nset ⟨n₀, (hNspec n₀).mpr ⟨hn₀, g₀, q₀, hq₀, hq₀X⟩⟩
      obtain ⟨hnminw, g₁, q₁, hq₁, hq₁X⟩ := (hNspec nmin).mp hnmin
      let sndF : SFormulaJ := incl.onBoundedFormula (pairIn 1 2 0)
      have hSafeSnd : SafeJ sndF :=
        bandJ_of_band (band_pairIn (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega)))
      let envSnd : ℕ → M := Function.update (Function.update (fun _ => X) 1 X) 2 nmin
      obtain ⟨Gset, hGset⟩ := ax_sepJ hM sndF 0 (by omega) hSafeSnd lam envSnd
      have hGspec : ∀ g : M, MemZ g Gset ↔ MemZ g lam ∧ PairInZ X nmin g := fun g => by
        rw [hGset g]; refine and_congr_right fun _ => ?_
        simp [sndF, realize_onBoundedFormula_formula,
          r_pairIn (f := 1) (a := 2) (b := 0) _ (by omega)
            ⟨by omega, by omega, by omega, by omega⟩ ⟨by omega, by omega, by omega⟩, envSnd]
      have hg₁lam : MemZ g₁ lam := ((hWL_pair nmin g₁).mp ⟨q₁, hq₁, ((hA q₁).mp (hXA q₁ hq₁X)).1⟩).2
      obtain ⟨gmin, hgmin, hminG⟩ := ax_found hM Gset ⟨g₁, (hGspec g₁).mpr ⟨hg₁lam, q₁, hq₁, hq₁X⟩⟩
      obtain ⟨_, qm, hqm, hqmX⟩ := (hGspec gmin).mp hgmin
      refine ⟨qm, hqmX, fun y hyX hRym => ?_⟩
      obtain ⟨ny, gy, _, hnyw, _, _, hqy⟩ := (hA_mem y).mp (hXA y hyX)
      rcases (hR_pair y qm ny gy nmin gmin (hXA y hyX) (hXA qm hqmX) hqy hqm).mp hRym with hlt | ⟨rfl, hglt⟩
      · exact hminN ny hlt ((hNspec ny).mpr ⟨hnyw, gy, y, hqy, hyX⟩)
      · have hgylam : MemZ gy lam := ((hWL_pair ny gy).mp ⟨y, hqy, ((hA y).mp (hXA y hyX)).1⟩).2
        exact hminG gy hglt ((hGspec gy).mpr ⟨hgylam, y, hqy, hyX⟩)
  obtain ⟨θ, hθOrd, e, heInj, heSurj, heOrd⟩ := exists_iso_ordinal_of_wellOrder hM hWO_A
  have hθ_sub_lam : SubZ θ lam := by
    intro ξ hξθ
    obtain ⟨q, hqA, hqe⟩ := heSurj ξ hξθ
    obtain ⟨n, g, μn, hnw, hpμn, hgn, hq⟩ := (hA_mem q).mp hqA
    obtain ⟨sn, hsn, hsnw⟩ := hw.1.2 n hnw
    obtain ⟨ssn, hssn, hssnw⟩ := hw.1.2 sn hsnw
    obtain ⟨κsn, _, hκsn⟩ := hCrit.2.2.1.1 sn hsnw
    obtain ⟨κssn, _, hκssn⟩ := hCrit.2.2.1.1 ssn hssnw
    have hκssnInacc : IsInaccessibleZ κssn := (hseqProps ssn κssn hssnw hκssn).2.1
    have hκssnβ : MemZ κssn β := hlamβ κssn (hseq_lt_lam ssn κssn hssnw hκssn)
    have hκssnLim : IsLimOrdZ κssn := inacc_limOrd hM hs hκssnβ hκssnInacc
    have hκsnlt : MemZ κsn κssn := hseqInc sn ssn κsn κssn hsnw hssn hκsn hκssn
    obtain ⟨c1, hc1, hc1κ⟩ := hκssnLim.2.2 κsn hκsnlt
    obtain ⟨c2, hc2, hc2κ⟩ := hκssnLim.2.2 c1 hc1κ
    have ⟨_, a', ha', _, hs_d, _, _⟩ := hs
    obtain ⟨u0, hu0⟩ := hs_d κsn ((ha' κsn).mpr (Or.inl (hβOrd.1 κssn hκssnβ κsn hκsnlt)))
    obtain ⟨u1, hu1⟩ := hs_d c1 ((ha' c1).mpr (Or.inl (hβOrd.1 κssn hκssnβ c1 hc1κ)))
    obtain ⟨u2, hu2⟩ := hs_d c2 ((ha' c2).mpr (Or.inl (hβOrd.1 κssn hκssnβ c2 hc2κ)))
    have hV0 := vat_of_vseq hM hs (Or.inl (hβOrd.1 κssn hκssnβ κsn hκsnlt)) hu0
    have hV1 := vat_of_vseq hM hs (Or.inl (hβOrd.1 κssn hκssnβ c1 hc1κ)) hu1
    have hV2 := vat_of_vseq hM hs (Or.inl (hβOrd.1 κssn hκssnβ c2 hc2κ)) hu2
    have hκsnOrd : IsOrdZ κsn := (hseqProps sn κsn hsnw hκsn).1.1.1
    have hPred_sub_u2 : ∀ q' : M, MemZ q' A → PairInZ R q' q → MemZ q' u2 := by
      intro q' hq'A hRq'q
      obtain ⟨m, gm, μm, hmw, hpμm, hgm, hq'⟩ := (hA_mem q').mp hq'A
      have hmle : MemZ m n ∨ m = n := by
        rcases (hR_pair q' q m gm n g hq'A hqA hq' hq).mp hRq'q with h | ⟨rfl, _⟩
        · exact Or.inl h
        · exact Or.inr rfl
      have hmκsn : MemZ m κsn := by
        obtain ⟨w0, hw0, hw0κ⟩ := (hseqProps sn κsn hsnw hκsn).2.1.2.1
        have hweq' : w = w0 := ax_ext hM w w0 fun z => ⟨fun hz => hw.2 w0 hw0.1 z hz, fun hz => hw0.2 w hw.1 z hz⟩
        exact hκsnOrd.1 w (hweq' ▸ hw0κ) m hmw
      obtain ⟨sm, hsm, hsmw⟩ := hw.1.2 m hmw
      obtain ⟨κm, _, hκm⟩ := hCrit.2.2.1.1 m hmw
      obtain ⟨κsm, _, hκsm⟩ := hCrit.2.2.1.1 sm hsmw
      obtain ⟨_, hμmlt⟩ := hμr_props m sm μm κm κsm hmw hsm hpμm hκm hκsm
      have hsmle : MemZ sm sn ∨ sm = sn := by
        rcases hmle with h | rfl
        · exact ord_succ_le_of_lt hM (ord_mem (omega_ord hM hw) hmw) (ord_mem (omega_ord hM hw) hsnw)
            ((hsn m).mpr (Or.inl h)) hsm
        · exact Or.inr (succ_uniq hM hsm hsn)
      have hκsmle : MemZ κsm κsn ∨ κsm = κsn := hseq_mono sm sn κsm κsn hsmw hsnw hsmle hκsm hκsn
      have hgmκsn : MemZ gm κsn := by
        have hgmκsm : MemZ gm κsm := (hseqProps sm κsm hsmw hκsm).1.1.1.1 μm hμmlt gm hgm
        rcases hκsmle with h | rfl
        · exact hκsnOrd.1 κsm h gm hgmκsm
        · exact hgmκsm
      have hmu0 := ord_mem_vat hM hs (Or.inl (hβOrd.1 κssn hκssnβ κsn hκsnlt)) hu0 m hmκsn
      have hgmu0 := ord_mem_vat hM hs (Or.inl (hβOrd.1 κssn hκssnβ κsn hκsnlt)) hu0 gm hgmκsn
      refine (vat_step hM (ord_succ hκsnOrd hc1) hc2 hV1 hV2 q').mpr fun t htq' => ?_
      rcases (hq' t).mp htq' with hS | hD
      · exact (vat_step hM hκsnOrd hc1 hV0 hV1 t).mpr fun z hzt => (hS z).mp hzt ▸ hmu0
      · exact (vat_step hM hκsnOrd hc1 hV0 hV1 t).mpr fun z hzt => by rcases (hD z).mp hzt with rfl | rfl <;> assumption
    let bF : SFormulaJ :=
      (memJ 0 2 ⊓ incl.onBoundedFormula (pairIn 3 0 4) ⊓ incl.onBoundedFormula (pairIn 5 0 1) ⊓ memJ 1 6) ⊔
      (∼(memJ 0 2 ⊓ incl.onBoundedFormula (pairIn 3 0 4) ⊓ exJ 20 (incl.onBoundedFormula (pairIn 5 0 20) ⊓ memJ 20 6)) ⊓
        eqJ 1 7)
    have hStepB : StepSafeJ bF :=
      bandJ_sup
        (bandJ_inf (bandJ_inf (bandJ_inf (bandJ_memJ (Or.inl (by omega)) (Or.inl (by omega)))
          (bandJ_of_band (band_pairIn (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega)))))
          (bandJ_of_band (band_pairIn (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega)))))
          (bandJ_memJ (Or.inl (by omega)) (Or.inl (by omega))))
        (bandJ_inf (bandJ_not (bandJ_inf (bandJ_inf (bandJ_memJ (Or.inl (by omega)) (Or.inl (by omega)))
          (bandJ_of_band (band_pairIn (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega)))))
          (bandJ_exJ (bandJ_inf (bandJ_of_band (band_pairIn (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega))))
            (bandJ_memJ (Or.inl (by omega)) (Or.inl (by omega)))))))
          (bandJ_eqJ (Or.inl (by omega)) (Or.inl (by omega))))
    let envB : ℕ → M := Function.update (Function.update (Function.update (Function.update
      (Function.update (Function.update (fun _ => A) 2 A) 3 R) 4 q) 5 e) 6 κssn) 7 e₀
    have hb_r : ∀ q' y : M, Formula.Realize bF (Function.update (Function.update envB 0 q') 1 y) ↔
        (MemZ q' A ∧ PairInZ R q' q ∧ PairInZ e q' y ∧ MemZ y κssn) ∨
        (¬ (MemZ q' A ∧ PairInZ R q' q ∧ ∃ y' : M, PairInZ e q' y' ∧ MemZ y' κssn) ∧ y = e₀) := fun q' y => by
      simp only [bF, Formula.realize_sup, Formula.realize_inf, Formula.realize_not, realize_exJ,
        realize_memJ, realize_eqJ, realize_onBoundedFormula_formula,
        r_pairIn (f := 3) (a := 0) (b := 4) _ (by omega)
          ⟨by omega, by omega, by omega, by omega⟩ ⟨by omega, by omega, by omega⟩,
        r_pairIn (f := 5) (a := 0) (b := 1) _ (by omega)
          ⟨by omega, by omega, by omega, by omega⟩ ⟨by omega, by omega, by omega⟩,
        r_pairIn (f := 5) (a := 0) (b := 20) _ (by omega)
          ⟨by omega, by omega, by omega, by omega⟩ ⟨by omega, by omega, by omega⟩, envB]
      simp [and_assoc]
    have he₀κssn : MemZ e₀ κssn := by
      rcases ord_zero_le hM he₀ hκssnLim.1 with h | heq
      · exact h
      · exact absurd hκsnlt (heq ▸ he₀ κsn)
    obtain ⟨fb, _, hfb_pair⟩ := ax_graphJ hM bF hStepB u2 envB (fun q' _ => by
      by_cases hcond : MemZ q' A ∧ PairInZ R q' q ∧ ∃ y' : M, PairInZ e q' y' ∧ MemZ y' κssn
      · obtain ⟨hq'A, hRq', y', hy', hy'κ⟩ := hcond
        refine ⟨y', (hb_r q' y').mpr (Or.inl ⟨hq'A, hRq', hy', hy'κ⟩), fun z hz => ?_⟩
        rcases (hb_r q' z).mp hz with ⟨_, _, hz', _⟩ | ⟨hno, _⟩
        · exact heInj.1.2 q' z y' hq'A hz' hy'
        · exact absurd ⟨hq'A, hRq', y', hy', hy'κ⟩ hno
      · refine ⟨e₀, (hb_r q' e₀).mpr (Or.inr ⟨hcond, rfl⟩), fun z hz => ?_⟩
        rcases (hb_r q' z).mp hz with ⟨hq'A, hRq', hz', hz'κ⟩ | ⟨_, h⟩
        · exact absurd ⟨hq'A, hRq', z, hz', hz'κ⟩ hcond
        · exact h)
    have hfbFun : IsFunZ fb u2 κssn :=
      ⟨fun q' hq' => by
         by_cases hcond : MemZ q' A ∧ PairInZ R q' q ∧ ∃ y' : M, PairInZ e q' y' ∧ MemZ y' κssn
         · obtain ⟨hq'A, hRq', y', hy', hy'κ⟩ := hcond
           exact ⟨y', hy'κ, (hfb_pair q' y').mpr ⟨hq', (hb_r q' y').mpr (Or.inl ⟨hq'A, hRq', hy', hy'κ⟩)⟩⟩
         · exact ⟨e₀, he₀κssn, (hfb_pair q' e₀).mpr ⟨hq', (hb_r q' e₀).mpr (Or.inr ⟨hcond, rfl⟩)⟩⟩,
       fun q' y₁ y₂ _ h1 h2 => by
         rcases (hb_r q' y₁).mp ((hfb_pair q' y₁).mp h1).2 with ⟨hq'A, hRq', hy1, hy1κ⟩ | ⟨hno1, rfl⟩
         · rcases (hb_r q' y₂).mp ((hfb_pair q' y₂).mp h2).2 with ⟨_, _, hy2, _⟩ | ⟨hno2, _⟩
           · exact heInj.1.2 q' y₁ y₂ hq'A hy1 hy2
           · exact absurd ⟨hq'A, hRq', y₁, hy1, hy1κ⟩ hno2
         · rcases (hb_r q' y₂).mp ((hfb_pair q' y₂).mp h2).2 with ⟨hq'A, hRq', hy2, hy2κ⟩ | ⟨_, rfl⟩
           · exact absurd ⟨hq'A, hRq', y₂, hy2, hy2κ⟩ hno1
           · rfl⟩
    obtain ⟨γ, hγκssn, hγbnd⟩ := hκssnInacc.2.2 c2 u2 fb hc2κ hV2 hfbFun
    have hξκssn : MemZ ξ κssn := by
      rcases ord_trichotomy hM (ord_mem hθOrd hξθ) hκssnLim.1 with hlt | rfl | hgt
      · exact hlt
      · exfalso
        have hγθ : MemZ γ θ := hθOrd.1 ξ hξθ γ hγκssn
        obtain ⟨q', hq'A, hq'γ⟩ := heSurj γ hγθ
        have hRq'q : PairInZ R q' q := (heOrd q' q γ ξ hq'A hqA hq'γ hqe).mpr hγκssn
        have hq'u2 : MemZ q' u2 := hPred_sub_u2 q' hq'A hRq'q
        exact mem_irrefl hM γ (hγbnd q' γ hq'u2 ((hfb_pair q' γ).mpr ⟨hq'u2, (hb_r q' γ).mpr (Or.inl ⟨hq'A, hRq'q, hq'γ, hγκssn⟩)⟩))
      · exfalso
        have hγltξ : MemZ γ ξ := (ord_mem hθOrd hξθ).1 κssn hgt γ hγκssn
        have hγθ : MemZ γ θ := hθOrd.1 ξ hξθ γ hγltξ
        obtain ⟨q', hq'A, hq'γ⟩ := heSurj γ hγθ
        have hRq'q : PairInZ R q' q := (heOrd q' q γ ξ hq'A hqA hq'γ hqe).mpr hγltξ
        have hq'u2 : MemZ q' u2 := hPred_sub_u2 q' hq'A hRq'q
        exact mem_irrefl hM γ (hγbnd q' γ hq'u2 ((hfb_pair q' γ).mpr ⟨hq'u2, (hb_r q' γ).mpr (Or.inl ⟨hq'A, hRq'q, hq'γ, hγκssn⟩)⟩))
    exact (hCrit.2.2.2.2.2 ξ).mpr ⟨ssn, κssn, hssnw, hκssn, hξκssn⟩
  let injF : SFormulaJ := exJ 20 (exJ 21 (exJ 22 (exJ 23
    (memJ 20 2 ⊓ incl.onBoundedFormula (pairIn 3 20 21) ⊓ memJ 22 4 ⊓
      incl.onBoundedFormula (pairIn 21 22 0) ⊓
      allJ 25 (memJ 25 20 ⟹ ∼(exJ 26 (exJ 27 (incl.onBoundedFormula (pairIn 3 25 26) ⊓
        memJ 27 4 ⊓ incl.onBoundedFormula (pairIn 26 27 0))))) ⊓
      incl.onBoundedFormula (isPair 23 20 22) ⊓ incl.onBoundedFormula (pairIn 5 23 1)))))
  have hStepInj : StepSafeJ injF :=
    bandJ_exJ (bandJ_exJ (bandJ_exJ (bandJ_exJ (bandJ_inf (bandJ_inf (bandJ_inf
      (bandJ_inf (bandJ_inf (bandJ_inf
        (bandJ_memJ (Or.inl (by omega)) (Or.inl (by omega)))
        (bandJ_of_band (band_pairIn (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega)))))
        (bandJ_memJ (Or.inl (by omega)) (Or.inl (by omega))))
        (bandJ_of_band (band_pairIn (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega)))))
        (bandJ_allJ (bandJ_imp (bandJ_memJ (Or.inl (by omega)) (Or.inl (by omega)))
          (bandJ_not (bandJ_exJ (bandJ_exJ (bandJ_inf (bandJ_inf
            (bandJ_of_band (band_pairIn (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega))))
            (bandJ_memJ (Or.inl (by omega)) (Or.inl (by omega))))
            (bandJ_of_band (band_pairIn (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega)))))))))))
        (bandJ_of_band (band_isPair (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega)))))
        (bandJ_of_band (band_pairIn (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega))))))))
  let envInj : ℕ → M := Function.update (Function.update (Function.update
    (Function.update (fun _ => w) 2 w) 3 I) 4 v) 5 e
  have hinj_r : ∀ γ ξ : M, Formula.Realize injF (Function.update (Function.update envInj 0 γ) 1 ξ) ↔
      ∃ n in_map γb q : M, MemZ n w ∧ PairInZ I n in_map ∧ MemZ γb v ∧ PairInZ in_map γb γ ∧
        (∀ m : M, MemZ m n → ¬ ∃ im a : M, PairInZ I m im ∧ MemZ a v ∧ PairInZ im a γ) ∧
        IsPairZ q n γb ∧ PairInZ e q ξ := fun γ ξ => by
    simp only [injF, realize_exJ, realize_allJ, Formula.realize_inf, Formula.realize_imp, Formula.realize_not,
      realize_memJ, realize_onBoundedFormula_formula,
      r_pairIn (f := 3) (a := 20) (b := 21) _ (by omega)
        ⟨by omega, by omega, by omega, by omega⟩ ⟨by omega, by omega, by omega⟩,
      r_pairIn (f := 21) (a := 22) (b := 0) _ (by omega)
        ⟨by omega, by omega, by omega, by omega⟩ ⟨by omega, by omega, by omega⟩,
      r_pairIn (f := 3) (a := 25) (b := 26) _ (by omega)
        ⟨by omega, by omega, by omega, by omega⟩ ⟨by omega, by omega, by omega⟩,
      r_pairIn (f := 26) (a := 27) (b := 0) _ (by omega)
        ⟨by omega, by omega, by omega, by omega⟩ ⟨by omega, by omega, by omega⟩,
      r_isPair (z := 23) (a := 20) (b := 22) _ (by omega) ⟨by omega, by omega, by omega⟩ ⟨by omega, by omega⟩,
      r_pairIn (f := 5) (a := 23) (b := 1) _ (by omega)
        ⟨by omega, by omega, by omega, by omega⟩ ⟨by omega, by omega, by omega⟩, envInj]
    simp [and_assoc]
  have hleast_pre : ∀ γ : M, MemZ γ μ →
      ∃ n in_map γb q ξ : M, MemZ n w ∧ PairInZ I n in_map ∧ MemZ γb v ∧ PairInZ in_map γb γ ∧
        (∀ m : M, MemZ m n → ¬ ∃ im a : M, PairInZ I m im ∧ MemZ a v ∧ PairInZ im a γ) ∧
        IsPairZ q n γb ∧ MemZ q A ∧ MemZ ξ θ ∧ PairInZ e q ξ := by
    intro γ hγμ
    let stF : SFormulaJ := exJ 20 (exJ 21 (incl.onBoundedFormula (pairIn 1 0 20) ⊓ memJ 21 2 ⊓
      incl.onBoundedFormula (pairIn 20 21 3)))
    have hSafeSt : SafeJ stF :=
      bandJ_exJ (bandJ_exJ (bandJ_inf (bandJ_inf
        (bandJ_of_band (band_pairIn (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega))))
        (bandJ_memJ (Or.inl (by omega)) (Or.inl (by omega))))
        (bandJ_of_band (band_pairIn (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega))))))
    let envSt : ℕ → M := Function.update (Function.update (Function.update (fun _ => I) 1 I) 2 v) 3 γ
    obtain ⟨St, hSt⟩ := ax_sepJ hM stF 0 (by omega) hSafeSt w envSt
    have hStspec : ∀ n : M, MemZ n St ↔ MemZ n w ∧ ∃ im a : M, PairInZ I n im ∧ MemZ a v ∧ PairInZ im a γ := fun n => by
      rw [hSt n]; refine and_congr_right fun _ => ?_
      simp [stF, realize_exJ, Formula.realize_inf, realize_memJ, realize_onBoundedFormula_formula,
        r_pairIn (f := 1) (a := 0) (b := 20) _ (by omega)
          ⟨by omega, by omega, by omega, by omega⟩ ⟨by omega, by omega, by omega⟩,
        r_pairIn (f := 20) (a := 21) (b := 3) _ (by omega)
          ⟨by omega, by omega, by omega, by omega⟩ ⟨by omega, by omega, by omega⟩, envSt, and_assoc]
    obtain ⟨n₀, i₀', a₀, hn₀, hi₀', ha₀, hγ₀⟩ := hOm.2.2.2.1 γ (hOm.1 μ hμN γ hγμ)
    obtain ⟨n, hnSt, hmin⟩ := ax_found hM St ⟨n₀, (hStspec n₀).mpr ⟨hn₀, i₀', a₀, hi₀', ha₀, hγ₀⟩⟩
    obtain ⟨hnw, in_map, γb, hin, hγbv, hγbγ⟩ := (hStspec n).mp hnSt
    obtain ⟨μn, hμnv, hpμn⟩ := iterPath_ex hM hw hFhom he₀w hnw (ord_zero_le hM he₀ (ord_mem (omega_ord hM hw) hnw)) hμ₀v
    have hinμ : PairInZ in_map μn μ := iterPath_omegaIterate hM hw hFhom hOm hμ₀v hpμn hi₀ hin hi₀μ
    obtain ⟨gn, hgn, gnHom⟩ := hOm.2.1 n hnw; rw [hOm.2.2.1 n gn in_map hnw hgn hin] at gnHom
    have hγbμn : MemZ γb μn := (gnHom.2 γb μn γ μ hγbv hμnv hγbγ hinμ).1.mpr hγμ
    obtain ⟨q, hq⟩ := exists_kpair hM n γb
    have hqA : MemZ q A := (hA_mem q).mpr ⟨n, γb, μn, hnw, hpμn, hγbμn, hq⟩
    obtain ⟨ξ, hξθ, hqe⟩ := heInj.1.1 q hqA
    exact ⟨n, in_map, γb, q, ξ, hnw, hin, hγbv, hγbγ,
      fun m hmn hex => hmin m hmn ((hStspec m).mpr ⟨(omega_ord hM hw).1 n hnw m hmn, hex⟩),
      hq, hqA, hξθ, hqe⟩
  obtain ⟨hμlam, _, hμlam_pair⟩ := ax_graphJ hM injF hStepInj μ envInj (fun γ hγμ => by
    obtain ⟨n, in_map, γb, q, ξ, hnw, hin, hγbv, hγbγ, hmin, hq, hqA, _, hqe⟩ := hleast_pre γ hγμ
    refine ⟨ξ, (hinj_r γ ξ).mpr ⟨n, in_map, γb, q, hnw, hin, hγbv, hγbγ, hmin, hq, hqe⟩, fun ξ' hξ' => ?_⟩
    obtain ⟨n', in', γb', q', hn'w, hin', hγb'v, hγb'γ, hmin', hq', hq'e⟩ := (hinj_r γ ξ').mp hξ'
    have hneq : n' = n := by
      rcases ord_trichotomy hM (ord_mem (omega_ord hM hw) hn'w) (ord_mem (omega_ord hM hw) hnw) with h | h | h
      · exact absurd ⟨in', γb', hin', hγb'v, hγb'γ⟩ (hmin n' h)
      · exact h
      · exact absurd ⟨in_map, γb, hin, hγbv, hγbγ⟩ (hmin' n h)
    subst hneq
    have hineq : in' = in_map := hOm.2.2.1 n' in' in_map hn'w hin' hin
    subst hineq
    obtain ⟨g, hg, gHom⟩ := hOm.2.1 n' hn'w; rw [hOm.2.2.1 n' g in' hn'w hg hin'] at gHom
    have hγbeq : γb' = γb := (gHom.2 γb' γb γ γ hγb'v hγbv hγb'γ hγbγ).2.mpr rfl
    have hqeq : q' = q := kpair_uniq hM (hγbeq ▸ hq') hq
    exact heInj.1.2 q ξ' ξ hqA (hqeq ▸ hq'e) hqe)
  refine ⟨hμlam, ⟨fun γ hγμ => ?_, fun γ ξ₁ ξ₂ hγμ h1 h2 => ?_⟩, fun γ₁ γ₂ ξ hγ1 hγ2 h1 h2 => ?_⟩
  · obtain ⟨n, in_map, γb, q, ξ, hnw, hin, hγbv, hγbγ, hmin, hq, _, hξθ, hqe⟩ := hleast_pre γ hγμ
    exact ⟨ξ, hθ_sub_lam ξ hξθ, (hμlam_pair γ ξ).mpr ⟨hγμ, (hinj_r γ ξ).mpr ⟨n, in_map, γb, q, hnw, hin, hγbv, hγbγ, hmin, hq, hqe⟩⟩⟩
  · obtain ⟨n1, in1, γb1, q1, hn1, hin1, hγb1v, hγb1γ, hmin1, hq1, hq1e⟩ := (hinj_r γ ξ₁).mp ((hμlam_pair γ ξ₁).mp h1).2
    obtain ⟨n2, in2, γb2, q2, hn2, hin2, hγb2v, hγb2γ, hmin2, hq2, hq2e⟩ := (hinj_r γ ξ₂).mp ((hμlam_pair γ ξ₂).mp h2).2
    have hneq : n1 = n2 := by
      rcases ord_trichotomy hM (ord_mem (omega_ord hM hw) hn1) (ord_mem (omega_ord hM hw) hn2) with h | h | h
      · exact absurd ⟨in1, γb1, hin1, hγb1v, hγb1γ⟩ (hmin2 n1 h)
      · exact h
      · exact absurd ⟨in2, γb2, hin2, hγb2v, hγb2γ⟩ (hmin1 n2 h)
    subst hneq
    have hineq : in1 = in2 := hOm.2.2.1 n1 in1 in2 hn1 hin1 hin2
    subst hineq
    obtain ⟨g, hg, gHom⟩ := hOm.2.1 n1 hn1; rw [hOm.2.2.1 n1 g in1 hn1 hg hin1] at gHom
    have hγbeq : γb1 = γb2 := (gHom.2 γb1 γb2 γ γ hγb1v hγb2v hγb1γ hγb2γ).2.mpr rfl
    have hqeq : q1 = q2 := kpair_uniq hM (hγbeq ▸ hq1) hq2
    obtain ⟨μ1, hμ1v, hpμ1⟩ := iterPath_ex hM hw hFhom he₀w hn1 (ord_zero_le hM he₀ (ord_mem (omega_ord hM hw) hn1)) hμ₀v
    have hinμ := iterPath_omegaIterate hM hw hFhom hOm hμ₀v hpμ1 hi₀ hin1 hi₀μ
    have hq2A : MemZ q2 A := (hA_mem q2).mpr ⟨n1, γb2, μ1, hn1, hpμ1, (gHom.2 γb2 μ1 γ μ hγb2v hμ1v hγb2γ hinμ).1.mpr hγμ, hq2⟩
    exact heInj.1.2 q2 ξ₁ ξ₂ hq2A (hqeq ▸ hq1e) hq2e
  · obtain ⟨n1, in1, γb1, q1, hn1, hin1, hγb1v, hγb1γ, _, hq1, hq1e⟩ := (hinj_r γ₁ ξ).mp ((hμlam_pair γ₁ ξ).mp h1).2
    obtain ⟨n2, in2, γb2, q2, hn2, hin2, hγb2v, hγb2γ, _, hq2, hq2e⟩ := (hinj_r γ₂ ξ).mp ((hμlam_pair γ₂ ξ).mp h2).2
    obtain ⟨g1, hg1, g1Hom⟩ := hOm.2.1 n1 hn1; rw [hOm.2.2.1 n1 g1 in1 hn1 hg1 hin1] at g1Hom
    obtain ⟨g2, hg2, g2Hom⟩ := hOm.2.1 n2 hn2; rw [hOm.2.2.1 n2 g2 in2 hn2 hg2 hin2] at g2Hom
    obtain ⟨μ1, hμ1v, hpμ1⟩ := iterPath_ex hM hw hFhom he₀w hn1 (ord_zero_le hM he₀ (ord_mem (omega_ord hM hw) hn1)) hμ₀v
    obtain ⟨μ2, hμ2v, hpμ2⟩ := iterPath_ex hM hw hFhom he₀w hn2 (ord_zero_le hM he₀ (ord_mem (omega_ord hM hw) hn2)) hμ₀v
    have hq1A : MemZ q1 A := (hA_mem q1).mpr ⟨n1, γb1, μ1, hn1, hpμ1,
      (g1Hom.2 γb1 μ1 γ₁ μ hγb1v hμ1v hγb1γ (iterPath_omegaIterate hM hw hFhom hOm hμ₀v hpμ1 hi₀ hin1 hi₀μ)).1.mpr hγ1, hq1⟩
    have hq2A : MemZ q2 A := (hA_mem q2).mpr ⟨n2, γb2, μ2, hn2, hpμ2,
      (g2Hom.2 γb2 μ2 γ₂ μ hγb2v hμ2v hγb2γ (iterPath_omegaIterate hM hw hFhom hOm hμ₀v hpμ2 hi₀ hin2 hi₀μ)).1.mpr hγ2, hq2⟩
    have hqeq : q1 = q2 := heInj.2 q1 q2 ξ hq1A hq2A hq1e hq2e
    obtain ⟨rfl, rfl⟩ := kpair_inj hM hq1 (hqeq ▸ hq2)
    have hineq : in1 = in2 := hOm.2.2.1 n1 in1 in2 hn1 hin1 hin2
    exact g1Hom.1.1.2 γb1 γ₁ γ₂ hγb1v hγb1γ (hineq ▸ hγb2γ)

/-- Main theorem of Camp 3d-3b: Schlutzenberg's satisfaction-free `ω`-th iterate structure package. -/
theorem reinhardt_omega_iterate_structure_proof [Nonempty M]
    (w seq κ₀ lam β s v f₀ F : M)
    (hCrit : IsCritSeqJ w seq κ₀ lam)
    (hβ : IsLimOrdZ β) (hlamβ : SubZ lam β) (hjβ : jApp β = β)
    (hs : IsVSeqZ s β) (hv : PairInZ s β v)
    (hIter : IsIterSeqZ w F f₀ v s β)
    (hf₀ : ∀ x : M, MemZ x v → PairInZ f₀ x (jApp x))
    (hFstep : ∀ n s_n fn fnext : M, MemZ n w → IsSuccZ s_n n →
      PairInZ F n fn → PairInZ F s_n fnext → fnext = jApp fn) :
    ∃ N I jw K μ : M,
      IsOmegaIterateZ w F v N I jw ∧
      jApp N = N ∧
      jApp jw = jw ∧
      (∀ m sm im ism : M, MemZ m w → IsSuccZ sm m →
        PairInZ I m im → PairInZ I sm ism → jApp im = ism) ∧
      (∀ n : M, MemZ n w → ∃ kn : M, PairInZ K n kn ∧ IsMemHomZ kn N N) ∧
      (∀ n k₁ k₂ : M, MemZ n w → PairInZ K n k₁ → PairInZ K n k₂ → k₁ = k₂) ∧
      (∀ e k₀ : M, IsEmpZ e → PairInZ K e k₀ → ∀ y : M, MemZ y N → PairInZ k₀ y (jApp y)) ∧
      (∀ n s_n kn knext : M, MemZ n w → IsSuccZ s_n n →
        PairInZ K n kn → PairInZ K s_n knext → knext = jApp kn) ∧
      (∀ n s_n kn κn κnext : M, MemZ n w → IsSuccZ s_n n →
        PairInZ K n kn → PairInZ seq n κn → PairInZ seq s_n κnext →
        (∀ α : M, MemZ α κn → PairInZ kn α α) ∧ PairInZ kn κn κnext) ∧
      (∀ m im x y n kn : M, MemZ m w → PairInZ I m im → MemZ x v → PairInZ im x y →
        MemZ n w → (MemZ m n ∨ m = n) → PairInZ K n kn → PairInZ kn y y) ∧
      (∀ n κn u in_map x : M, MemZ n w → PairInZ seq n κn → PairInZ s κn u →
        PairInZ I n in_map → MemZ x u → PairInZ in_map x x) ∧
      (∀ e i₀ : M, IsEmpZ e → PairInZ I e i₀ → PairInZ i₀ κ₀ lam) ∧
      (∀ α : M, MemZ α lam → PairInZ jw α α) ∧
      (∃ y : M, PairInZ jw lam y ∧ MemZ lam y) ∧
      IsRelHartogsZ μ lam N ∧
      InjectsZ μ lam ∧
      (∀ e i₀ α u : M, IsEmpZ e → PairInZ I e i₀ → MemZ α lam → PairInZ s α u →
        ∃ g : M, MemZ g N ∧ IsFunZ g u N ∧
          ∀ x y : M, MemZ x u → (PairInZ g x y ↔ PairInZ i₀ x y)) ∧
      (∀ e i₀ : M, IsEmpZ e → PairInZ I e i₀ →
        ¬ ∃ g : M, MemZ g N ∧ IsFunZ g lam N ∧
          ∀ ξ y : M, MemZ ξ lam → PairInZ i₀ ξ y → PairInZ g ξ y) ∧
      (¬ ∃ g : M, MemZ g N ∧ IsFunZ g lam N ∧
        ∀ ξ : M, MemZ ξ lam → PairInZ g ξ (jApp ξ)) := by
  have hw : IsOmegaZ w := hIter.1
  obtain ⟨e₀, he₀, he₀w⟩ := hw.1.1
  have hFzero : PairInZ F e₀ f₀ := hIter.2.2.2.2.2.2.1 e₀ he₀
  have ⟨hjw, hjs, hjv, hFhom, hF_ordLe, hF_rankExact, _⟩ := iterSeq_props hM hβ hjβ hs hv hIter hf₀ hFstep
  have hvAt : IsVAtZ v β := ⟨hβ.1, s, hs, hv⟩
  have hvTrans : IsTransZ v := vat_trans hM hvAt
  -- 1. Build `(N, I, jw)` and prove `j`-invariance
  obtain ⟨N, I, jw, hOm⟩ := exists_omegaIterate hM hβ hjβ hs hv hIter hf₀ hFstep
  obtain ⟨hjN, hjjw, hjI⟩ := omegaIterate_j_invariance hM hβ hjβ hs hv hIter hf₀ hFstep hOm
  -- 2. Build `K = ⟨j_n ↾ N | n ∈ w⟩` and prove `IsMemHomZ` and `PairInZ`-preservation
  let k0F : SFormulaJ := Term.equal (jTerm 0) (Term.var 1)
  have hStepK0 : StepSafeJ k0F := bandJ_jEq (Or.inl (by omega)) (Or.inl (by omega))
  obtain ⟨k₀, hk₀_mem, hk₀_pair⟩ := ax_graphJ hM k0F hStepK0 N (fun _ => N) (fun y _ =>
    ⟨jApp y, by simp [k0F, Formula.realize_equal, realize_jTerm, Term.realize_var],
     fun z hz => by simpa [k0F, Formula.realize_equal, realize_jTerm, Term.realize_var, eq_comm] using hz⟩)
  have hk₀_iff : ∀ y z : M, PairInZ k₀ y z ↔ MemZ y N ∧ z = jApp y := fun y z => by
    rw [hk₀_pair y z]; simp [k0F, Formula.realize_equal, realize_jTerm, Term.realize_var, eq_comm]
  have hk₀_hom : IsMemHomZ k₀ N N := by
    refine ⟨⟨⟨fun y hyN => ⟨jApp y, hjN ▸ (j_mem hM y N).mp hyN, (hk₀_iff y (jApp y)).mpr ⟨hyN, rfl⟩⟩,
      fun y z₁ z₂ _ h1 h2 => ((hk₀_iff y z₁).mp h1).2.trans ((hk₀_iff y z₂).mp h2).2.symm⟩,
      fun p hp => by
        obtain ⟨y, z, hyN, hq, hr⟩ := (hk₀_mem p).mp hp
        have hz : z = jApp y := by simpa [k0F, Formula.realize_equal, realize_jTerm, Term.realize_var, eq_comm] using hr
        exact ⟨y, z, hyN, hz ▸ hjN ▸ (j_mem hM y N).mp hyN, hq⟩⟩,
      fun x y hx hy _ _ h1 h2 => by
        rw [((hk₀_iff x hx).mp h1).2, ((hk₀_iff y hy).mp h2).2]
        exact ⟨j_mem hM x y, ⟨fun h => h ▸ rfl, j_inj hM⟩⟩⟩
  let stepKF : SFormulaJ := Term.equal (jTerm 23) (Term.var 24)
  have hStepK : StepSafeJ stepKF := bandJ_jEq (Or.inl (by omega)) (Or.inl (by omega))
  have hStepKFv : ∀ k : ℕ, k ∈ stepKF.freeVarFinset → k = 23 ∨ k = 24 := fun _ hk => mem_freeVarFinset_jEq hk
  obtain ⟨K, hKtot, hKuniq, hKzero, hKstep⟩ := omega_recJ hM hw stepKF hStepK hStepKFv jApp
    (fun env y₁ y₂ => by simp [stepKF, Formula.realize_equal, realize_jTerm, Term.realize_var, eq_comm]) k₀
  have hK_hom : ∀ n kn : M, MemZ n w → PairInZ K n kn → IsMemHomZ kn N N := by
    let pF : SFormulaJ := allJ 20 (incl.onBoundedFormula (pairIn 1 0 20) ⟹ incl.onBoundedFormula (isMemHomF 20 2 2))
    have hSafe : SafeJ pF :=
      bandJ_allJ (bandJ_imp (bandJ_of_band (band_pairIn (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega))))
        (bandJ_of_band (band_isMemHomF (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega)))))
    let env : ℕ → M := Function.update (Function.update (fun _ => K) 1 K) 2 N
    have hr : ∀ n : M, Formula.Realize pF (Function.update env 0 n) ↔
        ∀ kn : M, PairInZ K n kn → IsMemHomZ kn N N := fun n => by
      simp only [pF, realize_allJ, Formula.realize_imp, realize_onBoundedFormula_formula,
        r_pairIn (f := 1) (a := 0) (b := 20) _ (by omega)
          ⟨by omega, by omega, by omega, by omega⟩ ⟨by omega, by omega, by omega⟩,
        r_isMemHomF (h := 20) (A := 2) (B := 2) _ (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega)), env]
      simp
    intro n kn hnw hkn
    refine (hr n).mp (omega_indJ hM hw pF hSafe env
      (fun e he => (hr e).mpr fun g hg => hKuniq e g k₀ (emp_uniq hM he he₀ ▸ he₀w) hg (hKzero e he) ▸ hk₀_hom)
      (fun m sm hmw hsm ih => (hr sm).mpr fun g hg => by
        obtain ⟨km, hkm⟩ := hKtot m hmw
        rw [hKstep m sm km g hmw hsm hkm hg]
        simpa [hjN] using j_memHom hM ((hr m).mp ih km hkm)) n hnw) kn hkn
  have hK_pairInPres : ∀ n kn g a b g' a' b' : M, MemZ n w → PairInZ K n kn →
      MemZ g N → MemZ a N → MemZ b N →
      PairInZ kn g g' → PairInZ kn a a' → PairInZ kn b b' → PairInZ g a b → PairInZ g' a' b' := by
    let pF : SFormulaJ := allJ 20 (incl.onBoundedFormula (pairIn 1 0 20) ⟹ incl.onBoundedFormula (isPairInPresF 20 2))
    have hSafe : SafeJ pF :=
      bandJ_allJ (bandJ_imp (bandJ_of_band (band_pairIn (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega))))
        (bandJ_of_band (band_isPairInPresF (Or.inl (by omega)) (Or.inl (by omega)))))
    let env : ℕ → M := Function.update (Function.update (fun _ => K) 1 K) 2 N
    have hr : ∀ n : M, Formula.Realize pF (Function.update env 0 n) ↔
        ∀ kn : M, PairInZ K n kn → ∀ g a b g' a' b' : M, MemZ g N → MemZ a N → MemZ b N →
          PairInZ kn g g' → PairInZ kn a a' → PairInZ kn b b' → PairInZ g a b → PairInZ g' a' b' := fun n => by
      simp only [pF, realize_allJ, Formula.realize_imp, realize_onBoundedFormula_formula,
        r_pairIn (f := 1) (a := 0) (b := 20) _ (by omega)
          ⟨by omega, by omega, by omega, by omega⟩ ⟨by omega, by omega, by omega⟩,
        r_isPairInPresF (f := 20) (u := 2) _ (Or.inl (by omega)) (Or.inl (by omega)), env]
      simp
    intro n kn g a b g' a' b' hnw hkn
    refine (hr n).mp (omega_indJ hM hw pF hSafe env
      (fun e he => (hr e).mpr fun k1 hk1 g1 a1 b1 g1' a1' b1' _ _ _ h1 h2 h3 hp => by
        rw [hKuniq e k1 k₀ (emp_uniq hM he he₀ ▸ he₀w) hk1 (hKzero e he)] at h1 h2 h3
        rw [((hk₀_iff g1 g1').mp h1).2, ((hk₀_iff a1 a1').mp h2).2, ((hk₀_iff b1 b1').mp h3).2]
        exact (j_pairIn hM g1 a1 b1).mp hp)
      (fun m sm hmw hsm ih => (hr sm).mpr fun k1 hk1 => by
        obtain ⟨km, hkm⟩ := hKtot m hmw
        rw [hKstep m sm km k1 hmw hsm hkm hk1]
        simpa [hjN] using j_pairInPres hM ((hr m).mp ih km hkm)) n hnw) kn hkn g a b g' a' b'
  -- 3. Import Camp 3a (`reinhardt_critical_seq_measurable`) and identify `(w, seq, κ₀, lam)`
  obtain ⟨w', seq', κ₀', lam', hCrit', hκ₀lt', hjfixV₀', hseqInc', hseqProps', hlamCard', _, hjlam', _⟩ :=
    KunenZF.reinhardt_critical_seq_measurable hM
  have hweq : w = w' := ax_ext hM w w' fun z => ⟨fun hz => hCrit.1.2 w' hCrit'.1.1 z hz, fun hz => hCrit'.1.2 w hCrit.1.1 z hz⟩
  subst hweq
  have hκ₀eq : κ₀ = κ₀' := by
    rcases ord_trichotomy hM hCrit.2.1.1 hCrit'.2.1.1 with hlt | heq | hgt
    · exact absurd (hCrit'.2.1.2.2 κ₀ hlt) hCrit.2.1.2.1
    · exact heq
    · exact absurd (hCrit.2.1.2.2 κ₀' hgt) hCrit'.2.1.2.1
  subst hκ₀eq
  have hseq_eq : ∀ n y : M, MemZ n w → (PairInZ seq n y ↔ PairInZ seq' n y) := by
    let pF : SFormulaJ := allJ 20 (incl.onBoundedFormula (pairIn 1 0 20) ⇔ incl.onBoundedFormula (pairIn 2 0 20))
    have hSafe : SafeJ pF :=
      bandJ_allJ (bandJ_iff
        (bandJ_of_band (band_pairIn (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega))))
        (bandJ_of_band (band_pairIn (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega)))))
    let env : ℕ → M := Function.update (Function.update (fun _ => seq) 1 seq) 2 seq'
    have hr : ∀ n : M, Formula.Realize pF (Function.update env 0 n) ↔
        ∀ y : M, PairInZ seq n y ↔ PairInZ seq' n y := fun n => by
      simp only [pF, realize_allJ, Formula.realize_iff, realize_onBoundedFormula_formula,
        r_pairIn (f := 1) (a := 0) (b := 20) _ (by omega)
          ⟨by omega, by omega, by omega, by omega⟩ ⟨by omega, by omega, by omega⟩,
        r_pairIn (f := 2) (a := 0) (b := 20) _ (by omega)
          ⟨by omega, by omega, by omega, by omega⟩ ⟨by omega, by omega, by omega⟩, env]
      simp
    intro n y hnw
    refine (hr n).mp (omega_indJ hM hw pF hSafe env
      (fun e he => (hr e).mpr fun z =>
        ⟨fun h => hCrit.2.2.1.2 e z κ₀ (emp_uniq hM he he₀ ▸ he₀w) h (hCrit.2.2.2.1 e he) ▸ hCrit'.2.2.2.1 e he,
         fun h => hCrit'.2.2.1.2 e z κ₀ (emp_uniq hM he he₀ ▸ he₀w) h (hCrit'.2.2.2.1 e he) ▸ hCrit.2.2.2.1 e he⟩)
      (fun m sm hmw hsm ih => (hr sm).mpr fun z => by
        have hsmw : MemZ sm w := by obtain ⟨s', hs', hs'w⟩ := hw.1.2 m hmw; exact succ_uniq hM hsm hs' ▸ hs'w
        obtain ⟨ym, _, hym⟩ := hCrit.2.2.1.1 m hmw
        have hym' : PairInZ seq' m ym := ((hr m).mp ih ym).mp hym
        obtain ⟨ysm, _, hysm⟩ := hCrit.2.2.1.1 sm hsmw
        obtain ⟨ysm', _, hysm'⟩ := hCrit'.2.2.1.1 sm hsmw
        have hysmeq : ysm = ysm' :=
          (hCrit.2.2.2.2.1 m sm ym ysm hmw hsm hym hysm).trans
            (hCrit'.2.2.2.2.1 m sm ym ysm' hmw hsm hym' hysm').symm
        exact ⟨fun h => hCrit.2.2.1.2 sm z ysm hsmw h hysm ▸ hysmeq ▸ hysm',
          fun h => hCrit'.2.2.1.2 sm z ysm' hsmw h hysm' ▸ hysmeq.symm ▸ hysm⟩) n hnw) y
  have hlameq : lam = lam' := ax_ext hM lam lam' fun z => by
    rw [hCrit.2.2.2.2.2 z, hCrit'.2.2.2.2.2 z]
    exact exists_congr fun n => exists_congr fun y =>
      ⟨fun ⟨hnw, hny, hzy⟩ => ⟨hnw, (hseq_eq n y hnw).mp hny, hzy⟩,
       fun ⟨hnw, hny, hzy⟩ => ⟨hnw, (hseq_eq n y hnw).mpr hny, hzy⟩⟩
  subst hlameq
  have hseqInc : ∀ n sn y₁ y₂ : M, MemZ n w → IsSuccZ sn n → PairInZ seq n y₁ → PairInZ seq sn y₂ → MemZ y₁ y₂ :=
    fun n sn y₁ y₂ hnw hsn h1 h2 => by
      have hsnw : MemZ sn w := by obtain ⟨s', hs', hs'w⟩ := hw.1.2 n hnw; exact succ_uniq hM hsn hs' ▸ hs'w
      exact hseqInc' n sn y₁ y₂ hnw hsn ((hseq_eq n y₁ hnw).mp h1) ((hseq_eq sn y₂ hsnw).mp h2)
  have hseqProps : ∀ n y : M, MemZ n w → PairInZ seq n y →
      IsRegularCardZ y ∧ IsInaccessibleZ y ∧ IsMeasurableZ y :=
    fun n y hnw hny => hseqProps' n y hnw ((hseq_eq n y hnw).mp hny)
  have hseq_lt_lam : ∀ n κn : M, MemZ n w → PairInZ seq n κn → MemZ κn lam := by
    intro n κn hnw hny
    obtain ⟨sn, hsn, hsnw⟩ := hw.1.2 n hnw
    obtain ⟨κnext, _, hnext⟩ := hCrit.2.2.1.1 sn hsnw
    exact (hCrit.2.2.2.2.2 κn).mpr ⟨sn, κnext, hsnw, hnext, hseqInc n sn κn κnext hnw hsn hny hnext⟩
  have hseq_mono : ∀ m n κm κn : M, MemZ m w → MemZ n w → (MemZ m n ∨ m = n) →
      PairInZ seq m κm → PairInZ seq n κn → MemZ κm κn ∨ κm = κn := by
    let pF : SFormulaJ := allJ 20 (allJ 21 (allJ 22
      ((memJ 20 1 ⊓ (memJ 20 0 ⊔ eqJ 20 0) ⊓ incl.onBoundedFormula (pairIn 2 20 21) ⊓
        incl.onBoundedFormula (pairIn 2 0 22)) ⟹ (memJ 21 22 ⊔ eqJ 21 22))))
    have hSafe : SafeJ pF :=
      bandJ_allJ (bandJ_allJ (bandJ_allJ (bandJ_imp (bandJ_inf (bandJ_inf (bandJ_inf
        (bandJ_memJ (Or.inl (by omega)) (Or.inl (by omega)))
        (bandJ_sup (bandJ_memJ (Or.inl (by omega)) (Or.inl (by omega)))
          (bandJ_eqJ (Or.inl (by omega)) (Or.inl (by omega)))))
        (bandJ_of_band (band_pairIn (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega)))))
        (bandJ_of_band (band_pairIn (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega)))))
        (bandJ_sup (bandJ_memJ (Or.inl (by omega)) (Or.inl (by omega)))
          (bandJ_eqJ (Or.inl (by omega)) (Or.inl (by omega)))))))
    let env : ℕ → M := Function.update (Function.update (fun _ => w) 1 w) 2 seq
    have hr : ∀ n : M, Formula.Realize pF (Function.update env 0 n) ↔
        ∀ m κm κn : M, MemZ m w → (MemZ m n ∨ m = n) → PairInZ seq m κm → PairInZ seq n κn →
          MemZ κm κn ∨ κm = κn := fun n => by
      simp only [pF, realize_allJ, Formula.realize_imp, Formula.realize_inf, Formula.realize_sup,
        realize_memJ, realize_eqJ, realize_onBoundedFormula_formula,
        r_pairIn (f := 2) (a := 20) (b := 21) _ (by omega)
          ⟨by omega, by omega, by omega, by omega⟩ ⟨by omega, by omega, by omega⟩,
        r_pairIn (f := 2) (a := 0) (b := 22) _ (by omega)
          ⟨by omega, by omega, by omega, by omega⟩ ⟨by omega, by omega, by omega⟩, env]
      simp [and_imp]
    intro m n κm κn hmw hnw hmn hkm hkn
    refine (hr n).mp (omega_indJ hM hw pF hSafe env
      (fun e he => (hr e).mpr fun m' κm' κe hm' hme h1 h2 => by
        have hm'e : m' = e := by rcases hme with h | h; exact absurd h (he m'); exact h
        subst hm'e; exact Or.inr (hCrit.2.2.1.2 m' κm' κe hm' h1 h2))
      (fun k sk hkw hsk ih => (hr sk).mpr fun m' κm' κsk hm' hmsk h1 h2 => by
        rcases hmsk with hlt | rfl
        · obtain ⟨κk, _, hkk⟩ := hCrit.2.2.1.1 k hkw
          have hle := (hr k).mp ih m' κm' κk hm' ((hsk m').mp hlt) h1 hkk
          have hstep := hseqInc k sk κk κsk hkw hsk hkk h2
          have hskw : MemZ sk w := by obtain ⟨s', hs', hs'w⟩ := hw.1.2 k hkw; exact succ_uniq hM hsk hs' ▸ hs'w
          have hOrd := (hseqProps sk κsk hskw h2).1.1.1
          rcases hle with h | rfl
          · exact Or.inl (hOrd.1 κk hstep κm' h)
          · exact Or.inl hstep
        · exact Or.inr (hCrit.2.2.1.2 m' κm' κsk hm' h1 h2)) n hnw) m κm κn hmw hmn hkm hkn
  -- 4. `f_n ↾ V_{κ_n} = id` (`hF_fixV`) and `i_n ↾ V_{κ_n} = id` (Conjunct 11: `hI_fixV`)
  have hF_fixV : ∀ n κn u fn x : M, MemZ n w → PairInZ seq n κn → PairInZ s κn u →
      PairInZ F n fn → MemZ x u → PairInZ fn x x := by
    let pF : SFormulaJ := allJ 20 (allJ 21 (allJ 22
      ((incl.onBoundedFormula (pairIn 1 0 20) ⊓ incl.onBoundedFormula (pairIn 2 20 21) ⊓
        incl.onBoundedFormula (pairIn 3 0 22)) ⟹ incl.onBoundedFormula (isFixVAtF 22 21))))
    have hSafe : SafeJ pF :=
      bandJ_allJ (bandJ_allJ (bandJ_allJ (bandJ_imp (bandJ_inf (bandJ_inf
        (bandJ_of_band (band_pairIn (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega))))
        (bandJ_of_band (band_pairIn (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega)))))
        (bandJ_of_band (band_pairIn (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega)))))
        (bandJ_of_band (band_isFixVAtF (Or.inl (by omega)) (Or.inl (by omega)))))))
    let env : ℕ → M := Function.update (Function.update (Function.update (fun _ => seq) 1 seq) 2 s) 3 F
    have hr : ∀ n : M, Formula.Realize pF (Function.update env 0 n) ↔
        ∀ κn u fn : M, PairInZ seq n κn → PairInZ s κn u → PairInZ F n fn →
          ∀ x : M, MemZ x u → PairInZ fn x x := fun n => by
      simp only [pF, realize_allJ, Formula.realize_imp, Formula.realize_inf, realize_onBoundedFormula_formula,
        r_pairIn (f := 1) (a := 0) (b := 20) _ (by omega)
          ⟨by omega, by omega, by omega, by omega⟩ ⟨by omega, by omega, by omega⟩,
        r_pairIn (f := 2) (a := 20) (b := 21) _ (by omega)
          ⟨by omega, by omega, by omega, by omega⟩ ⟨by omega, by omega, by omega⟩,
        r_pairIn (f := 3) (a := 0) (b := 22) _ (by omega)
          ⟨by omega, by omega, by omega, by omega⟩ ⟨by omega, by omega, by omega⟩,
        r_isFixVAtF (f := 22) (u := 21) _ (Or.inl (by omega)) (Or.inl (by omega)), env]
      simp [and_imp]
    intro n κn u fn x hnw hκn hu hfn hxu
    refine (hr n).mp (omega_indJ hM hw pF hSafe env
      (fun e he => (hr e).mpr fun κe u' fe hκe hu' hfe z hzu' => by
        have hew : MemZ e w := emp_uniq hM he he₀ ▸ he₀w
        have hκeq : κe = κ₀ := hCrit.2.2.1.2 e κe κ₀ hew hκe (hCrit.2.2.2.1 e he)
        have hfeq : fe = f₀ := hFhom.2 e fe f₀ hew hfe (hIter.2.2.2.2.2.2.1 e he)
        rw [hκeq] at hu'
        rw [hfeq]
        have huAt : IsVAtZ u' κ₀ := vat_of_vseq hM hs (Or.inl (hlamβ κ₀ (hseq_lt_lam e κ₀ hew (hCrit.2.2.2.1 e he)))) hu'
        have hzv : MemZ z v := vat_mono hM hCrit.2.1.1 hβ.1 (Or.inl (hlamβ κ₀ (hseq_lt_lam e κ₀ hew (hCrit.2.2.2.1 e he)))) huAt hvAt z hzu'
        simpa [hjfixV₀' u' z huAt hzu'] using hf₀ z hzv)
      (fun m sm hmw hsm ih => (hr sm).mpr fun κsm u' fsm hκsm hu' hfsm => by
        obtain ⟨κm, _, hκm⟩ := hCrit.2.2.1.1 m hmw
        have hκmβ : MemZ κm β := hlamβ κm (hseq_lt_lam m κm hmw hκm)
        have ⟨_, a, ha, _, hs_d, _, _⟩ := hs
        obtain ⟨um, hum⟩ := hs_d κm ((ha κm).mpr (Or.inl hκmβ))
        obtain ⟨fm, hfm, _⟩ := hFhom.1 m hmw
        have hκeq : κsm = jApp κm := hCrit.2.2.2.2.1 m sm κm κsm hmw hsm hκm hκsm
        have hfeq : fsm = jApp fm := hFstep m sm fm fsm hmw hsm hfm hfsm
        have hsmw : MemZ sm w := by obtain ⟨s', hs', hs'w⟩ := hw.1.2 m hmw; exact succ_uniq hM hsm hs' ▸ hs'w
        have hκsmβ : MemZ κsm β := hlamβ κsm (hseq_lt_lam sm κsm hsmw hκsm)
        have hueq : u' = jApp um := vat_uniq hM (vat_of_vseq hM hs (Or.inl hκsmβ) hu')
          (hκeq ▸ (j_vat hM um κm).mp (vat_of_vseq hM hs (Or.inl hκmβ) hum))
        rw [hfeq, hueq]
        exact j_fixVAt hM ((hr m).mp ih κm um fm hκm hum hfm)) n hnw) κn u fn hκn hu hfn x hxu
  have hI_fixV : ∀ n κn u in_map x : M, MemZ n w → PairInZ seq n κn → PairInZ s κn u →
      PairInZ I n in_map → MemZ x u → PairInZ in_map x x := by
    intro n κn u in_map x₀ hnw hκn hu hin hx₀u
    have hκnβ : MemZ κn β := hlamβ κn (hseq_lt_lam n κn hnw hκn)
    have huAt : IsVAtZ u κn := vat_of_vseq hM hs (Or.inl hκnβ) hu
    have huTrans : IsTransZ u := vat_trans hM huAt
    have huSubV : SubZ u v := vat_mono hM (ord_mem hβ.1 hκnβ) hβ.1 (Or.inl hκnβ) huAt hvAt
    -- For every `z ∈ u` and `k ≥ n`, `IsIterPathZ w F n k z z`
    have hpath_fix : ∀ z k : M, MemZ z u → MemZ k w → (MemZ n k ∨ n = k) → IsIterPathZ w F n k z z := by
      intro z k hzu hkw hnk
      let pF : SFormulaJ := (memJ 1 0 ⊔ eqJ 1 0) ⟹ incl.onBoundedFormula (isIterPathF 2 3 1 0 4 4)
      have hSafe : SafeJ pF :=
        bandJ_imp (bandJ_sup (bandJ_memJ (Or.inl (by omega)) (Or.inl (by omega)))
          (bandJ_eqJ (Or.inl (by omega)) (Or.inl (by omega))))
          (bandJ_of_band (band_isIterPathF (Or.inl (by omega)) (Or.inl (by omega))
            (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega))))
      let env : ℕ → M := Function.update (Function.update (Function.update
        (Function.update (fun _ => n) 1 n) 2 w) 3 F) 4 z
      have hr : ∀ r : M, Formula.Realize pF (Function.update env 0 r) ↔
          ((MemZ n r ∨ n = r) → IsIterPathZ w F n r z z) := fun r => by
        simp only [pF, Formula.realize_imp, Formula.realize_sup, realize_memJ, realize_eqJ,
          realize_onBoundedFormula_formula,
          r_isIterPathF (w := 2) (H := 3) (m := 1) (n := 0) (x := 4) (y := 4) _
            (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega))
            (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega)), env]
        simp
      refine (hr k).mp (omega_indJ hM hw pF hSafe env
        (fun e he => (hr e).mpr fun hne => by
          have hneq : n = e := by rcases hne with h | h; exact absurd h (he n); exact h
          subst hneq; exact iterPath_refl hM hw hnw)
        (fun r sr hrw hsr ih => (hr sr).mpr fun hnsr => by
          rcases hnsr with hlt | rfl
          · have hnr : MemZ n r ∨ n = r := (hsr n).mp hlt
            obtain ⟨κr, _, hκr⟩ := hCrit.2.2.1.1 r hrw
            have hκrβ : MemZ κr β := hlamβ κr (hseq_lt_lam r κr hrw hκr)
            have ⟨_, a, ha, _, hs_d, _, _⟩ := hs
            obtain ⟨ur, hur⟩ := hs_d κr ((ha κr).mpr (Or.inl hκrβ))
            have hzur : MemZ z ur := vat_mono hM (ord_mem hβ.1 hκnβ) (ord_mem hβ.1 hκrβ)
              (hseq_mono n r κn κr hnw hrw hnr hκn hκr) huAt (vat_of_vseq hM hs (Or.inl hκrβ) hur) z hzu
            obtain ⟨fr, hfr, _⟩ := hFhom.1 r hrw
            exact iterPath_step_right hM hw hFhom ((hr r).mp ih hnr) hsr hfr (hF_fixV r κr ur fr z hrw hκr hur hfr hzur)
          · exact iterPath_refl hM hw hnw) k hkw) hnk
    by_contra hno₀
    let badF : SFormulaJ := ∼(incl.onBoundedFormula (pairIn 1 0 0))
    have hSafe : SafeJ badF := bandJ_not (bandJ_of_band (band_pairIn (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega))))
    obtain ⟨D, hD⟩ := ax_sepJ hM badF 0 (by omega) hSafe u (Function.update (fun _ => in_map) 1 in_map)
    have hDspec : ∀ x : M, MemZ x D ↔ MemZ x u ∧ ¬ PairInZ in_map x x := fun x => by
      rw [hD x]; refine and_congr_right fun _ => ?_
      simp [badF, realize_onBoundedFormula_formula,
        r_pairIn (f := 1) (a := 0) (b := 0) _ (by omega)
          ⟨by omega, by omega, by omega, by omega⟩ ⟨by omega, by omega, by omega⟩]
    obtain ⟨x, hxD, hmin⟩ := ax_found hM D ⟨x₀, (hDspec x₀).mpr ⟨hx₀u, hno₀⟩⟩
    obtain ⟨hxu, hno⟩ := (hDspec x).mp hxD
    obtain ⟨g, hg, gHom⟩ := hOm.2.1 n hnw
    rw [hOm.2.2.1 n g in_map hnw hg hin] at gHom
    obtain ⟨y, hyN, hxy⟩ := gHom.1.1.1 x (huSubV x hxu)
    have hyx : y = x := by
      apply ax_ext hM y x; intro z
      constructor
      · intro hzy
        have hzN : MemZ z N := hOm.1 y hyN z hzy
        obtain ⟨m, im, a, hmw, him, hav, haz⟩ := hOm.2.2.2.1 z hzN
        obtain ⟨k, hkw, hmk, hnk⟩ := max_omega hM hw hmw hnw
        obtain ⟨ik, hik, hikHom⟩ := hOm.2.1 k hkw
        obtain ⟨a', ha'v, hma'⟩ := iterPath_ex hM hw hFhom hmw hkw hmk hav
        have hika'z : PairInZ ik a' z := iterPath_omegaIterate hM hw hFhom hOm hav hma' him hik haz
        have hikxy : PairInZ ik x y := iterPath_omegaIterate hM hw hFhom hOm (huSubV x hxu) (hpath_fix x k hxu hkw hnk) hin hik hxy
        have ha'x : MemZ a' x := (hikHom.2 a' x z y ha'v (huSubV x hxu) hika'z hikxy).1.mpr hzy
        have ha'u : MemZ a' u := huTrans x hxu a' ha'x
        have hina' : PairInZ in_map a' a' := by
          by_contra hna'; exact hmin a' ha'x ((hDspec a').mpr ⟨ha'u, hna'⟩)
        have hika'a' : PairInZ ik a' a' :=
          iterPath_omegaIterate hM hw hFhom hOm (huSubV a' ha'u) (hpath_fix a' k ha'u hkw hnk) hin hik hina'
        rw [hikHom.1.1.2 a' z a' ha'v hika'z hika'a']
        exact ha'x
      · intro hzx
        have hzu : MemZ z u := huTrans x hxu z hzx
        have hinz : PairInZ in_map z z := by
          by_contra hnz; exact hmin z hzx ((hDspec z).mpr ⟨hzu, hnz⟩)
        exact (gHom.2 z x z y (huSubV z hzu) (huSubV x hxu) hinz hxy).1.mp hzx
    exact hno (hyx ▸ hxy)
  -- Corollaries of `hI_fixV`: `lam ⊆ N` and `κ_n ∈ N`
  have hlamSubN : SubZ lam N := by
    intro α hαlam
    obtain ⟨n, κn, hnw, hκn, hακn⟩ := (hCrit.2.2.2.2.2 α).mp hαlam
    have hκnβ : MemZ κn β := hlamβ κn (hseq_lt_lam n κn hnw hκn)
    have ⟨_, a, ha, _, hs_d, _, _⟩ := hs
    obtain ⟨u, hu⟩ := hs_d κn ((ha κn).mpr (Or.inl hκnβ))
    obtain ⟨in_map, hin, hinHom⟩ := hOm.2.1 n hnw
    have hαu : MemZ α u := ord_mem_vat hM hs (Or.inl hκnβ) hu α hακn
    have hfix := hI_fixV n κn u in_map α hnw hκn hu hin hαu
    obtain ⟨p, hp, hp'⟩ := hfix; obtain ⟨_, _, _, hαN, hp2⟩ := hinHom.1.2 p hp'
    rwa [(kpair_inj hM hp hp2).2]
  -- 5. Conjunct 9 (`hK_crit`): `∀ α ∈ κn, kn(α) = α ∧ kn(κn) = κnext`
  have hK_crit : ∀ n s_n kn κn κnext : M, MemZ n w → IsSuccZ s_n n →
      PairInZ K n kn → PairInZ seq n κn → PairInZ seq s_n κnext →
      (∀ α : M, MemZ α κn → PairInZ kn α α) ∧ PairInZ kn κn κnext := by
    let pF : SFormulaJ := allJ 20 (allJ 21 (allJ 22 (allJ 23
      ((incl.onBoundedFormula (isSucc 20 0) ⊓ incl.onBoundedFormula (pairIn 1 0 21) ⊓
        incl.onBoundedFormula (pairIn 2 0 22) ⊓ incl.onBoundedFormula (pairIn 2 20 23)) ⟹
        incl.onBoundedFormula (isCritFixF 21 22 23)))))
    have hSafe : SafeJ pF :=
      bandJ_allJ (bandJ_allJ (bandJ_allJ (bandJ_allJ (bandJ_imp (bandJ_inf (bandJ_inf (bandJ_inf
        (bandJ_of_band (band_isSucc (Or.inl (by omega)) (Or.inl (by omega))))
        (bandJ_of_band (band_pairIn (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega)))))
        (bandJ_of_band (band_pairIn (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega)))))
        (bandJ_of_band (band_pairIn (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega)))))
        (bandJ_of_band (band_isCritFixF (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega))))))))
    let env : ℕ → M := Function.update (Function.update (fun _ => K) 1 K) 2 seq
    have hr : ∀ n : M, Formula.Realize pF (Function.update env 0 n) ↔
        ∀ sn kn κn κnext : M, IsSuccZ sn n → PairInZ K n kn → PairInZ seq n κn → PairInZ seq sn κnext →
          (∀ α : M, MemZ α κn → PairInZ kn α α) ∧ PairInZ kn κn κnext := fun n => by
      simp only [pF, realize_allJ, Formula.realize_imp, Formula.realize_inf, realize_onBoundedFormula_formula,
        r_isSucc (s := 20) (z := 0) _ (by omega) (by omega),
        r_pairIn (f := 1) (a := 0) (b := 21) _ (by omega)
          ⟨by omega, by omega, by omega, by omega⟩ ⟨by omega, by omega, by omega⟩,
        r_pairIn (f := 2) (a := 0) (b := 22) _ (by omega)
          ⟨by omega, by omega, by omega, by omega⟩ ⟨by omega, by omega, by omega⟩,
        r_pairIn (f := 2) (a := 20) (b := 23) _ (by omega)
          ⟨by omega, by omega, by omega, by omega⟩ ⟨by omega, by omega, by omega⟩,
        r_isCritFixF (k := 21) (κ := 22) (κnext := 23) _ (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega)), env]
      simp [and_imp]
    intro n sn kn κn κnext hnw hsn hkn hκn hκnext
    refine (hr n).mp (omega_indJ hM hw pF hSafe env
      (fun e he => (hr e).mpr fun se ke κe κ1 hse hke hκe hκ1 => by
        have hew : MemZ e w := emp_uniq hM he he₀ ▸ he₀w
        have hkeq : ke = k₀ := hKuniq e ke k₀ hew hke (hKzero e he)
        have hκeq : κe = κ₀ := hCrit.2.2.1.2 e κe κ₀ hew hκe (hCrit.2.2.2.1 e he)
        have hκ1eq : κ1 = jApp κ₀ := hCrit.2.2.2.2.1 e se κ₀ κ1 hew hse (hκeq ▸ hκe) hκ1
        rw [hkeq, hκeq, hκ1eq]
        refine ⟨fun α hα => (hk₀_iff α α).mpr ⟨hlamSubN α ((hCrit.2.2.2.2.2 α).mpr ⟨e, κ₀, hew, hCrit.2.2.2.1 e he, hα⟩),
          (hCrit.2.1.2.2 α hα).symm⟩,
          (hk₀_iff κ₀ (jApp κ₀)).mpr ⟨hlamSubN κ₀ (hseq_lt_lam e κ₀ hew (hCrit.2.2.2.1 e he)), rfl⟩⟩)
      (fun m sm hmw hsm ih => (hr sm).mpr fun ssm ksm κsm κssm hssm hksm hκsm hκssm => by
        obtain ⟨km, hkm⟩ := hKtot m hmw
        obtain ⟨κm, _, hκm⟩ := hCrit.2.2.1.1 m hmw
        have hsmw : MemZ sm w := by obtain ⟨s', hs', hs'w⟩ := hw.1.2 m hmw; exact succ_uniq hM hsm hs' ▸ hs'w
        rw [hKstep m sm km ksm hmw hsm hkm hksm,
          hCrit.2.2.2.2.1 m sm κm κsm hmw hsm hκm hκsm,
          hCrit.2.2.2.2.1 sm ssm κsm κssm hsmw hssm hκsm hκssm]
        exact j_critFix hM ((hr m).mp ih sm km κm κsm hsm hkm hκm hκsm)) n hnw) sn kn κn κnext hsn hkn hκn hκnext
  -- 6. Conjunct 10 (`hK_stab`, Lemma 3.4): `m ≤ n → kn(im(x)) = im(x)`
  have hK_diag : ∀ n kn in_map x y : M, MemZ n w → PairInZ K n kn → PairInZ I n in_map →
      MemZ x v → PairInZ in_map x y → PairInZ kn y y := by
    let pF : SFormulaJ := allJ 20 (allJ 21
      ((incl.onBoundedFormula (pairIn 1 0 20) ⊓ incl.onBoundedFormula (pairIn 2 0 21)) ⟹
        incl.onBoundedFormula (isDiagFixF 20 21 3)))
    have hSafe : SafeJ pF :=
      bandJ_allJ (bandJ_allJ (bandJ_imp (bandJ_inf
        (bandJ_of_band (band_pairIn (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega))))
        (bandJ_of_band (band_pairIn (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega)))))
        (bandJ_of_band (band_isDiagFixF (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega))))))
    let env : ℕ → M := Function.update (Function.update (Function.update (fun _ => K) 1 K) 2 I) 3 v
    have hr : ∀ n : M, Formula.Realize pF (Function.update env 0 n) ↔
        ∀ kn in_map : M, PairInZ K n kn → PairInZ I n in_map →
          ∀ x y : M, MemZ x v → PairInZ in_map x y → PairInZ kn y y := fun n => by
      simp only [pF, realize_allJ, Formula.realize_imp, Formula.realize_inf, realize_onBoundedFormula_formula,
        r_pairIn (f := 1) (a := 0) (b := 20) _ (by omega)
          ⟨by omega, by omega, by omega, by omega⟩ ⟨by omega, by omega, by omega⟩,
        r_pairIn (f := 2) (a := 0) (b := 21) _ (by omega)
          ⟨by omega, by omega, by omega, by omega⟩ ⟨by omega, by omega, by omega⟩,
        r_isDiagFixF (k := 20) (i := 21) (u := 3) _ (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega)), env]
      simp [and_imp]
    intro n kn in_map x y hnw hkn hin hxv hxy
    refine (hr n).mp (omega_indJ hM hw pF hSafe env
      (fun e he => (hr e).mpr fun ke ie hke hie z y' hzv hzy' => by
        have hew : MemZ e w := emp_uniq hM he he₀ ▸ he₀w
        have hkeq : ke = k₀ := hKuniq e ke k₀ hew hke (hKzero e he)
        obtain ⟨se, hse, hsew⟩ := hw.1.2 e hew
        obtain ⟨ise, hise, hiseHom⟩ := hOm.2.1 se hsew
        have hjie : jApp ie = ise := hjI e se ie ise hew hse hie hise
        have h1 : PairInZ ise (jApp z) (jApp y') := hjie ▸ (j_pairIn hM ie z y').mp hzy'
        have h2 : PairInZ ise (jApp z) y' :=
          hOm.2.2.2.2.1 e se f₀ ie ise z (jApp z) y' hew hse (hIter.2.2.2.2.2.2.1 e he) hie hise hzv (hf₀ z hzv) hzy'
        have hjzv : MemZ (jApp z) v := hjv ▸ (j_mem hM z v).mp hzv
        have hy'eq : y' = jApp y' := hiseHom.1.1.2 (jApp z) y' (jApp y') hjzv h2 h1
        have hy'N : MemZ y' N := by
          obtain ⟨g, hg, gHom⟩ := hOm.2.1 e hew; rw [hOm.2.2.1 e g ie hew hg hie] at gHom
          obtain ⟨p, hp, hp'⟩ := hzy'; obtain ⟨_, _, _, hyN', hp2⟩ := gHom.1.2 p hp'; rwa [(kpair_inj hM hp hp2).2]
        rw [hkeq]; exact (hk₀_iff y' y').mpr ⟨hy'N, hy'eq⟩)
      (fun m sm hmw hsm ih => (hr sm).mpr fun ksm ism hksm hism => by
        obtain ⟨km, hkm⟩ := hKtot m hmw
        obtain ⟨im, him, _⟩ := hOm.2.1 m hmw
        rw [hKstep m sm km ksm hmw hsm hkm hksm, ← hjI m sm im ism hmw hsm him hism]
        simpa [hjv] using j_diagFix hM ((hr m).mp ih km im hkm him)) n hnw) kn in_map hkn hin x y hxv hxy
  have hK_stab : ∀ m im x y n kn : M, MemZ m w → PairInZ I m im → MemZ x v → PairInZ im x y →
      MemZ n w → (MemZ m n ∨ m = n) → PairInZ K n kn → PairInZ kn y y := by
    intro m im x y n kn hmw him hxv hxy hnw hmn hkn
    obtain ⟨x', hx'v, hpx'⟩ := iterPath_ex hM hw hFhom hmw hnw hmn hxv
    obtain ⟨in_map, hin, _⟩ := hOm.2.1 n hnw
    have hinx'y : PairInZ in_map x' y := iterPath_omegaIterate hM hw hFhom hOm hxv hpx' him hin hxy
    exact hK_diag n kn in_map x' y hnw hkn hin hx'v hinx'y
  -- 7. Conjuncts 12, 13, 14: `i₀(κ₀) = lam`, `jw ↾ lam = id`, `lam ∈ jw(lam)`
  have hκ₀v : MemZ κ₀ v := ord_mem_vat hM hs (Or.inr rfl) hv κ₀ (hlamβ κ₀ (hseq_lt_lam e₀ κ₀ he₀w (hCrit.2.2.2.1 e₀ he₀)))
  have hseq_path : ∀ n κn : M, MemZ n w → PairInZ seq n κn → IsIterPathZ w F e₀ n κ₀ κn := by
    let pF : SFormulaJ := allJ 20 (incl.onBoundedFormula (pairIn 1 0 20) ⟹
      incl.onBoundedFormula (isIterPathF 2 3 4 0 5 20))
    have hSafe : SafeJ pF :=
      bandJ_allJ (bandJ_imp (bandJ_of_band (band_pairIn (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega))))
        (bandJ_of_band (band_isIterPathF (Or.inl (by omega)) (Or.inl (by omega))
          (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega)))))
    let env : ℕ → M := Function.update (Function.update (Function.update
      (Function.update (Function.update (fun _ => seq) 1 seq) 2 w) 3 F) 4 e₀) 5 κ₀
    have hr : ∀ n : M, Formula.Realize pF (Function.update env 0 n) ↔
        ∀ κn : M, PairInZ seq n κn → IsIterPathZ w F e₀ n κ₀ κn := fun n => by
      simp only [pF, realize_allJ, Formula.realize_imp, realize_onBoundedFormula_formula,
        r_pairIn (f := 1) (a := 0) (b := 20) _ (by omega)
          ⟨by omega, by omega, by omega, by omega⟩ ⟨by omega, by omega, by omega⟩,
        r_isIterPathF (w := 2) (H := 3) (m := 4) (n := 0) (x := 5) (y := 20) _
          (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega))
          (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega)), env]
      simp
    intro n κn hnw hκn
    refine (hr n).mp (omega_indJ hM hw pF hSafe env
      (fun e he => (hr e).mpr fun κe hκe => by
        have heq : e = e₀ := emp_uniq hM he he₀; subst heq
        rw [hCrit.2.2.1.2 e κe κ₀ he₀w hκe (hCrit.2.2.2.1 e he)]
        exact iterPath_refl hM hw he₀w)
      (fun m sm hmw hsm ih => (hr sm).mpr fun κsm hκsm => by
        obtain ⟨κm, _, hκm⟩ := hCrit.2.2.1.1 m hmw
        rw [hCrit.2.2.2.2.1 m sm κm κsm hmw hsm hκm hκsm]
        exact iterPath_0_j hM hw hFhom he₀ hFzero hf₀ hFstep hmw hsm hκ₀v ((hr m).mp ih κm hκm)) n hnw) κn hκn
  have hI0_κ₀ : ∀ e i₀ : M, IsEmpZ e → PairInZ I e i₀ → PairInZ i₀ κ₀ lam := by
    intro e i₀ he hi₀
    have heq : e = e₀ := emp_uniq hM he he₀; subst heq
    obtain ⟨g, hg, gHom⟩ := hOm.2.1 e he₀w
    rw [hOm.2.2.1 e g i₀ he₀w hg hi₀] at gHom
    obtain ⟨y, hyN, hi₀y⟩ := gHom.1.1.1 κ₀ hκ₀v
    have hylam : y = lam := by
      apply ax_ext hM y lam; intro z
      constructor
      · intro hzy
        have hzN : MemZ z N := hOm.1 y hyN z hzy
        obtain ⟨n, in_map, a, hnw, hin, hav, haz⟩ := hOm.2.2.2.1 z hzN
        obtain ⟨κn, _, hκn⟩ := hCrit.2.2.1.1 n hnw
        have hiny : PairInZ in_map κn y :=
          iterPath_omegaIterate hM hw hFhom hOm hκ₀v (hseq_path n κn hnw hκn) hi₀ hin hi₀y
        obtain ⟨gn, hgn, gnHom⟩ := hOm.2.1 n hnw; rw [hOm.2.2.1 n gn in_map hnw hgn hin] at gnHom
        have hκnv : MemZ κn v := ord_mem_vat hM hs (Or.inr rfl) hv κn (hlamβ κn (hseq_lt_lam n κn hnw hκn))
        have haκn : MemZ a κn := (gnHom.2 a κn z y hav hκnv haz hiny).1.mpr hzy
        have ⟨_, a', ha', _, hs_d, _, _⟩ := hs
        obtain ⟨un, hun⟩ := hs_d κn ((ha' κn).mpr (Or.inl (hlamβ κn (hseq_lt_lam n κn hnw hκn))))
        have haun : MemZ a un := ord_mem_vat hM hs (Or.inl (hlamβ κn (hseq_lt_lam n κn hnw hκn))) hun a haκn
        have hza : z = a := gnHom.1.1.2 a z a hav haz (hI_fixV n κn un in_map a hnw hκn hun hin haun)
        rw [hza]; exact (hCrit.2.2.2.2.2 a).mpr ⟨n, κn, hnw, hκn, haκn⟩
      · intro hzlam
        obtain ⟨n, κn, hnw, hκn, hzκn⟩ := (hCrit.2.2.2.2.2 z).mp hzlam
        have hκnβ : MemZ κn β := hlamβ κn (hseq_lt_lam n κn hnw hκn)
        have ⟨_, a', ha', _, hs_d, _, _⟩ := hs
        obtain ⟨un, hun⟩ := hs_d κn ((ha' κn).mpr (Or.inl hκnβ))
        obtain ⟨in_map, hin, hinHom⟩ := hOm.2.1 n hnw
        have hzun : MemZ z un := ord_mem_vat hM hs (Or.inl hκnβ) hun z hzκn
        have hzv : MemZ z v := vat_mono hM (ord_mem hβ.1 hκnβ) hβ.1 (Or.inl hκnβ) (vat_of_vseq hM hs (Or.inl hκnβ) hun) hvAt z hzun
        have hκnv : MemZ κn v := ord_mem_vat hM hs (Or.inr rfl) hv κn hκnβ
        have hiny : PairInZ in_map κn y :=
          iterPath_omegaIterate hM hw hFhom hOm hκ₀v (hseq_path n κn hnw hκn) hi₀ hin hi₀y
        exact (hinHom.2 z κn z y hzv hκnv (hI_fixV n κn un in_map z hnw hκn hun hin hzun) hiny).1.mp hzκn
    exact hylam ▸ hi₀y
  have hjw_fix : ∀ α : M, MemZ α lam → PairInZ jw α α := by
    intro α hαlam
    obtain ⟨n, κn, hnw, hκn, hακn⟩ := (hCrit.2.2.2.2.2 α).mp hαlam
    have hκnβ : MemZ κn β := hlamβ κn (hseq_lt_lam n κn hnw hκn)
    have ⟨_, a', ha', _, hs_d, _, _⟩ := hs
    obtain ⟨un, hun⟩ := hs_d κn ((ha' κn).mpr (Or.inl hκnβ))
    obtain ⟨fn, hfn, _⟩ := hFhom.1 n hnw
    obtain ⟨in_map, hin, _⟩ := hOm.2.1 n hnw
    have hαun : MemZ α un := ord_mem_vat hM hs (Or.inl hκnβ) hun α hακn
    have hαv : MemZ α v := ord_mem_vat hM hs (Or.inr rfl) hv α (hlamβ α hαlam)
    exact hOm.2.2.2.2.2.2 n fn in_map α α α α hnw hfn hin hαv
      (hF_fixV n κn un fn α hnw hκn hun hfn hαun)
      (hI_fixV n κn un in_map α hnw hκn hun hin hαun)
      (hI_fixV n κn un in_map α hnw hκn hun hin hαun)
  have hjw_move : ∃ y : M, PairInZ jw lam y ∧ MemZ lam y := by
    obtain ⟨i₀, hi₀, hi₀Hom⟩ := hOm.2.1 e₀ he₀w
    have hκ₁v : MemZ (jApp κ₀) v := hjv ▸ (j_mem hM κ₀ v).mp hκ₀v
    obtain ⟨y, _, hi₀κ₁⟩ := hi₀Hom.1.1.1 (jApp κ₀) hκ₁v
    have hi₀κ₀ : PairInZ i₀ κ₀ lam := hI0_κ₀ e₀ i₀ he₀ hi₀
    exact ⟨y, hOm.2.2.2.2.2.2 e₀ f₀ i₀ κ₀ (jApp κ₀) lam y he₀w hFzero hi₀ hκ₀v (hf₀ κ₀ hκ₀v) hi₀κ₀ hi₀κ₁,
      (hi₀Hom.2 κ₀ (jApp κ₀) lam y hκ₀v hκ₁v hi₀κ₀ hi₀κ₁).1.mp hκ₀lt'⟩
  -- 8. Structural preservation of `i_r` and Conjuncts 15 & 16 (Theorem 3.7(5))
  have ⟨_, _, _, _, _, hP_ord, hP_fun⟩ :=
    iterPath_struct_pres hM hβ hjβ hs hv hIter hf₀ hFstep
  have ⟨_, _, _, hir_pairIn, hir_ord, hir_inj_iff⟩ :=
    omegaIterate_ir_struct hM hβ hjβ hs hv hIter hf₀ hFstep hOm
  obtain ⟨i₀, hi₀, hi₀Hom⟩ := hOm.2.1 e₀ he₀w
  obtain ⟨μ₀, μ, hμ₀, hμ₀v, hμN, hi₀μ, hμr_props, hRelH⟩ :=
    omegaIterate_rel_hartogs hM hCrit hβ hlamβ hs hv hIter hf₀ hFstep hOm hFhom he₀ he₀w hi₀
      hκ₀lt' hκ₀v hseqProps hseq_lt_lam hseqInc hseq_path hI0_κ₀ hir_ord hir_inj_iff
  have hInj_μ_lam : InjectsZ μ lam :=
    omegaIterate_mu_injects_lam hM hCrit hw hlamβ hs hOm hFhom he₀ he₀w hi₀
      hμ₀ hμ₀v hμN hi₀μ hP_ord hseqProps hseq_lt_lam hseqInc hseq_mono hμr_props
  -- 10. Conjunct 17 (Theorem 3.19(2a)): `i₀ ↾ V_α ∈ N` for all `α ∈ lam`
  have hLocRep : ∀ e i₀' α u : M, IsEmpZ e → PairInZ I e i₀' → MemZ α lam → PairInZ s α u →
      ∃ g : M, MemZ g N ∧ IsFunZ g u N ∧ ∀ x y : M, MemZ x u → (PairInZ g x y ↔ PairInZ i₀' x y) := by
    intro e i₀' α u he hi₀' hαlam hu
    have heq : e = e₀ := emp_uniq hM he he₀; subst heq
    have hi₀eq : i₀' = i₀ := hOm.2.2.1 e i₀' i₀ he₀w hi₀' hi₀; subst i₀'
    obtain ⟨n, κn, hnw, hκn, hακn⟩ := (hCrit.2.2.2.2.2 α).mp hαlam
    have hκnβ : MemZ κn β := hlamβ κn (hseq_lt_lam n κn hnw hκn)
    have hαβ : MemZ α β := hlamβ α hαlam
    have huAt : IsVAtZ u α := vat_of_vseq hM hs (Or.inl hαβ) hu
    have huSubV : SubZ u v := vat_mono hM (ord_mem hβ.1 hαβ) hβ.1 (Or.inl hαβ) huAt hvAt
    -- Build `g' = i_{0, n} ↾ u` via `ax_graphJ`
    let p0nF : SFormulaJ := incl.onBoundedFormula (isIterPathF 2 3 4 5 0 1)
    have hStep0n : StepSafeJ p0nF :=
      bandJ_of_band (band_isIterPathF (Or.inl (by omega)) (Or.inl (by omega))
        (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega)))
    let env0n : ℕ → M := Function.update (Function.update (Function.update
      (Function.update (fun _ => w) 2 w) 3 F) 4 e) 5 n
    have hp0n_r : ∀ x y : M, Formula.Realize p0nF (Function.update (Function.update env0n 0 x) 1 y) ↔
        IsIterPathZ w F e n x y := fun x y => by
      simp [p0nF, realize_onBoundedFormula_formula,
        r_isIterPathF (w := 2) (H := 3) (m := 4) (n := 5) (x := 0) (y := 1) _
          (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega))
          (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega)), env0n]
    obtain ⟨g', hg'_mem, hg'_pair⟩ := ax_graphJ hM p0nF hStep0n u env0n (fun x hxu => by
      obtain ⟨y, _, hpy⟩ := iterPath_ex hM hw hFhom he₀w hnw (ord_zero_le hM he₀ (ord_mem (omega_ord hM hw) hnw)) (huSubV x hxu)
      exact ⟨y, (hp0n_r x y).mpr hpy, fun y' hy' => iterPath_uniq hM hw hFhom (huSubV x hxu) ((hp0n_r x y').mp hy') hpy⟩)
    -- Show `g' ∈ v` using `α' = i_{0, n}(α) ∈ β` and `iterPath_rank`
    obtain ⟨α', _, hpα'⟩ := iterPath_ex hM hw hFhom he₀w hnw (ord_zero_le hM he₀ (ord_mem (omega_ord hM hw) hnw))
      (ord_mem_vat hM hs (Or.inr rfl) hv α hαβ)
    obtain ⟨hα'β, hαleα'⟩ := iterPath_ord_le hM hw hβ hs hv hFhom hF_ordLe hαβ hpα'
    have ⟨_, a', ha', _, hs_d, _, _⟩ := hs
    obtain ⟨u', hu'⟩ := hs_d α' ((ha' α').mpr (Or.inl hα'β))
    have hu'At : IsVAtZ u' α' := vat_of_vseq hM hs (Or.inl hα'β) hu'
    have hg'_ran : ∀ x y : M, MemZ x u → IsIterPathZ w F e n x y → MemZ y u' := by
      intro x y hxu hxy
      obtain ⟨ρx, hrρx⟩ := exists_rank hM hβ hs hv (huSubV x hxu)
      obtain ⟨ρy, hrρy⟩ := exists_rank hM hβ hs hv (iterPath_mem_v hM hw hFhom (huSubV x hxu) hxy)
      have hpρ := iterPath_rank hM hw hβ hs hv hFhom hF_rankExact (huSubV x hxu) hxy hrρx hrρy
      have hρxleα : MemZ ρx α ∨ ρx = α := by
        rcases ord_trichotomy hM (ord_mem hβ.1 hrρx.1) (ord_mem hβ.1 hαβ) with h | rfl | h
        · exact Or.inl h
        · exact Or.inr rfl
        · exact absurd hxu (hrρx.2.2 α u h hu)
      have hρyleα' : MemZ ρy α' ∨ ρy = α' := by
        have hh := iterPath_hom hM hw hFhom (ord_mem_vat hM hs (Or.inr rfl) hv ρx hrρx.1)
          (ord_mem_vat hM hs (Or.inr rfl) hv α hαβ) hpρ hpα'
        exact hρxleα.imp hh.1.mp hh.2.mp
      obtain ⟨wρ, hwρ, hywρ⟩ := hrρy.2.1
      exact vat_mono hM (ord_mem hβ.1 hrρy.1) (ord_mem hβ.1 hα'β) hρyleα'
        (vat_of_vseq hM hs (Or.inl hrρy.1) hwρ) hu'At y hywρ
    have hg'v : MemZ g' v := by
      obtain ⟨c1, hc1, hc1β⟩ := hβ.2.2 α' hα'β
      obtain ⟨c2, hc2, hc2β⟩ := hβ.2.2 c1 hc1β
      obtain ⟨c3, hc3, hc3β⟩ := hβ.2.2 c2 hc2β
      obtain ⟨v1, hv1⟩ := hs_d c1 ((ha' c1).mpr (Or.inl hc1β))
      obtain ⟨v2, hv2⟩ := hs_d c2 ((ha' c2).mpr (Or.inl hc2β))
      obtain ⟨v3, hv3⟩ := hs_d c3 ((ha' c3).mpr (Or.inl hc3β))
      have hV1 := vat_of_vseq hM hs (Or.inl hc1β) hv1
      have hV2 := vat_of_vseq hM hs (Or.inl hc2β) hv2
      have hV3 := vat_of_vseq hM hs (Or.inl hc3β) hv3
      have hα'Ord : IsOrdZ α' := ord_mem hβ.1 hα'β
      have hsub2 : SubZ g' v2 := fun p hp => by
        obtain ⟨x, y, hxu, hq, hr⟩ := (hg'_mem p).mp hp
        have hxu' : MemZ x u' := vat_mono hM (ord_mem hβ.1 hαβ) hα'Ord hαleα' huAt hu'At x hxu
        have hyu' : MemZ y u' := hg'_ran x y hxu ((hp0n_r x y).mp hr)
        refine (vat_step hM (ord_succ hα'Ord hc1) hc2 hV1 hV2 p).mpr fun t htp => ?_
        rcases (hq t).mp htp with hS | hD
        · exact (vat_step hM hα'Ord hc1 hu'At hV1 t).mpr fun z hzt => (hS z).mp hzt ▸ hxu'
        · exact (vat_step hM hα'Ord hc1 hu'At hV1 t).mpr fun z hzt => by rcases (hD z).mp hzt with rfl | rfl <;> assumption
      exact vat_mono hM (ord_succ (ord_succ (ord_succ hα'Ord hc1) hc2) hc3) hβ.1 (Or.inl hc3β) hV3 hvAt g'
        ((vat_step hM (ord_succ (ord_succ hα'Ord hc1) hc2) hc3 hV2 hV3 g').mpr hsub2)
    -- Push `g'` through `i_n` to obtain `g = i_n(g') ∈ N`
    obtain ⟨in_map, hin, hinHom⟩ := hOm.2.1 n hnw
    obtain ⟨g, hgN, hg'g⟩ := hinHom.1.1.1 g' hg'v
    have huv : MemZ u v := by
      obtain ⟨sα, hsα, hsαβ⟩ := hβ.2.2 α hαβ
      obtain ⟨vsα, hvsα⟩ := hs_d sα ((ha' sα).mpr (Or.inl hsαβ))
      exact vat_mono hM (ord_succ (ord_mem hβ.1 hαβ) hsα) hβ.1 (Or.inl hsαβ)
        (vat_of_vseq hM hs (Or.inl hsαβ) hvsα) hvAt u
        ((vat_step hM (ord_mem hβ.1 hαβ) hsα huAt (vat_of_vseq hM hs (Or.inl hsαβ) hvsα) u).mpr fun _ h => h)
    have hu'v : MemZ u' v := by
      obtain ⟨sα', hsα', hsα'β⟩ := hβ.2.2 α' hα'β
      obtain ⟨vsα', hvsα'⟩ := hs_d sα' ((ha' sα').mpr (Or.inl hsα'β))
      exact vat_mono hM (ord_succ (ord_mem hβ.1 hα'β) hsα') hβ.1 (Or.inl hsα'β)
        (vat_of_vseq hM hs (Or.inl hsα'β) hvsα') hvAt u'
        ((vat_step hM (ord_mem hβ.1 hα'β) hsα' hu'At (vat_of_vseq hM hs (Or.inl hsα'β) hvsα') u').mpr fun _ h => h)
    obtain ⟨un, hun⟩ := hs_d κn ((ha' κn).mpr (Or.inl hκnβ))
    have hu_in_un : MemZ u un := by
      obtain ⟨sα, hsα, hsακ⟩ := (inacc_limOrd hM hs hκnβ (hseqProps n κn hnw hκn).2.1).2.2 α hακn
      obtain ⟨vsα, hvsα⟩ := hs_d sα ((ha' sα).mpr (Or.inl (hβ.1.1 κn hκnβ sα hsακ)))
      exact vat_mono hM (ord_succ (ord_mem hβ.1 hαβ) hsα) (ord_mem hβ.1 hκnβ) (Or.inl hsακ)
        (vat_of_vseq hM hs (Or.inl (hβ.1.1 κn hκnβ sα hsακ)) hvsα) (vat_of_vseq hM hs (Or.inl hκnβ) hun) u
        ((vat_step hM (ord_mem hβ.1 hαβ) hsα huAt (vat_of_vseq hM hs (Or.inl (hβ.1.1 κn hκnβ sα hsακ)) hvsα) u).mpr fun _ h => h)
    have hinu : PairInZ in_map u u := hI_fixV n κn un in_map u hnw hκn hun hin hu_in_un
    have hg'_fun : IsFunZ g' u u' :=
      ⟨fun x hxu => by
         obtain ⟨y, _, hxy⟩ := iterPath_ex hM hw hFhom he₀w hnw (ord_zero_le hM he₀ (ord_mem (omega_ord hM hw) hnw)) (huSubV x hxu)
         exact ⟨y, hg'_ran x y hxu hxy, (hg'_pair x y).mpr ⟨hxu, (hp0n_r x y).mpr hxy⟩⟩,
       fun x y₁ y₂ hxu h1 h2 =>
         iterPath_uniq hM hw hFhom (huSubV x hxu) ((hp0n_r x y₁).mp ((hg'_pair x y₁).mp h1).2)
           ((hp0n_r x y₂).mp ((hg'_pair x y₂).mp h2).2)⟩
    have hg_spec : ∀ x y : M, MemZ x u → (PairInZ g x y ↔ PairInZ i₀ x y) := by
      intro x y hxu
      have hxun : MemZ x un := vat_trans hM (vat_of_vseq hM hs (Or.inl hκnβ) hun) u hu_in_un x hxu
      have hinx : PairInZ in_map x x := hI_fixV n κn un in_map x hnw hκn hun hin hxun
      obtain ⟨y', hy'v, hxy'⟩ := iterPath_ex hM hw hFhom he₀w hnw (ord_zero_le hM he₀ (ord_mem (omega_ord hM hw) hnw)) (huSubV x hxu)
      obtain ⟨z, _, hi₀xz⟩ := hi₀Hom.1.1.1 x (huSubV x hxu)
      have hiny'z : PairInZ in_map y' z := iterPath_omegaIterate hM hw hFhom hOm (huSubV x hxu) hxy' hi₀ hin hi₀xz
      have hpg_xz : PairInZ g x z :=
        (hir_pairIn n in_map g' x y' g x z hnw hin hg'v (huSubV x hxu) hy'v hg'g hinx hiny'z).mp
          ((hg'_pair x y').mpr ⟨hxu, (hp0n_r x y').mpr hxy'⟩)
      constructor
      · intro hgxy
        have hyN : MemZ y N := by
          obtain ⟨p, hp, hpg⟩ := hgxy; obtain ⟨d, hd⟩ := ax_pair hM x y
          exact hOm.1 d (hOm.1 p (hOm.1 g hgN p hpg) d ((hp d).mpr (Or.inr hd))) y ((hd y).mpr (Or.inr rfl))
        obtain ⟨m, im, b, hmw, him, hbv, hby⟩ := hOm.2.2.2.1 y hyN
        obtain ⟨k, hkw, hmk, hnk⟩ := max_omega hM hw hmw hnw
        obtain ⟨ik, hik, hikHom⟩ := hOm.2.1 k hkw
        obtain ⟨bk, hbkv, hmbk⟩ := iterPath_ex hM hw hFhom hmw hkw hmk hbv
        obtain ⟨gk, hgkv, hngk⟩ := iterPath_ex hM hw hFhom hnw hkw hnk hg'v
        obtain ⟨uk, hukv, hnuk⟩ := iterPath_ex hM hw hFhom hnw hkw hnk huv
        obtain ⟨u'k, _, hnu'k⟩ := iterPath_ex hM hw hFhom hnw hkw hnk hu'v
        obtain ⟨xk, hxkv, hnxk⟩ := iterPath_ex hM hw hFhom hnw hkw hnk (huSubV x hxu)
        obtain ⟨y'k, hy'kv, hny'k⟩ := iterPath_ex hM hw hFhom hnw hkw hnk hy'v
        have hkbk := iterPath_omegaIterate hM hw hFhom hOm hbv hmbk him hik hby
        have hkgk := iterPath_omegaIterate hM hw hFhom hOm hg'v hngk hin hik hg'g
        have hkuk := iterPath_omegaIterate hM hw hFhom hOm huv hnuk hin hik hinu
        have hkxk := iterPath_omegaIterate hM hw hFhom hOm (huSubV x hxu) hnxk hin hik hinx
        have hky'k := iterPath_omegaIterate hM hw hFhom hOm hy'v hny'k hin hik hiny'z
        have hxkuk : MemZ xk uk := (hikHom.2 xk uk x u hxkv hukv hkxk hkuk).1.mpr hxu
        have hp1 := (hir_pairIn k ik gk xk bk g x y hkw hik hgkv hxkv hbkv hkgk hkxk hkbk).mpr hgxy
        have hp2 := (hir_pairIn k ik gk xk y'k g x z hkw hik hgkv hxkv hy'kv hkgk hkxk hky'k).mpr hpg_xz
        have hbky'k : bk = y'k := (hP_fun n k g' u u' gk uk u'k hg'v huv hu'v hngk hnuk hnu'k hg'_fun).2 xk bk y'k hxkuk hp1 hp2
        have hyz : y = z := (hikHom.2 bk y'k y z hbkv hy'kv hkbk hky'k).2.mp hbky'k
        exact hyz ▸ hi₀xz
      · intro hi₀xy
        have hyz : y = z := hi₀Hom.1.1.2 x y z (huSubV x hxu) hi₀xy hi₀xz
        exact hyz ▸ hpg_xz
    refine ⟨g, hgN, ⟨fun x hxu => ?_, fun x y₁ y₂ hxu h1 h2 => ?_⟩, hg_spec⟩
    · obtain ⟨y, hyN, hi₀xy⟩ := hi₀Hom.1.1.1 x (huSubV x hxu)
      exact ⟨y, hyN, (hg_spec x y hxu).mpr hi₀xy⟩
    · exact hi₀Hom.1.1.2 x y₁ y₂ (huSubV x hxu) ((hg_spec x y₁ hxu).mp h1) ((hg_spec x y₂ hxu).mp h2)
  -- 11. Conjuncts 18 & 19 (Theorem 3.19(2b)): `i₀ ↾ lam ∉ N` and `j ↾ lam ∉ N`
  have hNo_i₀_lam : ∀ e i₀' : M, IsEmpZ e → PairInZ I e i₀' →
      ¬ ∃ g : M, MemZ g N ∧ IsFunZ g lam N ∧ ∀ ξ y : M, MemZ ξ lam → PairInZ i₀' ξ y → PairInZ g ξ y := by
    intro e i₀' he hi₀' ⟨g, hgN, hgFun, hgag⟩
    have heq : e = e₀ := emp_uniq hM he he₀; subst heq
    have hi₀eq : i₀' = i₀ := hOm.2.2.1 e i₀' i₀ he₀w hi₀' hi₀; subst i₀'
    obtain ⟨n, in_map, g', hnw, hin, hg'v, hg'g⟩ := hOm.2.2.2.1 g hgN
    obtain ⟨sn, hsn, hsnw⟩ := hw.1.2 n hnw
    obtain ⟨kn, hkn⟩ := hKtot n hnw
    obtain ⟨κn, _, hκn⟩ := hCrit.2.2.1.1 n hnw
    obtain ⟨κsn, _, hκsn⟩ := hCrit.2.2.1.1 sn hsnw
    have hκnlam : MemZ κn lam := hseq_lt_lam n κn hnw hκn
    have hκsnlam : MemZ κsn lam := hseq_lt_lam sn κsn hsnw hκsn
    have hκnv : MemZ κn v := ord_mem_vat hM hs (Or.inr rfl) hv κn (hlamβ κn hκnlam)
    have hκsnv : MemZ κsn v := ord_mem_vat hM hs (Or.inr rfl) hv κsn (hlamβ κsn hκsnlam)
    obtain ⟨y, hyN, hi₀κn⟩ := hi₀Hom.1.1.1 κn hκnv
    obtain ⟨y', _, hi₀κsn⟩ := hi₀Hom.1.1.1 κsn hκsnv
    have hkn_g : PairInZ kn g g := hK_stab n in_map g' g n kn hnw hin hg'v hg'g hnw (Or.inr rfl) hkn
    have hkn_y : PairInZ kn y y := hK_stab e i₀ κn y n kn he₀w hi₀ hκnv hi₀κn hnw
      (ord_zero_le hM he₀ (ord_mem (omega_ord hM hw) hnw)) hkn
    have hkn_κ : PairInZ kn κn κsn := (hK_crit n sn kn κn κsn hnw hsn hkn hκn hκsn).2
    have hg_κn : PairInZ g κn y := hgag κn y hκnlam hi₀κn
    have hg_κsn_y : PairInZ g κsn y :=
      hK_pairInPres n kn g κn y g κsn y hnw hkn hgN (hlamSubN κn hκnlam) hyN hkn_g hkn_κ hkn_y hg_κn
    have hg_κsn_y' : PairInZ g κsn y' := hgag κsn y' hκsnlam hi₀κsn
    have hyy' : y = y' := hgFun.2 κsn y y' hκsnlam hg_κsn_y hg_κsn_y'
    have hκeq : κn = κsn := (hi₀Hom.2 κn κsn y y' hκnv hκsnv hi₀κn hi₀κsn).2.mpr hyy'
    exact mem_irrefl hM κsn (hκeq ▸ hseqInc n sn κn κsn hnw hsn hκn hκsn)
  have hNo_j_lam : ¬ ∃ g : M, MemZ g N ∧ IsFunZ g lam N ∧ ∀ ξ : M, MemZ ξ lam → PairInZ g ξ (jApp ξ) := by
    rintro ⟨g, hgN, hgFun, hgag⟩
    obtain ⟨m, im, g', hmw, him, hg'v, hg'g⟩ := hOm.2.2.2.1 g hgN
    obtain ⟨n, hmn, hnw⟩ := hw.1.2 m hmw
    obtain ⟨sn, hsn, hsnw⟩ := hw.1.2 n hnw
    obtain ⟨kn, hkn⟩ := hKtot n hnw
    obtain ⟨κm, _, hκm⟩ := hCrit.2.2.1.1 m hmw
    obtain ⟨κn, _, hκn⟩ := hCrit.2.2.1.1 n hnw
    obtain ⟨κsn, _, hκsn⟩ := hCrit.2.2.1.1 sn hsnw
    have hκmlam : MemZ κm lam := hseq_lt_lam m κm hmw hκm
    have hκnlam : MemZ κn lam := hseq_lt_lam n κn hnw hκn
    have hkn_g : PairInZ kn g g :=
      hK_stab m im g' g n kn hmw him hg'v hg'g hnw (Or.inl ((hmn m).mpr (Or.inr rfl))) hkn
    have hκmκn : MemZ κm κn := hseqInc m n κm κn hmw hmn hκm hκn
    have hkn_crit := hK_crit n sn kn κn κsn hnw hsn hkn hκn hκsn
    have hkn_κm : PairInZ kn κm κm := hkn_crit.1 κm hκmκn
    have hkn_κn : PairInZ kn κn κsn := hkn_crit.2
    have hjκm : jApp κm = κn := (hCrit.2.2.2.2.1 m n κm κn hmw hmn hκm hκn).symm
    have hg_κm_κn : PairInZ g κm κn := hjκm ▸ hgag κm hκmlam
    have hg_κm_κsn : PairInZ g κm κsn :=
      hK_pairInPres n kn g κm κn g κm κsn hnw hkn hgN (hlamSubN κm hκmlam) (hlamSubN κn hκnlam)
        hkn_g hkn_κm hkn_κn hg_κm_κn
    have hκeq : κn = κsn := hgFun.2 κm κn κsn hκmlam hg_κm_κn hg_κm_κsn
    exact mem_irrefl hM κsn (hκeq ▸ hseqInc n sn κn κsn hnw hsn hκn hκsn)
  exact ⟨N, I, jw, K, μ, hOm, hjN, hjjw, hjI,
    fun n hnw => let ⟨kn, hkn⟩ := hKtot n hnw; ⟨kn, hkn, hK_hom n kn hnw hkn⟩,
    hKuniq,
    fun e k₀' he hk₀' y hyN => by
      have hew : MemZ e w := emp_uniq hM he he₀ ▸ he₀w
      rw [hKuniq e k₀' k₀ hew hk₀' (hKzero e he)]
      exact (hk₀_iff y (jApp y)).mpr ⟨hyN, rfl⟩,
    hKstep, hK_crit, hK_stab, hI_fixV, hI0_κ₀, hjw_fix, hjw_move,
    hRelH, hInj_μ_lam, hLocRep, hNo_i₀_lam, hNo_j_lam⟩

end OmegaIterateStructure

end SchlutzenbergOmegaIterProof

/-- Top-level solution matching `KunenZF.reinhardt_omega_iterate_structure` verbatim. -/
theorem solution {M : Type u} [setLangJ.Structure M] [Nonempty M]
    (hM : M ⊨ reinhardtTheory) :
    let _ : ContinuumHypothesis.setLang.Structure M := incl.reduct M
    ∀ w seq κ₀ lam β s v f₀ F : M,
      IsCritSeqJ w seq κ₀ lam →
      IsLimOrdZ β →
      SubZ lam β →
      jApp β = β →
      IsVSeqZ s β →
      PairInZ s β v →
      IsIterSeqZ w F f₀ v s β →
      (∀ x : M, MemZ x v → PairInZ f₀ x (jApp x)) →
      (∀ n s_n fn fnext : M, MemZ n w → IsSuccZ s_n n →
        PairInZ F n fn → PairInZ F s_n fnext → fnext = jApp fn) →
      ∃ N I jw K μ : M,
        IsOmegaIterateZ w F v N I jw ∧
        jApp N = N ∧
        jApp jw = jw ∧
        (∀ m sm im ism : M, MemZ m w → IsSuccZ sm m →
          PairInZ I m im → PairInZ I sm ism → jApp im = ism) ∧
        (∀ n : M, MemZ n w → ∃ kn : M, PairInZ K n kn ∧ IsMemHomZ kn N N) ∧
        (∀ n k₁ k₂ : M, MemZ n w → PairInZ K n k₁ → PairInZ K n k₂ → k₁ = k₂) ∧
        (∀ e k₀ : M, IsEmpZ e → PairInZ K e k₀ → ∀ y : M, MemZ y N → PairInZ k₀ y (jApp y)) ∧
        (∀ n s_n kn knext : M, MemZ n w → IsSuccZ s_n n →
          PairInZ K n kn → PairInZ K s_n knext → knext = jApp kn) ∧
        (∀ n s_n kn κn κnext : M, MemZ n w → IsSuccZ s_n n →
          PairInZ K n kn → PairInZ seq n κn → PairInZ seq s_n κnext →
          (∀ α : M, MemZ α κn → PairInZ kn α α) ∧ PairInZ kn κn κnext) ∧
        (∀ m im x y n kn : M, MemZ m w → PairInZ I m im → MemZ x v → PairInZ im x y →
          MemZ n w → (MemZ m n ∨ m = n) → PairInZ K n kn → PairInZ kn y y) ∧
        (∀ n κn u in_map x : M, MemZ n w → PairInZ seq n κn → PairInZ s κn u →
          PairInZ I n in_map → MemZ x u → PairInZ in_map x x) ∧
        (∀ e i₀ : M, IsEmpZ e → PairInZ I e i₀ → PairInZ i₀ κ₀ lam) ∧
        (∀ α : M, MemZ α lam → PairInZ jw α α) ∧
        (∃ y : M, PairInZ jw lam y ∧ MemZ lam y) ∧
        IsRelHartogsZ μ lam N ∧
        InjectsZ μ lam ∧
        (∀ e i₀ α u : M, IsEmpZ e → PairInZ I e i₀ → MemZ α lam → PairInZ s α u →
          ∃ g : M, MemZ g N ∧ IsFunZ g u N ∧
            ∀ x y : M, MemZ x u → (PairInZ g x y ↔ PairInZ i₀ x y)) ∧
        (∀ e i₀ : M, IsEmpZ e → PairInZ I e i₀ →
          ¬ ∃ g : M, MemZ g N ∧ IsFunZ g lam N ∧
            ∀ ξ y : M, MemZ ξ lam → PairInZ i₀ ξ y → PairInZ g ξ y) ∧
        (¬ ∃ g : M, MemZ g N ∧ IsFunZ g lam N ∧
          ∀ ξ : M, MemZ ξ lam → PairInZ g ξ (jApp ξ)) := by
  intro _ w seq κ₀ lam β s v f₀ F hCrit hβ hlamβ hjβ hs hv hIter hf₀ hFstep
  exact SchlutzenbergOmegaIterProof.reinhardt_omega_iterate_structure_proof
    hM w seq κ₀ lam β s v f₀ F hCrit hβ hlamβ hjβ hs hv hIter hf₀ hFstep
