import Mathlib.ModelTheory.Semantics
import Definitions.Def_KunenZF_language
import Definitions.Def_CH_ZFC

/-!
# The theory `ZF(j)` and the Reinhardt-embedding axioms

`ZFj` is ZF with the Separation and Collection schemes extended to all formulas
mentioning `j`.  `ElemSchema` is the elementarity scheme for `j` over pure
`∈`-formulas; `nontrivFormula` says `j` moves some set.  `reinhardtTheory` is
`ZF(j) + "j is a nontrivial elementary embedding V → V"`.
-/

namespace KunenZF

open FirstOrder FirstOrder.Language
open SFormulaJ

noncomputable section

/-- An instance of the Separation scheme for `{∈, j}`-formulas. -/
def IsSeparationJ (σ : SFormulaJ) : Prop :=
  ∃ (φ : SFormulaJ) (x a b : ℕ), x ≠ a ∧ x ≠ b ∧ a ≠ b ∧ b ∉ φ.freeVarFinset ∧
    σ = allJ a (exJ b (allJ x (memJ x b ⇔ (memJ x a ⊓ φ))))

/-- An instance of the Collection scheme for `{∈, j}`-formulas. -/
def IsCollectionJ (σ : SFormulaJ) : Prop :=
  ∃ (φ : SFormulaJ) (x y a b : ℕ), [x, y, a, b].Nodup ∧ b ∉ φ.freeVarFinset ∧
    σ = allJ a ((allJ x (memJ x a ⟹ exJ y φ)) ⟹
      exJ b (allJ x (memJ x a ⟹ exJ y (memJ y b ⊓ φ))))

/-- `ZF(j)`: ZF with Separation and Collection for all `{∈, j}`-formulas. -/
def ZFj : setLangJ.Theory :=
  incl.onTheory ContinuumHypothesis.ZF ∪ closeJ '' {σ | IsSeparationJ σ} ∪
    closeJ '' {σ | IsCollectionJ σ}

/-- The elementarity instance for a pure `∈`-formula `φ`: `∀ x̄, φ(x̄) ↔ φ(j x̄)`. -/
def elemFormula (φ : ContinuumHypothesis.SFormula) : SFormulaJ :=
  incl.onBoundedFormula φ ⇔ (incl.onBoundedFormula φ).subst (fun v => jTerm v)

/-- The elementarity scheme for `j`, over pure `∈`-formulas. -/
def ElemSchema : setLangJ.Theory :=
  closeJ '' {σ | ∃ φ : ContinuumHypothesis.SFormula, σ = elemFormula φ}

/-- `j` is nontrivial: it moves some set. -/
def nontrivFormula : SFormulaJ := exJ 0 (∼(Term.equal (jTerm 0) (Term.var 0)))

/-- `j` fixes every ordinal. -/
def fixesOrdinalsFormula : SFormulaJ :=
  allJ 0 (isOrdinalJ 0 ⟹ Term.equal (jTerm 0) (Term.var 0))

/-- Existentially bind each named variable in the list `s`. -/
def exJsJ (s : List ℕ) (φ : SFormulaJ) : SFormulaJ :=
  s.foldr (fun v acc => exJ v acc) φ

/-- `j` is definable from parameters by the pure formula `δ(x, y, p̄)`. -/
def defByFormula (δ : ContinuumHypothesis.SFormula) : setLangJ.Sentence :=
  let body := allJ 0 (allJ 1 (Term.equal (jTerm 0) (Term.var 1) ⇔ incl.onBoundedFormula δ))
  closeJ (exJsJ body.freeVarFinset.toList body)

/-- `ZF(j) + "j is a nontrivial elementary embedding V → V"`. -/
def reinhardtTheory : setLangJ.Theory := ZFj ∪ ElemSchema ∪ {closeJ nontrivFormula}

/-- The same theory with the Axiom of Choice added. -/
def zfcReinhardtTheory : setLangJ.Theory :=
  reinhardtTheory ∪ {incl.onSentence ContinuumHypothesis.acSentence}

/-- The Reinhardt theory plus "`j` is definable from parameters by `δ`". -/
def reinhardtDefinableTheory (δ : ContinuumHypothesis.SFormula) : setLangJ.Theory :=
  reinhardtTheory ∪ {defByFormula δ}

end

end KunenZF
