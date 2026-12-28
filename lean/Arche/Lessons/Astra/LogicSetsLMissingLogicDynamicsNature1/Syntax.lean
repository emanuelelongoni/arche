import Arche.Lessons.Astra.LogicSetsLMissingLogicDynamicsNature1.Pairs
import Arche.Lessons.Astra.LogicSetsLMissingLogicDynamicsNature1.History

/-! The finite list of tests forms a single formula with free variables
x and X. Each clause is proved uniform over all transitive structures. -/
set_option autoImplicit false
namespace Arche.Lessons.Astra.LogicSetsLMissingLogicDynamicsNature1.Syntax
noncomputable section
open ZFSet FirstOrder Language Structure
open Arche.Lessons.ModelsOfSetTheory
open Arche.Lessons.Astra.LogicSetsLMissingLogicDynamicsNature1.Shared
universe u

open Arche.Lessons.Astra.LogicSetsLMissingLogicDynamicsNature1.Language Arche.Lessons.Astra.LogicSetsLMissingLogicDynamicsNature1.Pairs Arche.Lessons.Astra.LogicSetsLMissingLogicDynamicsNature1.History
variable {α : Type}

lemma eTotal (A E f : α) :
    Expr.{u} (fun v => Total (v A) (v E) (v f)) := by
  unfold Total
  express [entry _ _ _]

lemma eHead (A E f : α) :
    Expr.{u} (fun v => Head (v A) (v E) (v f)) := by
  unfold Head
  express [nested _ _ _ _]

lemma eShift (A E f g : α) :
    Expr.{u} (fun v => Shift (v A) (v E) (v f) (v g)) := by
  unfold Shift
  express [nested _ _ _ _, entry _ _ _]

lemma eSelectors (A E U : α) :
    Expr.{u} (fun v => Selectors (v A) (v E) (v U)) := by
  unfold Selectors
  express [eTotal _ _ _, eHead _ _ _, eShift _ _ _ _, entry _ _ _]

lemma eBotRow (E r : α) :
    Expr.{u} (fun v => BotRow (v E) (v r)) := by
  unfold BotRow
  express

lemma eEqRow (A E f g r : α) :
    Expr.{u} (fun v => EqRow (v A) (v E) (v f) (v g) (v r)) := by
  unfold EqRow
  express [entry _ _ _]

lemma eMemRow (A E f g r : α) :
    Expr.{u} (fun v => MemRow (v A) (v E) (v f) (v g) (v r)) := by
  unfold MemRow
  express [entry _ _ _]

lemma eImpRow (E p q r : α) :
    Expr.{u} (fun v => ImpRow (v E) (v p) (v q) (v r)) := by
  unfold ImpRow
  express

lemma eAllRow (A E p r : α) :
    Expr.{u} (fun v => AllRow (v A) (v E) (v p) (v r)) := by
  unfold AllRow
  express [entry _ _ _]

lemma eClosed (A E U R : α) :
    Expr.{u} (fun v => Closed (v A) (v E) (v U) (v R)) := by
  unfold Closed
  express [eBotRow _ _, eEqRow _ _ _ _ _, eMemRow _ _ _ _ _, eImpRow _ _ _ _, eAllRow _ _ _ _]

lemma eEarlier (H Q t p : α) :
    Expr.{u} (fun v => Earlier (v H) (v Q) (v t) (v p)) := by
  unfold Earlier
  express [entry _ _ _]

lemma eJustified (A E U R H Q t r : α) :
    Expr.{u} (fun v => Justified (v A) (v E) (v U) (v R) (v H) (v Q) (v t) (v r)) := by
  unfold Justified
  express [eBotRow _ _, eEqRow _ _ _ _ _, eMemRow _ _ _ _ _, eImpRow _ _ _ _, eAllRow _ _ _ _, eEarlier _ _ _ _]

lemma eGrounded (A E U R H Q : α) :
    Expr.{u} (fun v => Grounded (v A) (v E) (v U) (v R) (v H) (v Q)) := by
  unfold Grounded
  express [eJustified _ _ _ _ _ _ _ _, entry _ _ _]

lemma eSection (A e r y : α) :
    Expr.{u} (fun v => Section (v A) (v e) (v r) (v y)) := by
  unfold Section
  express [entry _ _ _]

lemma eSections (A E R B : α) :
    Expr.{u} (fun v => Sections (v A) (v E) (v R) (v B)) := by
  unfold Sections
  express [eSection _ _ _ _]

lemma eTable (X A B : α) :
    Expr.{u} (fun v => Table (v X) (v A) (v B)) := by
  unfold Table
  express [eSelectors _ _ _, eClosed _ _ _ _, eGrounded _ _ _ _ _ _, eSections _ _ _ _]

lemma eStep (X G a B : α) :
    Expr.{u} (fun v => Step (v X) (v G) (v a) (v B)) := by
  unfold Step
  express [eTable _ _ _, entry _ _ _]

lemma eGood (X a G : α) :
    Expr.{u} (fun v => Good (v X) (v a) (v G)) := by
  unfold Good
  express [eStep _ _ _ _, entry _ _ _]

lemma eWitness (x X : α) :
    Expr.{u} (fun v => Witness (v x) (v X)) := by
  unfold Witness
  express [eGood _ _ _, ordinal _, entry _ _ _]


end
end Arche.Lessons.Astra.LogicSetsLMissingLogicDynamicsNature1.Syntax

