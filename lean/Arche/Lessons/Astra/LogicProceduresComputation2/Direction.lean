import Arche.Lessons.Undecidable.Halting

/-! The witness for `logic.procedures.false-wrong-way`. -/

set_option autoImplicit false

namespace Arche.Lessons.Astra.LogicProceduresComputation2.Direction

open Arche.Lessons.Undecidable Universal Halting
open Nat.Partrec (Code)

/-- In this numbering program 11 searches for a zero of a successor. -/
lemma never (x : ℕ) : ¬ (φ 11 x).Dom := by
  rw [φ, show 11 = Encodable.encode (Code.rfind' Code.succ) from rfl,
    Denumerable.ofNat_encode, Code.eval, Nat.unpaired]
  intro h
  obtain ⟨n,hv,_⟩ := Nat.rfind_dom.mp h
  simp [Code.eval] at hv

/-- Program 0 is the constant zero function. -/
lemma always (x : ℕ) : φ 0 x = Part.some 0 := by
  rw [φ, show 0 = Encodable.encode Code.zero from rfl, Denumerable.ofNat_encode, Code.eval]
  rfl

open Classical in
/-- Reduce to the two fixed questions that have opposite answers. -/
noncomputable def translate (S : Set ℕ) (x : ℕ) : ℕ := if x ∈ S then 0 else 11

/-- The empty set reduces by the constant function 11, and every decidable set
reduces by the two-case function. Decidability passes from the target to the
source, and undecidability from the source to the target. -/
theorem witness :
    (∀ x, ¬ (φ 11 x).Dom) ∧ (∀ x, φ 0 x = Part.some 0) ∧ ¬ K 11 ∧ K 0 ∧
    Computable (fun _ : ℕ => (11 : ℕ)) ∧ (∀ x : ℕ, x ∈ (∅ : Set ℕ) ↔ K 11) ∧
    ((fun x : ℕ => x ∈ (∅ : Set ℕ)) ≤₀ K) ∧ DecSet ∅ ∧ ¬ ComputablePred K ∧
    (∀ S : Set ℕ, DecSet S → Computable (translate S) ∧
      (∀ x, x ∈ S ↔ K (translate S x)) ∧ ((fun x => x ∈ S) ≤₀ K)) ∧
    (∀ S R : Set ℕ, ((fun x => x ∈ S) ≤₀ (fun y => y ∈ R)) →
      (DecSet R → DecSet S) ∧ (¬ DecSet S → ¬ DecSet R)) ∧
    ¬ (∀ S R : Set ℕ, ((fun x => x ∈ S) ≤₀ (fun y => y ∈ R)) → DecSet S → DecSet R) := by
  classical
  have hn : ¬ K 11 := never 11
  have hy : K 0 := by rw [K, always]; trivial
  have he (x : ℕ) : x ∈ (∅ : Set ℕ) ↔ K 11 := by simp [hn]
  have red : (fun x : ℕ => x ∈ (∅ : Set ℕ)) ≤₀ K := ⟨_,Computable.const 11,he⟩
  have d := finiteDec ∅ Set.finite_empty
  refine ⟨never,always,hn,hy,Computable.const 11,he,red,d,diagonal,?_,?_,?_⟩
  · intro S hs
    have hc : Computable (translate S) :=
      ComputablePred.ite (Computable.const 0) (Computable.const 11) hs
    have ht (x : ℕ) : x ∈ S ↔ K (translate S x) := by
      by_cases h : x ∈ S <;> simp [translate,h,hy,hn]
    exact ⟨hc,ht,translate S,hc,ht⟩
  · intro S R h
    have back : DecSet R → DecSet S := ComputablePred.computable_of_manyOneReducible h
    exact ⟨back,mt back⟩
  · exact fun h => diagonal (h ∅ {x | K x} red d)

end Arche.Lessons.Astra.LogicProceduresComputation2.Direction
