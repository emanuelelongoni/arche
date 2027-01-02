import Mathlib
import Arche.Lessons.Astra.ZooMatrixGroupsOverSmallFields1.Trace
import Arche.Lessons.Linear.InvolutionsAndQuaternionsInSL2
open Arche.Lessons.Linear.InvolutionsAndQuaternionsInSL2
open scoped MatrixGroups
open Matrix
namespace Arche.Lessons.Astra.ZooMatrixGroupsOverSmallFields1.Special

abbrev F := ZMod 3
abbrev G := SL(2,F)
def u : G := ⟨!![1,1;0,1],by decide⟩
def a : G := ⟨!![0,1;-1,0],by decide⟩
def b : G := ⟨!![1,1;1,-1],by decide⟩
def c : G := ⟨!![1,-1;-1,-1],by decide⟩
def r : G := ⟨!![0,1;-1,-1],by decide⟩
def v : G := ⟨!![1,0;-1,1],by decide⟩
def w : G := ⟨!![-1,1;-1,0],by decide⟩
def four : Finset G := {a,-a,b,-b,c,-c}
def pos : Finset G := {u,v,r,w}
def negInv : Finset G := {u⁻¹,v⁻¹,r⁻¹,w⁻¹}
def three : Finset G := pos ∪ negInv
def six : Finset G := three.image (-·)
def tr (t : F) : Set G := {x | x.val.trace = t}

lemma card : Nat.card G = 24 := by
  rw [Matrix.card_SL_field]
  decide

lemma sq : a^2 = -1 := by decide
lemma ne : (-1:G) ≠ 1 := by decide
lemma tr_one : (1:G).val.trace = -1 := by decide
lemma tr_minus : (-1:G).val.trace = 1 := by decide
lemma fcard : four.card = 6 := by decide
lemma tcard : three.card = 8 := by decide
lemma scard : six.card = 8 := by decide

lemma pow3 {x : G} (h : x.val.trace = -1) : x^3 = 1 := by
  have he : x.val*x.val = -x.val - 1 := by
    rw [squareFormula, h, neg_smul,one_smul]
  apply Subtype.ext
  rw [pow_succ, _root_.sq]
  change (x.val*x.val)*x.val = 1
  rw [he,sub_mul,neg_mul,one_mul,he]
  abel

lemma trace0 {x : G} (h : x.val.trace = 0) : orderOf x = 4 := by
  have hx : x^2 = -1 := by
    apply Subtype.ext
    rw [_root_.sq]
    change x.val*x.val = (-1:G).val
    rw [squareFormula,h]
    simp
  exact orderOf_eq_prime_pow (p := 2) (n := 1) (show x^2 ≠ 1 by rw [hx]; exact ne)
    (show x^4 = 1 by rw [show 4 = 2*2 by rfl, pow_mul,hx]; simp)

lemma traceNeg {x : G} (h : x.val.trace = -1) (hn : x ≠ 1) : orderOf x = 3 := by
  have : Fact (Nat.Prime 3) := ⟨by decide⟩
  exact orderOf_eq_prime (pow3 h) hn

lemma tracePos {x : G} (h : x.val.trace = 1) (hn : x ≠ -1) : orderOf x = 6 := by
  have hx : x^3 = -1 := by
    have hh := pow3 (x := -x) (by simp [h])
    simpa [pow_succ,neg_eq_iff_eq_neg] using hh
  apply orderOf_eq_of_pow_and_pow_div_prime
  · rw [show 6 = 3*2 by rfl,pow_mul,hx]
    simp
  · intro p hp hd
    have he : p = 2 ∨ p = 3 := by
      have hl := hp.two_le
      have hu := Nat.le_of_dvd (by decide : 0 < 6) hd
      interval_cases p <;> first | decide | contradiction
    rcases he with rfl|rfl
    · exact hx ▸ ne
    · change x^2 ≠ 1
      intro h2
      rw [pow_succ,h2,one_mul] at hx
      exact hn hx

lemma traceCases (x : G) : x.val.trace = 0 ∨ x.val.trace = -1 ∨ x.val.trace = 1 :=
  (by decide : ∀ t : F, t = 0 ∨ t = -1 ∨ t = 1) _

lemma orderCases (x : G) :
    (x = 1 ∧ orderOf x = 1) ∨ (x = -1 ∧ orderOf x = 2) ∨
    (x.val.trace = 0 ∧ orderOf x = 4) ∨ (x.val.trace = -1 ∧ orderOf x = 3) ∨
    (x.val.trace = 1 ∧ orderOf x = 6) := by
  by_cases ho : x = 1
  · exact .inl ⟨ho,by simp [ho]⟩
  by_cases hm : x = -1
  · exact .inr (.inl ⟨hm,(orderTwoOdd (by decide : (2:F) ≠ 0) x).mpr hm⟩)
  right; right
  rcases traceCases x with h|h|h
  · exact .inl ⟨h,trace0 h⟩
  · exact .inr (.inl ⟨h,traceNeg h ho⟩)
  · exact .inr (.inr ⟨h,tracePos h hm⟩)

lemma powers : (∀ x ∈ four, x.val.trace = 0) ∧
    (∀ x ∈ three, x.val.trace = -1 ∧ x ≠ 1) ∧ (∀ x ∈ six, x.val.trace = 1 ∧ x ≠ -1) := by decide

lemma counts : (tr 0).ncard = 6 ∧ (tr (-1)).ncard = 9 ∧ (tr 1).ncard = 9 := by
  have f (s : F) : (tr s).ncard = 3^2 - 3 + Fintype.card (Trace.Roots s) * 3 := by
    change Nat.card (Trace.Fiber s) = _
    rw [Trace.count, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
    rfl
  rw [f, f, f]
  decide

lemma traces :
    tr 0 = ↑four ∧ tr (-1) = insert 1 (three : Set G) ∧ tr 1 = insert (-1) (six : Set G) := by
  refine ⟨(Set.eq_of_subset_of_ncard_le (show ↑four ⊆ tr 0 from fun x hx => powers.1 x hx) ?_).symm,
    (Set.eq_of_subset_of_ncard_le ?_ ?_).symm, (Set.eq_of_subset_of_ncard_le ?_ ?_).symm⟩
  · rw [counts.1,Set.ncard_coe_finset,fcard]
  · rintro x (rfl|hx)
    · exact tr_one
    exact (powers.2.1 x hx).1
  · rw [counts.2.1,Set.ncard_insert_of_notMem (by exact fun h => (powers.2.1 1 h).2 rfl),
      Set.ncard_coe_finset,tcard]
  · rintro x (rfl|hx)
    · exact tr_minus
    exact (powers.2.2 x hx).1
  · rw [counts.2.2,Set.ncard_insert_of_notMem (by exact fun h => (powers.2.2 (-1) h).2 rfl),
      Set.ncard_coe_finset,scard]

def ByOrder (n : ℕ) := {x : G | orderOf x = n}

lemma sets :
    ByOrder 1 = {1} ∧ ByOrder 2 = {-1} ∧ ByOrder 3 = ↑three ∧
    ByOrder 4 = ↑four ∧ ByOrder 6 = ↑six := by
  obtain ⟨h0,hm,hp⟩ := traces
  refine ⟨Set.ext (fun x => orderOf_eq_one_iff), Set.ext (fun x => orderTwoOdd (by decide : (2:F) ≠ 0) x),
    Set.ext (fun x => ⟨fun hx => ?_,fun h => traceNeg (powers.2.1 x h).1 (powers.2.1 x h).2⟩),
    Set.ext (fun x => ⟨fun hx => ?_,fun h => trace0 (powers.1 x h)⟩),
    Set.ext (fun x => ⟨fun hx => ?_,fun h => tracePos (powers.2.2 x h).1 (powers.2.2 x h).2⟩)⟩
  · change orderOf x = 3 at hx
    have ht : x ∈ tr (-1) := by
      change x.val.trace = -1
      have := orderCases x
      grind
    rw [hm] at ht
    rcases ht with rfl|h
    · simp at hx
    exact h
  · change orderOf x = 4 at hx
    rw [← h0]
    change x.val.trace = 0
    have := orderCases x
    grind
  · change orderOf x = 6 at hx
    have ht : x ∈ tr 1 := by
      change x.val.trace = 1
      have := orderCases x
      grind
    rw [hp] at ht
    rcases ht with rfl|h
    · rw [(orderTwoOdd (by decide : (2:F) ≠ 0) _).mpr rfl] at hx
      contradiction
    exact h

theorem orderCounts : (ByOrder 1).ncard = 1 ∧ (ByOrder 2).ncard = 1 ∧ (ByOrder 3).ncard = 8 ∧
    (ByOrder 4).ncard = 6 ∧ (ByOrder 6).ncard = 8 := by
  obtain ⟨o,t,th,f,s⟩ := sets
  simp [o,t,th,f,s,tcard,fcard,scard]

end Arche.Lessons.Astra.ZooMatrixGroupsOverSmallFields1.Special
