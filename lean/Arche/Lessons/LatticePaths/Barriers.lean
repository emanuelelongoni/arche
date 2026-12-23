import Mathlib.Algebra.BigOperators.Finprod
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Vector
import Mathlib.Data.Int.Order.Units
import Mathlib.Algebra.GroupWithZero.Units.Fintype
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic

namespace Arche.Lessons.LatticePaths.Barriers
open Finset

/-- The sequences of `n` steps `+1` or `-1`. -/
abbrev Steps (n : ℕ) := List.Vector ℤˣ n

/-- The place after `k` steps of the path that starts in `a`. -/
def place (a : ℤ) (l : List ℤˣ) (k : ℕ) : ℤ := a + ((l.take k).map ((↑) : ℤˣ → ℤ)).sum

/-- The end point of the path. -/
def finish (a : ℤ) (l : List ℤˣ) : ℤ := place a l l.length

/-- The path touches a wall at one of the times `0, …, n`. -/
def Touches (W : ℤ → Prop) (a : ℤ) (l : List ℤˣ) : Prop := ∃ k ≤ l.length, W (place a l k)

/-- The number of sequences of `n` steps with the sum `d`. -/
def N (n : ℕ) (d : ℤ) : ℕ := #{l : Steps n | finish 0 l.toList = d}

lemma place_zero (a : ℤ) (l : List ℤˣ) : place a l 0 = a := by simp [place]

lemma place_succ (a : ℤ) (x : ℤˣ) (l : List ℤˣ) (k : ℕ) :
    place a (x :: l) (k+1) = place (a+x) l k := by simp [place, add_assoc]

@[simp] lemma finish_nil (a : ℤ) : finish a [] = a := by simp [finish, place]

@[simp] lemma finish_cons (a : ℤ) (x : ℤˣ) (l : List ℤˣ) :
    finish a (x :: l) = finish (a+x) l := by simp [finish, place_succ]

lemma finish_shift (a b : ℤ) (l : List ℤˣ) : finish (a+b) l = finish a l + b := by
  simp only [finish, place]; ring

lemma touches_nil (W : ℤ → Prop) (a : ℤ) : Touches W a [] ↔ W a := by
  simp [Touches, place]

lemma touches_cons (W : ℤ → Prop) (a : ℤ) (x : ℤˣ) (l : List ℤˣ) :
    Touches W a (x :: l) ↔ W a ∨ Touches W (a+x) l := by
  constructor
  · rintro ⟨_|k, hk, h⟩
    · exact .inl (by rwa [place_zero] at h)
    · exact .inr ⟨k, by simpa using hk, by rwa [place_succ] at h⟩
  · rintro (h | ⟨k, hk, h⟩)
    · exact ⟨0, by simp, by rwa [place_zero]⟩
    · exact ⟨k+1, by simpa using hk, by rwa [place_succ]⟩

lemma touches_start {W : ℤ → Prop} {a : ℤ} (h : W a) (l : List ℤˣ) : Touches W a l :=
  ⟨0, by simp, by rwa [place_zero]⟩

/-! ### The reflection -/

/-- Reflect everything after the first touch: the steps up to the first touch of a wall
stay, all later steps change their sign. -/
def reflect (W : ℤ → Prop) [DecidablePred W] : ℤ → List ℤˣ → List ℤˣ
  | _, [] => []
  | a, x :: l => if W a then (x :: l).map Neg.neg else x :: reflect W (a+x) l

variable (W : ℤ → Prop) [DecidablePred W]

lemma reflect_of_wall {a : ℤ} (h : W a) (l : List ℤˣ) : reflect W a l = l.map Neg.neg := by
  cases l <;> simp [reflect, h]

lemma reflect_length (a : ℤ) (l : List ℤˣ) : (reflect W a l).length = l.length := by
  induction l generalizing a with
  | nil => rfl
  | cons x l ih => rw [reflect]; split <;> simp [ih]

lemma reflect_reflect (a : ℤ) (l : List ℤˣ) : reflect W a (reflect W a l) = l := by
  induction l generalizing a with
  | nil => rfl
  | cons x l ih =>
    by_cases h : W a
    · rw [reflect_of_wall W h, reflect_of_wall W h]; simp
    · simp [reflect, h, ih]

/-- The first touch is the same for the new path. -/
lemma touches_reflect (a : ℤ) (l : List ℤˣ) : Touches W a (reflect W a l) ↔ Touches W a l := by
  induction l generalizing a with
  | nil => rfl
  | cons x l ih =>
    by_cases h : W a
    · exact iff_of_true (touches_start h _) (touches_start h _)
    · simp [reflect, h, touches_cons, ih]

lemma finish_neg (a : ℤ) (l : List ℤˣ) : finish a (l.map Neg.neg) = 2*a - finish a l := by
  induction l generalizing a with
  | nil => simp; ring
  | cons x l ih =>
    rw [List.map_cons, finish_cons, ih, finish_cons, finish_shift, finish_shift, Units.val_neg]
    ring

/-- The new end point is the mirror image of the old one in the wall that is touched. -/
lemma finish_reflect {a : ℤ} {l : List ℤˣ} (h : Touches W a l) :
    ∃ w, W w ∧ finish a (reflect W a l) = 2*w - finish a l := by
  induction l generalizing a with
  | nil => exact ⟨a, (touches_nil W a).mp h, by simp [reflect]; ring⟩
  | cons x l ih =>
    by_cases ha : W a
    · exact ⟨a, ha, by rw [reflect_of_wall W ha, finish_neg]⟩
    · obtain ⟨w, hw, e⟩ := ih (((touches_cons W a x l).mp h).resolve_left ha)
      exact ⟨w, hw, by simpa [reflect, ha] using e⟩

/-- The reflection as a map of the sequences of `n` steps. -/
def reflectV {n : ℕ} (a : ℤ) (l : Steps n) : Steps n :=
  ⟨reflect W a l.toList, by rw [reflect_length]; exact l.toList_length⟩

@[simp] lemma reflectV_toList {n : ℕ} (a : ℤ) (l : Steps n) :
    (reflectV W a l).toList = reflect W a l.toList := rfl

lemma reflectV_reflectV {n : ℕ} (a : ℤ) (l : Steps n) : reflectV W a (reflectV W a l) = l :=
  Subtype.ext (reflect_reflect W a _)

/-! ### Free paths -/

lemma card_free (n : ℕ) (a b : ℤ) : #{l : Steps n | finish a l.toList = b} = N n (b-a) := by
  unfold N
  congr 1
  ext l
  have := finish_shift 0 a l.toList
  rw [zero_add] at this
  simp only [mem_filter, mem_univ, true_and]
  omega

lemma unit_cases (x : ℤˣ) : (x : ℤ) = 1 ∨ (x : ℤ) = -1 := by
  rcases Int.units_eq_one_or x with h | h <;> simp [h]

lemma N_neg (n : ℕ) (d : ℤ) : N n (-d) = N n d := by
  have f (l : List ℤˣ) : finish 0 (l.map Neg.neg) = -finish 0 l := by rw [finish_neg]; ring
  refine card_bij' (fun l _ => l.map Neg.neg) (fun l _ => l.map Neg.neg) ?_ ?_ ?_ ?_
  · intro l hl
    simp only [mem_filter, mem_univ, true_and, List.Vector.toList_map, f] at hl ⊢
    omega
  · intro l hl
    simp only [mem_filter, mem_univ, true_and, List.Vector.toList_map, f] at hl ⊢
    omega
  · intro l _; apply Subtype.ext; change (l.toList.map _).map _ = _; simp; rfl
  · intro l _; apply Subtype.ext; change (l.toList.map _).map _ = _; simp; rfl

lemma N_succ (n : ℕ) (d : ℤ) : N (n+1) d = N n (d-1) + N n (d+1) := by
  have e (x : ℤˣ) : #{l : Steps n | finish 0 (x :: l.toList) = d} = N n (d-x) := by
    simp only [finish_cons, zero_add]; exact card_free n x d
  have s : N (n+1) d = ∑ x : ℤˣ, #{l : Steps n | finish 0 (x :: l.toList) = d} := by
    unfold N
    rw [← card_sigma]
    refine card_bij' (fun l _ => ⟨l.head, l.tail⟩) (fun p _ => p.1 ::ᵥ p.2) ?_ ?_ ?_ ?_
    · intro l hl
      simp only [mem_sigma, mem_filter, mem_univ, true_and] at hl ⊢
      rwa [← List.Vector.toList_cons, List.Vector.cons_head_tail]
    · intro p hp
      simpa [-finish_cons] using (mem_sigma.mp hp).2
    · simp
    · simp
  rw [s]
  simp only [e]
  rw [show (univ : Finset ℤˣ) = {1, -1} from by decide, sum_pair (by decide)]
  simp

/-- The closed form of `N(n,d)`. -/
theorem closedForm (n : ℕ) (d : ℤ) :
    N n d = if Even (n+d) ∧ |d| ≤ n then n.choose ((n+d)/2).toNat else 0 := by
  induction n generalizing d with
  | zero =>
    have : N 0 d = if 0 = d then 1 else 0 := by
      unfold N
      have h (l : Steps 0) : finish 0 l.toList = 0 := by rw [List.Vector.eq_nil l]; simp
      simp only [h]
      split <;> simp_all
    rw [this]
    by_cases h : d = 0
    · simp [h]
    · rw [ite_eq_right (Ne.symm h), ite_eq_right]
      rintro ⟨-, h'⟩
      exact h (abs_nonpos_iff.mp (by simpa using h'))
  | succ n ih =>
    rw [N_succ, ih, ih]
    simp only [Int.even_iff, abs_le]
    push_cast
    by_cases p : ((n:ℤ)+1+d) % 2 = 0
    swap
    · rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
    by_cases q : -((n:ℤ)+1) ≤ d ∧ d ≤ n+1
    swap
    · rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
    rw [ite_eq_left (c := ((n:ℤ)+1+d) % 2 = 0 ∧ _) ⟨p, q⟩]
    obtain ⟨k, hk⟩ : ∃ k : ℕ, (n:ℤ)+1+d = 2*k := ⟨(((n:ℤ)+1+d)/2).toNat, by omega⟩
    rw [show (((n:ℤ)+1+d)/2).toNat = k by omega]
    rcases k with _ | k
    · push_cast at hk
      rw [ite_eq_right (by omega), ite_eq_left (by omega),
        show (((n:ℤ)+(d+1))/2).toNat = 0 by omega]
      simp
    push_cast at hk
    rw [ite_eq_left (by omega), show (((n:ℤ)+(d-1))/2).toNat = k by omega, Nat.choose_succ_succ]
    by_cases t : k = n
    · rw [ite_eq_right (by omega), t]; simp
    · rw [ite_eq_left (by omega), show (((n:ℤ)+(d+1))/2).toNat = k+1 by omega]

/-! ### Step 1: one wall -/

/-- A path from a positive to a negative place touches zero. -/
lemma crosses {a : ℤ} {l : List ℤˣ} (ha : 0 < a) (hl : finish a l < 0) :
    Touches (· = 0) a l := by
  induction l generalizing a with
  | nil => simp at hl; omega
  | cons x l ih =>
    rw [touches_cons]
    right
    rw [finish_cons] at hl
    by_cases h : a + x = 0
    · exact touches_start (W := (· = 0)) h l
    · exact ih (by have := unit_cases x; omega) hl

/-- The paths from `a` to `b` that touch zero correspond to all paths from `a` to `-b`. -/
lemma touching (n : ℕ) {a b : ℤ} (ha : 0 < a) (hb : 0 < b) [DecidablePred (Touches (· = 0) a)] :
    #{l : Steps n | finish a l.toList = b ∧ Touches (· = 0) a l.toList} = N n (a+b) := by
  rw [← N_neg, show -(a+b) = -b-a by ring, ← card_free]
  have key (l : List ℤˣ) (h : Touches (· = 0) a l) :
      finish a (reflect (· = 0) a l) = -finish a l := by
    obtain ⟨w, rfl, e⟩ := finish_reflect _ h
    rw [e]; ring
  refine card_bij' (fun l _ => reflectV (· = 0) a l) (fun l _ => reflectV (· = 0) a l) ?_ ?_
    (fun l _ => reflectV_reflectV _ a l) (fun l _ => reflectV_reflectV _ a l)
  · intro l hl
    simp only [mem_filter, mem_univ, true_and, reflectV_toList] at hl ⊢
    rw [key _ hl.2, hl.1]
  · intro l hl
    simp only [mem_filter, mem_univ, true_and, reflectV_toList] at hl ⊢
    have t := crosses (l := l.toList) ha (by omega)
    exact ⟨by rw [key _ t, hl, neg_neg], (touches_reflect _ a _).mpr t⟩

open scoped Classical in
/-- Part (a). -/
theorem oneWall (n : ℕ) {a b : ℤ} (ha : 0 < a) (hb : 0 < b) :
    (#{l : Steps n | finish a l.toList = b ∧ ∀ k ≤ n, place a l.toList k ≠ 0} : ℤ) =
      N n (b-a) - N n (a+b) := by
  have e (l : Steps n) : (∀ k ≤ n, place a l.toList k ≠ 0) ↔ ¬ Touches (· = 0) a l.toList := by
    simp [Touches]
  simp only [e]
  have s := card_filter_add_card_filter_not (s := {l : Steps n | finish a l.toList = b})
    (fun l => Touches (· = 0) a l.toList)
  rw [filter_filter, filter_filter, touching n ha hb, card_free] at s
  omega

/-! ### Step 2: the images of the end point -/

/-- The sign of a number of the set `E`: `+` for `b+2kh`, `-` for `-b+2kh`, and `0` outside `E`. -/
def sign (h b e : ℤ) : ℤ := (if 2*h ∣ e-b then 1 else 0) - (if 2*h ∣ e+b then 1 else 0)

lemma sign_zero (h b e : ℤ) : sign h b (2*0-e) = -sign h b e := by
  unfold sign
  rw [show 2*0-e-b = -(e+b) by ring, show 2*0-e+b = -(e-b) by ring]
  simp only [dvd_neg]
  ring

lemma sign_h (h b e : ℤ) : sign h b (2*h-e) = -sign h b e := by
  unfold sign
  rw [show 2*h-e-b = 2*h-(e+b) by ring, show 2*h-e+b = 2*h-(e-b) by ring]
  simp only [dvd_sub_right (dvd_refl (2*h))]
  ring

lemma sign_between {h b e : ℤ} (hb : 0 < b) (hb' : b < h) (he : 0 < e) (he' : e < h) :
    sign h b e = if e = b then 1 else 0 := by
  have two : ¬ 2*h ∣ e+b := fun d => by have := Int.le_of_dvd (by omega) d; omega
  have one : 2*h ∣ e-b ↔ e = b := by
    constructor
    · intro d
      have := Int.eq_zero_of_abs_lt_dvd d (by rw [abs_lt]; omega)
      omega
    · rintro rfl; simp
  simp [sign, one, two]

/-! ### Step 3: two walls -/

open scoped Classical in
/-- The paths that touch a wall cancel. -/
lemma cancel (n : ℕ) (h a b : ℤ) :
    ∑ l : Steps n with Touches (fun x => x = 0 ∨ x = h) a l.toList,
      sign h b (finish a l.toList) = 0 := by
  have key (l : List ℤˣ) (t : Touches (fun x => x = 0 ∨ x = h) a l) :
      sign h b (finish a (reflect (fun x => x = 0 ∨ x = h) a l)) = -sign h b (finish a l) := by
    obtain ⟨w, rfl | rfl, e⟩ := finish_reflect _ t <;> rw [e]
    · exact sign_zero ..
    · exact sign_h ..
  refine sum_involution (fun l _ => reflectV (fun x => x = 0 ∨ x = h) a l) ?_ ?_ ?_
    (fun l _ => reflectV_reflectV _ a l)
  · intro l hl
    rw [reflectV_toList, key _ (mem_filter.mp hl).2]; ring
  · intro l hl ne eq
    have := key _ (mem_filter.mp hl).2
    rw [← reflectV_toList, eq] at this
    omega
  · intro l hl
    simp only [mem_filter, mem_univ, true_and, reflectV_toList] at hl ⊢
    exact (touches_reflect _ a _).mpr hl

/-- A path that touches no wall stays between the walls. -/
lemma stays {h a : ℤ} {l : List ℤˣ} (ha : 0 < a) (ha' : a < h)
    (t : ¬ Touches (fun x => x = 0 ∨ x = h) a l) : 0 < finish a l ∧ finish a l < h := by
  induction l generalizing a with
  | nil => simp [ha, ha']
  | cons x l ih =>
    rw [touches_cons, not_or] at t
    have u := unit_cases x
    have s : ¬ (a+x = 0 ∨ a+x = h) := fun q => t.2 (touches_start q l)
    rw [finish_cons]
    exact ih (by omega) (by omega) t.2

/-- The free paths to all points `c+2kh`. Only finitely many of these numbers are not zero. -/
lemma images (n : ℕ) {h : ℤ} (hh : 0 < h) (a c : ℤ) :
    (Function.support fun k : ℤ => (N n (c-a+2*k*h) : ℤ)).Finite ∧
    ∑ᶠ k : ℤ, (N n (c-a+2*k*h) : ℤ) =
      ∑ l : Steps n, if 2*h ∣ finish a l.toList - c then 1 else 0 := by
  have e (k : ℤ) : (N n (c-a+2*k*h) : ℤ) =
      ∑ l : Steps n, if finish a l.toList = c+2*k*h then (1:ℤ) else 0 := by
    rw [show c-a+2*k*h = c+2*k*h-a by ring, ← card_free]
    simp
  have inj {k k' : ℤ} (q : c+2*k*h = c+2*k'*h) : k = k' := by
    have : (k-k')*h = 0 := by linarith
    rcases mul_eq_zero.mp this with r | r <;> omega
  have fin (l : Steps n) :
      (Function.support fun k : ℤ => if finish a l.toList = c+2*k*h then (1:ℤ) else 0).Finite := by
    apply Set.Subsingleton.finite
    intro k hk k' hk'
    simp only [Function.mem_support, ne_eq, ite_eq_right_iff, one_ne_zero, imp_false,
      not_not] at hk hk'
    exact inj (hk.symm.trans hk')
  simp only [e]
  constructor
  · refine (Set.finite_iUnion fin).subset fun k hk => ?_
    obtain ⟨l, -, hl⟩ := exists_ne_zero_of_sum_ne_zero hk
    exact Set.mem_iUnion.mpr ⟨l, hl⟩
  · rw [finsum_sum_comm _ _ fun l _ => fin l]
    refine sum_congr rfl fun l _ => ?_
    split_ifs with d
    · obtain ⟨k, hk⟩ := d
      have hk' : finish a l.toList = c+2*k*h := by linear_combination hk
      rw [finsum_eq_single _ k fun k' hk'' => ite_eq_right fun q => hk'' (inj (q.symm.trans hk'))]
      exact ite_eq_left hk'
    · apply finsum_eq_zero_of_forall_eq_zero
      exact fun k => ite_eq_right fun q => d ⟨k, by rw [q]; ring⟩

open scoped Classical in
/-- Part (b), with the assertion that the sum over the integers has only finitely many
terms that are not zero. -/
theorem twoWalls (n : ℕ) {a b h : ℤ} (ha : 0 < a) (ha' : a < h) (hb : 0 < b) (hb' : b < h) :
    (Function.support fun k : ℤ => (N n (b-a+2*k*h) : ℤ) - N n (-b-a+2*k*h)).Finite ∧
    (#{l : Steps n | finish a l.toList = b ∧
        ∀ k ≤ n, place a l.toList k ≠ 0 ∧ place a l.toList k ≠ h} : ℤ) =
      ∑ᶠ k : ℤ, ((N n (b-a+2*k*h) : ℤ) - N n (-b-a+2*k*h)) := by
  obtain ⟨f₁, s₁⟩ := images n (ha.trans ha') a b
  obtain ⟨f₂, s₂⟩ := images n (ha.trans ha') a (-b)
  refine ⟨(f₁.union f₂).subset (Function.support_sub _ _), ?_⟩
  have total : ∑ᶠ k : ℤ, ((N n (b-a+2*k*h) : ℤ) - N n (-b-a+2*k*h)) =
      ∑ l : Steps n, sign h b (finish a l.toList) := by
    rw [finsum_sub_distrib f₁ f₂, s₁, s₂, ← sum_sub_distrib]
    simp only [sign, sub_neg_eq_add]
  rw [total, ← sum_filter_add_sum_filter_not _
    (fun l : Steps n => Touches (fun x => x = 0 ∨ x = h) a l.toList), cancel, zero_add]
  have e (l : Steps n) : (∀ k ≤ n, place a l.toList k ≠ 0 ∧ place a l.toList k ≠ h) ↔
      ¬ Touches (fun x => x = 0 ∨ x = h) a l.toList := by
    simp [Touches, not_or]
  rw [sum_congr rfl (g := fun l : Steps n => if finish a l.toList = b then (1:ℤ) else 0)
    fun l hl => by
      obtain ⟨p, q⟩ := stays ha ha' (mem_filter.mp hl).2
      exact sign_between hb hb' p q]
  rw [sum_boole, filter_filter]
  simp only [e, and_comm (a := finish a _ = b)]

open scoped Classical in
/-- comb.paths.barriers.proof. The closed form of `N`, part (a) and part (b). -/
theorem barriers (n : ℕ) :
    (∀ d : ℤ, N n d = if Even (n+d) ∧ |d| ≤ n then n.choose ((n+d)/2).toNat else 0) ∧
    (∀ a b : ℤ, 0 < a → 0 < b →
      (#{l : Steps n | finish a l.toList = b ∧ ∀ k ≤ n, place a l.toList k ≠ 0} : ℤ) =
        N n (b-a) - N n (a+b)) ∧
    (∀ a b h : ℤ, 2 ≤ h → 0 < a → a < h → 0 < b → b < h →
      (Function.support fun k : ℤ => (N n (b-a+2*k*h) : ℤ) - N n (-b-a+2*k*h)).Finite ∧
      (#{l : Steps n | finish a l.toList = b ∧
          ∀ k ≤ n, place a l.toList k ≠ 0 ∧ place a l.toList k ≠ h} : ℤ) =
        ∑ᶠ k : ℤ, ((N n (b-a+2*k*h) : ℤ) - N n (-b-a+2*k*h))) :=
  ⟨closedForm n, fun _ _ ha hb => oneWall n ha hb,
    fun _ _ _ _ ha ha' hb hb' => twoWalls n ha ha' hb hb'⟩

end Arche.Lessons.LatticePaths.Barriers
