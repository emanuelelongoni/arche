import Mathlib.Data.Fintype.Vector
import Mathlib.Data.Set.Card
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic

namespace Arche.Lessons.LatticePaths.Parking
open Finset

/-- The street with the places `1,…,n`. The places in `occ` are taken, and the remaining cars have
the wishes in the list. All of them find a place: the first one takes the least free place that is
not before its wish, and then the others find a place. -/
def AllPark (n : ℕ) : Finset ℕ → List ℕ → Prop
  | _, [] => True
  | occ, w :: l => ∃ p, IsLeast {p | w ≤ p ∧ p ≤ n ∧ p ∉ occ} p ∧ AllPark n (insert p occ) l

variable {n : ℕ}

open scoped Classical in
/-- The place on the circle that a car with the wish `w` takes: it drives on until a place is
free. The places of the circle are the residues modulo `n+1`, and `0` is the new place `n+1`. -/
noncomputable def next (occ : Finset (ZMod (n+1))) (w : ZMod (n+1)) : ZMod (n+1) :=
  if h : ∃ t : ℕ, w + t ∉ occ then w + (Nat.find h : ℕ) else w

/-- The places that are taken in the end. -/
noncomputable def fill : Finset (ZMod (n+1)) → List (ZMod (n+1)) → Finset (ZMod (n+1))
  | occ, [] => occ
  | occ, w :: l => fill (insert (next occ w) occ) l

lemma next_eq {occ : Finset (ZMod (n+1))} {w : ZMod (n+1)} (T : ℕ)
    (taken : ∀ t < T, w + (t:ℕ) ∈ occ) (free : w + (T:ℕ) ∉ occ) : next occ w = w + (T:ℕ) := by
  have h : ∃ t : ℕ, w + t ∉ occ := ⟨T, free⟩
  rw [next, dite_eq_left h, (Nat.find_eq_iff h).mpr ⟨free, fun t ht => not_not.mpr (taken t ht)⟩]

/-- As long as a place is free, a car finds one. -/
lemma next_free {occ : Finset (ZMod (n+1))} (h : #occ ≤ n) (w : ZMod (n+1)) : next occ w ∉ occ := by
  obtain ⟨z, hz⟩ : ∃ z, z ∉ occ := by
    by_contra! all
    rw [eq_univ_iff_forall.mpr all, card_univ, ZMod.card] at h
    omega
  have e : ∃ t : ℕ, w + t ∉ occ := ⟨(z-w).val, by simpa using hz⟩
  rw [next, dite_eq_left e]
  exact Nat.find_spec e

/-- All cars find a place on the circle. -/
lemma card_fill (occ : Finset (ZMod (n+1))) (l : List (ZMod (n+1))) (h : #occ + l.length ≤ n) :
    #(fill occ l) = #occ + l.length := by
  induction l generalizing occ with
  | nil => rfl
  | cons w l ih =>
    rw [List.length_cons] at h
    have c := card_insert_of_notMem (next_free (occ := occ) (by omega) w)
    rw [fill, ih _ (by omega), c, List.length_cons]
    omega

lemma subset_fill (occ : Finset (ZMod (n+1))) (l : List (ZMod (n+1))) : occ ⊆ fill occ l := by
  induction l generalizing occ with
  | nil => exact Subset.rfl
  | cons w l ih => exact (subset_insert _ _).trans (ih _)

/-- A place that a car wished is taken in the end. -/
lemma wished {w : ZMod (n+1)} {l : List (ZMod (n+1))} (h : w ∈ l) (occ : Finset (ZMod (n+1))) :
    w ∈ fill occ l := by
  induction l generalizing occ with
  | nil => simp at h
  | cons v l ih =>
    rcases List.mem_cons.mp h with rfl | h
    · refine subset_fill _ l ?_
      by_cases t : w ∈ occ
      · exact mem_insert_of_mem t
      · have : next occ w = w := by simpa using next_eq (occ := occ) (w := w) 0 (by simp) (by simpa)
        rw [this]; exact mem_insert_self ..
    · exact ih h _

/-! ### Step 1: the street and the circle -/

lemma cast_inj {a b : ℕ} (ha : a ≤ n) (hb : b ≤ n) (h : (a : ZMod (n+1)) = b) : a = b := by
  have := congrArg ZMod.val h
  rwa [ZMod.val_natCast_of_lt (by omega), ZMod.val_natCast_of_lt (by omega)] at this

lemma mem_cast {occ : Finset ℕ} (h : occ ⊆ Icc 1 n) {p : ℕ} (hp : p ≤ n) :
    (p : ZMod (n+1)) ∈ occ.image (Nat.cast : ℕ → ZMod (n+1)) ↔ p ∈ occ := by
  rw [mem_image]
  constructor
  · rintro ⟨q, hq, e⟩
    rwa [← cast_inj (mem_Icc.mp (h hq)).2 hp e]
  · exact fun hq => ⟨p, hq, rfl⟩

/-- All cars park in the original street if and only if the new place remains free. -/
theorem street_iff (occ : Finset ℕ) (h : occ ⊆ Icc 1 n) (l : List ℕ) (hl : ∀ w ∈ l, w ∈ Icc 1 n) :
    AllPark n occ l ↔
      0 ∉ fill (occ.image (Nat.cast : ℕ → ZMod (n+1))) (l.map Nat.cast) := by
  have zero {occ : Finset ℕ} (h : occ ⊆ Icc 1 n) :
      (0 : ZMod (n+1)) ∉ occ.image (Nat.cast : ℕ → ZMod (n+1)) := fun q => by
    have := (mem_cast h (Nat.zero_le n)).mp (by simpa using q)
    simpa using h this
  induction l generalizing occ with
  | nil => exact iff_of_true trivial (zero h)
  | cons w l ih =>
    have hw := mem_Icc.mp (hl w (by simp))
    have shift (t : ℕ) : (w : ZMod (n+1)) + (t:ℕ) = ((w+t : ℕ) : ZMod (n+1)) := by push_cast; rfl
    rw [List.map_cons, fill]
    by_cases free : ∃ p, w ≤ p ∧ p ≤ n ∧ p ∉ occ
    · -- The car takes the same place on the circle.
      classical
      have least : IsLeast {p | w ≤ p ∧ p ≤ n ∧ p ∉ occ} (Nat.find free) :=
        ⟨Nat.find_spec free, fun q hq => Nat.find_min' free hq⟩
      obtain ⟨p, hp⟩ : ∃ p, p = Nat.find free := ⟨_, rfl⟩
      rw [← hp] at least
      obtain ⟨⟨h₁, h₂, h₃⟩, low⟩ := least
      have same : next (occ.image (Nat.cast : ℕ → ZMod (n+1))) (w : ZMod (n+1)) = p := by
        rw [next_eq (p-w), shift, show w+(p-w) = p by omega]
        · intro t ht
          rw [shift, mem_cast h (by omega)]
          by_contra q
          have := low ⟨Nat.le_add_right w t, by omega, q⟩
          omega
        · rw [shift, show w+(p-w) = p by omega, mem_cast h h₂]
          exact h₃
      have step := ih (insert p occ) (insert_subset (mem_Icc.mpr ⟨by omega, h₂⟩) h)
        (fun v hv => hl v (by simp [hv]))
      rw [same, ← image_insert]
      refine Iff.trans ?_ step
      constructor
      · rintro ⟨q, ⟨hq, hq'⟩, a⟩
        rwa [show p = q from le_antisymm (low hq) (hq' ⟨h₁, h₂, h₃⟩)]
      · exact fun a => ⟨p, ⟨⟨h₁, h₂, h₃⟩, low⟩, a⟩
    · -- In the street the car leaves, and on the circle it takes the new place.
      push Not at free
      refine iff_of_false (fun ⟨p, ⟨⟨h₁, h₂, h₃⟩, _⟩, _⟩ => h₃ (free p h₁ h₂)) (not_not.mpr ?_)
      refine subset_fill _ _ ?_
      have end' : (((w+(n+1-w) : ℕ)) : ZMod (n+1)) = 0 := by
        rw [show w+(n+1-w) = n+1 by omega]; exact ZMod.natCast_self _
      rw [next_eq (n+1-w), shift, end']
      · exact mem_insert_self ..
      · intro t ht
        rw [shift, mem_cast h (by omega)]
        exact free _ (by omega) (by omega)
      · rw [shift, end']; exact zero h

/-! ### Step 2: rotations -/

lemma next_add (occ : Finset (ZMod (n+1))) (w c : ZMod (n+1)) :
    next (occ.image (· + c)) (w + c) = next occ w + c := by
  have e (t : ℕ) : w + c + t ∉ occ.image (· + c) ↔ w + t ∉ occ := by
    rw [show w + c + t = w + t + c by ring, (add_left_injective c).mem_finset_image]
  by_cases h : ∃ t : ℕ, w + t ∉ occ
  · classical
    have low (t : ℕ) (ht : t < Nat.find h) := Nat.find_min h ht
    rw [next_eq (Nat.find h) (fun t ht => not_not.mp (low t ht)) (Nat.find_spec h),
      next_eq (Nat.find h) (fun t ht => not_not.mp ((e t).not.mpr (low t ht)))
        ((e _).mpr (Nat.find_spec h))]
    ring
  · have h' : ¬ ∃ t : ℕ, w + c + t ∉ occ.image (· + c) := by simpa only [e] using h
    rw [next, dite_eq_right h', next, dite_eq_right h]

/-- Adding `c` to all wishes moves the taken places by `c`. -/
lemma fill_add (occ : Finset (ZMod (n+1))) (l : List (ZMod (n+1))) (c : ZMod (n+1)) :
    fill (occ.image (· + c)) (l.map (· + c)) = (fill occ l).image (· + c) := by
  induction l generalizing occ with
  | nil => rfl
  | cons w l ih => rw [List.map_cons, fill, next_add, fill, ← ih, image_insert]

/-- The number of the lists of wishes on the circle for which the place `c` remains free. -/
noncomputable def leaves (c : ZMod (n+1)) : ℕ := #{v : List.Vector (ZMod (n+1)) n | c ∉ fill ∅ v.toList}

lemma leaves_eq (c : ZMod (n+1)) : leaves c = leaves (0 : ZMod (n+1)) := by
  have move (v : List.Vector (ZMod (n+1)) n) (c d : ZMod (n+1)) :
      d + c ∉ fill ∅ (v.map (· + c)).toList ↔ d ∉ fill ∅ v.toList := by
    have := fill_add ∅ v.toList c
    rw [image_empty] at this
    rw [List.Vector.toList_map, this, (add_left_injective c).mem_finset_image]
  symm
  refine card_bij' (fun v _ => v.map (· + c)) (fun v _ => v.map (· + -c)) ?_ ?_ ?_ ?_
  · intro v hv
    simp only [mem_filter, mem_univ, true_and] at hv ⊢
    have := (move v c 0).mpr hv
    rwa [zero_add] at this
  · intro v hv
    simp only [mem_filter, mem_univ, true_and] at hv ⊢
    have := (move v (-c) c).mpr hv
    rwa [add_neg_cancel] at this
  · intro v _; apply List.Vector.toList_injective; simp [Function.comp_def]
  · intro v _; apply List.Vector.toList_injective; simp [Function.comp_def]

/-- The `(n+1)^n` lists are divided equally among the `n+1` places. -/
lemma leaves_zero (hn : 1 ≤ n) : leaves (0 : ZMod (n+1)) = (n+1)^(n-1) := by
  have one (v : List.Vector (ZMod (n+1)) n) : #{c | c ∉ fill ∅ v.toList} = 1 := by
    have c := card_fill ∅ v.toList (by simp)
    rw [card_empty, zero_add, v.toList_length] at c
    rw [filter_not, filter_mem_eq_inter, univ_inter, card_sdiff_of_subset (subset_univ _), c,
      card_univ, ZMod.card]
    omega
  have total : ∑ c : ZMod (n+1), leaves c = (n+1)^n := by
    unfold leaves
    simp only [card_filter]
    rw [sum_comm]
    simp only [← card_filter, one]
    rw [sum_const, card_univ, card_vector, ZMod.card, smul_eq_mul, mul_one]
  simp only [leaves_eq] at total
  rw [sum_const, card_univ, ZMod.card, smul_eq_mul] at total
  refine Nat.eq_of_mul_eq_mul_left n.succ_pos (total.trans ?_)
  rw [← pow_succ', Nat.sub_add_cancel hn]

/-- x.comb.paths.parking.solution. Among the lists of `n` wishes in `{1,…,n}` there are
`(n+1)^(n-1)` for which all cars find a place. -/
theorem parking (n : ℕ) (hn : 1 ≤ n) :
    {l : List ℕ | l.length = n ∧ (∀ w ∈ l, 1 ≤ w ∧ w ≤ n) ∧ AllPark n ∅ l}.ncard =
      (n+1)^(n-1) := by
  rw [← leaves_zero hn, leaves, ← Set.ncard_coe_finset]
  symm
  refine Set.ncard_congr (fun v _ => v.toList.map ZMod.val) ?_ ?_ ?_
  · intro v hv
    have hv : 0 ∉ fill ∅ v.toList := by simpa using hv
    have range : ∀ w ∈ v.toList.map ZMod.val, 1 ≤ w ∧ w ≤ n := by
      intro w hw
      obtain ⟨z, hz, rfl⟩ := List.mem_map.mp hw
      have ne : z ≠ 0 := by rintro rfl; exact hv (wished hz ∅)
      have := (ZMod.val_eq_zero z).not.mpr ne
      have := z.val_lt
      omega
    refine ⟨by simp, range, ?_⟩
    rw [street_iff ∅ (empty_subset _) _ fun w hw => mem_Icc.mpr (range w hw), image_empty]
    simpa [Function.comp_def] using hv
  · intro v v' _ _ e
    exact List.Vector.toList_injective ((List.map_injective_iff.mpr (ZMod.val_injective _)) e)
  · rintro l ⟨len, range, park⟩
    rw [street_iff ∅ (empty_subset _) _ fun w hw => mem_Icc.mpr (range w hw), image_empty] at park
    obtain ⟨v, hv⟩ : ∃ v : List.Vector (ZMod (n+1)) n, v.toList = l.map Nat.cast :=
      ⟨⟨l.map Nat.cast, by simp [len]⟩, rfl⟩
    rw [← hv] at park
    refine ⟨v, by simpa using park, ?_⟩
    rw [hv]
    rw [List.map_map]
    exact (List.map_congr_left fun w hw =>
      ZMod.val_natCast_of_lt (by have := range w hw; omega)).trans (List.map_id l)

end Arche.Lessons.LatticePaths.Parking
