import Arche.Lessons.UniversalAlgebra.QuantumSlices

/-! # The bracket of a sliced diagram

A diagram without ends, read as a composition of the maps `ω`, `θ`, `σ` and `σ⁻¹`, is the number
`δ⟨D⟩`. The rule for a crossing gives the sum over the states. In a state each cap, moved down past
the cups below it, closes a circle or straightens a bend; both keep the count of closed curves and
the value in step. -/

namespace Arche.Lessons.UniversalAlgebra.QuantumPicture
open QuantumSlices

/-! ## The bracket -/

/-- The states of a diagram, each with `a(s) - b(s)`. At a crossing `σ` the `A`-smoothing is two
vertical strands and the `B`-smoothing a cup over a cap; for `σ⁻¹` it is the other way round. -/
def states : List Slice → List (ℤ × List Arc)
  | [] => [(0, [])]
  | .cup i :: D => (states D).map fun p => (p.1, .cup i :: p.2)
  | .cap i :: D => (states D).map fun p => (p.1, .cap i :: p.2)
  | .cross true i :: D =>
      (states D).map (fun p => (p.1 + 1, p.2)) ++
        (states D).map (fun p => (p.1 - 1, .cup i :: .cap i :: p.2))
  | .cross false i :: D =>
      (states D).map (fun p => (p.1 - 1, p.2)) ++
        (states D).map (fun p => (p.1 + 1, .cup i :: .cap i :: p.2))

/-- `⟨D⟩ = ∑ A^{a(s)-b(s)} δ^{|s|-1}`, the bracket of `top.knots.bracket`. -/
def bracket {k : Type*} [Field k] (A : k) (D : List Slice) : k :=
  ((states D).map fun p => A ^ p.1 * δ A ^ (curves p.2 - 1)).sum

/-! ## Diagrams without crossings -/
section Reduce
variable {k : Type*} [Field k] {A : k}

/-- Only words of the right length matter. -/
lemma cap_congr {f g : List Bool → k} {m : ℕ} (c : k) (h : ∀ w, w.length = m + 2 → f w = c * g w)
    (i : ℕ) (w : List Bool) (hw : w.length = m) : capOp A i f w = c * capOp A i g w := by
  simp only [capOp, Finset.mul_sum]
  refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
  rw [h _ (by simp; omega)]
  ring

lemma cup_congr {f g : List Bool → k} {m : ℕ} (c : k) (h : ∀ w, w.length = m → f w = c * g w)
    (i : ℕ) (hi : i ≤ m) (w : List Bool) (hw : w.length = m + 2) :
    cupOp A i f w = c * cupOp A i g w := by
  obtain ⟨a, x, y, b, rfl, rfl⟩ : ∃ a x y b, w = a ++ x :: y :: b ∧ a.length = i :=
    ⟨w.take i, w[i], w[i + 1], w.drop (i + 2), by simp, by simp; omega⟩
  rw [cup_app, cup_app, h _ (by simp at hw ⊢; omega)]
  ring

variable (A)
/-- The vector of a diagram without crossings. -/
def arcVec (D : List Arc) : List Bool → k := vec A (D.map Arc.slice)
variable {A}

/-- A cap over a word of cups: it closes a circle, or straightens a bend, or passes a cup. -/
lemma push (hA : A ≠ 0) {c : List Arc} {M : ℕ} (hc : Cups c M) : ∀ m i, M = m + 2 → i ≤ m →
    ∃ c' e, Cups c' m ∧
      (∀ w, w.length = m → capOp A i (arcVec A c) w = δ A ^ e * arcVec A c' w) ∧
      (sight c).cap i = ⟨(sight c').mate, (sight c).loops + e⟩ ∧ (sight c').loops = (sight c).loops := by
  induction hc with
  | nil => intro m i h; omega
  | @cup c0 m0 i0 h0 hi0 ih =>
    intro m i hm hi
    obtain rfl : m0 = m := by omega
    have ne := h0.mate_ne
    rcases Nat.lt_trichotomy i i0 with lt | rfl | gt
    · by_cases one : i0 = i + 1
      · subst one
        refine ⟨c0, 0, h0, fun w hw => ?_, ?_, rfl⟩
        · rw [pow_zero, one_mul]
          exact op_left hA _ i w (by omega)
        · exact sight_left i _ (ne i (by omega))
      · obtain ⟨i1, rfl⟩ : ∃ i1, i0 = i1 + 2 := ⟨i0 - 2, by omega⟩
        obtain ⟨m', rfl⟩ : ∃ m', m0 = m' + 2 := ⟨m0 - 2, by omega⟩
        obtain ⟨c', e, hc', hv, hs, hl⟩ := ih m' i rfl (by omega)
        refine ⟨.cup i1 :: c', e, .cup i1 hc' (by omega), fun w hw => ?_, ?_, hl⟩
        · refine (op_far' (arcVec A c0) i1 i (by omega) w (by omega)).trans ?_
          exact cup_congr _ hv i1 (by omega) w hw
        · refine (sight_far' i1 i (by omega) _ h0.mutual (ne _ (by omega)) (ne _ (by omega))).trans ?_
          rw [hs]; rfl
    · refine ⟨c0, 1, h0, fun w hw => ?_, sight_circle i _, rfl⟩
      rw [pow_one]
      exact op_circle _ i w (by omega)
    · by_cases one : i = i0 + 1
      · subst one
        refine ⟨c0, 0, h0, fun w hw => ?_, ?_, rfl⟩
        · rw [pow_zero, one_mul]
          exact op_right hA _ i0 w (by omega)
        · exact sight_right i0 _ (ne i0 (by omega))
      · obtain ⟨j, rfl⟩ : ∃ j, i = j + 2 := ⟨i - 2, by omega⟩
        obtain ⟨m', rfl⟩ : ∃ m', m0 = m' + 2 := ⟨m0 - 2, by omega⟩
        obtain ⟨c', e, hc', hv, hs, hl⟩ := ih m' j rfl (by omega)
        refine ⟨.cup i0 :: c', e, .cup i0 hc' (by omega), fun w hw => ?_, ?_, hl⟩
        · refine (op_far (arcVec A c0) i0 j (by omega) w (by omega)).trans ?_
          exact cup_congr _ hv i0 (by omega) w hw
        · refine (sight_far i0 j (by omega) _ h0.mutual (ne _ (by omega)) (ne _ (by omega))).trans ?_
          rw [hs]; rfl

/-- A diagram without crossings and with ends only above is `δ^{|s|}` times a word of cups. -/
lemma normal (hA : A ≠ 0) (D : List Arc) : ∀ m, Fits (D.map Arc.slice) 0 m →
    ∃ c, Cups c m ∧ (sight c).loops = 0 ∧ (sight D).mate = (sight c).mate ∧
      ∀ w, w.length = m → arcVec A D w = δ A ^ curves D * arcVec A c w := by
  induction D with
  | nil =>
    rintro m ⟨⟩
    exact ⟨[], .nil, rfl, rfl, fun w _ => by simp [curves, sight]⟩
  | cons s D ih =>
    cases s with
    | cup i =>
      rintro _ (_ | ⟨_, h, hi⟩)
      obtain ⟨c, hc, hl, hm, hv⟩ := ih _ h
      refine ⟨.cup i :: c, .cup i hc hi, hl, ?_, fun w hw => cup_congr _ hv i hi w hw⟩
      simp only [sight, Sight.cup, hm]
    | cap i =>
      rintro m (_ | _ | ⟨_, h, hi⟩)
      obtain ⟨c, hc, hl, hm, hv⟩ := ih _ h
      obtain ⟨c', e, hc', hv', hs, hl'⟩ := push hA hc m i rfl hi
      have hs1 := congrArg Sight.mate hs
      have hs2 := congrArg Sight.loops hs
      refine ⟨c', hc', hl'.trans hl, ?_, fun w hw => ?_⟩
      · rw [← hs1]
        simp only [sight, Sight.cap, hm]
      · have count : curves (.cap i :: D) = curves D + e := by
          simp only [Sight.cap, hl, zero_add] at hs2
          simp only [curves, sight, Sight.cap, hm]
          split_ifs at hs2 ⊢ <;> omega
        refine (cap_congr _ hv i w hw).trans ?_
        rw [hv' w hw, count, pow_add, mul_assoc]

/-- A closed curve counts `δ`: without crossings and without ends the value is `δ^{|s|}`. -/
lemma value_arcs (hA : A ≠ 0) (D : List Arc) (h : Fits (D.map Arc.slice) 0 0) :
    arcVec A D [] = δ A ^ curves D := by
  obtain ⟨c, hc, -, -, hv⟩ := normal hA D 0 h
  cases hc
  rw [hv [] rfl]
  simp [arcVec, vec]

/-- A diagram that is not empty has a closed curve. -/
lemma curves_pos (i : ℕ) (D : List Arc) (h : Fits ((Arc.cap i :: D).map Arc.slice) 0 0) :
    0 < curves (.cap i :: D) := by
  obtain _ | _ | ⟨_, h, hi⟩ := h
  obtain ⟨c, hc, -, hm, -⟩ := normal (one_ne_zero (α := ℚ)) D 2 h
  obtain _ | ⟨j, hc, hj⟩ := hc
  cases hc
  obtain rfl : i = 0 := by omega
  obtain rfl : j = 0 := by omega
  simp [curves, sight, Sight.cap, hm, Sight.cup]

/-! ## Crossings -/

lemma cup_sum {ι : Type*} (i : ℕ) (l : List ι) (c : ι → k) (f : ι → List Bool → k) (w : List Bool) :
    cupOp A i (fun w => (l.map fun p => c p * f p w).sum) w =
      (l.map fun p => c p * cupOp A i (f p) w).sum := by
  unfold cupOp
  split
  · rw [← List.sum_map_mul_left]
    exact congrArg List.sum (List.map_congr_left fun p _ => by ring)
  · simp

lemma cap_sum {ι : Type*} (i : ℕ) (l : List ι) (c : ι → k) (f : ι → List Bool → k) (w : List Bool) :
    capOp A i (fun w => (l.map fun p => c p * f p w).sum) w =
      (l.map fun p => c p * capOp A i (f p) w).sum := by
  induction l with
  | nil => simp [capOp]
  | cons p l ih =>
    simp only [List.map_cons, List.sum_cons, ← ih]
    simp only [capOp, Finset.mul_sum, mul_add, Finset.sum_add_distrib]
    congr 1
    exact Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => by ring

/-- The rule for a crossing, applied to all crossings: the sum over the states. -/
lemma vec_states (hA : A ≠ 0) (D : List Slice) :
    vec A D = fun w => ((states D).map fun p => A ^ p.1 * arcVec A p.2 w).sum := by
  induction D with
  | nil => funext w; simp [states, arcVec]
  | cons s D ih =>
    have both (i : ℕ) (w) : cupOp A i (capOp A i (vec A D)) w =
        ((states D).map fun p => A ^ p.1 * arcVec A (.cup i :: .cap i :: p.2) w).sum := by
      rw [ih, funext (cap_sum i (states D) _ _), cup_sum]
      rfl
    funext w
    match s with
    | .cup i => simp only [vec, sliceOp, states, ih, cup_sum, List.map_map]; rfl
    | .cap i => simp only [vec, sliceOp, states, ih, cap_sum, List.map_map]; rfl
    | .cross true i =>
      simp only [vec, sliceOp, states, both, List.map_append, List.sum_append, List.map_map]
      rw [ih, ← List.sum_map_mul_left, ← List.sum_map_mul_left]
      congr 2 <;> refine List.map_congr_left fun p _ => ?_
      · simp only [Function.comp_apply, zpow_add₀ hA, zpow_one]; ring
      · simp only [Function.comp_apply, zpow_sub₀ hA, zpow_one]; field_simp
    | .cross false i =>
      simp only [vec, sliceOp, states, both, List.map_append, List.sum_append, List.map_map]
      rw [ih, ← List.sum_map_mul_left, ← List.sum_map_mul_left]
      congr 2 <;> refine List.map_congr_left fun p _ => ?_
      · simp only [Function.comp_apply, zpow_sub₀ hA, zpow_one]; field_simp
      · simp only [Function.comp_apply, zpow_add₀ hA, zpow_one]; ring
end Reduce

/-- The smoothings fit together as the diagram does. -/
lemma states_fit {D : List Slice} {n m : ℕ} (h : Fits D n m) :
    ∀ p ∈ states D, Fits (p.2.map Arc.slice) n m := by
  induction h with
  | nil n => intro p hp; simp only [states, List.mem_singleton] at hp; subst hp; exact .nil n
  | cup i _ hi ih =>
    intro p hp
    obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hp
    exact .cup i (ih r hr) hi
  | cap i _ hi ih =>
    intro p hp
    obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hp
    exact .cap i (ih r hr) hi
  | @cross D n m s i _ hi ih =>
    intro p hp
    obtain ⟨m', rfl⟩ : ∃ m', m = m' + 2 := ⟨m - 2, by omega⟩
    cases s <;> rcases List.mem_append.mp hp with hp | hp <;>
      obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hp
    · exact ih r hr
    · exact .cup i (.cap i (ih r hr) (by omega)) (by omega)
    · exact ih r hr
    · exact .cup i (.cap i (ih r hr) (by omega)) (by omega)

/-- The number that a diagram without ends gives as a composition of the maps `ω`, `θ`, `σ` and
`σ⁻¹` is `δ⟨D⟩`. -/
theorem picture {k : Type*} [Field k] {A : k} (hA : A ≠ 0) (D : List Slice) (h : Fits D 0 0)
    (ne : D ≠ []) : value A D = δ A * bracket A D := by
  have fit := states_fit h
  -- the last slice is a cap, so no state is empty
  have pos : ∀ p ∈ states D, 0 < curves p.2 := by
    cases h with
    | nil => exact absurd rfl ne
    | cap i h hi =>
      intro p hp
      have f := fit p hp
      obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hp
      exact curves_pos i p.2 f
    | cross s i h hi => omega
  rw [value, vec_states hA, bracket, ← List.sum_map_mul_left]
  refine congrArg List.sum (List.map_congr_left fun p hp => ?_)
  obtain ⟨r, hr⟩ : ∃ r, curves p.2 = r + 1 := ⟨curves p.2 - 1, by have := pos p hp; omega⟩
  rw [value_arcs hA p.2 (fit p hp), hr, Nat.add_sub_cancel, pow_succ]
  ring

/-- The bracket of the circle without crossings is `1`. -/
lemma bracket_circle {k : Type*} [Field k] (A : k) : bracket A [.cap 0, .cup 0] = 1 := by
  simp [bracket, states, curves, sight, Sight.cap, Sight.cup]

end Arche.Lessons.UniversalAlgebra.QuantumPicture
