import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Normed.Module.RCLike.Real
import Mathlib.Tactic

open Set Metric
namespace Arche.Lessons.ConvexBodies.MiddleBall

variable {n : ℕ}

/-- The space `ℝⁿ` with the Euclidean length. -/
abbrev V (n : ℕ) := EuclideanSpace ℝ (Fin n)

/-- The cube `W = [-2,2]ⁿ`. -/
def W (n : ℕ) : Set (V n) := {x | ∀ i, x i ∈ Icc (-2 : ℝ) 2}

/-- The centres `(±1, …, ±1)`. -/
def centres (n : ℕ) : Set (V n) := {p | ∀ i, p i = 1 ∨ p i = -1}

/-- The numbers `r ≥ 0` such that the closed ball with the radius `r` around `0` has no interior
point in common with any of the balls in the corners. -/
def fits (n : ℕ) : Set ℝ :=
  {r | 0 ≤ r ∧ ∀ p ∈ centres n, interior (closedBall 0 r) ∩ interior (closedBall p 1) = ∅}

/-- The fact on two balls. -/
lemma common {p q : V n} {r s : ℝ} (hr : 0 < r) (hs : 0 < s) :
    (interior (closedBall p r) ∩ interior (closedBall q s)).Nonempty ↔ ‖p - q‖ < r + s := by
  rw [interior_closedBall _ hr.ne', interior_closedBall _ hs.ne']
  constructor
  · rintro ⟨x, hp, hq⟩
    rw [mem_ball, dist_eq_norm] at hp hq
    have := norm_sub_le_norm_sub_add_norm_sub p x q
    rw [norm_sub_rev p x] at this
    linarith
  · intro h
    have hrs : 0 < r + s := add_pos hr hs
    refine ⟨p + (r / (r + s)) • (q - p), ?_, ?_⟩
    · rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul,
        Real.norm_of_nonneg (by positivity), norm_sub_rev, div_mul_eq_mul_div, div_lt_iff₀ hrs]
      exact mul_lt_mul_of_pos_left h hr
    · have e : p + (r / (r + s)) • (q - p) - q = (s / (r + s)) • (p - q) := by
        have : s / (r + s) = 1 - r / (r + s) := by field_simp; ring
        rw [this]
        module
      rw [mem_ball, dist_eq_norm, e, norm_smul, Real.norm_of_nonneg (by positivity),
        div_mul_eq_mul_div, div_lt_iff₀ hrs]
      exact mul_lt_mul_of_pos_left h hs

lemma coord_le (x : V n) (i : Fin n) : |x i| ≤ ‖x‖ := PiLp.norm_apply_le x i

/-! Step 1. -/

lemma inside {p : V n} (hp : p ∈ centres n) : closedBall p 1 ⊆ W n := by
  intro x hx i
  rw [mem_closedBall, dist_eq_norm] at hx
  have h := abs_le.mp ((coord_le (x - p) i).trans hx)
  rw [PiLp.sub_apply] at h
  rcases hp i with e | e <;> rw [e] at h <;> constructor <;> linarith [h.1, h.2]

lemma apart {p q : V n} (hp : p ∈ centres n) (hq : q ∈ centres n) (hpq : p ≠ q) :
    interior (closedBall p 1) ∩ interior (closedBall q 1) = ∅ := by
  rw [← not_nonempty_iff_eq_empty, common one_pos one_pos, not_lt]
  obtain ⟨i, hi⟩ : ∃ i, p i ≠ q i := by
    by_contra! h
    exact hpq (PiLp.ext h)
  refine le_trans ?_ (coord_le (p - q) i)
  rw [PiLp.sub_apply]
  rcases hp i with e | e <;> rcases hq i with e' | e' <;> rw [e, e'] at hi ⊢ <;>
    first | exact absurd rfl hi | norm_num

/-! Step 2. -/

lemma centre_norm {p : V n} (hp : p ∈ centres n) : ‖p‖ = √n := by
  rw [EuclideanSpace.norm_eq]
  congr 1
  have (i : Fin n) : ‖p i‖ ^ 2 = 1 := by rcases hp i with e | e <;> rw [e] <;> norm_num
  simp only [this, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]

/-- The point with all coordinates `1`. -/
noncomputable def ones (n : ℕ) : V n := WithLp.toLp 2 fun _ => 1

lemma ones_mem : ones n ∈ centres n := fun _ => Or.inl rfl

lemma fits_iff {r : ℝ} (hr : 0 < r) : r ∈ fits n ↔ r + 1 ≤ √n := by
  have key {p : V n} (hp : p ∈ centres n) :
      interior (closedBall 0 r) ∩ interior (closedBall p 1) = ∅ ↔ r + 1 ≤ √n := by
    rw [← not_nonempty_iff_eq_empty, common hr one_pos, not_lt, zero_sub, norm_neg, centre_norm hp]
  exact ⟨fun h => (key ones_mem).mp (h.2 _ ones_mem), fun h => ⟨hr.le, fun p hp => (key hp).mpr h⟩⟩

lemma nontrivial (hn : 1 ≤ n) : Nontrivial (V n) :=
  Module.nontrivial_of_finrank_pos (R := ℝ) (by simpa using Nat.pos_of_ne_zero (by omega))

lemma one_le_sqrt (hn : 1 ≤ n) : 1 ≤ √n := Real.one_le_sqrt.mpr (by exact_mod_cast hn)

/-- A ball with the radius `0` has no interior points. -/
lemma zero_fits (hn : 1 ≤ n) : 0 ∈ fits n := by
  have := nontrivial hn
  refine ⟨le_rfl, fun p _ => ?_⟩
  rw [closedBall_zero, interior_singleton, empty_inter]

lemma radius (hn : 1 ≤ n) : IsGreatest (fits n) (√n - 1) := by
  have h1 := one_le_sqrt hn
  constructor
  · rcases h1.eq_or_lt with h | h
    · rw [← h, sub_self]
      exact zero_fits hn
    · exact (fits_iff (sub_pos.mpr h)).mpr (by linarith)
  · intro r hr
    rcases hr.1.eq_or_lt with h | h
    · rw [← h]
      linarith
    · linarith [(fits_iff h).mp hr]

/-! Step 3. -/

lemma axis_mem {r : ℝ} (hr : 0 ≤ r) (i : Fin n) :
    EuclideanSpace.single i r ∈ closedBall (0 : V n) r := by
  simp [abs_of_nonneg hr]

lemma inside_iff (hn : 1 ≤ n) {r : ℝ} (hr : 0 ≤ r) : closedBall (0 : V n) r ⊆ W n ↔ r ≤ 2 := by
  constructor
  · intro h
    simpa using (h (axis_mem hr ⟨0, hn⟩) ⟨0, hn⟩).2
  · intro h x hx i
    rw [mem_closedBall_zero_iff] at hx
    exact abs_le.mp ((coord_le x i).trans (hx.trans h))

lemma equal_iff : √n - 1 = 1 ↔ n = 4 := by
  constructor
  · intro h
    have h2 : √n = 2 := by linarith
    have := Real.sq_sqrt (Nat.cast_nonneg (α := ℝ) n)
    rw [h2] at this
    exact_mod_cast (by linarith : (n : ℝ) = 4)
  · rintro rfl
    rw [show ((4 : ℕ) : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    norm_num

lemma contained_iff (hn : 1 ≤ n) : closedBall (0 : V n) (√n - 1) ⊆ W n ↔ n ≤ 9 := by
  rw [inside_iff hn (sub_nonneg.mpr (one_le_sqrt hn)), sub_le_iff_le_add, Real.sqrt_le_iff]
  norm_num

lemma count : (centres n).ncard = 2 ^ n := by
  let c : (Fin n → Bool) → V n := fun ε => WithLp.toLp 2 fun i => if ε i then 1 else -1
  have ca (ε : Fin n → Bool) (i : Fin n) : c ε i = if ε i then 1 else -1 := rfl
  have inj : Function.Injective c := by
    intro ε δ h
    ext i
    have := congrArg (fun v : V n => v i) h
    simp only [ca] at this
    cases h1 : ε i <;> cases h2 : δ i <;> simp [h1, h2] at this ⊢ <;> norm_num at this
  have im : centres n = c '' univ := by
    ext p
    constructor
    · intro hp
      refine ⟨fun i => decide (p i = 1), mem_univ _, ?_⟩
      ext i
      rw [ca]
      rcases hp i with e | e <;> rw [e] <;> norm_num
    · rintro ⟨ε, _, rfl⟩ i
      rw [ca]
      split_ifs <;> simp
  rw [im, ncard_image_of_injective _ inj, ncard_univ, Nat.card_eq_fintype_card]
  simp

/-- x.geo.convex-bodies.middle-ball.solution. Parts (a), (b) and (c). -/
theorem middle_ball (n : ℕ) (hn : 1 ≤ n) :
    -- (a)
    ((centres n).ncard = 2 ^ n ∧ (∀ p ∈ centres n, closedBall p 1 ⊆ W n) ∧
      ∀ p ∈ centres n, ∀ q ∈ centres n, p ≠ q →
        interior (closedBall p 1) ∩ interior (closedBall q 1) = ∅) ∧
    -- (b)
    IsGreatest {r : ℝ | 0 ≤ r ∧ ∀ p ∈ centres n,
      interior (closedBall 0 r) ∩ interior (closedBall p 1) = ∅} (√n - 1) ∧
    -- (c)
    ((√n - 1 = 1 ↔ n = 4) ∧ (¬ closedBall (0 : V n) (√n - 1) ⊆ W n ↔ 10 ≤ n) ∧
      (n = 9 → closedBall (0 : V n) (√n - 1) ⊆ W n ∧ ∀ i,
        (∃ x ∈ closedBall (0 : V n) (√n - 1), x i = 2) ∧
        ∃ x ∈ closedBall (0 : V n) (√n - 1), x i = -2)) := by
  refine ⟨⟨count, fun p => inside, fun p hp q hq => apart hp hq⟩, radius hn, equal_iff,
    by rw [contained_iff hn]; omega, ?_⟩
  intro h9
  have r2 : √n - 1 = 2 := by
    rw [h9, show ((9 : ℕ) : ℝ) = 3 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    norm_num
  refine ⟨(contained_iff hn).mpr h9.le, fun i => ?_⟩
  rw [r2]
  have h := axis_mem (n := n) zero_le_two i
  exact ⟨⟨_, h, by simp⟩, ⟨-EuclideanSpace.single i 2, by simp, by simp⟩⟩

end Arche.Lessons.ConvexBodies.MiddleBall
