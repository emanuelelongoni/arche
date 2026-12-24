import Arche.Lessons.GeoCauchy.Shared

/-! Convex spherical polygons: look from one corner. -/

open InnerProductGeometry Real
open scoped RealInnerProductSpace
namespace Arche.Lessons.GeoCauchy.Polygon
open Shared

variable {n : ℕ} {p : ℕ → E}

/-- Step 1, sublists. -/
lemma sub (c : Convex n p) {m : ℕ} (hm : 3 ≤ m) {f : ℕ → ℕ}
    (mono : ∀ i j, i < j → j < m → f i < f j) (lt : ∀ i < m, f i < n) :
    Convex m fun i => p (f i) :=
  ⟨hm, fun i hi => c.unit _ (lt i hi),
    fun i j k ij jk km => c.pos _ _ _ (mono i j ij (jk.trans km)) (mono j k jk km) (lt k km)⟩

/-- Step 1, the shifted list. -/
lemma shift (c : Convex n p) : Convex n fun i => p (nxt n i) := by
  refine ⟨c.three, fun i hi => c.unit _ (by unfold nxt; split_ifs <;> omega), fun i j k ij jk kn => ?_⟩
  apply c.cyc <;> unfold nxt <;> split_ifs <;> omega

/-- The points in the order in which they follow `p i`. -/
def idx (n i t : ℕ) : ℕ := if i + 1 + t < n then i + 1 + t else i + 1 + t - n

/-- The condition of (b): the other points lie on the left side of each side. -/
def LeftOfSides (n : ℕ) (p : ℕ → E) : Prop :=
  ∀ i < n, ∀ j < n, j ≠ i → j ≠ nxt n i → 0 < det (p i) (p (nxt n i)) (p j)

noncomputable def θ (n : ℕ) (p : ℕ → E) (i t : ℕ) : ℝ :=
  angle (proj (p i) (p (idx n i 0))) (proj (p i) (p (idx n i t)))

/-- Step 2: seen from `p i` the other points follow each other by left turns, whose sum `θ` stays
less than `π`. -/
lemma order (hn : 3 ≤ n) (u : ∀ i < n, ‖p i‖ = 1) (h : LeftOfSides n p) {i : ℕ} (hi : i < n) :
    (∀ s, 0 < s → s ≤ n - 2 → 0 < θ n p i s ∧ θ n p i s < π) ∧
    (∀ t s, t < s → s ≤ n - 2 → θ n p i t < θ n p i s) ∧
    ∀ t s, t < s → s ≤ n - 2 → 0 < det (p i) (p (idx n i t)) (p (idx n i s)) := by
  have x := u i hi
  have first (t : ℕ) (t0 : 0 < t) (ht : t ≤ n - 2) :
      0 < det (p i) (proj (p i) (p (idx n i 0))) (proj (p i) (p (idx n i t))) := by
    rw [det_proj]
    have : idx n i 0 = nxt n i := by unfold idx nxt; split_ifs <;> omega
    rw [this]
    apply h i hi <;> unfold idx <;> (try unfold nxt) <;> split_ifs <;> omega
  have a0 := (ne_zero_of_det (first 1 one_pos (by omega)).ne').1
  have first' (t : ℕ) (ht : t ≤ n - 2) :
      0 ≤ det (p i) (proj (p i) (p (idx n i 0))) (proj (p i) (p (idx n i t))) := by
    rcases Nat.eq_zero_or_pos t with rfl | t0
    · apply le_of_eq; simp only [det_eq]; ring
    · exact (first t t0 ht).le
  have nz (t : ℕ) (ht : t ≤ n - 2) : proj (p i) (p (idx n i t)) ≠ 0 := by
    rcases Nat.eq_zero_or_pos t with rfl | t0
    · exact a0
    · exact (ne_zero_of_det (first t t0 ht).ne').2
  have small (s : ℕ) (s0 : 0 < s) (hs : s ≤ n - 2) : 0 < θ n p i s ∧ θ n p i s < π :=
    angle_pos_of_det x (orth x _) (orth x _) (first s s0 hs)
  have step (t : ℕ) (ht : t + 1 ≤ n - 2) : θ n p i t < θ n p i (t + 1) := by
    apply sin_pos_of_det x a0 (orth x _) (orth x _) (orth x _) (first' t (by omega)) (first' _ ht)
    rw [det_proj, det_cycle]
    have : idx n i (t + 1) = nxt n (idx n i t) := by unfold idx nxt; split_ifs <;> omega
    rw [this]
    have hi' : idx n i t < n := by unfold idx; split_ifs <;> omega
    apply h _ hi' _ hi <;> simp only [idx, nxt] <;> split_ifs <;> omega
  have mono (t s : ℕ) (ts : t < s) (hs : s ≤ n - 2) : θ n p i t < θ n p i s := by
    induction s, ts using Nat.le_induction with
    | base => exact step t hs
    | succ s ts ih => exact (ih (by omega)).trans (step s hs)
  refine ⟨small, mono, fun t s ts hs => ?_⟩
  rw [← det_proj, (turn x a0 (orth x _) (orth x _) (orth x _) (first' t (by omega)) (first' s hs)).1]
  have pos := norm_pos_iff.mpr (nz t (by omega))
  have pos' := norm_pos_iff.mpr (nz s hs)
  refine mul_pos (mul_pos pos pos') (sin_pos_of_pos_of_lt_pi (sub_pos.mpr (mono t s ts hs)) ?_)
  have := (small s (by omega) hs).2
  have := angle_nonneg (proj (p i) (p (idx n i 0))) (proj (p i) (p (idx n i t)))
  unfold θ at *; linarith

/-- Step 3: neighbours suffice. -/
lemma neighbours (hn : 3 ≤ n) (u : ∀ i < n, ‖p i‖ = 1) (h : LeftOfSides n p) : Convex n p := by
  refine ⟨hn, u, fun i j k ij jk kn => ?_⟩
  have := (order hn u h (show i < n by omega)).2.2 (j - i - 1) (k - i - 1) (by omega) (by omega)
  rwa [show idx n i (j - i - 1) = j by unfold idx; split_ifs <;> omega,
    show idx n i (k - i - 1) = k by unfold idx; split_ifs <;> omega] at this

/-- Every convex polygon satisfies the condition of (b), by (a). -/
lemma left (c : Convex n p) : LeftOfSides n p := by
  intro i hi j hj ji jn
  have := c.three
  apply c.cyc hi _ hj <;> unfold nxt at * <;> split_ifs at * <;> omega

/-- Step 4: the angles lie between `0` and `π`. -/
lemma corner_mem (c : Convex n p) {i : ℕ} (hi : i < n) : 0 < corner n p i ∧ corner n p i < π := by
  have := c.three
  apply ang_mem (c.unit i hi)
  have := (order c.three c.unit (left c) hi).2.2 0 (n - 2) (by omega) le_rfl
  rwa [show idx n i 0 = nxt n i by unfold idx nxt; split_ifs <;> omega,
    show idx n i (n - 2) = prv n i by unfold idx prv; split_ifs <;> omega] at this

/-- Step 4: the angle at `p_{i+1}` without `p_i`. -/
lemma corner_next (c : Convex n p) (hn : 4 ≤ n) {i j : ℕ} (hi : i < n) (hj : j < n - 1)
    (e : skip i j = nxt n i) :
    corner (n - 1) (fun t => p (skip i t)) j =
      corner n p (nxt n i) - ang (p (nxt n i)) (p (prv n i)) (p i) := by
  have hx : nxt n i < n := by unfold nxt; split_ifs <;> omega
  have e1 : skip i (nxt (n - 1) j) = nxt n (nxt n i) := by
    simp only [skip, nxt] at *; split_ifs at * <;> omega
  have e2 : skip i (prv (n - 1) j) = prv n i := by
    simp only [skip, nxt, prv] at *; split_ifs at * <;> omega
  have e3 : prv n (nxt n i) = i := by grind [nxt, prv]
  have o := (order c.three c.unit (left c) hx).2.2
  have i1 : idx n (nxt n i) 0 = nxt n (nxt n i) := by simp only [idx, nxt]; split_ifs <;> omega
  have i2 : idx n (nxt n i) (n - 3) = prv n i := by unfold idx nxt prv; split_ifs <;> omega
  have i3 : idx n (nxt n i) (n - 2) = i := by unfold idx nxt; split_ifs <;> omega
  have a := o 0 (n - 3) (by omega) (by omega)
  have b := o 0 (n - 2) (by omega) le_rfl
  have d := o (n - 3) (n - 2) (by omega) le_rfl
  rw [i1, i2] at a; rw [i1, i3] at b; rw [i2, i3] at d
  simp only [corner, e, e1, e2, e3]
  rw [ang_add (c.unit _ hx) a b d]; ring

/-- Step 4: the angle at `p_{i-1}` without `p_i`. -/
lemma corner_prev (c : Convex n p) (hn : 4 ≤ n) {i j : ℕ} (hi : i < n) (hj : j < n - 1)
    (e : skip i j = prv n i) :
    corner (n - 1) (fun t => p (skip i t)) j =
      corner n p (prv n i) - ang (p (prv n i)) (p i) (p (nxt n i)) := by
  have hx : prv n i < n := by unfold prv; split_ifs <;> omega
  have e1 : skip i (nxt (n - 1) j) = nxt n i := by
    unfold skip nxt prv at *; split_ifs at * <;> omega
  have e2 : skip i (prv (n - 1) j) = prv n (prv n i) := by
    unfold skip prv at *; split_ifs at * <;> omega
  have e3 : nxt n (prv n i) = i := by grind [nxt, prv]
  have o := (order c.three c.unit (left c) hx).2.2
  have i1 : idx n (prv n i) 0 = i := by unfold idx prv; split_ifs <;> omega
  have i2 : idx n (prv n i) 1 = nxt n i := by unfold idx nxt prv; split_ifs <;> omega
  have i3 : idx n (prv n i) (n - 2) = prv n (prv n i) := by unfold idx prv; split_ifs <;> omega
  have a := o 0 1 (by omega) (by omega)
  have b := o 0 (n - 2) (by omega) le_rfl
  have d := o 1 (n - 2) (by omega) le_rfl
  rw [i1, i2] at a; rw [i1, i3] at b; rw [i2, i3] at d
  simp only [corner, e, e1, e2, e3]
  rw [ang_add (c.unit _ hx) a b d]; ring

/-- Rotation by any number of places. -/
lemma rotate (c : Convex n p) (r : ℕ) : Convex n fun i => p ((i + r) % n) := by
  have := c.three
  induction r with
  | zero =>
    refine ⟨c.three, fun i hi => c.unit _ (Nat.mod_lt _ (by omega)), fun i j k ij jk kn => ?_⟩
    simp only [add_zero]
    rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt kn]
    exact c.pos i j k ij jk kn
  | succ r ih =>
    have e : (fun i => p ((i + (r + 1)) % n)) = fun i => p ((i + 1 + r) % n) := by
      funext i; congr 2; ring
    have s := shift ih
    refine ⟨c.three, fun i hi => c.unit _ (Nat.mod_lt _ (by omega)), fun i j k ij jk kn => ?_⟩
    have f (i : ℕ) (hi : i < n) : (nxt n i + r) % n = (i + (r + 1)) % n := by
      unfold nxt; split_ifs with h
      · rw [show i + (r + 1) = r + n by omega, Nat.add_mod_right, zero_add]
      · congr 1; ring
    have := s.pos i j k ij jk kn
    simp only [f i (by omega), f j (by omega), f k kn] at this
    exact this

/-- geo.cauchy.polygon.proof. (a) The shifted list and all sublists with at least three points are
convex. (b) It suffices that all other points lie on the left side of each side. (c) All angles lie
in `(0, π)`; if `p i` is removed, the angles at its neighbours decrease by the angles of the
triangle `p_{i-1} p_i p_{i+1}`. -/
theorem polygon (n : ℕ) (p : ℕ → E) :
    (Convex n p → Convex n (fun i => p (nxt n i)) ∧
      ∀ m, 3 ≤ m → ∀ f : ℕ → ℕ, (∀ i j, i < j → j < m → f i < f j) → (∀ i < m, f i < n) →
        Convex m fun i => p (f i)) ∧
    (3 ≤ n → (∀ i < n, ‖p i‖ = 1) →
      (∀ i < n, ∀ j < n, j ≠ i → j ≠ nxt n i → 0 < det (p i) (p (nxt n i)) (p j)) → Convex n p) ∧
    (Convex n p → (∀ i < n, 0 < corner n p i ∧ corner n p i < π) ∧
      (4 ≤ n → ∀ i < n, ∀ j < n - 1,
        (skip i j = nxt n i → corner (n - 1) (fun t => p (skip i t)) j =
          corner n p (nxt n i) - ang (p (nxt n i)) (p (prv n i)) (p i)) ∧
        (skip i j = prv n i → corner (n - 1) (fun t => p (skip i t)) j =
          corner n p (prv n i) - ang (p (prv n i)) (p i) (p (nxt n i))))) :=
  ⟨fun c => ⟨shift c, fun _ hm _ mono lt => sub c hm mono lt⟩, neighbours,
    fun c => ⟨fun _ hi => corner_mem c hi, fun hn _ hi _ hj =>
      ⟨corner_next c hn hi hj, corner_prev c hn hi hj⟩⟩⟩
end Arche.Lessons.GeoCauchy.Polygon
