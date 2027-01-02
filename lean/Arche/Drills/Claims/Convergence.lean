import Mathlib
import Arche.Lessons.Voting.ArrowDecisive

set_option autoImplicit false

/-! Certificates for what the assignments in `library/inquiries/convergence.yaml` assert. -/

namespace Arche.Drills.Claims.Convergence

open Filter Topology Set
open scoped ENNReal

/-! ### The staircase and the slope

The plane is `ℂ` with its Euclidean distance; a way is a map from the times in `[0, 1]`. Its length is
`eVariationOn`: the least upper bound of the lengths of all polygons with corners on it, in the order
in which one walks. -/

/-- The length of a way that is walked in the times from `0` to `1`. -/
noncomputable def length {E : Type*} [PseudoEMetricSpace E] (f : ℝ → E) : ℝ≥0∞ :=
  eVariationOn f (Icc 0 1)

/-- How far to the right one is after `v` steps of size one: the first half of a step goes right. -/
noncomputable def right (v : ℝ) : ℝ := ⌊v⌋ + min 1 (2 * Int.fract v)

/-- How far up one is after `v` steps of size one: the second half of a step goes up. -/
noncomputable def up (v : ℝ) : ℝ := ⌊v⌋ + max 0 (2 * Int.fract v - 1)

/-- The staircase with `n` equal steps from `0` to `1 + i`. -/
noncomputable def stairs (n : ℕ) (t : ℝ) : ℂ := ⟨right (n * t) / n, up (n * t) / n⟩

/-- The diagonal from `0` to `1 + i`. -/
noncomputable def diagonal (t : ℝ) : ℂ := ⟨t, t⟩

theorem right_add_up (v : ℝ) : right v + up v = 2 * v := by
  have h := Int.floor_add_fract v
  unfold right up
  rcases le_total (2 * Int.fract v) 1 with k | k
  · rw [min_eq_right k, max_eq_left (by linarith)]; linarith
  · rw [min_eq_left k, max_eq_right (by linarith)]; linarith

theorem right_near (v : ℝ) : |right v - v| ≤ 1 := by
  have h := Int.floor_add_fract v
  have h0 := Int.fract_nonneg v
  have h1 := Int.fract_lt_one v
  unfold right
  rcases le_total (2 * Int.fract v) 1 with k | k
  · rw [min_eq_right k, abs_le]; constructor <;> linarith
  · rw [min_eq_left k, abs_le]; constructor <;> linarith

theorem right_step (k : ℤ) {s : ℝ} (h0 : 0 ≤ s) (h1 : s < 1) : right (k + s) = k + min 1 (2 * s) := by
  have f : ⌊(k + s : ℝ)⌋ = k := by rw [Int.floor_eq_iff]; constructor <;> linarith
  have g : Int.fract (k + s : ℝ) = s := by rw [Int.fract, f]; ring
  rw [right, f, g]

theorem right_mono : Monotone right := by
  intro v w h
  rcases (Int.floor_mono h).lt_or_eq with k | k
  · have k' : (⌊v⌋ : ℝ) + 1 ≤ ⌊w⌋ := by exact_mod_cast k
    have := min_le_left 1 (2 * Int.fract v)
    have : 0 ≤ min 1 (2 * Int.fract w) := le_min zero_le_one (by have := Int.fract_nonneg w; linarith)
    unfold right; linarith
  · have : Int.fract v ≤ Int.fract w := by rw [Int.fract, Int.fract, k]; linarith
    unfold right; rw [k]; gcongr

theorem up_step (k : ℤ) {s : ℝ} (h0 : 0 ≤ s) (h1 : s < 1) :
    up (k + s) = k + max 0 (2 * s - 1) := by
  have f : ⌊(k + s : ℝ)⌋ = k := by rw [Int.floor_eq_iff]; constructor <;> linarith
  have g : Int.fract (k + s : ℝ) = s := by rw [Int.fract, f]; ring
  rw [up, f, g]

theorem up_mono : Monotone up := by
  intro v w h
  rcases (Int.floor_mono h).lt_or_eq with k | k
  · have k' : (⌊v⌋ : ℝ) + 1 ≤ ⌊w⌋ := by exact_mod_cast k
    have : max 0 (2 * Int.fract v - 1) ≤ 1 :=
      max_le zero_le_one (by have := Int.fract_lt_one v; linarith)
    have := le_max_left 0 (2 * Int.fract w - 1)
    unfold up; linarith
  · have : Int.fract v ≤ Int.fract w := by rw [Int.fract, Int.fract, k]; linarith
    unfold up; rw [k]; gcongr

/-- Assignment `staircase`: the way `stairs n` is the staircase with `n` equal steps. It begins at `0`
and ends at `1 + i`; in step `k` it goes to the right by `1 / n`, and then up by `1 / n`. -/
theorem stairs_shape {n : ℕ} (hn : 0 < n) :
    stairs n 0 = 0 ∧ stairs n 1 = ⟨1, 1⟩ ∧
      ∀ k : ℕ, ∀ s ∈ Icc (0 : ℝ) 1,
        stairs n ((k + s / 2) / n) = ⟨(k + s) / n, k / n⟩ ∧
        stairs n ((k + 1 / 2 + s / 2) / n) = ⟨(k + 1) / n, (k + s) / n⟩ := by
  have hn' : (n : ℝ) ≠ 0 := by positivity
  have r0 (k : ℕ) : right k = k := by simpa using right_step k le_rfl one_pos
  have u0 (k : ℕ) : up k = k := by simpa using up_step k le_rfl one_pos
  refine ⟨?_, ?_, fun k s hs => ⟨?_, ?_⟩⟩
  · have := r0 0; have := u0 0
    apply Complex.ext <;> simp_all [stairs]
  · simp [stairs, r0, u0, hn']
  · have a := right_step k (s := s / 2) (by linarith [hs.1]) (by linarith [hs.2])
    have b := up_step k (s := s / 2) (by linarith [hs.1]) (by linarith [hs.2])
    rw [min_eq_right (by linarith [hs.2])] at a
    rw [max_eq_left (by linarith [hs.2])] at b
    push_cast at a b
    rw [stairs, mul_div_cancel₀ _ hn', a, b]
    congr 2 <;> ring
  · rcases hs.2.lt_or_eq with h | rfl
    · have a := right_step k (s := 1 / 2 + s / 2) (by linarith [hs.1]) (by linarith)
      have b := up_step k (s := 1 / 2 + s / 2) (by linarith [hs.1]) (by linarith)
      rw [min_eq_left (by linarith [hs.1])] at a
      rw [max_eq_right (by linarith [hs.1])] at b
      push_cast at a b
      rw [stairs, mul_div_cancel₀ _ hn', add_assoc, a, b]
      congr 2; ring
    · have a := r0 (k + 1); have b := u0 (k + 1)
      push_cast at a b
      rw [stairs, mul_div_cancel₀ _ hn', add_assoc, add_halves, a, b]

theorem length_le_of_dist {f : ℝ → ℂ} {C : NNReal}
    (h : ∀ s t, s ≤ t → dist (f s) (f t) ≤ C * (t - s)) (a b : ℝ) (hab : a ≤ b) :
    eVariationOn f (Icc a b) ≤ C * ENNReal.ofReal (b - a) := by
  have L : LipschitzWith C f := LipschitzWith.of_dist_le_mul fun s t => by
    rcases le_total s t with k | k
    · rw [Real.dist_eq, abs_sub_comm, abs_of_nonneg (by linarith)]; exact h s t k
    · rw [Real.dist_eq, abs_of_nonneg (by linarith), dist_comm]; exact h t s k
  have e := (L.lipschitzOnWith (s := univ)).comp_eVariationOn_le (g := id) (s := Icc a b)
    (mapsTo_univ _ _)
  have m := (monotone_id.monotoneOn (Icc a b)).eVariationOn_eq (left_mem_Icc.2 hab)
    (right_mem_Icc.2 hab)
  rw [inter_self] at m
  exact e.trans (by gcongr; exact m.le)

/-- Assignment `staircase`: however many steps the staircase has, its length is `2`. -/
theorem length_stairs {n : ℕ} (hn : 0 < n) : length (stairs n) = 2 := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  apply le_antisymm
  · have := length_le_of_dist (f := stairs n) (C := 2) (fun s t h => ?_) 0 1 zero_le_one
    · simpa [length] using this
    · have m : (n : ℝ) * s ≤ n * t := by gcongr
      have a := right_mono m
      have b := up_mono m
      have c := right_add_up (n * s)
      have d := right_add_up (n * t)
      rw [dist_comm, Complex.dist_eq]
      refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
      simp only [stairs, Complex.sub_re, Complex.sub_im, ← sub_div]
      rw [abs_of_nonneg (div_nonneg (by linarith) hn'.le),
        abs_of_nonneg (div_nonneg (by linarith) hn'.le), ← add_div, div_le_iff₀ hn']
      push_cast
      nlinarith
  · let u : ℕ → ℝ := fun i => i / (2 * n)
    have hu : Monotone u := fun i j h => by dsimp [u]; gcongr
    have key (i : ℕ) : edist (stairs n (u (i + 1))) (stairs n (u i)) = ENNReal.ofReal (1 / n) := by
      have S := (stairs_shape hn).2.2
      have z : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := by simp
      have o : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := by simp
      rw [edist_dist]
      congr 1
      obtain ⟨k, rfl | rfl⟩ := Nat.even_or_odd' i
      · have e1 : u (2 * k) = (k + 0 / 2) / n := by simp only [u]; push_cast; field_simp; ring
        have e2 : u (2 * k + 1) = (k + 1 / 2) / n := by simp only [u]; push_cast; field_simp
        rw [e1, e2, (S k 0 z).1, (S k 1 o).1]
        refine (Complex.dist_of_im_eq ?_).trans ?_
        · rfl
        rw [Real.dist_eq]
        rw [← sub_div, show (k + 1 - (k + 0) : ℝ) = 1 by ring, abs_of_nonneg (by positivity)]
      · have e1 : u (2 * k + 1) = (k + 1 / 2 + 0 / 2) / n := by
          simp only [u]; push_cast; field_simp; ring
        have e2 : u (2 * k + 1 + 1) = (k + 1 / 2 + 1 / 2) / n := by
          simp only [u]; push_cast; field_simp
        rw [e1, e2, (S k 0 z).2, (S k 1 o).2]
        refine (Complex.dist_of_re_eq ?_).trans ?_
        · rfl
        rw [Real.dist_eq]
        rw [← sub_div, show (k + 1 - (k + 0) : ℝ) = 1 by ring, abs_of_nonneg (by positivity)]
    have := eVariationOn.sum_le_of_monotoneOn_Iic (f := stairs n) (s := Icc 0 1) (n := 2 * n) (u := u)
      (hu.monotoneOn _) (fun i hi => ⟨by positivity, by
        dsimp [u]; rw [div_le_one (by positivity)]; exact_mod_cast hi⟩)
    rw [Finset.sum_congr rfl fun i _ => key i] at this
    refine le_trans (le_of_eq ?_) this
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
      ← ENNReal.ofReal_mul (by positivity)]
    push_cast
    rw [mul_assoc, mul_one_div_cancel hn'.ne']
    simp

/-- Assignment `staircase`: the diagonal has the length `√2`. -/
theorem length_diagonal : length diagonal = ENNReal.ofReal (√2) := by
  have D (s t : ℝ) (h : s ≤ t) : dist (diagonal s) (diagonal t) = √2 * (t - s) := by
    rw [Complex.dist_eq_re_im]
    simp only [diagonal]
    rw [show (s - t) ^ 2 + (s - t) ^ 2 = 2 * (t - s) ^ 2 by ring, Real.sqrt_mul (by norm_num),
      Real.sqrt_sq (by linarith)]
  apply le_antisymm
  · have := length_le_of_dist (f := diagonal) (C := ⟨√2, Real.sqrt_nonneg 2⟩)
      (fun s t h => (D s t h).le) 0 1 zero_le_one
    refine this.trans (le_of_eq ?_)
    rw [sub_zero, ENNReal.ofReal_one, mul_one, ENNReal.ofReal]
    congr 1
    exact (Real.toNNReal_of_nonneg (Real.sqrt_nonneg 2)).symm
  · have := eVariationOn.edist_le diagonal (s := Icc 0 1) (x := 0) (y := 1) (by simp) (by simp)
    rwa [edist_dist, D 0 1 zero_le_one, sub_zero, mul_one] at this

/-- Assignment `staircase`, part 1: as `n` grows, the staircases come as near to the diagonal as you
like, at all times at once. -/
theorem stairs_tendsto : TendstoUniformly stairs diagonal atTop := by
  rw [Metric.tendstoUniformly_iff]
  intro ε hε
  have l : Tendsto (fun n : ℕ => (2 : ℝ) / n) atTop (𝓝 0) := tendsto_const_div_atTop_nhds_zero_nat 2
  filter_upwards [l.eventually (gt_mem_nhds hε), eventually_gt_atTop 0] with n h hn t
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  refine lt_of_le_of_lt ?_ h
  have a := right_near (n * t)
  have b : |up (n * t) - n * t| ≤ 1 := by
    have := right_add_up (n * t)
    rw [show up (n * t) - n * t = -(right (n * t) - n * t) by linarith, abs_neg]; exact a
  rw [dist_comm, Complex.dist_eq]
  refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
  simp only [stairs, diagonal, Complex.sub_re, Complex.sub_im]
  rw [div_sub' hn'.ne', div_sub' hn'.ne', abs_div, abs_div, abs_of_pos hn', ← add_div]
  gcongr
  linarith

/-- Assignment `staircase`, part 1 and the first list: the length is not continuous. The staircases
converge uniformly to the diagonal, and their lengths do not converge to its length. -/
theorem length_not_continuous :
    TendstoUniformly stairs diagonal atTop ∧
      ¬ Tendsto (fun n => length (stairs n)) atTop (𝓝 (length diagonal)) := by
  refine ⟨stairs_tendsto, fun h => ?_⟩
  have c : Tendsto (fun n => length (stairs n)) atTop (𝓝 2) :=
    tendsto_const_nhds.congr' (by
      filter_upwards [eventually_gt_atTop 0] with n hn using (length_stairs hn).symm)
  have e := tendsto_nhds_unique h c
  rw [length_diagonal, ← ENNReal.ofReal_ofNat 2,
    ENNReal.ofReal_eq_ofReal_iff (Real.sqrt_nonneg 2) (by norm_num)] at e
  have := Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)
  rw [e] at this
  norm_num at this

/-- Assignment `staircase`, part 3: if at each time the places on the ways converge to the place on the
limit, and the lengths converge to `l`, then the limit is not longer than `l`. This holds in every
metric space, and for ways that need not be continuous. -/
theorem length_limit_le {ι E : Type*} [PseudoEMetricSpace E] {p : Filter ι} [p.NeBot]
    {F : ι → ℝ → E} {f : ℝ → E} {l : ℝ≥0∞}
    (h : ∀ t ∈ Icc (0 : ℝ) 1, Tendsto (fun i => F i t) p (𝓝 (f t)))
    (hl : Tendsto (fun i => length (F i)) p (𝓝 l)) : length f ≤ l :=
  le_of_forall_lt fun v hv => by
    obtain ⟨w, vw, wl⟩ := exists_between hv
    exact vw.trans_le (ge_of_tendsto hl
      ((eVariationOn.lowerSemicontinuous_aux h wl).mono fun _ h => h.le))

/-! #### Polygons on a circle -/

theorem dist_circle (c : ℂ) {r : ℝ} (hr : 0 ≤ r) (a b : ℝ) :
    dist (circleMap c r a) (circleMap c r b) = 2 * r * |Real.sin ((a - b) / 2)| := by
  have e : circleMap c r a - circleMap c r b =
      r * Complex.exp (b * Complex.I) * (Complex.exp (Complex.I * ((a - b : ℝ) : ℂ)) - 1) := by
    simp only [circleMap]
    rw [mul_sub, mul_assoc (r : ℂ), ← Complex.exp_add]
    push_cast
    ring_nf
  rw [Complex.dist_eq, e, norm_mul, norm_mul, Complex.norm_exp_ofReal_mul_I,
    Complex.norm_exp_I_mul_ofReal_sub_one, Complex.norm_real, Real.norm_of_nonneg hr,
    Real.norm_eq_abs, abs_mul, abs_two]
  ring

/-- The angles `θ 0, …, θ m` of the corners of a polygon that goes round the circle once: they increase
by `2π` in all, and each side takes the shorter way, so that it is a step of at most half a circle. -/
def OnceRound (m : ℕ) (θ : ℕ → ℝ) : Prop :=
  θ m = θ 0 + 2 * Real.pi ∧ ∀ i < m, 0 < θ (i + 1) - θ i ∧ θ (i + 1) - θ i ≤ Real.pi

/-- Side `i` of the polygon with corners at the angles `θ` on the circle with centre `c`, radius `r`. -/
noncomputable def side (c : ℂ) (r : ℝ) (θ : ℕ → ℝ) (i : ℕ) : ℝ :=
  dist (circleMap c r (θ (i + 1))) (circleMap c r (θ i))

theorem side_eq (c : ℂ) {r : ℝ} (hr : 0 ≤ r) {m : ℕ} {θ : ℕ → ℝ} (h : OnceRound m θ) {i : ℕ}
    (hi : i < m) : side c r θ i = 2 * r * Real.sin ((θ (i + 1) - θ i) / 2) := by
  obtain ⟨a, b⟩ := h.2 i hi
  rw [side, dist_circle c hr, abs_of_nonneg]
  exact Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)

theorem sum_angles {m : ℕ} {θ : ℕ → ℝ} (h : OnceRound m θ) :
    ∑ i ∈ Finset.range m, (θ (i + 1) - θ i) = 2 * Real.pi := by
  rw [Finset.sum_range_sub, h.1]; ring

/-- If all steps of the polygon are at most `η`, its length is not much below `2πr`. -/
theorem polygon_ge (c : ℂ) {r : ℝ} (hr : 0 ≤ r) {m : ℕ} {θ : ℕ → ℝ} (h : OnceRound m θ) {η : ℝ}
    (hη : ∀ i < m, θ (i + 1) - θ i ≤ η) :
    2 * Real.pi * r * (1 - η ^ 2 / 24) ≤ ∑ i ∈ Finset.range m, side c r θ i := by
  rw [← sum_angles h, Finset.sum_mul, Finset.sum_mul]
  refine Finset.sum_le_sum fun i hi => ?_
  have hi := Finset.mem_range.1 hi
  rw [side_eq c hr h hi]
  have p := (h.2 i hi).1
  have q := hη i hi
  set d := θ (i + 1) - θ i
  have s := Real.sin_gt_sub_cube (x := d / 2) (by linarith)
  have : d ^ 2 ≤ η ^ 2 := by gcongr
  have : d * (1 - η ^ 2 / 24) ≤ 2 * Real.sin (d / 2) := by nlinarith
  nlinarith [mul_le_mul_of_nonneg_left this hr]

/-- The angles of the corners of a regular polygon with `n` corners. -/
noncomputable def regular (n i : ℕ) : ℝ := i * (2 * Real.pi / n)

theorem regular_step (n i : ℕ) : regular n (i + 1) - regular n i = 2 * Real.pi / n := by
  simp only [regular]; push_cast; ring

/-- A regular polygon with at least two corners (with two, it goes to and fro on a diameter) goes round
the circle once in the sense of `OnceRound`. -/
theorem regular_onceRound {n : ℕ} (hn : 2 ≤ n) : OnceRound n (regular n) := by
  have pi := Real.pi_pos
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  refine ⟨?_, fun i _ => ?_⟩
  · simp only [regular]; push_cast; field_simp; ring
  · rw [regular_step]
    exact ⟨by positivity, by rw [div_le_iff₀ (by linarith)]; nlinarith⟩

/-- The length of a circle of radius `r`, walked round once, is `2πr`. -/
theorem length_circle (c : ℂ) {r : ℝ} (hr : 0 ≤ r) :
    eVariationOn (circleMap c r) (Icc 0 (2 * Real.pi)) = ENNReal.ofReal (2 * Real.pi * r) := by
  have pi := Real.pi_pos
  apply le_antisymm
  · have := length_le_of_dist (f := circleMap c r) (C := ⟨r, hr⟩) (fun s t h => ?_) 0
      (2 * Real.pi) (by positivity)
    · refine this.trans (le_of_eq ?_)
      rw [sub_zero, mul_comm, ENNReal.ofReal_mul (by positivity) (q := r)]
      congr 2
      exact (Real.toNNReal_of_nonneg hr).symm
    · rw [dist_comm, dist_circle c hr]
      have := Real.abs_sin_le_abs (x := (t - s) / 2)
      rw [abs_of_nonneg (show 0 ≤ (t - s) / 2 by linarith)] at this
      change _ ≤ r * (t - s)
      nlinarith
  · have l : Tendsto (fun n : ℕ => ENNReal.ofReal
        (2 * Real.pi * r * (1 - (2 * Real.pi / n) ^ 2 / 24))) atTop
        (𝓝 (ENNReal.ofReal (2 * Real.pi * r))) := by
      apply ENNReal.tendsto_ofReal
      have := (tendsto_const_div_atTop_nhds_zero_nat (2 * Real.pi)).pow 2
      simpa using ((this.div_const 24).const_sub 1).const_mul (2 * Real.pi * r)
    refine le_of_tendsto l ?_
    filter_upwards [eventually_ge_atTop 2] with n hn
    let θ := regular n
    have o : OnceRound n θ := regular_onceRound hn
    refine (ENNReal.ofReal_le_ofReal (polygon_ge c hr o fun i _ => (regular_step n i).le)).trans ?_
    simp only [side]
    rw [ENNReal.ofReal_sum_of_nonneg fun _ _ => dist_nonneg]
    simp_rw [← edist_dist]
    refine eVariationOn.sum_le_of_monotoneOn_Iic (f := circleMap c r) (u := θ) ?_ ?_
    · intro i _ j _ hij; dsimp [θ, regular]; gcongr
    · intro i hi
      refine ⟨by dsimp [θ, regular]; positivity, ?_⟩
      have : (i : ℝ) ≤ n := by exact_mod_cast hi
      calc θ i ≤ n * (2 * Real.pi / n) := by dsimp [θ, regular]; gcongr
        _ = 2 * Real.pi := by field_simp

/-- Assignment `staircase`, part 3: the circle is longer than each of the polygons with corners on it
that go round it once, among them the regular ones
(`regular_onceRound`). -/
theorem polygon_lt (c : ℂ) {r : ℝ} (hr : 0 < r) {m : ℕ} {θ : ℕ → ℝ} (h : OnceRound m θ) :
    ENNReal.ofReal (∑ i ∈ Finset.range m, side c r θ i) <
      eVariationOn (circleMap c r) (Icc 0 (2 * Real.pi)) := by
  have pi := Real.pi_pos
  rw [length_circle c hr.le, ENNReal.ofReal_lt_ofReal_iff (by positivity), ← sum_angles h,
    Finset.sum_mul]
  have hm : 0 < m := by
    rcases Nat.eq_zero_or_pos m with rfl | k
    · have := h.1; linarith
    · exact k
  refine Finset.sum_lt_sum_of_nonempty (Finset.nonempty_range_iff.2 hm.ne') fun i hi => ?_
  have hi := Finset.mem_range.1 hi
  rw [side_eq c hr.le h hi]
  have := Real.sin_lt (x := (θ (i + 1) - θ i) / 2) (by linarith [(h.2 i hi).1])
  nlinarith

/-- Assignment `staircase`, part 2: for polygons with corners on a circle that go round it once, the
lengths tend to the length `2πr` of the circle if the longest side tends to `0`. -/
theorem polygon_tendsto (c : ℂ) {r : ℝ} (hr : 0 < r) {ι : Type*} {p : Filter ι} {m : ι → ℕ}
    {θ : ι → ℕ → ℝ} (h : ∀ j, OnceRound (m j) (θ j))
    (hs : ∀ δ > 0, ∀ᶠ j in p, ∀ i < m j, side c r (θ j) i ≤ δ) :
    Tendsto (fun j => ENNReal.ofReal (∑ i ∈ Finset.range (m j), side c r (θ j) i)) p
      (𝓝 (eVariationOn (circleMap c r) (Icc 0 (2 * Real.pi)))) := by
  have pi := Real.pi_pos
  rw [length_circle c hr.le]
  apply ENNReal.tendsto_ofReal
  have up (j) : ∑ i ∈ Finset.range (m j), side c r (θ j) i < 2 * Real.pi * r := by
    have := polygon_lt c hr (h j)
    rwa [length_circle c hr.le, ENNReal.ofReal_lt_ofReal_iff (by positivity)] at this
  rw [Metric.tendsto_nhds]
  intro ε hε
  have l : Tendsto (fun η : ℝ => 2 * Real.pi * r * (1 - η ^ 2 / 24)) (𝓝[>] 0)
      (𝓝 (2 * Real.pi * r)) := by
    have : Continuous fun η : ℝ => 2 * Real.pi * r * (1 - η ^ 2 / 24) := by fun_prop
    simpa using (this.tendsto 0).mono_left nhdsWithin_le_nhds
  obtain ⟨η, hη, η0⟩ := ((l.eventually (lt_mem_nhds (sub_lt_self _ hε))).and
    self_mem_nhdsWithin).exists
  have η0 : 0 < η := η0
  filter_upwards [hs (2 * r * (η / Real.pi)) (by positivity)] with j hj
  have := polygon_ge c hr.le (h j) (η := η) fun i hi => by
    have a := hj i hi
    obtain ⟨b, b'⟩ := (h j).2 i hi
    rw [side_eq c hr.le (h j) hi] at a
    have a := le_of_mul_le_mul_left a (by positivity)
    have s := (Real.mul_le_sin (x := (θ j (i + 1) - θ j i) / 2) (by linarith)
      (by linarith)).trans a
    rw [show 2 / Real.pi * ((θ j (i + 1) - θ j i) / 2) = (θ j (i + 1) - θ j i) / Real.pi by ring]
      at s
    exact (div_le_div_iff_of_pos_right pi).1 s
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith [up j]

/-! ### Can a vote be fair?

`Pref X` is an order of the proposals `X`, `Profile N X` a list with one order for each person of the
group `N`, `Rule N X` a rule that turns each such list into an order. `Pareto` and `IIA` are the two
conditions of the question, and `Three X` says that there are at least three proposals. -/

section Votes

open Arche.Lessons.Voting.ArrowDecisive

/-- The three orders `0 1 2`, `2 0 1` and `1 2 0` of three proposals. -/
def turned (i : Fin 3) : Pref (Fin 3) where
  r a b := a + i < b + i
  asym h := not_lt_of_gt h
  total h := lt_or_gt_of_ne fun e => h (add_right_cancel e)
  chain h k := lt_trans h k

/-- Assignment `votes`, part 1: three people and three proposals for which the majority gives no order
at all. No order puts `a` before `b` whenever more than half of the people say so. -/
theorem majority_no_order : ∃ P : Profile (Fin 3) (Fin 3), ¬ ∃ q : Pref (Fin 3),
    ∀ a b, 3 < 2 * Nat.card {i // (P i).r a b} → q.r a b := by
  refine ⟨turned, fun ⟨q, h⟩ => ?_⟩
  have h01 := h 0 1 (by
    change 3 < 2 * Nat.card {i : Fin 3 // 0 + i < 1 + i}
    rw [Nat.card_eq_fintype_card]; decide)
  have h12 := h 1 2 (by
    change 3 < 2 * Nat.card {i : Fin 3 // 1 + i < 2 + i}
    rw [Nat.card_eq_fintype_card]; decide)
  have h20 := h 2 0 (by
    change 3 < 2 * Nat.card {i : Fin 3 // 2 + i < 0 + i}
    rw [Nat.card_eq_fintype_card]; decide)
  exact q.asym (q.chain h01 h12) h20

variable {N X : Type}

/-- The group puts `a` before `b` whenever all in `S` do so and all others do the opposite. -/
def Forces (F : Rule N X) (S : Set N) (a b : X) : Prop :=
  ∀ P : Profile N X, (∀ i, (P i).r a b ↔ i ∈ S) → (F P).r a b

/-- `S` is decisive: this holds for each two different proposals. -/
def Decisive (F : Rule N X) (S : Set N) : Prop := ∀ a b, a ≠ b → Forces F S a b

/-- Some order of the proposals, of which there may be infinitely many. -/
def someOrder : Pref X where
  r := WellOrderingRel
  asym h := asymm h
  total {a b} h := (trichotomous_of WellOrderingRel a b).imp_right fun k => k.resolve_left h
  chain h k := _root_.trans h k

/-- An order with `a` first and `b` second. -/
def firstTwo (a b : X) : Pref X := liftSet (liftSet someOrder {b}) {a}

open Classical in
/-- The list of orders of the note: those in both sets, in one only and in none write four different
orders of `a`, `b`, `c`. -/
noncomputable def four (S T : Set N) (a b c : X) : Profile N X := fun i =>
  if i ∈ S then (if i ∈ T then firstTwo a b else firstTwo c a)
  else (if i ∈ T then firstTwo b c else firstTwo c b)

theorem four_votes (S T : Set N) {a b c : X} (ab : a ≠ b) (bc : b ≠ c) (ac : a ≠ c) (i : N) :
    ((four S T a b c i).r a b ↔ i ∈ S) ∧ ((four S T a b c i).r b c ↔ i ∈ T) ∧
      ((four S T a b c i).r a c ↔ i ∈ S ∩ T) := by
  by_cases u : i ∈ S <;> by_cases v : i ∈ T <;>
    simp [four, u, v, firstTwo, liftSet, ab, bc, ac, ab.symm, bc.symm, ac.symm]

variable {F : Rule N X} {S T : Set N} {a b c : X}

/-- Assignment `votes`, the note: the group must put `a` before `c`, so the people in both sets decide
between `a` and `c`. -/
theorem forces_inter (ind : IIA F) (ab : a ≠ b) (bc : b ≠ c) (ac : a ≠ c) (hS : Forces F S a b)
    (hT : Forces F T b c) : Forces F (S ∩ T) a c := by
  have H := four_votes S T ab bc ac
  intro Q h
  exact (ind (four S T a b c) Q a c fun i => (H i).2.2.trans (h i).symm).mp
    ((F _).chain (hS _ fun i => (H i).1) (hT _ fun i => (H i).2.1))

/-- Assignment `votes`, part 2: it does not matter which proposals `a` and `b` are. A set that decides
between two proposals in one direction decides between each two. -/
theorem forces_all (h3 : Three X) (un : Pareto F) (ind : IIA F) (ab : a ≠ b) (h : Forces F S a b) :
    Decisive F S := by
  have all (x y : X) : Forces F univ x y := fun P h => un P x y fun i => (h i).2 trivial
  have R {x y z : X} (xy : x ≠ y) (yz : y ≠ z) (xz : x ≠ z) (u : Forces F S x y) :
      Forces F S x z := by simpa using forces_inter ind xy yz xz u (all y z)
  have L {x y z : X} (xy : x ≠ y) (yz : y ≠ z) (xz : x ≠ z) (u : Forces F S x y) :
      Forces F S z y := by simpa using forces_inter ind xz.symm xy yz.symm (all z x) u
  have row (y) (ay : a ≠ y) : Forces F S a y := by
    by_cases e : b = y
    · exact e ▸ h
    · exact R ab e ay h
  intro x y xy
  by_cases xa : x = a
  · subst x; exact row y xy
  by_cases ay : a = y
  · subst y
    obtain ⟨z, zx, za⟩ := third h3 x a
    exact R zx.symm za xy (L za.symm zx (Ne.symm xa) (row z za.symm))
  · exact L ay xy.symm (Ne.symm xa) (row y ay)

/-- Assignment `votes`, part 2, for a group of any size, finite or not, and at least three proposals:
if a rule keeps both conditions and always gives an order, then its decisive sets are the members of an
ultrafilter on the set of all people. The group puts `a` before `b` exactly if those who do so are
decisive. -/
theorem decisive_ultrafilter (h3 : Three X) (un : Pareto F) (ind : IIA F) :
    ∃ U : Ultrafilter N, (∀ S, S ∈ U ↔ Decisive F S) ∧
      ∀ P a b, (F P).r a b ↔ {i | (P i).r a b} ∈ U := by
  obtain ⟨x, y, z, xy, yz, xz⟩ := id h3
  have full : Decisive F univ := fun a b _ P h => un P a b fun i => (h i).2 trivial
  have empty : ¬ Decisive F ∅ := fun e => by
    have ba (i : N) : ((fun _ => firstTwo y x : Profile N X) i).r y x := by
      simp [firstTwo, liftSet, xy]
    exact (F _).asym (un _ y x ba) (e x y xy _ fun i => by simp [(firstTwo y x).asym (ba i)])
  have meet {S T : Set N} (u : Decisive F S) (v : Decisive F T) : Decisive F (S ∩ T) :=
    forces_all h3 un ind xz (forces_inter ind xy yz xz (u x y xy) (v y z yz))
  have either (S : Set N) : Decisive F S ∨ Decisive F Sᶜ := by
    have H (i) := (four_votes S univ xy yz xz i).1
    rcases (F (four S univ x y z)).total xy with u | u
    · exact .inl (forces_all h3 un ind xy fun Q q =>
        (ind _ Q x y fun i => (H i).trans (q i).symm).mp u)
    · refine .inr (forces_all h3 un ind xy.symm fun Q q => (ind _ Q y x fun i => ?_).mp u)
      rw [q, mem_compl_iff, ← H i]
      exact ⟨(four S univ x y z i).asym, fun e => ((four S univ x y z i).total xy).resolve_left e⟩
  have up {S T : Set N} (u : Decisive F S) (st : S ⊆ T) : Decisive F T :=
    (either T).resolve_right fun v => empty (by
      have := meet u v
      rwa [← sdiff_eq, sdiff_eq_empty.2 st] at this)
  let f : Filter N :=
    { sets := {S | Decisive F S}
      univ_sets := full
      sets_of_superset := up
      inter_sets := meet }
  have hf (S : Set N) : S ∈ f ↔ Decisive F S := Iff.rfl
  let U := Ultrafilter.ofComplNotMemIff f fun S => by
    rw [hf, hf]
    exact ⟨(either S).resolve_right, fun u v => empty (by simpa using meet u v)⟩
  have hU (S : Set N) : S ∈ U ↔ Decisive F S := Iff.rfl
  refine ⟨U, hU, fun P a b => ⟨fun h => ?_, fun h => ?_⟩⟩
  · by_contra k
    have d := (hU _).1 (Ultrafilter.compl_mem_iff_notMem.2 k)
    have ab := (F P).ne h
    refine (F P).asym h (d b a ab.symm P fun i => ?_)
    exact ⟨(P i).asym, fun e => ((P i).total ab).resolve_left e⟩
  · have ab : a ≠ b := by
      rintro rfl
      have : {i | (P i).r a a} = ∅ := by
        ext i; simpa using fun k => (P i).asym k k
      exact empty ((hU _).1 (this ▸ h))
    exact (hU _).1 h a b ab P fun _ => Iff.rfl

/-- Assignment `votes`, part 3: in a finite group the rules that are left copy one person. -/
theorem finite_copies [Finite N] (h3 : Three X) (un : Pareto F) (ind : IIA F) :
    ∃ d : N, ∀ P a b, (F P).r a b ↔ (P d).r a b := by
  obtain ⟨U, -, h⟩ := decisive_ultrafilter h3 un ind
  obtain ⟨d, -, hd⟩ := Ultrafilter.eq_pure_of_finite_mem (f := U) finite_univ univ_mem
  refine ⟨d, fun P a b => (h P a b).trans ?_⟩
  rw [hd]
  exact Ultrafilter.mem_pure

/-- Assignment `votes`, part 3: copying one person keeps both conditions, in every group. -/
theorem copy_keeps (d : N) :
    Pareto (fun P : Profile N X => P d) ∧ IIA (fun P : Profile N X => P d) :=
  ⟨fun _ _ _ h => h d, fun _ _ _ _ h => h d⟩

/-- Assignment `votes`, part 4, the rule that one gets for infinitely many people: each ultrafilter on
the set of all people gives a rule that keeps both conditions and always gives an order. -/
theorem ultrafilter_rule (U : Ultrafilter N) : ∃ F : Rule N X, Pareto F ∧ IIA F ∧
    ∀ P a b, (F P).r a b ↔ {i | (P i).r a b} ∈ U := by
  refine ⟨fun P =>
    { r := fun a b => ∀ᶠ i in (U : Filter N), (P i).r a b
      asym := fun h k => ((h.and k).exists).elim fun i e => (P i).asym e.1 e.2
      total := fun h => Ultrafilter.eventually_or.1 (.of_forall fun i => (P i).total h)
      chain := fun h k => (h.and k).mono fun i e => (P i).chain e.1 e.2 }, ?_, ?_, ?_⟩
  · exact fun P a b h => Eventually.of_forall h
  · exact fun P Q a b h => eventually_congr (.of_forall h)
  · exact fun P a b => Iff.rfl

end Votes

/-! ### What holds a grain of salt together?

A family has an unordered sum if it is `Summable`. -/

/-- The energy that the particle at the point `(a, b, c)` gives to the one at the origin. -/
noncomputable def energy (a b c : ℤ) : ℝ := (-1) ^ (a + b + c) / √((a : ℝ) ^ 2 + b ^ 2 + c ^ 2)

/-- Assignment `salt`, part 1, a straight line of particles: the family `(-1) ^ a / |a|`, over all whole
numbers `a` except `0`, has no unordered sum. -/
theorem line_not_summable : ¬ Summable fun a : {a : ℤ // a ≠ 0} => (-1 : ℝ) ^ a.1 / |(a.1 : ℝ)| := by
  intro h
  let e : ℕ → {a : ℤ // a ≠ 0} := fun n => ⟨n + 1, by omega⟩
  have he : Function.Injective e := fun m n h => by simpa [e] using h
  have k := (h.comp_injective he).abs
  refine Real.not_summable_one_div_natCast ((summable_nat_add_iff 1).1 (k.congr fun n => ?_))
  have : (0 : ℝ) < n + 1 := by positivity
  simp [e, abs_div, abs_zpow, abs_of_pos this]

theorem energy_line (a : ℤ) : energy a 0 0 = (-1) ^ a / |(a : ℝ)| := by
  simp [energy, Real.sqrt_sq_eq_abs]

/-- Assignment `salt`, part 1, a plane of particles: there is no unordered sum. -/
theorem plane_not_summable :
    ¬ Summable fun v : {v : ℤ × ℤ // v ≠ 0} => energy v.1.1 v.1.2 0 := by
  intro h
  let e : {a : ℤ // a ≠ 0} → {v : ℤ × ℤ // v ≠ 0} := fun a => ⟨(a, 0), by simp [a.2]⟩
  have he : Function.Injective e := fun a b h => by simpa [e, Subtype.ext_iff] using h
  exact line_not_summable ((h.comp_injective he).congr fun a => energy_line a)

/-- Assignment `salt`, part 1, space: the family of the question, over all points with whole coordinates
except the origin, has no unordered sum. -/
theorem space_not_summable :
    ¬ Summable fun v : {v : ℤ × ℤ × ℤ // v ≠ 0} => energy v.1.1 v.1.2.1 v.1.2.2 := by
  intro h
  let e : {a : ℤ // a ≠ 0} → {v : ℤ × ℤ × ℤ // v ≠ 0} := fun a => ⟨(a, 0, 0), by simp [a.2]⟩
  have he : Function.Injective e := fun a b h => by simpa [e, Subtype.ext_iff] using h
  exact line_not_summable ((h.comp_injective he).congr fun a => energy_line a)

end Arche.Drills.Claims.Convergence
