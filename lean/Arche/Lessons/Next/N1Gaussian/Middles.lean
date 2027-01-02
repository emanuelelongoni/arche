import Arche.Lessons.Next.N1Gaussian.NoSize
import Arche.Lessons.Rings.QuadraticDomains
import Mathlib.Topology.MetricSpace.HausdorffDistance

/-!
# Fill the middles of a grid

`R = ℤ + ℤ√-7` and `S = ℤ + ℤw` with `w = (1 + √-7)/2`, as sets of complex numbers.
-/

namespace Arche.Lessons.Next.N1Gaussian.Middles

open QuadraticAlgebra Shared Arche.QuadraticNorm

/-- The number `√-7 = i√7`. -/
noncomputable def u : ℂ := (√(7 : ℝ) : ℂ) * Complex.I

/-- The number `w = (1 + √-7)/2`. -/
noncomputable def w : ℂ := (1 + u) / 2

/-- The set `R = ℤ + ℤ√-7`. -/
def gridR : Set ℂ := {z | ∃ x y : ℤ, z = x + y * u}

/-- The set `S = ℤ + ℤw`. -/
def gridS : Set ℂ := {z | ∃ x y : ℤ, z = x + y * w}

/-- The points `(a + b√-7)/2` with `a` and `b` odd: the centres of the rectangles of `R`. -/
def middles : Set ℂ := {z | ∃ a b : ℤ, Odd a ∧ Odd b ∧ z = (a + b * u) / 2}

theorem u_sq : u ^ 2 = -7 := by
  have e : ((√(7 : ℝ) : ℝ) : ℂ) ^ 2 = 7 := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]; simp
  rw [u, mul_pow, e, Complex.I_sq]; ring

/-! ## Step 1: the farthest points -/

/-- The map of `ring.quadratic.lattice` for `n = 7`. -/
theorem embed_eq (q : L 7) : embed 7 q = q.re + q.im * u := by
  apply Complex.ext
  · rw [(coord q).1]; simp [u]
  · rw [(coord q).2]; simp [u]

theorem embed_mem (q : L 7) : embed 7 q ∈ gridR := ⟨q.re, q.im, embed_eq q⟩

theorem exists_embed {p : ℂ} (hp : p ∈ gridR) : ∃ q : L 7, embed 7 q = p := by
  obtain ⟨x, y, rfl⟩ := hp
  exact ⟨⟨x, y⟩, embed_eq _⟩

/-- The rounded point is a nearest one, so its distance is the distance from `R`. -/
theorem infDist_eq (z : ℂ) : Metric.infDist z gridR = ‖z - embed 7 (near 7 z)‖ := by
  rw [← dist_eq_norm]
  refine le_antisymm (Metric.infDist_le_dist_of_mem (embed_mem _)) ?_
  refine (Metric.le_infDist ⟨_, embed_mem 0⟩).2 fun p hp => ?_
  obtain ⟨q, rfl⟩ := exists_embed hp
  rw [dist_eq_norm, dist_eq_norm]
  exact le_of_sq_le_sq ((nearest (by norm_num) z).1 q) (norm_nonneg _)

/-- The squared distance is at most `(1 + 7)/4 = 2`. -/
theorem infDist_sq_le (z : ℂ) : Metric.infDist z gridR ^ 2 ≤ 2 := by
  rw [infDist_eq]
  exact (nearest (by norm_num) z).2.trans (by norm_num)

/-- At the centres of the rectangles the squared distance is `2`. -/
theorem infDist_middle {z : ℂ} (hz : z ∈ middles) : Metric.infDist z gridR ^ 2 = 2 := by
  obtain ⟨_, _, ⟨j, rfl⟩, ⟨k, rfl⟩, rfl⟩ := hz
  refine le_antisymm (infDist_sq_le _) ?_
  have h := ((lattice (n := 7) (by norm_num)).2 ⟨j, k⟩).1
  have e : (⟨1 / 2, √((7 : ℕ) : ℝ) / 2⟩ : ℂ) + embed 7 ⟨j, k⟩ =
      (((2 * j + 1 : ℤ) : ℂ) + ((2 * k + 1 : ℤ) : ℂ) * u) / 2 := by
    have e0 : (⟨1 / 2, √((7 : ℕ) : ℝ) / 2⟩ : ℂ) = (1 + u) / 2 := by
      apply Complex.ext <;> simp [u]
    rw [embed_eq, e0]; push_cast; ring
  rw [e] at h
  rw [infDist_eq]
  exact le_trans (by norm_num) (h _)

/-- A real number at the distance `1/2` from an integer is half an odd number. -/
theorem half_odd {s : ℝ} {x : ℤ} (h : (s - x) ^ 2 = 1 / 4) : ∃ a : ℤ, Odd a ∧ s = a / 2 := by
  have : (s - x - 1 / 2) * (s - x + 1 / 2) = 0 := by linear_combination h
  rcases mul_eq_zero.1 this with e | e
  · exact ⟨2 * x + 1, ⟨x, rfl⟩, by push_cast; linarith⟩
  · exact ⟨2 * x - 1, ⟨x - 1, by ring⟩, by push_cast; linarith⟩

/-- Elsewhere it is less: the squared distance is `s² + 7t²` with `|s|, |t| ≤ 1/2`. -/
theorem middle_of_infDist {z : ℂ} (h : Metric.infDist z gridR ^ 2 = 2) : z ∈ middles := by
  have half (x : ℝ) : (x - round x) ^ 2 ≤ 1 / 4 := by
    have := pow_le_pow_left₀ (abs_nonneg _) (abs_sub_round x) 2
    rw [sq_abs] at this
    linarith
  rw [infDist_eq, distance (by norm_num)] at h
  simp only [near, Nat.cast_ofNat] at h
  have hs := half z.re
  have ht := half (z.im / √7)
  obtain ⟨a, ha, ea⟩ := half_odd (s := z.re) (x := round z.re) (by linarith)
  obtain ⟨b, hb, eb⟩ := half_odd (s := z.im / √7) (x := round (z.im / √7)) (by linarith)
  refine ⟨a, b, ha, hb, ?_⟩
  rw [div_eq_iff (by positivity)] at eb
  apply Complex.ext
  · simp [u, ea]
  · simp [u, eb]; ring

/-- (a) -/
theorem farthest (z : ℂ) : Metric.infDist z gridR ≤ √2 ∧
    (Metric.infDist z gridR = √2 ↔ z ∈ middles) := by
  refine ⟨Real.le_sqrt_of_sq_le (infDist_sq_le z), fun h => middle_of_infDist ?_, fun h => ?_⟩
  · rw [h, Real.sq_sqrt (by norm_num)]
  · rw [← infDist_middle h, Real.sqrt_sq Metric.infDist_nonneg]

/-! ## Step 2: three classes are too few -/

theorem disc7 : (0 : ℤ) ^ 2 < 4 * 7 := by norm_num

theorem u_root : u ^ 2 - ((0 : ℤ) : ℂ) * u + ((7 : ℤ) : ℂ) = 0 := by rw [u_sq]; simp

/-- The pairs of integers `R 0 7` are the ring `R`. -/
theorem range_emb : Set.range (emb u_root) = gridR := by
  ext z
  exact ⟨fun ⟨q, e⟩ => ⟨q.re, q.im, e.symm⟩, fun ⟨x, y, e⟩ => ⟨⟨x, y⟩, e.symm⟩⟩

theorem norm7 (z : R 0 7) : norm z = z.re ^ 2 + 7 * z.im ^ 2 := by rw [norm_eq]; ring

/-- `x² + 7y² ≤ 3` only for `0`, `1` and `-1`. -/
theorem small7 {z : R 0 7} (hz : norm z ≤ 3) : z = 0 ∨ z = 1 ∨ z = -1 := by
  obtain ⟨x, y⟩ := z
  rw [norm7] at hz
  simp only at hz
  have hy : y = 0 := by
    have h1 : y < 1 := by nlinarith [sq_nonneg x]
    have h2 : -1 < y := by nlinarith [sq_nonneg x]
    omega
  subst hy
  have h1 : x < 2 := by nlinarith
  have h2 : -2 < x := by nlinarith
  obtain rfl | rfl | rfl : x = 0 ∨ x = 1 ∨ x = -1 := by omega
  · exact Or.inl rfl
  · exact Or.inr (Or.inl rfl)
  · exact Or.inr (Or.inr (by ext <;> simp))

/-- The units are `1` and `-1`. -/
theorem units7 {z : R 0 7} : IsUnit z ↔ z = 1 ∨ z = -1 := by
  constructor
  · intro h
    have h1 := (isUnit_iff disc7).1 h
    refine (small7 (by rw [h1]; norm_num)).resolve_left ?_
    rintro rfl
    simp at h1
  · rintro (rfl | rfl)
    · exact isUnit_one
    · exact isUnit_one.neg

/-- `2` is not a unit, so `R` is not a field. -/
theorem not_field : ¬ IsField (R 0 7) := by
  intro F
  have re2 : (2 : R 0 7).re = 2 := rfl
  have h2 : (2 : R 0 7) ≠ 0 := fun h => by
    have := congrArg QuadraticAlgebra.re h
    rw [re2] at this
    simp at this
  obtain ⟨b, hb⟩ := F.mul_inv_cancel h2
  rcases units7.1 (IsUnit.of_mul_eq_one b hb) with h | h <;>
  · have := congrArg QuadraticAlgebra.re h
    rw [re2] at this
    simp at this

/-- If each class modulo `z` contains `0`, `1` or `-1`, there are at most three classes. -/
theorem three_classes {z : R 0 7} (cl : ∀ b, ∃ q r, b = q * z + r ∧ (r = 0 ∨ r = 1 ∨ r = -1)) :
    Nat.card (R 0 7 ⧸ Ideal.span {z}) ≤ 3 := by
  let f : Fin 3 → R 0 7 ⧸ Ideal.span {z} := fun i => Ideal.Quotient.mk _ (![0, 1, -1] i)
  have hf : Function.Surjective f := by
    intro c
    obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective c
    obtain ⟨q, r, e, hr⟩ := cl b
    have h : Ideal.Quotient.mk (Ideal.span {z}) r = Ideal.Quotient.mk (Ideal.span {z}) b := by
      rw [Ideal.Quotient.eq, Ideal.mem_span_singleton]
      exact ⟨-q, by rw [e]; ring⟩
    rw [← h]
    rcases hr with rfl | rfl | rfl
    · exact ⟨0, rfl⟩
    · exact ⟨1, rfl⟩
    · exact ⟨2, rfl⟩
  simpa using Nat.card_le_card_of_surjective f hf

/-- (b) -/
theorem not_euclidean : ¬ NoSize.Euclidean (R 0 7) := by
  intro E
  obtain ⟨z, h0, hu, cl⟩ := NoSize.side E not_field
  have three := three_classes (z := z) fun b => by
    obtain ⟨q, r, e, hr⟩ := cl b
    exact ⟨q, r, e, hr.imp_right units7.1⟩
  have hN : norm z ≤ 3 := by
    rw [← (ResidueCount.residue_count disc7 u_root z h0).2.1]
    exact_mod_cast three
  exact (small7 hN).elim h0 fun h => hu (units7.2 h)

/-! ## Step 3: the new ring -/

/-- `S` is a ring, since `-7 ≡ 1` modulo `4`. -/
theorem ring_S : ∃ T : Subring ℂ, (T : Set ℂ) = gridS := by
  have h7 : ¬ IsSquare (-7 : ℤ) := fun ⟨r, hr⟩ => by nlinarith [mul_self_nonneg r]
  obtain ⟨T, hT, _⟩ := (Arche.QuadraticDomains.halves (z := u) h7 (by rw [u_sq]; simp)).2
    (by norm_num)
  exact ⟨T, hT⟩

/-- `x + yw = ((2x + y) + y√-7)/2`. -/
theorem coordinates (x y : ℤ) : (x + y * w : ℂ) = (((2 * x + y : ℤ) : ℂ) + y * u) / 2 := by
  rw [w]; push_cast; ring

/-- `S` consists of `R` (even `y`) and the middles (odd `y`). -/
theorem union_S : gridS = gridR ∪ middles := by
  ext z
  constructor
  · rintro ⟨x, y, rfl⟩
    rcases Int.even_or_odd y with ⟨v, rfl⟩ | hy
    · exact Or.inl ⟨x + v, v, by rw [coordinates]; push_cast; ring⟩
    · exact Or.inr ⟨2 * x + y, y, (even_two_mul x).add_odd hy, hy, coordinates x y⟩
  · rintro (⟨x, v, rfl⟩ | ⟨a, b, ha, hb, rfl⟩)
    · exact ⟨x - v, 2 * v, by rw [coordinates]; push_cast; ring⟩
    · obtain ⟨x, hx⟩ := ha.sub_odd hb
      obtain rfl : a = 2 * x + b := by omega
      exact ⟨x, b, (coordinates x b).symm⟩

/-! ## Step 4: one division in both rings -/

/-- `N(1 + √-7) = 8`. -/
theorem norm_a : ‖1 + u‖ ^ 2 = 8 := by
  rw [Complex.sq_norm, Complex.normSq_apply]
  have : √(7 : ℝ) * √7 = 7 := Real.mul_self_sqrt (by norm_num)
  simp [u, this]; norm_num

theorem a_ne : 1 + u ≠ 0 := fun h => by simpa [h] using norm_a

/-- `5/a = 5(1 - √-7)/8`. -/
theorem quotient_a : 5 / (1 + u) = 5 * (1 - u) / 8 := by
  rw [div_eq_div_iff a_ne (by norm_num)]
  linear_combination 5 * u_sq

/-- `q = 1 - w` lies in `S`, and `5 = qa + 1`. -/
theorem divide_S : 1 - w ∈ gridS ∧ 5 = (1 - w) * (1 + u) + 1 := by
  refine ⟨⟨1, -1, by push_cast; ring⟩, ?_⟩
  rw [w]
  linear_combination (1 / 2 : ℂ) * u_sq

/-- The point `5/8 - (5/8)√-7` is rounded to `1 - √-7`. -/
theorem rounded : near 7 (5 / (1 + u)) = ⟨1, -1⟩ := by
  have h7 : √(7 : ℝ) ≠ 0 := by positivity
  have e1 : (5 / (1 + u)).re = 5 / 8 := by rw [quotient_a]; simp [u]
  have e2 : (5 / (1 + u)).im / √((7 : ℕ) : ℝ) = -(5 / 8) := by
    rw [quotient_a]; simp [u]; field_simp
  rw [near, e1, e2]
  congr 1
  · rw [round_eq, Int.floor_eq_iff]; norm_num
  · rw [round_eq, Int.floor_eq_iff]; norm_num

/-- The squared distance of `5/a` from `R` is `9/64 + 7 · 9/64 = 9/8`. -/
theorem far (q : L 7) : 9 / 8 ≤ ‖5 / (1 + u) - embed 7 q‖ ^ 2 := by
  refine le_trans (le_of_eq ?_) ((nearest (by norm_num) _).1 q)
  have h7 : √(7 : ℝ) ≠ 0 := by positivity
  rw [rounded, distance (by norm_num), quotient_a]
  simp [u]
  field_simp
  norm_num

/-- In `R` every remainder has a norm of at least `8 · 9/8 = 9`. -/
theorem remainder_R {q : ℂ} (hq : q ∈ gridR) : 9 ≤ ‖5 - q * (1 + u)‖ ^ 2 := by
  obtain ⟨p, rfl⟩ := exists_embed hq
  have e : 5 - embed 7 p * (1 + u) = (1 + u) * (5 / (1 + u) - embed 7 p) := by
    rw [mul_sub, mul_div_cancel₀ _ a_ne]; ring
  rw [e, norm_mul, mul_pow, norm_a]
  linarith [far p]

/-- `x.ring.quadratic.fill-the-middles.solution`. Let `R = ℤ + ℤ√-7` and `S = ℤ + ℤw`.
(a) No point has a distance greater than `√2` from `R`, and the points at the distance `√2` are
the numbers `(a + b√-7)/2` with odd `a`, `b`; there are such points.
(b) The ring `R 0 7` of pairs of integers is isomorphic to `R` by `x + yθ ↦ x + y√-7`, and it is
not a Euclidean domain, whatever the Euclidean norm.
(c) `S` is a subring of `ℂ` and consists of `R` and the points of (a).
(d) `5 = q(1 + √-7) + r` with `q, r` in `S` and `N(r) < N(1 + √-7)`, where `N(z) = |z|²`; for
`q, r` in `R` always `N(r) ≥ 9`, while `N(1 + √-7) = 8`. -/
theorem fill_the_middles :
    ((∀ z : ℂ, Metric.infDist z gridR ≤ √2) ∧
      {z : ℂ | Metric.infDist z gridR = √2} = middles ∧ middles.Nonempty) ∧
    ((Function.Injective (emb u_root) ∧ Set.range (emb u_root) = gridR) ∧
      ¬ NoSize.Euclidean (R 0 7)) ∧
    ((∃ T : Subring ℂ, (T : Set ℂ) = gridS) ∧
      gridS = gridR ∪ {z : ℂ | Metric.infDist z gridR = √2}) ∧
    (‖1 + u‖ ^ 2 = 8 ∧
      (∃ q ∈ gridS, ∃ r ∈ gridS, 5 = q * (1 + u) + r ∧ ‖r‖ ^ 2 < ‖1 + u‖ ^ 2) ∧
      ∀ q ∈ gridR, ∀ r ∈ gridR, 5 = q * (1 + u) + r → 9 ≤ ‖r‖ ^ 2) := by
  have ha : {z : ℂ | Metric.infDist z gridR = √2} = middles :=
    Set.ext fun z => (farthest z).2
  refine ⟨⟨fun z => (farthest z).1, ha, ⟨_, 1, 1, odd_one, odd_one, rfl⟩⟩,
    ⟨⟨emb_injective disc7 u_root, range_emb⟩, not_euclidean⟩, ⟨ring_S, ?_⟩, norm_a,
    ⟨1 - w, divide_S.1, 1, ⟨1, 0, by simp⟩, divide_S.2, ?_⟩, fun q hq r _ e => ?_⟩
  · rw [ha]; exact union_S
  · rw [norm_a]; norm_num
  · have := remainder_R hq
    rwa [show 5 - q * (1 + u) = r by linear_combination e] at this

end Arche.Lessons.Next.N1Gaussian.Middles
