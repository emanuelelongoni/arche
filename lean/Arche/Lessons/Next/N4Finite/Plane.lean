import Arche.Lessons.TruthInStructures.Colouring
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Tactic

/-!
# Colouring the plane when distance one is forbidden

The plane is `ℂ` with its Euclidean distance; the point `(x, y)` is `x + y i`, and the rotation by
the angle `θ` about `A` sends `A + z` to `A + exp (i θ) z`.
-/

namespace Arche.Lessons.Next.N4Finite.Plane

open Complex

/-- The points of `S` can be coloured with `k` colours so that two points at distance `1` never have
the same colour. -/
def Colourable (S : Set ℂ) (k : ℕ) : Prop :=
  ∃ f : S → Fin k, ∀ x y : S, dist x.1 y.1 = 1 → f x ≠ f y

/-- The figure: seven different points `A, B, C, D, B', C', D'` with the eleven distances `1`. -/
structure Seven (A B C D B' C' D' : ℂ) : Prop where
  different : [A, B, C, D, B', C', D'].Nodup
  AB : dist A B = 1
  AC : dist A C = 1
  BC : dist B C = 1
  BD : dist B D = 1
  CD : dist C D = 1
  AB' : dist A B' = 1
  AC' : dist A C' = 1
  BC' : dist B' C' = 1
  BD' : dist B' D' = 1
  CD' : dist C' D' = 1
  DD' : dist D D' = 1

/-- `AD = √3`. -/
theorem diagonal {u v : ℂ} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (huv : ‖u - v‖ = 1) :
    ‖u + v‖ = √3 := by
  have := parallelogram_law_with_norm ℝ u v
  rw [hu, hv, huv] at this
  rw [eq_comm, Real.sqrt_eq_iff_mul_self_eq (by norm_num) (norm_nonneg _)]
  linarith

/-- For a rotation by the angle `θ` the distance of `D` and its image is `2 √3 sin (θ / 2)`. -/
theorem rotation_distance (z : ℂ) (hz : ‖z‖ = √3) {θ : ℝ} (h0 : 0 ≤ θ) (h1 : θ ≤ Real.pi) :
    ‖exp (I * θ) * z - z‖ = 2 * √3 * Real.sin (θ / 2) := by
  have e : exp (I * θ) * z - z = (exp (I * θ) - 1) * z := by ring
  have hs : 0 ≤ Real.sin (θ / 2) :=
    Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
  rw [e, norm_mul, hz, norm_exp_I_mul_ofReal_sub_one, Real.norm_of_nonneg (by positivity)]
  ring

/-- The distance takes all values from `0` to `2 √3`. -/
theorem rotation_values {r : ℝ} (h0 : 0 ≤ r) (h1 : r ≤ 2 * √3) :
    ∃ θ : ℝ, 0 ≤ θ ∧ θ ≤ Real.pi ∧ 2 * √3 * Real.sin (θ / 2) = r := by
  have cont : ContinuousOn (fun θ : ℝ => 2 * √3 * Real.sin (θ / 2)) (Set.Icc 0 Real.pi) := by
    fun_prop
  obtain ⟨θ, hθ, e⟩ := intermediate_value_Icc Real.pi_pos.le cont
    (show r ∈ Set.Icc _ _ by simpa using ⟨h0, h1⟩)
  exact ⟨θ, hθ.1, hθ.2, e⟩

/-- The seven points, for every start `A` and all `u`, `v` of length `1` with `|u - v| = 1`. -/
theorem seven_points (A : ℂ) {u v : ℂ} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (huv : ‖u - v‖ = 1) :
    dist A (A + u + v) = √3 ∧ ∃ θ : ℝ, Seven A (A + u) (A + v) (A + u + v)
      (A + exp (I * θ) * u) (A + exp (I * θ) * v) (A + exp (I * θ) * (u + v)) := by
  have h3 := diagonal hu hv huv
  have big : 1 < √3 := by rw [Real.lt_sqrt] <;> norm_num
  refine ⟨by rw [dist_eq, ← h3, ← norm_neg]; ring_nf, ?_⟩
  obtain ⟨θ, h0, h1, hθ⟩ := rotation_values (r := 1) zero_le_one (by linarith)
  have hD := (rotation_distance (u + v) h3 h0 h1).trans hθ
  have hw : ‖exp (I * θ)‖ = 1 := by rw [mul_comm]; exact norm_exp_ofReal_mul_I θ
  refine ⟨θ, ?_⟩
  generalize exp (I * θ) = w at hD hw ⊢
  -- The rotation moves points at distance `1` from `A` by less than `1`, but it moves them.
  have hw1 : ‖w - 1‖ * √3 = 1 := by rw [← h3, ← norm_mul, ← hD]; ring_nf
  have small : ‖w - 1‖ < 1 := by nlinarith [norm_nonneg (w - 1)]
  have pos : 0 < ‖w - 1‖ := by
    rcases (norm_nonneg (w - 1)).eq_or_lt with h | h
    · rw [← h] at hw1; norm_num at hw1
    · exact h
  have hwu : ‖w * u‖ = 1 := by rw [norm_mul, hw, hu, one_mul]
  have hwv : ‖w * v‖ = 1 := by rw [norm_mul, hw, hv, one_mul]
  have hws : ‖w * (u + v)‖ = √3 := by rw [norm_mul, hw, h3, one_mul]
  have mu : ‖w * u - u‖ = ‖w - 1‖ := by
    rw [show w * u - u = (w - 1) * u by ring, norm_mul, hu, mul_one]
  have mv : ‖w * v - v‖ = ‖w - 1‖ := by
    rw [show w * v - v = (w - 1) * v by ring, norm_mul, hv, mul_one]
  have hvu : ‖v - u‖ = 1 := by rw [norm_sub_rev, huv]
  have hwuv : ‖w * u - w * v‖ = 1 := by rw [← mul_sub, norm_mul, hw, huv, one_mul]
  constructor
  · have ne {x y : ℂ} (h : ‖x‖ ≠ ‖y‖) : x ≠ y := fun e => h (e ▸ rfl)
    have ne' {x y : ℂ} (h : ‖x - y‖ ≠ 0) : x ≠ y := fun e => h (by simp [e])
    have a1 : u ≠ v := ne' (by rw [huv]; norm_num)
    have a2 : u ≠ w * u := (ne' (by rw [mu]; exact pos.ne')).symm
    have a3 : v ≠ w * v := (ne' (by rw [mv]; exact pos.ne')).symm
    have a4 : u ≠ w * v := fun e => by rw [← e, huv] at mv; exact small.ne mv.symm
    have a5 : v ≠ w * u := fun e => by rw [← e, hvu] at mu; exact small.ne mu.symm
    have a6 : w * u ≠ w * v := ne' (by rw [hwuv]; norm_num)
    have a7 : u + v ≠ w * (u + v) := (ne' (by rw [hD]; norm_num)).symm
    have z1 {x : ℂ} (h : ‖x‖ = 1) : (0 : ℂ) ≠ x := ne (by rw [h]; norm_num)
    have z3 {x : ℂ} (h : ‖x‖ = √3) : (0 : ℂ) ≠ x := ne (by rw [h, norm_zero]; linarith)
    have l {x y : ℂ} (hx : ‖x‖ = 1) (hy : ‖y‖ = √3) : x ≠ y := ne (by rw [hx, hy]; exact big.ne)
    have base : [0, u, v, u + v, w * u, w * v, w * (u + v)].Nodup := by
      simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
        not_false_eq_true, List.nodup_nil, and_true]
      exact ⟨⟨z1 hu, z1 hv, z3 h3, z1 hwu, z1 hwv, z3 hws⟩, ⟨a1, l hu h3, a2, a4, l hu hws⟩,
        ⟨l hv h3, a5, a3, l hv hws⟩, ⟨(l hwu h3).symm, (l hwv h3).symm, a7⟩,
        ⟨a6, l hwu hws⟩, l hwv hws⟩
    have := base.map (add_right_injective A)
    simpa [add_assoc] using this
  all_goals rw [dist_eq]
  · rw [show A - (A + u) = -u by ring, norm_neg, hu]
  · rw [show A - (A + v) = -v by ring, norm_neg, hv]
  · rw [show A + u - (A + v) = u - v by ring, huv]
  · rw [show A + u - (A + u + v) = -v by ring, norm_neg, hv]
  · rw [show A + v - (A + u + v) = -u by ring, norm_neg, hu]
  · rw [show A - (A + w * u) = -(w * u) by ring, norm_neg, hwu]
  · rw [show A - (A + w * v) = -(w * v) by ring, norm_neg, hwv]
  · rw [show A + w * u - (A + w * v) = w * u - w * v by ring, hwuv]
  · rw [show A + w * u - (A + w * (u + v)) = -(w * v) by ring, norm_neg, hwv]
  · rw [show A + w * v - (A + w * (u + v)) = -(w * u) by ring, norm_neg, hwu]
  · rw [show A + u + v - (A + w * (u + v)) = -(w * (u + v) - (u + v)) by ring, norm_neg, hD]

/-- With three colours, `A, B, C` have different colours, and so have `B, C, D`: `D` has the colour
of `A`. -/
theorem same_colour (a b c d : Fin 3) (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c) (bd : b ≠ d)
    (cd : c ≠ d) : d = a := by
  omega

/-- Three colours are not enough for the seven points. -/
theorem not_three {A B C D B' C' D' : ℂ} (h : Seven A B C D B' C' D') :
    ¬ Colourable {A, B, C, D, B', C', D'} 3 := by
  rintro ⟨f, hf⟩
  have hD := same_colour (f ⟨A, by simp⟩) (f ⟨B, by simp⟩) (f ⟨C, by simp⟩) (f ⟨D, by simp⟩)
    (hf _ _ h.AB) (hf _ _ h.AC) (hf _ _ h.BC) (hf _ _ h.BD) (hf _ _ h.CD)
  have hD' := same_colour (f ⟨A, by simp⟩) (f ⟨B', by simp⟩) (f ⟨C', by simp⟩) (f ⟨D', by simp⟩)
    (hf _ _ h.AB') (hf _ _ h.AC') (hf _ _ h.BC') (hf _ _ h.BD') (hf _ _ h.CD')
  exact hf _ _ h.DD' (hD.trans hD'.symm)

/-- The number of the strip of width `3/5` that contains `x`. -/
noncomputable def strip (x : ℝ) : ℤ := ⌊x / (3 / 5)⌋

theorem strip_spec (x : ℝ) : 3 / 5 * (strip x : ℝ) ≤ x ∧ x < 3 / 5 * ((strip x : ℝ) + 1) := by
  have h1 := Int.floor_le (x / (3 / 5))
  have h2 := Int.lt_floor_add_one (x / (3 / 5))
  rw [le_div_iff₀ (by norm_num)] at h1
  rw [div_lt_iff₀ (by norm_num)] at h2
  unfold strip
  constructor <;> linarith

/-- Two numbers whose strips have different numbers with the same remainder modulo `3` differ by
more than `2 · 3/5 > 1`. -/
theorem far {x y : ℝ} (hne : strip x ≠ strip y) (hmod : strip x % 3 = strip y % 3) :
    1 < |x - y| := by
  obtain ⟨hx, hx'⟩ := strip_spec x
  obtain ⟨hy, hy'⟩ := strip_spec y
  have : strip x + 3 ≤ strip y ∨ strip y + 3 ≤ strip x := by omega
  rcases this with h | h
  · have h' : (strip x : ℝ) + 3 ≤ strip y := by exact_mod_cast h
    rw [abs_sub_comm]
    exact lt_of_lt_of_le (by linarith) (le_abs_self _)
  · have h' : (strip y : ℝ) + 3 ≤ strip x := by exact_mod_cast h
    exact lt_of_lt_of_le (by linarith) (le_abs_self _)

/-- Two points of one square have a distance of at most `3/5 · √2 < 1`. -/
theorem near {p q : ℂ} (hx : strip p.re = strip q.re) (hy : strip p.im = strip q.im) :
    dist p q ≤ 3 / 5 * √2 ∧ 3 / 5 * √2 < 1 := by
  obtain ⟨a1, a2⟩ := strip_spec p.re
  obtain ⟨b1, b2⟩ := strip_spec q.re
  obtain ⟨c1, c2⟩ := strip_spec p.im
  obtain ⟨d1, d2⟩ := strip_spec q.im
  rw [hx] at a1 a2
  rw [hy] at c1 c2
  have h2 : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  constructor
  · rw [dist_eq_re_im, Real.sqrt_le_left (by positivity)]
    have e1 : (p.re - q.re) ^ 2 ≤ (3 / 5) ^ 2 := sq_le_sq' (by linarith) (by linarith)
    have e2 : (p.im - q.im) ^ 2 ≤ (3 / 5) ^ 2 := sq_le_sq' (by linarith) (by linarith)
    rw [mul_pow, h2]
    linarith
  · nlinarith [Real.sqrt_nonneg 2]

/-- The colour of the squares: the remainders of the two numbers. -/
noncomputable def colour (p : ℂ) : ZMod 3 × ZMod 3 := (strip p.re, strip p.im)

/-- Points at distance `1` have different colours. -/
theorem colour_ne {p q : ℂ} (h : dist p q = 1) : colour p ≠ colour q := by
  intro e
  have m1 : strip p.re % 3 = strip q.re % 3 :=
    (ZMod.intCast_eq_intCast_iff' _ _ 3).mp (congrArg Prod.fst e)
  have m2 : strip p.im % 3 = strip q.im % 3 :=
    (ZMod.intCast_eq_intCast_iff' _ _ 3).mp (congrArg Prod.snd e)
  by_cases hx : strip p.re = strip q.re
  · by_cases hy : strip p.im = strip q.im
    · obtain ⟨h1, h2⟩ := near hx hy
      linarith
    · have h1 := far hy m2
      have h2 := abs_im_le_norm (p - q)
      rw [sub_im, ← dist_eq, h] at h2
      linarith
  · have h1 := far hx m1
    have h2 := abs_re_le_norm (p - q)
    rw [sub_re, ← dist_eq, h] at h2
    linarith

/-- Nine colours are enough. -/
theorem nine : Colourable Set.univ 9 := by
  have e : ZMod 3 × ZMod 3 ≃ Fin 9 := finProdFinEquiv (m := 3) (n := 3)
  exact ⟨fun p => e (colour p.1), fun x y h he => colour_ne h (e.injective he)⟩

/-- Finite sets decide: the graph of all points of the plane, joined at distance `1`. -/
theorem finite_sets (k : ℕ) (h : ∀ S : Finset ℂ, Colourable S k) : Colourable Set.univ k := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · -- With no colour not even one point can be coloured.
    obtain ⟨f, -⟩ := h {0}
    exact (f ⟨0, by simp⟩).elim0
  · obtain ⟨f, hf⟩ := TruthInStructures.Colouring.logical (fun x y : ℂ => dist x y = 1) hk h
    exact ⟨fun x => f x.1, fun x y => hf x.1 y.1⟩

/-- `top.finite.eg-plane-colouring`.
(1) From every point `A` and all vectors `u`, `v` of length `1` with a difference of length `1` a
rotation gives seven different points with eleven distances `1`, and these points cannot be coloured
with three colours. Such `u`, `v` exist.
(2) The colouring by squares of side `3/5` is proper, so nine colours are enough.
(3) If every finite set of points can be coloured with `k` colours, so can the plane. So if `k`
colours are too few for the plane, they are too few for some finite set.
(4) For `k = 3` there is such a set with seven points. -/
theorem plane_colouring :
    ((∃ u v : ℂ, ‖u‖ = 1 ∧ ‖v‖ = 1 ∧ ‖u - v‖ = 1) ∧
      ∀ A u v : ℂ, ‖u‖ = 1 → ‖v‖ = 1 → ‖u - v‖ = 1 →
        dist A (A + u + v) = √3 ∧ ∃ θ : ℝ,
          let w := exp (I * θ)
          Seven A (A + u) (A + v) (A + u + v) (A + w * u) (A + w * v) (A + w * (u + v)) ∧
          ¬ Colourable {A, A + u, A + v, A + u + v, A + w * u, A + w * v, A + w * (u + v)} 3) ∧
    ((∀ p q : ℂ, dist p q = 1 → colour p ≠ colour q) ∧ Colourable Set.univ 9) ∧
    (∀ k : ℕ, ((∀ S : Finset ℂ, Colourable S k) → Colourable Set.univ k) ∧
      (¬ Colourable Set.univ k → ∃ S : Finset ℂ, ¬ Colourable S k)) ∧
    (¬ Colourable Set.univ 3 ∧ ∃ S : Finset ℂ, S.card = 7 ∧ ¬ Colourable S 3) := by
  classical
  have start : ∃ u v : ℂ, ‖u‖ = 1 ∧ ‖v‖ = 1 ∧ ‖u - v‖ = 1 := by
    have h3 : √3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    have n (z : ℂ) (h : z.re ^ 2 + z.im ^ 2 = 1) : ‖z‖ = 1 := by
      rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, Complex.sq_norm, normSq_apply]
      linarith
    refine ⟨1, ⟨1 / 2, √3 / 2⟩, by simp, n _ ?_, n _ ?_⟩
    · simp only [div_pow, h3]; norm_num
    · simp only [sub_re, sub_im, one_re, one_im, zero_sub, neg_sq, div_pow, h3]; norm_num
  have seven : ∃ S : Finset ℂ, S.card = 7 ∧ ¬ Colourable S 3 := by
    obtain ⟨u, v, hu, hv, huv⟩ := start
    obtain ⟨-, θ, h⟩ := seven_points 0 hu hv huv
    exact ⟨_, List.toFinset_card_of_nodup h.different, by simpa using not_three h⟩
  refine ⟨⟨start, fun A u v hu hv huv => ?_⟩, ⟨fun _ _ => colour_ne, nine⟩,
    fun k => ⟨finite_sets k, fun h => ?_⟩, ?_, seven⟩
  · obtain ⟨h, θ, hθ⟩ := seven_points A hu hv huv
    exact ⟨h, θ, hθ, not_three hθ⟩
  · by_contra hno
    push Not at hno
    exact h (finite_sets k hno)
  · rintro ⟨f, hf⟩
    obtain ⟨S, -, hS⟩ := seven
    exact hS ⟨fun x => f ⟨x.1, trivial⟩, fun x y => hf ⟨x.1, trivial⟩ ⟨y.1, trivial⟩⟩

end Arche.Lessons.Next.N4Finite.Plane
