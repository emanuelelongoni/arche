import Arche.Lessons.Next.N10Table.Box
import Arche.Lessons.Next.N10Table.SharedBMap

/-!
# Closed paths of the same kind have the same length

Certificate for `geo.table.equal-lengths.proof`. The map `T` and its angle `Φ` come from
`Conics/Poncelet.lean` and `Conics/TangentMap.lean`.
-/

namespace Arche.Lessons.Next.N10Table.EqualLengths
open Arche.Lessons.Conics
open Arche.Lessons.Conics.Focal (Plane ellipse)
open TangentMap Poncelet
open Arche.Lessons.Conics.Reflection (h self_mem)
open SharedB SharedBMap

/-! ### Step 1: the points `P, T P, T² P, …` are the path of a ball -/

/-- A line through `Q` that is its own mirror image is the tangent at `Q` or perpendicular to it. -/
lemma fixed {a b : ℝ} {Q : Plane} (hQ : Q ∈ ellipse a b) {u v w : ℝ} (n : u ^ 2 + v ^ 2 = 1)
    (e : mirror a b Q '' Line u v w = Line u v w) :
    u * (Q 0 / a ^ 2) + v * (Q 1 / b ^ 2) = 0 ∨ Line u v w = Tan (a ^ 2) (b ^ 2) Q := by
  have hk : 0 < κ a b Q := κ_pos hQ
  have sk : σ a b Q u v * κ a b Q = u * (Q 0 / a ^ 2) + v * (Q 1 / b ^ 2) := div_mul_cancel₀ _ hk.ne'
  have mu := mirror_unit hQ u v
  rw [mirror_Line hQ] at e
  obtain ⟨r, -, h0, h1, h2⟩ := Line_eq (by linarith) (by rw [mu]; linarith) e.symm
  rw [h0, h1] at mu
  have r2 : r ^ 2 = 1 ^ 2 := by linear_combination mu + (1 - r ^ 2) * n
  set s := σ a b Q u v
  rcases sq_eq_sq_iff_eq_or_eq_neg.1 r2 with hr | hr
  · left
    rw [hr] at h0 h1
    rw [← sk]
    have : s * κ a b Q = 0 := by
      unfold κ; linear_combination (-(Q 0 / a ^ 2) / 2) * h0 - (Q 1 / b ^ 2) / 2 * h1
    exact this
  · right
    rw [hr] at h0 h1 h2
    have u' : u = s * (Q 0 / a ^ 2) := by linear_combination h0 / 2
    have v' : v = s * (Q 1 / b ^ 2) := by linear_combination h1 / 2
    have w' : w = s := by linear_combination h2 / 2
    have s0 : s ≠ 0 := by
      intro z; rw [u', v', z] at n; norm_num at n
    rw [Box.Tan_eq]
    ext X
    change u * X 0 + v * X 1 = w ↔ Q 0 / a ^ 2 * X 0 + Q 1 / b ^ 2 * X 1 = 1
    rw [w', u', v']
    constructor
    · intro t; apply mul_left_cancel₀ s0; linear_combination t
    · intro t; linear_combination s * t

/-- The tangent at a point of `S` has no point inside `S`, so it is no tangent of `D`. -/
lemma not_touching {a b a' b' : ℝ} (ha : 0 < a) (hb : 0 < b) {Q : Plane} (hQ : Q ∈ ellipse a b)
    (inn : ∀ X : Plane, X 0 ^ 2 / a' ^ 2 + X 1 ^ 2 / b' ^ 2 ≤ 1 → X 0 ^ 2 / a ^ 2 + X 1 ^ 2 / b ^ 2 < 1) :
    ¬ IsTangent (a' ^ 2) (b' ^ 2) (Tan (a ^ 2) (b ^ 2) Q) := by
  rintro ⟨M, hM, e⟩
  have m : M ∈ Tan (a ^ 2) (b ^ 2) Q := by
    rw [e]; change _ = _; rw [← hM]; ring
  have i := inn M hM.le
  by_cases ne : M = Q
  · rw [ne] at i
    have : Q 0 ^ 2 / a ^ 2 + Q 1 ^ 2 / b ^ 2 = 1 := hQ
    linarith
  · have : 1 < M 0 ^ 2 / a ^ 2 + M 1 ^ 2 / b ^ 2 := Reflection.step_one ha hb hQ m ne
    linarith

/-- Two different lines through `Q` are not both perpendicular to the tangent at `Q`. -/
lemma not_both_perp {a b : ℝ} {Q : Plane} (hQ : Q ∈ ellipse a b) {u v w u' v' w' : ℝ}
    (n : u ^ 2 + v ^ 2 = 1) (n' : u' ^ 2 + v' ^ 2 = 1) (m : Q ∈ Line u v w) (m' : Q ∈ Line u' v' w')
    (o : u * (Q 0 / a ^ 2) + v * (Q 1 / b ^ 2) = 0) (o' : u' * (Q 0 / a ^ 2) + v' * (Q 1 / b ^ 2) = 0) :
    Line u v w = Line u' v' w' := by
  have hk : 0 < κ a b Q := κ_pos hQ
  have m : u * Q 0 + v * Q 1 = w := m
  have m' : u' * Q 0 + v' * Q 1 = w' := m'
  have d : u * v' - v * u' = 0 := by
    have : κ a b Q * (u * v' - v * u') = 0 := by
      unfold κ
      linear_combination (Q 0 / a ^ 2 * v' - Q 1 / b ^ 2 * u') * o
        - (Q 0 / a ^ 2 * v - Q 1 / b ^ 2 * u) * o'
    exact (mul_eq_zero.1 this).resolve_left hk.ne'
  set r := u * u' + v * v' with hr
  have h0 : u' = r * u := by rw [hr]; linear_combination (-u') * n - v * d
  have h1 : v' = r * v := by rw [hr]; linear_combination (-v') * n + u * d
  have r0 : r ≠ 0 := by intro z; rw [h0, h1, z] at n'; norm_num at n'
  ext X
  change u * X 0 + v * X 1 = w ↔ u' * X 0 + v' * X 1 = w'
  rw [← m, ← m', h0, h1]
  constructor
  · intro t; linear_combination r * t
  · intro t; apply mul_left_cancel₀ r0; linear_combination t

/-- Step 1. The reflection exchanges the two tangents of `D` through a point of `S`. -/
theorem step_one {a b a' b' : ℝ} (hb : 0 < b) (hab : b < a) (ha' : 0 < a') (hb' : 0 < b')
    (foc : a ^ 2 - b ^ 2 = a' ^ 2 - b' ^ 2)
    (inn : ∀ X : Plane, X 0 ^ 2 / a' ^ 2 + X 1 ^ 2 / b' ^ 2 ≤ 1 → X 0 ^ 2 / a ^ 2 + X 1 ^ 2 / b ^ 2 < 1)
    {P Q R : Plane} (hQ : Q ∈ ellipse a b) (nP : P ≠ Q) (nR : R ≠ Q)
    (t1 : IsTangent (a' ^ 2) (b' ^ 2) (thru Q P)) (t2 : IsTangent (a' ^ 2) (b' ^ 2) (thru Q R))
    (ne : thru Q P ≠ thru Q R) : Bounce a b P Q R := by
  have ha : 0 < a := hb.trans hab
  have hc2 : √(a ^ 2 - b ^ 2) ^ 2 = a ^ 2 - b ^ 2 := Real.sq_sqrt (by nlinarith)
  have out : 1 < Q 0 ^ 2 / a' ^ 2 + Q 1 ^ 2 / b' ^ 2 := by
    by_contra! H
    have := inn Q H
    have e : Q 0 ^ 2 / a ^ 2 + Q 1 ^ 2 / b ^ 2 = 1 := hQ
    linarith
  have two := Box.the_two ha' hb' out ne t1 t2 (left_mem _ _) (left_mem _ _)
  obtain ⟨u, v, w, n, e⟩ := exists_unit nP
  obtain ⟨u', v', w', n', e'⟩ := exists_unit nR
  -- the mirror image of a tangent of `D` through `Q` is a tangent of `D` through `Q`
  have keep {u v w : ℝ} (n : u ^ 2 + v ^ 2 = 1) (m : Q ∈ Line u v w)
      (t : IsTangent (a' ^ 2) (b' ^ 2) (Line u v w)) :
      mirror a b Q '' Line u v w = thru Q P ∨ mirror a b Q '' Line u v w = thru Q R := by
    refine (two _).1 ⟨?_, by rwa [mem_mirror hQ, mirror_self hQ]⟩
    have n1 := (mirror_unit hQ u v).trans n
    have k1 := Caustic.step_two hb hab.le (Real.sqrt_nonneg _) hc2 hQ n n1 m (mirror_Line hQ u v w)
    rw [mirror_Line hQ, Caustic.confocal_iff ha' hb' (hc2.trans foc) n1, k1]
    exact (Caustic.confocal_iff ha' hb' (hc2.trans foc) n).1 t
  have m1 : Q ∈ Line u v w := e ▸ left_mem Q P
  have m2 : Q ∈ Line u' v' w' := e' ▸ left_mem Q R
  have k1 := keep n m1 (e ▸ t1)
  have k2 := keep n' m2 (e' ▸ t2)
  unfold Bounce
  rw [thru_comm P Q, e]
  refine (k1.resolve_left fun f1 => ?_).symm
  -- otherwise both lines stay in place
  have f2 : mirror a b Q '' Line u' v' w' = thru Q R := by
    refine k2.resolve_left fun f => ne ?_
    rw [e', ← mirror_image_invol hQ (Line u' v' w'), f, e, f1, e]
  rw [e] at f1
  rw [e'] at f2
  rcases fixed hQ n f1 with p1 | p1
  · rcases fixed hQ n' f2 with p2 | p2
    · exact ne (by rw [e, e']; exact not_both_perp hQ n n' m1 m2 p1 p2)
    · exact not_touching ha hb hQ inn (by rw [← p2, ← e']; exact t2)
  · exact not_touching ha hb hQ inn (by rw [← p1, ← e]; exact t1)

/-! ### Step 2: `T` is differentiable -/

/-- The map `Φ` of the unit circle is differentiable. -/
theorem step_two {E : Ellipse} (hD : E.D ⊆ {X | X.1 ^ 2 + X.2 ^ 2 < 1}) : Differentiable ℝ (Φ E) := by
  have mono := strictMono_α hD
  have bij := bijective_α hD
  have right : Function.RightInverse (Function.invFun (α E)) (α E) :=
    Function.rightInverse_invFun bij.surjective
  have cont : Continuous (Function.invFun (α E)) := by
    have : Function.invFun (α E) = (mono.orderIsoOfSurjective _ bij.surjective).symm := by
      funext x
      apply mono.injective
      rw [right x]
      exact ((mono.orderIsoOfSurjective _ bij.surjective).apply_symm_apply x).symm
    rw [this]; exact OrderIso.continuous _
  intro θ
  have pos := deriv_α_pos hD (Function.invFun (α E) θ)
  have h1 := (hasDerivAt_α hD (Function.invFun (α E) θ)).differentiableAt.hasDerivAt
  have h2 := HasDerivAt.of_local_left_inverse cont.continuousAt h1 pos.ne'
    (Filter.Eventually.of_forall right)
  exact ((hasDerivAt_β hD _).comp θ h2).differentiableAt

/-! ### Step 3: the derivative of the length -/

/-- The unit vectors before and after a bounce differ by a multiple of the normal vector. -/
theorem unit_vectors {a b : ℝ} (ha : 0 < a) (hb : 0 < b) {P Q R : Plane} (hP : P ∈ ellipse a b)
    (hQ : Q ∈ ellipse a b) (hR : R ∈ ellipse a b) (nP : P ≠ Q) (nR : R ≠ Q) (hB : Bounce a b P Q R) :
    ∃ m : ℝ, (Q 0 - P 0) / dist Q P - (R 0 - Q 0) / dist R Q = m * (Q 0 / a ^ 2) ∧
      (Q 1 - P 1) / dist Q P - (R 1 - Q 1) / dist R Q = m * (Q 1 / b ^ 2) := by
  have hk : 0 < κ a b Q := κ_pos hQ
  have eQ : h a b Q Q = 1 := self_mem hQ
  obtain ⟨r, r0, e0, e1⟩ := bounce_dir ha hb hP hQ hR nP nR hB
  set t := (1 - h a b Q P) / κ a b Q with ht
  have tk : t * κ a b Q = 1 - h a b Q P := div_mul_cancel₀ _ hk.ne'
  have d0 : 0 < dist Q P := dist_pos.2 nP.symm
  have len : dist R Q = r * dist Q P := by
    rw [← sq_eq_sq₀ dist_nonneg (by positivity), mul_pow, dist_sq2, dist_sq2, e0, e1]
    unfold κ h at tk; unfold h at eQ
    linear_combination 4 * r ^ 2 * t * (tk - eQ)
  refine ⟨2 * t / dist Q P, ?_, ?_⟩
  · rw [len, e0]; field_simp; ring
  · rw [len, e1]; field_simp; ring

/-- geo.table.equal-lengths.proof. `S` has the half axes `a > b` and `D` has the half axes `a'`, `b'`; the
foci are the same because `a² - b² = a'² - b'²`. The hypothesis `n ≥ 3` is not needed. -/
theorem equal_lengths {a b a' b' : ℝ} (hb : 0 < b) (hab : b < a) (ha' : 0 < a') (hb' : 0 < b')
    (foc : a ^ 2 - b ^ 2 = a' ^ 2 - b' ^ 2) :
    let S := std (a ^ 2) (b ^ 2) (by nlinarith) (by positivity)
    let D := std (a' ^ 2) (b' ^ 2) (by positivity) (by positivity)
    D.D ⊆ S.inside → ∀ T, IsTangentMap S D T →
      (∀ P, IsPath a b fun i => toP (T^[i] P)) ∧
      ∀ n : ℕ, (∀ P, T^[n] P = P) → ∀ P Q,
        ∑ i ∈ Finset.range n, dist (toP (T^[i + 1] P)) (toP (T^[i] P)) =
          ∑ i ∈ Finset.range n, dist (toP (T^[i + 1] Q)) (toP (T^[i] Q)) := by
  intro S D inside T hT
  have ha : 0 < a := hb.trans hab
  have el (X : S.curve) : toP X ∈ ellipse a b := (mem_curve_std _ _ X.1).1 X.2
  have inn : ∀ X : Plane, X 0 ^ 2 / a' ^ 2 + X 1 ^ 2 / b' ^ 2 ≤ 1 →
      X 0 ^ 2 / a ^ 2 + X 1 ^ 2 / b ^ 2 < 1 := fun X hX =>
    (mem_inside_std (by positivity) (by positivity) (X 0, X 1)).1
      (inside ((mem_D_std (by positivity) (by positivity) (X 0, X 1)).2 hX))
  have ne (X) : toP (T X) ≠ toP X := fun e => T_ne hT X (toP_inj e)
  have path (P) : IsPath a b fun i => toP (T^[i] P) := by
    refine ⟨fun i => el _, fun i => ?_, fun i => ?_⟩
    · simpa only [Function.iterate_succ_apply'] using ne (T^[i] P)
    · change Bounce a b (toP (T^[i] P)) (toP (T^[i + 1] P)) (toP (T^[i + 1 + 1] P))
      rw [Function.iterate_succ_apply' T (i + 1), Function.iterate_succ_apply' T i]
      set X := T^[i] P
      refine step_one hb hab ha' hb' foc inn (el _) (ne X).symm (ne _) ?_ ?_ fun e => ?_
      · exact (touches_std (by positivity) (by positivity) (T_ne hT X).symm).1
          (touches_comm.1 (hT X).2.1)
      · exact (touches_std (by positivity) (by positivity) (T_ne hT (T X))).1 (hT (T X)).2.1
      · refine TT_ne hT X (Subtype.ext (toP_inj (second_unique ha hb (el (T X)) (el X) (el _)
          (ne X).symm (ne _) ?_)))
        rw [e]; exact right_mem _ _
  refine ⟨path, fun n hn => ?_⟩
  -- the affine map from the unit circle to `S`
  let F : Aff := ⟨a, 0, b, 0, 0, ha, hb⟩
  have hF (Y : ℝ × ℝ) : S.q (F.map Y) = Y.1 ^ 2 + Y.2 ^ 2 - 1 := by
    rw [q_std]; simp only [Aff.map, F]; field_simp; ring
  let p (θ : ℝ) : S.curve := ⟨F.map (e θ), (mem_curve hF _).2 (by simp [e])⟩
  set f := Φ (F.pull D) with hf
  have df : Differentiable ℝ f := step_two (pull_sub hF inside)
  have next (θ) : T (p θ) = p (f θ) := Subtype.ext
    ((Poncelet.step_one hF inside θ _).1 ⟨(T (p θ)).2, T_ne hT (p θ), (hT (p θ)).2⟩)
  have iter (i : ℕ) (θ) : T^[i] (p θ) = p (f^[i] θ) := by
    induction i generalizing θ with
    | zero => rfl
    | succ i ih => rw [Function.iterate_succ_apply, Function.iterate_succ_apply, next, ih]
  have dfi (i : ℕ) : Differentiable ℝ (f^[i]) := df.iterate i
  -- the coordinates of the points `P_i θ`
  let x (i : ℕ) (θ : ℝ) : ℝ := (T^[i] (p θ)).1.1
  let y (i : ℕ) (θ : ℝ) : ℝ := (T^[i] (p θ)).1.2
  have xe (i) : x i = fun θ => a * Real.cos (f^[i] θ) := by
    funext θ; change (T^[i] (p θ)).1.1 = _; rw [iter]
    change a * Real.cos _ + 0 * Real.sin _ + 0 = _; ring
  have ye (i) : y i = fun θ => b * Real.sin (f^[i] θ) := by
    funext θ; change (T^[i] (p θ)).1.2 = _; rw [iter]
    change b * Real.sin _ + 0 = _; ring
  have dx (i θ) : HasDerivAt (x i) (deriv (x i) θ) θ := by
    refine DifferentiableAt.hasDerivAt ?_
    rw [xe]; exact ((dfi i θ).cos).const_mul a
  have dy (i θ) : HasDerivAt (y i) (deriv (y i) θ) θ := by
    refine DifferentiableAt.hasDerivAt ?_
    rw [ye]; exact ((dfi i θ).sin).const_mul b
  -- `P_i'` is a vector along the tangent
  have along (i θ) : deriv (x i) θ * (x i θ / a ^ 2) + deriv (y i) θ * (y i θ / b ^ 2) = 0 := by
    have h1 : HasDerivAt (x i) (a * (-Real.sin (f^[i] θ) * deriv (f^[i]) θ)) θ := by
      rw [xe]; exact ((dfi i θ).hasDerivAt.cos).const_mul a
    have h2 : HasDerivAt (y i) (b * (Real.cos (f^[i] θ) * deriv (f^[i]) θ)) θ := by
      rw [ye]; exact ((dfi i θ).hasDerivAt.sin).const_mul b
    rw [h1.deriv, h2.deriv, xe, ye]; field_simp; ring
  let l (i : ℕ) (θ : ℝ) : ℝ := dist (toP (T^[i + 1] (p θ))) (toP (T^[i] (p θ)))
  have l0 (i θ) : 0 < l i θ := dist_pos.2 ((path (p θ)).ne i)
  have l2 (i θ) : l i θ ^ 2 = (x (i + 1) θ - x i θ) ^ 2 + (y (i + 1) θ - y i θ) ^ 2 := dist_sq2 _ _
  -- the unit vectors `u_i`
  let U (i : ℕ) (θ : ℝ) : ℝ := (x (i + 1) θ - x i θ) / l i θ
  let V (i : ℕ) (θ : ℝ) : ℝ := (y (i + 1) θ - y i θ) / l i θ
  have dl (i θ) : HasDerivAt (l i) ((deriv (x (i + 1)) θ - deriv (x i) θ) * U i θ
      + (deriv (y (i + 1)) θ - deriv (y i) θ) * V i θ) θ := by
    have le : l i = fun θ => √((x (i + 1) θ - x i θ) ^ 2 + (y (i + 1) θ - y i θ) ^ 2) := by
      funext θ; rw [← l2, Real.sqrt_sq (l0 i θ).le]
    have h1 := (((dx (i + 1) θ).sub (dx i θ)).pow 2).add (((dy (i + 1) θ).sub (dy i θ)).pow 2)
    have h2 := h1.sqrt (by
      change (x (i + 1) θ - x i θ) ^ 2 + (y (i + 1) θ - y i θ) ^ 2 ≠ 0
      rw [← l2]; exact (pow_pos (l0 i θ) 2).ne')
    rw [le]
    convert h2 using 1
    change _ = _ / (2 * √((x (i + 1) θ - x i θ) ^ 2 + (y (i + 1) θ - y i θ) ^ 2))
    rw [← l2, Real.sqrt_sq (l0 i θ).le]
    have := (l0 i θ).ne'
    simp only [U, V, Pi.sub_apply]
    field_simp
    push_cast; ring
  -- by the first step `u_i - u_{i+1}` is perpendicular to the tangent at `P_{i+1}`
  have perp (i θ) : deriv (x (i + 1)) θ * (U i θ - U (i + 1) θ)
      + deriv (y (i + 1)) θ * (V i θ - V (i + 1) θ) = 0 := by
    have pa := path (p θ)
    obtain ⟨m, h0, h1⟩ := unit_vectors ha hb (pa.on i) (pa.on (i + 1)) (pa.on (i + 2))
      (pa.ne i).symm (pa.ne (i + 1)) (pa.bounce i)
    have h0 : U i θ - U (i + 1) θ = m * (x (i + 1) θ / a ^ 2) := h0
    have h1 : V i θ - V (i + 1) θ = m * (y (i + 1) θ / b ^ 2) := h1
    rw [h0, h1]; linear_combination m * along (i + 1) θ
  -- the indices modulo `n`
  have xn : x n = x 0 := by funext θ; simp only [x, hn]; rfl
  have yn : y n = y 0 := by funext θ; simp only [y, hn]; rfl
  have Tn (X) : T^[n + 1] X = T^[0 + 1] X := by
    rw [Function.iterate_succ_apply', hn]; rfl
  have Un : U n = U 0 := by
    funext θ; simp only [U, x, l, Tn, hn]; rfl
  have Vn : V n = V 0 := by
    funext θ; simp only [V, y, l, Tn, hn]; rfl
  have zero (θ) : HasDerivAt (fun θ => ∑ i ∈ Finset.range n, l i θ) 0 θ := by
    have := HasDerivAt.fun_sum (u := Finset.range n) fun i _ => dl i θ
    convert this using 1
    -- collect the terms with `P_i'`
    let A (i : ℕ) : ℝ := deriv (x i) θ * U i θ + deriv (y i) θ * V i θ
    have term (i) : (deriv (x (i + 1)) θ - deriv (x i) θ) * U i θ
        + (deriv (y (i + 1)) θ - deriv (y i) θ) * V i θ = A (i + 1) - A i := by
      simp only [A]; linear_combination perp i θ
    rw [Finset.sum_congr rfl fun i _ => term i, Finset.sum_range_sub]
    simp only [A, xn, yn, Un, Vn, sub_self]
  intro P Q
  obtain ⟨θ, hθ⟩ := exists_param hF P.2
  obtain ⟨η, hη⟩ := exists_param hF Q.2
  have eP : P = p θ := Subtype.ext hθ
  have eQ : Q = p η := Subtype.ext hη
  rw [eP, eQ]
  exact is_const_of_deriv_eq_zero (fun θ => (zero θ).differentiableAt) (fun θ => (zero θ).deriv) θ η

end Arche.Lessons.Next.N10Table.EqualLengths
