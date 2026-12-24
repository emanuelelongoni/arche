import Arche.Lessons.EntirePaths.ResiduePaths

open Set Filter Metric Complex MeasureTheory
open scoped Topology Real
noncomputable section
namespace Arche.Lessons.EntirePaths.Wedge
open ResiduePaths

/-- Three pieces, on `[0,1]`, `[1,2]` and `[2,3]`. -/
def glue (p q r : ℝ → ℂ) (t : ℝ) : ℂ := if t ≤ 1 then p t else if t ≤ 2 then q t else r t

section
variable {p q r : ℝ → ℂ}

lemma first {t : ℝ} (h : t ≤ 1) : glue p q r t = p t := ite_eq_left h

lemma second (pq : p 1 = q 1) {t : ℝ} (h : 1 ≤ t) (k : t ≤ 2) : glue p q r t = q t := by
  rcases h.eq_or_lt with rfl | h
  · rw [first le_rfl, pq]
  · rw [glue, ite_eq_right h.not_ge, ite_eq_left k]

lemma third (qr : q 2 = r 2) {t : ℝ} (h : 2 ≤ t) : glue p q r t = r t := by
  rcases h.eq_or_lt with rfl | h
  · rw [glue, ite_eq_right (by norm_num), ite_eq_left le_rfl, qr]
  · rw [glue, ite_eq_right (by linarith), ite_eq_right h.not_ge]

lemma closed (dp : ContDiff ℝ 1 p) (dq : ContDiff ℝ 1 q) (dr : ContDiff ℝ 1 r)
    (pq : p 1 = q 1) (qr : q 2 = r 2) (rp : p 0 = r 3) : Closed (glue p q r) 0 3 where
  cont := by
    refine Continuous.continuousOn (Continuous.if_le dp.continuous
      (Continuous.if_le dq.continuous dr.continuous continuous_id continuous_const ?_)
      continuous_id continuous_const ?_)
    · rintro t rfl; exact qr
    · rintro t rfl; simp [pq]
  ends := by rw [first zero_le_one, third qr (by norm_num), rp]
  pieces := by
    refine ⟨3, fun i => i, Nat.mono_cast, by simp, by simp, fun i hi => ?_⟩
    interval_cases i
    · exact dp.contDiffOn.congr fun t ht => first (by simpa using ht.2)
    · exact dq.contDiffOn.congr fun t ht => second pq (by simpa using ht.1)
        (by have := ht.2; norm_num at this; exact this)
    · exact dr.contDiffOn.congr fun t ht => third qr (by simpa using ht.1)

lemma image (pq : p 1 = q 1) (qr : q 2 = r 2) {S : Set ℂ} (hp : ∀ t ∈ Icc (0:ℝ) 1, p t ∈ S)
    (hq : ∀ t ∈ Icc (1:ℝ) 2, q t ∈ S) (hr : ∀ t ∈ Icc (2:ℝ) 3, r t ∈ S) :
    trace (glue p q r) 0 3 ⊆ S := by
  rintro _ ⟨t, ht, rfl⟩
  rcases le_total t 1 with h | h
  · rw [first h]; exact hp t ⟨ht.1, h⟩
  rcases le_total t 2 with k | k
  · rw [second pq h k]; exact hq t ⟨h, k⟩
  · rw [third qr k]; exact hr t ⟨k, ht.2⟩

lemma pieceInt {f : ℂ → ℂ} {g h : ℝ → ℂ} {u v : ℝ} (uv : u ≤ v)
    (e : ∀ t ∈ Icc u v, g t = h t) : along f g u v = along f h u v := by
  refine intervalIntegral.integral_congr_uIoo fun t ht => ?_
  rw [uIoo_of_le uv] at ht
  have : g =ᶠ[𝓝 t] h := by
    filter_upwards [Icc_mem_nhds ht.1 ht.2] with s hs using e s hs
  simp only [this.eq_of_nhds, this.deriv_eq]

lemma sum (dp : ContDiff ℝ 1 p) (dq : ContDiff ℝ 1 q) (dr : ContDiff ℝ 1 r)
    (pq : p 1 = q 1) (qr : q 2 = r 2) (rp : p 0 = r 3) {f : ℂ → ℂ}
    (cf : ContinuousOn f (trace (glue p q r) 0 3)) :
    along f (glue p q r) 0 3 = along f p 0 1 + along f q 1 2 + along f r 2 3 := by
  have c := closed dp dq dr pq qr rp
  have i := integrable c (cf.comp c.cont fun t ht => mem_image_of_mem _ ht)
  have m (u v : ℝ) (h0 : 0 ≤ u) (h1 : u ≤ v) (h2 : v ≤ 3) := i.mono_set (c := u) (d := v) (by
    rw [uIcc_of_le h1, uIcc_of_le (by norm_num)]; exact Icc_subset_Icc h0 h2)
  rw [← pieceInt zero_le_one fun t ht => first (p := p) (q := q) (r := r) ht.2,
    ← pieceInt one_le_two fun t ht => second (r := r) pq ht.1 ht.2,
    ← pieceInt (by norm_num) fun t ht => third (p := p) qr ht.1]
  have a := intervalIntegral.integral_add_adjacent_intervals
    (m 0 1 le_rfl zero_le_one (by norm_num)) (m 1 2 zero_le_one one_le_two (by norm_num))
  have b := intervalIntegral.integral_add_adjacent_intervals
    (m 0 2 le_rfl zero_le_two (by norm_num)) (m 2 3 zero_le_two (by norm_num) le_rfl)
  exact (b.symm.trans (by rw [← a]; rfl))
end

/-- The segment from `0` to `v`. -/
def out (v : ℂ) (t : ℝ) : ℂ := t * v
/-- The segment from `v` to `0`. -/
def back (v : ℂ) (t : ℝ) : ℂ := (3 - t) * v
/-- The arc of the circle of radius `R` from the angle `u` to the angle `v`. -/
def arc (R u v t : ℝ) : ℂ := circleMap 0 R (u + (t-1)*(v-u))

lemma cid : ContDiff ℝ 1 fun t : ℝ => (t:ℂ) := ofRealCLM.contDiff
lemma did (t : ℝ) : HasDerivAt (fun t : ℝ => (t:ℂ)) 1 t := ofRealCLM.hasDerivAt

lemma cout (v : ℂ) : ContDiff ℝ 1 (out v) := cid.mul contDiff_const
lemma cback (v : ℂ) : ContDiff ℝ 1 (back v) := (contDiff_const.sub cid).mul contDiff_const
lemma carc (R u v : ℝ) : ContDiff ℝ 1 (arc R u v) :=
  (contDiff_circleMap 0 R).comp (by fun_prop : ContDiff ℝ 1 fun t : ℝ => u + (t-1)*(v-u))

lemma dout (v : ℂ) (t : ℝ) : deriv (out v) t = v := by
  have : HasDerivAt (out v) (1 * v) t := (did t).mul_const v
  rw [this.deriv, one_mul]

lemma dback (v : ℂ) (t : ℝ) : deriv (back v) t = -v := by
  have : HasDerivAt (back v) (-1 * v) t := ((did t).const_sub 3).mul_const v
  rw [this.deriv, neg_one_mul]

lemma harc (R u v t : ℝ) :
    HasDerivAt (arc R u v) ((v-u : ℝ) * (circleMap 0 R (u + (t-1)*(v-u)) * I)) t := by
  have h : HasDerivAt (fun t : ℝ => u + (t-1)*(v-u)) (v-u) t := by
    have := (((hasDerivAt_id t).sub_const 1).mul_const (v-u)).const_add u
    rwa [one_mul] at this
  have H := HasDerivAt.scomp (h := fun t : ℝ => u + (t-1)*(v-u)) t
    (hasDerivAt_circleMap 0 R (u + (t-1)*(v-u))) h
  rw [real_smul] at H
  exact H

lemma darc (R u v t : ℝ) :
    deriv (arc R u v) t = (v-u : ℝ) * deriv (circleMap 0 R) (u + (t-1)*(v-u)) := by
  rw [(harc R u v t).deriv, deriv_circleMap]

lemma cancel (f : ℂ → ℂ) (v : ℂ) : along f (back v) 2 3 = -along f (out v) 0 1 := by
  have := intervalIntegral.integral_comp_sub_left (a := 2) (b := 3)
    (fun x : ℝ => f (out v x) * v) 3
  rw [show (3:ℝ)-3 = 0 by norm_num, show (3:ℝ)-2 = 1 by norm_num] at this
  simp only [along, dout, dback]
  rw [← this, ← intervalIntegral.integral_neg]
  refine intervalIntegral.integral_congr fun t _ => ?_
  simp [out, back]

lemma arcInt (f : ℂ → ℂ) (R u v : ℝ) : along f (arc R u v) 1 2 =
    ∫ x in u..v, f (circleMap 0 R x) * deriv (circleMap 0 R) x := by
  have := intervalIntegral.smul_integral_comp_mul_add (a := 1) (b := 2)
    (fun x : ℝ => f (circleMap 0 R x) * deriv (circleMap 0 R) x) (v-u) (2*u - v)
  rw [show (v-u)*1 + (2*u-v) = u by ring, show (v-u)*2 + (2*u-v) = v by ring] at this
  rw [← this, along, ← intervalIntegral.integral_smul]
  refine intervalIntegral.integral_congr fun t _ => ?_
  simp only [darc, arc, real_smul]
  rw [show u + (t-1)*(v-u) = (v-u)*t + (2*u-v) by ring]
  push_cast; ring

/-- The plane without the ray `{s b : s ≥ 1}`. -/
def plane (b : ℂ) : Set ℂ := (fun z => 1 - z / b) ⁻¹' slitPlane

lemma planeOpen (b : ℂ) : IsOpen (plane b) := isOpen_slitPlane.preimage (by fun_prop)

lemma planeStar (b : ℂ) : StarConvex ℝ 0 (plane b) := by
  intro z hz u v hu hv huv
  have := starConvex_one_slitPlane hz hu hv huv
  change 1 - _ / b ∈ slitPlane
  convert this using 1
  have h : (u:ℂ) + v = 1 := by exact_mod_cast huv
  simp only [real_smul, mul_zero, zero_add, mul_one]
  linear_combination (-1 : ℂ) * h

/-- The ray itself is outside; in particular `b` is. -/
lemma notMem {b : ℂ} (hb : b ≠ 0) : b ∉ plane b := by
  simp [plane, div_self hb]

/-- A point with another angle is in this plane. -/
lemma memPlane {ρ φ ψ : ℝ} (hρ : 0 ≤ ρ) (h : 0 < |φ - ψ|) (k : |φ - ψ| < 2*π) :
    (ρ * exp (φ * I) : ℂ) ∈ plane (exp (ψ * I)) := by
  change 1 - _ ∈ slitPlane
  by_contra H
  rw [mem_slitPlane_iff, not_or, not_lt, not_not] at H
  have e : (ρ * exp (φ * I) / exp (ψ * I) : ℂ) = ρ * exp ((φ-ψ : ℝ) * I) := by
    rw [mul_div_assoc, ← exp_sub]; push_cast; ring_nf
  rw [e] at H
  simp only [sub_re, sub_im, one_re, one_im, re_ofReal_mul, im_ofReal_mul, exp_ofReal_mul_I_re,
    exp_ofReal_mul_I_im] at H
  obtain ⟨H1, H2⟩ := H
  have hr : ρ ≠ 0 := by rintro rfl; simp at H1; linarith
  have s : Real.sin (φ-ψ) = 0 := by
    have : ρ * Real.sin (φ-ψ) = 0 := by linarith
    exact (mul_eq_zero.1 this).resolve_left hr
  have c : 0 < Real.cos (φ-ψ) := by
    have pr := hρ.lt_of_ne' hr
    by_contra h; push Not at h
    nlinarith [mul_nonpos_of_nonneg_of_nonpos hρ h]
  have c1 : Real.cos (φ-ψ) = 1 := by nlinarith [Real.sin_sq_add_cos_sq (φ-ψ)]
  obtain ⟨m, hm⟩ := (Real.cos_eq_one_iff _).1 c1
  rw [← hm, abs_mul, abs_of_pos Real.two_pi_pos] at h k
  have : (1:ℝ) ≤ |(m:ℝ)| := by
    have : m ≠ 0 := by rintro rfl; simp at h
    exact_mod_cast Int.one_le_abs this
  nlinarith [Real.two_pi_pos]

section
variable {n : ℕ} {R : ℝ}

/-- `a = e^{iπ/n}` and, more generally, the zeros `a^{2k+1}` of `1 + z^n`. -/
def zero (n k : ℕ) : ℂ := exp (((2*k+1)*π/n : ℝ) * I)

/-- The path `γ` of the prose: `0`, `R`, along the circle to `R a²`, and back to `0`. -/
def sector (n : ℕ) (R : ℝ) := glue (out R) (arc R 0 (2*π/n)) (back (R * exp ((2*π/n : ℝ) * I)))

/-- The second path: from `0` to `R a²`, through the other angles to `R`, and back to `0`. -/
def rest (n : ℕ) (R : ℝ) := glue (out (R * exp ((2*π/n : ℝ) * I))) (arc R (2*π/n) (2*π)) (back R)

lemma joins (n : ℕ) (R : ℝ) :
    out R 1 = arc R 0 (2*π/n) 1 ∧ arc R 0 (2*π/n) 2 = back (R * exp ((2*π/n : ℝ) * I)) 2 ∧
    out (R * exp ((2*π/n : ℝ) * I)) 1 = arc R (2*π/n) (2*π) 1 ∧
    arc R (2*π/n) (2*π) 2 = back R 2 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [out, back, arc, circleMap] <;> norm_num

lemma ends (v w : ℂ) : out v 0 = back w 3 := by simp [out, back]

lemma sectorClosed (n : ℕ) (R : ℝ) : Closed (sector n R) 0 3 :=
  closed (cout _) (carc _ _ _) (cback _) (joins n R).1 (joins n R).2.1 (ends _ _)

lemma restClosed (n : ℕ) (R : ℝ) : Closed (rest n R) 0 3 :=
  closed (cout _) (carc _ _ _) (cback _) (joins n R).2.2.1 (joins n R).2.2.2 (ends _ _)

/-- The points of `γ` have the angles from `0` to `2π/n`. -/
lemma sectorAngles (hR : 0 ≤ R) {S : Set ℂ}
    (h : ∀ ρ φ : ℝ, 0 ≤ ρ → 0 ≤ φ → φ ≤ 2*π/n → (ρ * exp (φ*I) : ℂ) ∈ S) :
    trace (sector n R) 0 3 ⊆ S := by
  have p : 0 ≤ 2*π/n := by positivity
  refine image (joins n R).1 (joins n R).2.1 (fun t ht => ?_) (fun t ht => ?_) fun t ht => ?_
  · simpa [out] using h (t*R) 0 (mul_nonneg ht.1 hR) le_rfl p
  · have := h R (0 + (t-1)*(2*π/n-0)) hR (by nlinarith [ht.1]) (by nlinarith [ht.2])
    simpa [arc, circleMap] using this
  · have := h ((3-t)*R) (2*π/n) (mul_nonneg (by linarith [ht.2]) hR) p le_rfl
    simpa [back, mul_assoc] using this

/-- The points of the second path have the angles from `2π/n` to `2π`. -/
lemma restAngles (hn : 1 ≤ n) (hR : 0 ≤ R) {S : Set ℂ}
    (h : ∀ ρ φ : ℝ, 0 ≤ ρ → 2*π/n ≤ φ → φ ≤ 2*π → (ρ * exp (φ*I) : ℂ) ∈ S) :
    trace (rest n R) 0 3 ⊆ S := by
  have p : 2*π/n ≤ 2*π := div_le_self Real.two_pi_pos.le (by exact_mod_cast hn)
  refine image (joins n R).2.2.1 (joins n R).2.2.2 (fun t ht => ?_) (fun t ht => ?_) fun t ht => ?_
  · have := h (t*R) (2*π/n) (mul_nonneg ht.1 hR) le_rfl p
    simpa [out, mul_assoc] using this
  · have := h R (2*π/n + (t-1)*(2*π-2*π/n)) hR (by nlinarith [ht.1]) (by nlinarith [ht.2])
    simpa [arc, circleMap] using this
  · have := h ((3-t)*R) (2*π) (mul_nonneg (by linarith [ht.2]) hR) p le_rfl
    simpa [back] using this

lemma tnorm (n k : ℕ) : ‖zero n k‖ = 1 := norm_exp_ofReal_mul_I _

lemma powers (hn : 2 ≤ n) (k : ℕ) : zero n k ^ n = -1 := by
  have h : (n:ℂ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
  rw [zero, ← exp_natCast_mul,
    show (n:ℂ) * (((2*k+1)*π/n : ℝ) * I) = k * (2*π*I) + π*I by push_cast; field_simp,
    exp_add, exp_nat_mul_two_pi_mul_I, exp_pi_mul_I, one_mul]

/-- The zeros of `1 + z^n`. -/
lemma allZeros (hn : 2 ≤ n) {z : ℂ} (hz : 1 + z^n = 0) : ∃ k < n, z = zero n k := by
  have h : (n:ℂ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
  have a0 : zero n 0 ≠ 0 := exp_ne_zero _
  have q : (z / zero n 0)^n = 1 := by
    rw [div_pow, powers hn, show z^n = -1 by linear_combination hz]
    norm_num
  have : NeZero n := ⟨by omega⟩
  obtain ⟨k, hk, e⟩ := (isPrimitiveRoot_exp n (by omega)).eq_pow_of_pow_eq_one q
  refine ⟨k, hk, ?_⟩
  rw [eq_div_iff a0] at e
  rw [← e, zero, zero, ← exp_natCast_mul, ← exp_add]
  congr 1; push_cast; field_simp; ring

/-- Step 2: the zeros with `k ≥ 1` lie on rays that `γ` does not meet. -/
lemma sectorPlane (hR : 0 ≤ R) {k : ℕ} (h1 : 1 ≤ k) (hk : k < n) :
    trace (sector n R) 0 3 ⊆ plane (zero n k) := by
  have np : (0:ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have k1 : (1:ℝ) ≤ k := by exact_mod_cast h1
  have k2 : (k:ℝ) + 1 ≤ n := by exact_mod_cast hk
  refine sectorAngles hR fun ρ φ hρ h0 hφ => ?_
  have A : φ < (2*k+1)*π/n := hφ.trans_lt (by gcongr; nlinarith [Real.pi_pos])
  have B : (2*k+1)*π/n < 2*π := by rw [div_lt_iff₀ np]; nlinarith [Real.pi_pos]
  refine memPlane hρ (abs_pos.2 (by linarith)) ?_
  rw [abs_of_neg (by linarith)]; linarith

/-- Step 2: the second path does not meet the ray through `a`. -/
lemma restPlane (hn : 2 ≤ n) (hR : 0 ≤ R) : trace (rest n R) 0 3 ⊆ plane (zero n 0) := by
  have np : (0:ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  refine restAngles (by omega) hR fun ρ φ hρ h0 hφ => ?_
  have p : 0 < π/n := by positivity
  have e : (2*((0:ℕ):ℝ)+1)*π/n = π/n := by simp
  rw [mul_div_assoc] at h0
  refine memPlane hρ ?_ ?_ <;> rw [e, abs_of_pos (by linarith)] <;> linarith

lemma offPlane {A : Set ℂ} {k : ℕ} (h : A ⊆ plane (zero n k)) : zero n k ∉ A :=
  fun m => notMem (exp_ne_zero _) (h m)

/-- The path avoids `a`, as `R > 1`. -/
lemma avoids (hn : 2 ≤ n) (hR : 1 < R) : zero n 0 ∉ trace (sector n R) 0 3 := by
  have np : (0:ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have p : 0 < π/n := by positivity
  have p2 : π/n < 2*π := (div_le_self Real.pi_pos.le (by exact_mod_cast (by omega : 1 ≤ n))).trans_lt
    (by linarith [Real.pi_pos])
  have e : (2*((0:ℕ):ℝ)+1)*π/n = π/n := by simp
  have R0 : 0 ≤ R := by linarith
  have ne {z : ℂ} (h : z ∈ plane (zero n 0)) : z ∈ ({zero n 0}ᶜ : Set ℂ) :=
    fun k => notMem (exp_ne_zero _) (k ▸ h)
  refine fun m => image (S := {zero n 0}ᶜ) (joins n R).1 (joins n R).2.1 (fun t ht => ne ?_)
    (fun t ht k => ?_) (fun t ht => ne ?_) m rfl
  · have := memPlane (ρ := t*R) (φ := 0) (ψ := (2*((0:ℕ):ℝ)+1)*π/n) (mul_nonneg ht.1 R0)
      (by rw [e, zero_sub, abs_neg, abs_of_pos p]; exact p)
      (by rw [e, zero_sub, abs_neg, abs_of_pos p]; exact p2)
    simpa [out, zero] using this
  · have := congrArg norm (show arc R 0 (2*π/n) t = zero n 0 from k)
    rw [tnorm, arc, norm_circleMap_zero, abs_of_nonneg R0] at this
    exact hR.ne' this
  · have d : 2*π/n - π/n = π/n := by ring
    have := memPlane (ρ := (3-t)*R) (φ := 2*π/n) (ψ := (2*((0:ℕ):ℝ)+1)*π/n)
      (mul_nonneg (by linarith [ht.2]) R0)
      (by rw [e, d, abs_of_pos p]; exact p) (by rw [e, d, abs_of_pos p]; exact p2)
    simpa [back, zero, mul_assoc] using this

/-- Step 2: the whole circle is `γ` and the second path together. -/
lemma whole {f : ℂ → ℂ} (c1 : ContinuousOn f (trace (sector n R) 0 3))
    (c2 : ContinuousOn f (trace (rest n R) 0 3)) (cs : ContinuousOn f (sphere 0 |R|)) :
    along f (sector n R) 0 3 + along f (rest n R) 0 3 = ∮ z in C(0,R), f z := by
  have J := joins n R
  rw [sector, rest, sum (cout _) (carc _ _ _) (cback _) J.1 J.2.1 (ends _ _) c1,
    sum (cout _) (carc _ _ _) (cback _) J.2.2.1 J.2.2.2 (ends _ _) c2, cancel, cancel,
    arcInt, arcInt]
  have ci : Continuous fun x => f (circleMap 0 R x) * deriv (circleMap 0 R) x := by
    refine Continuous.mul (cs.comp_continuous (continuous_circleMap 0 R) fun x =>
      circleMap_mem_sphere' 0 R x) ?_
    exact ((continuous_circleMap 0 R).mul continuous_const).congr fun x =>
      (deriv_circleMap 0 R x).symm
  have A := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
    (ci.intervalIntegrable 0 (2*π/n)) (ci.intervalIntegrable (2*π/n) (2*π))
  have B : (∮ z in C(0,R), f z) =
      ∫ x in (0:ℝ)..2*π, f (circleMap 0 R x) * deriv (circleMap 0 R) x :=
    intervalIntegral.integral_congr fun x _ => mul_comm _ _
  rw [B, ← A]; ring

/-- Step 2: `n(γ, a) = 1`. -/
lemma windOne (hn : 2 ≤ n) (hR : 1 < R) : wind (sector n R) 0 3 (zero n 0) = 1 := by
  have R0 : 0 ≤ R := by linarith
  have inv {A : Set ℂ} (h : zero n 0 ∉ A) : ContinuousOn (fun z => (z - zero n 0)⁻¹) A :=
    (continuousOn_id.sub continuousOn_const).inv₀ fun z hz e => h (sub_eq_zero.1 e ▸ hz)
  have m : zero n 0 ∈ ball (0:ℂ) R := by simpa [tnorm] using hR
  have w := whole (inv (avoids hn hR)) (inv (offPlane (restPlane hn R0)))
    (inv (by simp [tnorm, abs_of_nonneg R0, hR.ne]))
  have r : wind (rest n R) 0 3 (zero n 0) = 0 := outside (restClosed n R) (planeOpen _)
    (planeStar _) (restPlane hn R0) (notMem (exp_ne_zero _))
  have r' : along (fun z => (z - zero n 0)⁻¹) (rest n R) 0 3 = 0 :=
    (mul_eq_zero.1 r).resolve_left (inv_ne_zero two_pi_I_ne_zero)
  rw [r', add_zero, circleIntegral.integral_sub_inv_of_mem_ball m] at w
  rw [wind, w, inv_mul_cancel₀ two_pi_I_ne_zero]

/-- A simple zero `w` of `q` gives `1/q` the residue `1/q'(w)`. -/
lemma simplePole {q : ℂ → ℂ} {w : ℂ} (hq : AnalyticAt ℂ q w) (z0 : q w = 0) (d : deriv q w ≠ 0) :
    ∃ H : ℂ → ℂ, AnalyticAt ℂ H w ∧ ∀ᶠ z in 𝓝[≠] w, (q z)⁻¹ =
      ComplexAnalysis.Residue.part 0 (fun _ => (deriv q w)⁻¹) w z + H z := by
  let g := fun z => (dslope q w z)⁻¹
  have gw : g w = (deriv q w)⁻¹ := by simp [g]
  have ag : AnalyticAt ℂ g w := (hq.dslope w).inv (by simpa using d)
  refine ⟨dslope g w, ag.dslope w, ?_⟩
  filter_upwards [self_mem_nhdsWithin] with z hz
  have hz : z - w ≠ 0 := sub_ne_zero.2 hz
  have gz : g z = (z - w) * (q z)⁻¹ := by
    simp only [g]
    rw [dslope_of_ne _ (sub_ne_zero.1 hz), slope_def_field, z0, sub_zero, inv_div, div_eq_mul_inv]
  rw [dslope_of_ne _ (sub_ne_zero.1 hz), slope_def_field, gz, gw]
  simp only [ComplexAnalysis.Residue.part, zero_add, Finset.sum_range_one, Nat.cast_zero, neg_zero,
    zero_sub, zpow_neg_one]
  field_simp; ring

/-- Steps 2 and 3: the integral over `γ` is `-2πi a/n`. -/
lemma byResidues (hn : 2 ≤ n) (hR : 1 < R) :
    along (fun z => (1 + z^n)⁻¹) (sector n R) 0 3 = 2*π*I * (-zero n 0 / n) := by
  classical
  have R0 : 0 ≤ R := by linarith
  have h : (n:ℂ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
  have off {k : ℕ} (hk : k < n) : zero n k ∉ trace (sector n R) 0 3 := by
    rcases k.eq_zero_or_pos with rfl | h1
    · exact avoids hn hR
    · exact offPlane (sectorPlane R0 h1 hk)
  have dq (w : ℂ) : HasDerivAt (fun z : ℂ => 1 + z^n) (n * w^(n-1)) w := by
    simpa using (hasDerivAt_pow n w).const_add 1
  have res {w : ℂ} (hw : w^n = -1) : (deriv (fun z : ℂ => 1 + z^n) w)⁻¹ = -w/n := by
    have w0 : w ≠ 0 := by rintro rfl; rw [zero_pow (by omega)] at hw; norm_num at hw
    have : w^(n-1) * w = -1 := by rw [← pow_succ, Nat.sub_add_cancel (by omega), hw]
    have p0 : w^(n-1) ≠ 0 := pow_ne_zero _ w0
    rw [(dq w).deriv]; field_simp; linear_combination this
  let s := (Finset.range n).image (zero n)
  have hs {w} (hw : w ∈ s) : ∃ k < n, zero n k = w := by simpa [s] using hw
  have H (w : ℂ) : ∃ H : ℂ → ℂ, w ∈ s → AnalyticAt ℂ H w ∧ ∀ᶠ z in 𝓝[≠] w, (1 + z^n)⁻¹ =
      ComplexAnalysis.Residue.part 0
        (fun _ => (deriv (fun z : ℂ => 1 + z^n) w)⁻¹) w z + H z := by
    by_cases hw : w ∈ s
    · obtain ⟨k, _, rfl⟩ := hs hw
      obtain ⟨H, hH⟩ := simplePole (q := fun z => 1 + z^n) (w := zero n k) (by fun_prop)
        (by simp [powers hn]) (by
          rw [(dq _).deriv]; exact mul_ne_zero h (pow_ne_zero _ (exp_ne_zero _)))
      exact ⟨H, fun _ => hH⟩
    · exact ⟨0, fun h => absurd h hw⟩
  choose H hH using H
  have T := (residuePaths isOpen_univ (mem_univ 0) (convex_univ.starConvex (mem_univ (0:ℂ)))
    (sectorClosed n R) (subset_univ _)).2 s (fun z => (1 + z^n)⁻¹)
    (fun w hw => ⟨mem_univ _, by obtain ⟨k, hk, rfl⟩ := hs hw; exact off hk⟩)
    (fun z hz => DifferentiableAt.differentiableWithinAt (by
      refine (dq z).differentiableAt.inv fun e => hz.2 ?_
      obtain ⟨k, hk, rfl⟩ := allZeros hn e
      exact Finset.mem_coe.2 (Finset.mem_image_of_mem _ (Finset.mem_range.2 hk))))
    (fun _ => 0) (fun w _ => (deriv (fun z : ℂ => 1 + z^n) w)⁻¹) H hH
  rw [T, Finset.sum_eq_single_of_mem (zero n 0)
    (Finset.mem_image_of_mem _ (Finset.mem_range.2 (by omega))), windOne hn hR, one_mul,
    res (powers hn 0)]
  intro w hw ne
  obtain ⟨k, hk, rfl⟩ := hs hw
  have k1 : 1 ≤ k := by
    rcases k.eq_zero_or_pos with rfl | h1
    · exact absurd rfl ne
    · exact h1
  rw [outside (sectorClosed n R) (planeOpen _) (planeStar _) (sectorPlane R0 k1 hk)
    (notMem (exp_ne_zero _)), zero_mul]

/-- Step 1: the two segments and the arc. -/
lemma byPieces (hn : 2 ≤ n) (hR : 1 < R) :
    along (fun z => (1 + z^n)⁻¹) (sector n R) 0 3 =
      (1 - zero n 0 ^ 2) * ((∫ x in (0:ℝ)..R, (1 + x^n)⁻¹ : ℝ) : ℂ) +
        along (fun z => (1 + z^n)⁻¹) (arc R 0 (2*π/n)) 1 2 := by
  let f := fun z : ℂ => (1 + z^n)⁻¹
  have h : (n:ℂ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
  have R0 : 0 ≤ R := by linarith
  have J := joins n R
  have cf : ContinuousOn f (trace (sector n R) 0 3) := by
    refine ContinuousOn.inv₀ (by fun_prop) fun z hz e => ?_
    obtain ⟨k, hk, rfl⟩ := allZeros hn e
    rcases k.eq_zero_or_pos with rfl | h1
    · exact avoids hn hR hz
    · exact offPlane (sectorPlane R0 h1 hk) hz
  have a2 : exp ((2*π/n : ℝ) * I) = zero n 0 ^ 2 := by
    rw [zero, ← exp_natCast_mul]; congr 1; push_cast; ring
  have a2n : (zero n 0 ^ 2)^n = 1 := by rw [← pow_mul, mul_comm, pow_mul, powers hn]; norm_num
  -- the segment on the real axis
  have S1 : along f (out R) 0 1 = ((∫ x in (0:ℝ)..R, (1 + x^n)⁻¹ : ℝ) : ℂ) := by
    have := intervalIntegral.smul_integral_comp_mul_right (a := 0) (b := 1)
      (fun x : ℝ => (((1 + x^n)⁻¹ : ℝ) : ℂ)) R
    rw [zero_mul, one_mul] at this
    rw [← intervalIntegral.integral_ofReal, ← this, along, ← intervalIntegral.integral_smul]
    refine intervalIntegral.integral_congr fun t _ => ?_
    simp only [dout, f, out, real_smul]; push_cast; ring
  -- on the ray `z = a² x` the function takes the same values
  have S2 : along f (out (R * zero n 0 ^ 2)) 0 1 = zero n 0 ^ 2 * along f (out R) 0 1 := by
    rw [along, along, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun t _ => ?_
    simp only [dout, f, out]
    rw [show (t:ℂ) * (R * zero n 0 ^ 2) = t * R * zero n 0 ^ 2 by ring, mul_pow _ (zero n 0 ^ 2),
      a2n, mul_one]
    ring
  rw [sector, sum (cout _) (carc _ _ _) (cback _) J.1 J.2.1 (ends _ _) cf, cancel, a2, S2, S1]
  ring

/-- Step 1: the arc contributes at most `(2πR/n)/(R^n - 1)`. -/
lemma arcSmall (hn : 2 ≤ n) (hR : 1 < R) :
    ‖along (fun z => (1 + z^n)⁻¹) (arc R 0 (2*π/n)) 1 2‖ ≤ 2*π*R/n * (1/(R^n-1)) := by
  have R0 : 0 < R := by linarith
  have big : 0 < R^n - 1 := sub_pos.2 (one_lt_pow₀ hR (by omega))
  rw [arcInt]
  have := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := 2*π/n)
    (f := fun x => (1 + circleMap 0 R x ^ n)⁻¹ * deriv (circleMap 0 R) x)
    (C := (R^n-1)⁻¹ * R) fun x _ => by
      have low : R^n - 1 ≤ ‖1 + circleMap 0 R x ^ n‖ := by
        have := norm_sub_le (1 + circleMap 0 R x ^ n) 1
        rw [add_sub_cancel_left, norm_pow, norm_circleMap_zero, abs_of_pos R0, norm_one] at this
        linarith
      rw [norm_mul, norm_inv, deriv_circleMap, norm_mul, norm_circleMap_zero, norm_I, mul_one,
        abs_of_pos R0]
      gcongr
  refine this.trans (le_of_eq ?_)
  rw [sub_zero, abs_of_nonneg (by positivity)]
  field_simp

/-- A limit of the integrals of a nonnegative function is the improper integral. -/
lemma improper {g : ℝ → ℝ} {V : ℝ} (cg : ContinuousOn g (Ici 0)) (pos : ∀ x, 0 ≤ x → 0 ≤ g x)
    (lim : Tendsto (fun R : ℝ => ∫ x in (0:ℝ)..R, g x) atTop (𝓝 V)) :
    IntegrableOn g (Ioi 0) ∧ ∫ x in Ioi (0:ℝ), g x = V := by
  have loc (R : ℝ) : IntegrableOn g (Ioc 0 R) :=
    ((cg.mono Icc_subset_Ici_self).integrableOn_Icc).mono_set Ioc_subset_Icc_self
  have int : IntegrableOn g (Ioi 0) := by
    refine integrableOn_Ioi_of_intervalIntegral_norm_tendsto V 0 loc tendsto_id (lim.congr' ?_)
    filter_upwards [eventually_ge_atTop 0] with R hR
    refine intervalIntegral.integral_congr fun x hx => ?_
    rw [uIcc_of_le hR] at hx
    exact (Real.norm_of_nonneg (pos x hx.1)).symm
  exact ⟨int, tendsto_nhds_unique (intervalIntegral_tendsto_integral_Ioi 0 int tendsto_id) lim⟩

/-- `x.ana.complex.wedge.solution`: the integral converges and has the stated value. -/
theorem wedge (n : ℕ) (hn : 2 ≤ n) :
    IntegrableOn (fun x : ℝ => 1/(1 + x^n)) (Ioi 0) ∧
    ∫ x in Ioi (0:ℝ), 1/(1 + x^n) = (π/n) / Real.sin (π/n) := by
  have np : (0:ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have n2 : (2:ℝ) ≤ n := by exact_mod_cast hn
  have sp : 0 < Real.sin (π/n) := Real.sin_pos_of_pos_of_lt_pi (by positivity)
    ((div_lt_iff₀ np).2 (by nlinarith [Real.pi_pos]))
  let a := zero n 0
  let J := fun R : ℝ => ∫ x in (0:ℝ)..R, (1 + x^n)⁻¹
  let A := fun R : ℝ => along (fun z => (1 + z^n)⁻¹) (arc R 0 (2*π/n)) 1 2
  -- `a - 1/a = 2i sin(π/n)`
  have a0 : a ≠ 0 := exp_ne_zero _
  have ea : a = exp ((π/n : ℝ) * I) := by simp [a, zero]
  have sin : a - a⁻¹ = 2*I*(Real.sin (π/n) : ℂ) := by
    rw [ea, ← exp_neg, ofReal_sin, Complex.sin, ← neg_mul]
    linear_combination (-(exp (-((π/n : ℝ):ℂ) * I)) + exp (((π/n : ℝ):ℂ) * I)) * I_sq
  have sc : (Real.sin (π/n) : ℂ) ≠ 0 := by exact_mod_cast sp.ne'
  have fact : 1 - a^2 = -a * (2*I*(Real.sin (π/n) : ℂ)) := by
    rw [← sin]; field_simp; ring
  have ne : 1 - a^2 ≠ 0 := by
    rw [fact]; exact mul_ne_zero (neg_ne_zero.2 a0) (mul_ne_zero (mul_ne_zero two_ne_zero I_ne_zero) sc)
  -- the arc tends to zero, because `n ≥ 2`
  have limA : Tendsto A atTop (𝓝 0) := by
    refine squeeze_zero_norm' (a := fun R : ℝ => 4*π/n * R⁻¹) ?_
      (by simpa using tendsto_inv_atTop_zero.const_mul (4*π/n))
    filter_upwards [eventually_ge_atTop 2] with R hR
    refine (arcSmall hn (by linarith)).trans ?_
    have R0 : 0 < R := by linarith
    have p : R^2 ≤ R^n := pow_le_pow_right₀ (by linarith) hn
    have b : R^2/2 ≤ R^n - 1 := by nlinarith
    calc 2*π*R/n * (1/(R^n-1)) ≤ 2*π*R/n * (1/(R^2/2)) := by gcongr
      _ = 4*π/n * R⁻¹ := by field_simp; ring
  have eq : ∀ᶠ R in atTop, ((J R : ℝ) : ℂ) = (2*π*I * (-a/n) - A R) / (1 - a^2) := by
    filter_upwards [eventually_gt_atTop 1] with R hR
    rw [eq_div_iff ne]
    linear_combination (byResidues hn hR) - (byPieces hn hR)
  have val : (2*π*I * (-a/n) - 0) / (1 - a^2) = (((π/n) / Real.sin (π/n) : ℝ) : ℂ) := by
    have h : (n:ℂ) ≠ 0 := by exact_mod_cast np.ne'
    have := I_ne_zero
    rw [fact]; push_cast at sc ⊢; field_simp; ring
  have limJ : Tendsto J atTop (𝓝 ((π/n) / Real.sin (π/n))) := by
    have : Tendsto (fun R => ((J R : ℝ) : ℂ)) atTop (𝓝 (((π/n) / Real.sin (π/n) : ℝ) : ℂ)) := by
      rw [← val]
      exact ((tendsto_const_nhds.sub limA).div_const _).congr' (eq.mono fun _ h => h.symm)
    exact (continuous_re.tendsto _).comp this
  have pos {x : ℝ} (hx : 0 ≤ x) : 0 < 1 + x^n := by positivity
  simp only [one_div]
  exact improper (continuousOn_const.add (continuousOn_id.pow n) |>.inv₀ fun x hx => (pos hx).ne')
    (fun x hx => (inv_pos.2 (pos hx)).le) limJ

end
end Arche.Lessons.EntirePaths.Wedge
