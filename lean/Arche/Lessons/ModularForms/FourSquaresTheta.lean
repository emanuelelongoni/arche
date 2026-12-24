import Mathlib
import Arche.Lessons.Partitions.TripleProduct
import Arche.Lessons.GammaFunction.Theta
import Arche.Lessons.ModularForms.Poisson
import Arche.Lessons.ModularForms.HalfPlane

open Complex Filter Topology
open scoped Real
namespace Arche.Lessons.ModularForms.FourSquaresTheta
open HalfPlane (HP)
noncomputable section

/-- nt.modforms.four-squares.proof, step 1. Nonvanishing of the product
on the right of the specialized triple-product identity. -/
theorem product_ne_zero (p : ℂ) (hp : ‖p‖ < 1) :
    Multipliable (fun m : ℕ => (1 - p^(2*m+2)) * (1+p^(2*m+1))^2) ∧
    (∏' m : ℕ, (1 - p^(2*m+2)) * (1+p^(2*m+1))^2) ≠ 0 := by
  let a := fun m : ℕ => -(p^(2*m+2))
  let b := fun m : ℕ => p^(2*m+1)
  have geom := summable_norm_geometric_of_norm_lt_one hp
  have sa : Summable (fun m => ‖a m‖) := by
    simp only [a,norm_neg]
    exact geom.comp_injective (show Function.Injective (fun m : ℕ => 2*m+2) by intro i j e; dsimp at e; omega)
  have sb : Summable (fun m => ‖b m‖) :=
    geom.comp_injective (show Function.Injective (fun m : ℕ => 2*m+1) by intro i j e; dsimp at e; omega)
  have nz (x : ℂ) (hx : ‖x‖ < 1) : 1 + x ≠ 0 := by
    intro he
    have : x = -1 := by linear_combination he
    simp [this] at hx
  have na : ∀ m, 1 + a m ≠ 0 := by
    intro m
    apply nz
    simp only [a,norm_neg,norm_pow]
    exact pow_lt_one₀ (norm_nonneg _) hp (by omega)
  have nb : ∀ m, 1 + b m ≠ 0 := by
    intro m
    apply nz
    simp only [b,norm_pow]
    exact pow_lt_one₀ (norm_nonneg _) hp (by omega)
  have pa := tprod_one_add_ne_zero_of_summable na sa
  have pb := tprod_one_add_ne_zero_of_summable nb sb
  have ma := multipliable_one_add_of_summable sa
  have mb := multipliable_one_add_of_summable sb
  simp only [sub_eq_add_neg,sq]
  refine ⟨ma.mul (mb.mul mb), ?_⟩
  rw [ma.tprod_mul (mb.mul mb),mb.tprod_mul mb]
  exact mul_ne_zero pa (mul_ne_zero pb pb)

/-! The triple product for complex numbers: the finite identity, and a limit. -/

open Partitions.TripleProduct Partitions.Gaussian

/-- The finite products `(1-q)(1-q²)⋯(1-qⁿ)` converge to a number that is not `0`. -/
lemma euler_limit (q : ℂ) (hq : ‖q‖ < 1) :
    (∀ n, euler q n ≠ 0) ∧ ∃ l ≠ 0, Tendsto (euler q) atTop (𝓝 l) := by
  have s : Summable fun n : ℕ => ‖-q^(n+1)‖ := by
    simpa [Function.comp_def] using
      (summable_norm_geometric_of_norm_lt_one hq).comp_injective (add_left_injective 1)
  have nz (n : ℕ) : 1 + -q^(n+1) ≠ 0 := by
    intro e
    have e' : q^(n+1) = 1 := by linear_combination -e
    have := pow_lt_one₀ (norm_nonneg q) hq (Nat.succ_ne_zero n)
    rw [← norm_pow, e', norm_one] at this
    exact lt_irrefl _ this
  refine ⟨fun n => ?_, _, tprod_one_add_ne_zero_of_summable nz s, ?_⟩
  · exact Finset.prod_ne_zero_iff.mpr fun i _ => by simpa [sub_eq_add_neg] using nz i
  · have t := (multipliable_one_add_of_summable s).tendsto_prod_tprod_nat
    simp only [← sub_eq_add_neg] at t ⊢
    exact t

lemma gaussian_euler (q : ℂ) (k w : ℕ) :
    G q k w * (euler q k * euler q w) = euler q (k+w) := by
  simp only [euler_fac, pow_add, ← factorial q k w]
  ring

/-- The coefficient of `p^(n²)` in the finite identity. -/
def coeff (e : ℕ → ℂ) (M : ℕ) (n : ℤ) : ℂ := if n.natAbs ≤ M then
  e (M+M) * e M * ((e (n+M).toNat)⁻¹ * (e (M-n).toNat)⁻¹) else 0

lemma coeff_bound {e : ℕ → ℂ} {l : ℂ} (hl : l ≠ 0) (lim : Tendsto e atTop (𝓝 l)) :
    ∃ K, ∀ M n, ‖coeff e M n‖ ≤ K := by
  obtain ⟨B,hB⟩ := lim.norm.bddAbove_range
  have B1 (n) : ‖e n‖ ≤ B := hB ⟨n,rfl⟩
  obtain ⟨C,hC⟩ := (lim.inv₀ hl).norm.bddAbove_range
  have C1 (n) : ‖(e n)⁻¹‖ ≤ C := hC ⟨n,rfl⟩
  have B0 : 0 ≤ B := (norm_nonneg _).trans (B1 0)
  have C0 : 0 ≤ C := (norm_nonneg _).trans (C1 0)
  refine ⟨B*B*(C*C), fun M n => ?_⟩
  unfold coeff
  split_ifs
  · rw [norm_mul, norm_mul, norm_mul]
    exact mul_le_mul (mul_le_mul (B1 _) (B1 _) (norm_nonneg _) B0)
      (mul_le_mul (C1 _) (C1 _) (norm_nonneg _) C0) (by positivity) (by positivity)
  · rw [norm_zero]; positivity

lemma coeff_limit {e : ℕ → ℂ} {l : ℂ} (hl : l ≠ 0) (lim : Tendsto e atTop (𝓝 l)) (n : ℤ) :
    Tendsto (fun M => coeff e M n) atTop (𝓝 1) := by
  have t1 : Tendsto (fun M : ℕ => M+M) atTop atTop := by
    refine tendsto_atTop.mpr fun b => ?_
    filter_upwards [eventually_ge_atTop b] with M hM
    omega
  have t2 : Tendsto (fun M : ℕ => (n+M).toNat) atTop atTop := by
    refine tendsto_atTop.mpr fun b => ?_
    filter_upwards [eventually_ge_atTop (b + n.natAbs)] with M hM
    omega
  have t3 : Tendsto (fun M : ℕ => ((M:ℤ)-n).toNat) atTop atTop := by
    refine tendsto_atTop.mpr fun b => ?_
    filter_upwards [eventually_ge_atTop (b + n.natAbs)] with M hM
    omega
  have t := ((lim.comp t1).mul lim).mul (((lim.comp t2).inv₀ hl).mul ((lim.comp t3).inv₀ hl))
  rw [show l*l*(l⁻¹*l⁻¹) = 1 by field_simp] at t
  refine t.congr' ?_
  filter_upwards [eventually_ge_atTop n.natAbs] with M hM
  simp [coeff, hM]

/-- The finite identity, with the Gaussian coefficients written as quotients of products. -/
lemma finite_sum (p : ℂ) (h0 : p ≠ 0) (nz : ∀ n, euler (p^2) n ≠ 0) (M : ℕ) :
    (∏ i ∈ Finset.range M, (1 - p^(2*i+2)) * (1+p^(2*i+1))^2) =
      ∑' n : ℤ, coeff (euler (p^2)) M n * p^(n^2).toNat := by
  have f := finite p 1 1 h0 (one_mul 1) 1 0 (by decide) M
  have left : (∏ i ∈ Finset.range M, (1 - p^(2*i+2)) * (1+p^(2*i+1))^2) =
      (∏ i ∈ Finset.range M, oddPair p 1 1 1 0 i) * euler (p^2) M := by
    rw [euler, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ => ?_
    simp only [oddPair, one_mul, add_zero, Nat.sub_zero, ← pow_mul]
    ring
  rw [left, f, Finset.sum_mul]
  symm
  rw [← (Equiv.subRight (M:ℤ)).tsum_eq]
  rw [tsum_eq_sum (s := (Finset.range (M+M+1)).map Nat.castEmbedding)]
  · rw [Finset.sum_map]
    refine Finset.sum_congr rfl fun k hk => ?_
    have hk' := Finset.mem_range.mp hk
    have a1 : ((k:ℤ) - M).natAbs ≤ M := by omega
    have a2 : ((k:ℤ) - M + M).toNat = k := by omega
    have a3 : ((M:ℤ) - (k - M)).toNat = M+M-k := by omega
    have g := gaussian_euler (p^2) k (M+M-k)
    rw [show k + (M+M-k) = M+M by omega] at g
    simp only [Nat.castEmbedding_apply, Equiv.subRight_apply, coeff, a1, ite_true, a2, a3, theta,
      one_pow, one_mul, Nat.cast_one, Nat.cast_zero, zero_mul, add_zero, mul_one]
    rw [← g]
    have := nz k
    have := nz (M+M-k)
    field_simp
  · intro k hk
    have : ¬ (k - (M:ℤ)).natAbs ≤ M := by
      intro q
      apply hk
      rw [Finset.mem_map]
      exact ⟨k.toNat, Finset.mem_range.mpr (by omega), by simp; omega⟩
    simp [coeff, this]

lemma square_summable (p : ℂ) (h0 : p ≠ 0) (hp : ‖p‖ < 1) :
    Summable fun n : ℤ => ‖p‖^(n^2).toNat := by
  have a : 0 < -Real.log ‖p‖ := by
    have := Real.log_neg (norm_pos_iff.mpr h0) hp
    linarith
  refine (Poisson.one_dim a).congr fun n => ?_
  rw [← Real.rpow_natCast ‖p‖, Real.rpow_def_of_pos (norm_pos_iff.mpr h0)]
  congr 1
  have : (((n^2).toNat : ℕ) : ℝ) = (n:ℝ)^2 := by
    have := Int.toNat_of_nonneg (sq_nonneg n)
    exact_mod_cast congrArg (Int.cast (R := ℝ)) this
  rw [this]
  ring

/-- nt.modforms.four-squares.proof, step 1. The triple product with `z = 1` as an identity of
functions: let `M → ∞` in the finite identity. -/
theorem product (p : ℂ) (h0 : p ≠ 0) (hp : ‖p‖ < 1) :
    ∑' n : ℤ, p^(n^2).toNat = ∏' m : ℕ, (1 - p^(2*m+2)) * (1+p^(2*m+1))^2 := by
  have hq : ‖p^2‖ < 1 := by rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg _) hp two_ne_zero
  obtain ⟨nz,l,hl,lim⟩ := euler_limit (p^2) hq
  obtain ⟨K,hK⟩ := coeff_bound hl lim
  have L : Tendsto (fun M => ∑' n : ℤ, coeff (euler (p^2)) M n * p^(n^2).toNat) atTop
      (𝓝 (∑' n : ℤ, 1 * p^(n^2).toNat)) := by
    refine tendsto_tsum_of_dominated_convergence ((square_summable p h0 hp).mul_left K)
      (fun n => (coeff_limit hl lim n).mul_const _) (Eventually.of_forall fun M n => ?_)
    rw [norm_mul, norm_pow]
    exact mul_le_mul_of_nonneg_right (hK M n) (by positivity)
  simp only [one_mul, ← finite_sum p h0 nz] at L
  exact tendsto_nhds_unique L (product_ne_zero p hp).1.tendsto_prod_tprod_nat

/-! The theta function. -/

/-- `θ(z) = ∑ p^(n²)` with `p = e^(πiz)`. -/
def θ (z : ℂ) : ℂ := ∑' n : ℤ, cexp (π*I*z) ^ (n^2).toNat

lemma pnorm {z : ℂ} (hz : 0 < z.im) : ‖cexp (π*I*z)‖ < 1 := by
  rw [Complex.norm_exp, Real.exp_lt_one_iff]
  have : (π*I*z : ℂ).re = -(π*z.im) := by simp
  rw [this]
  have := mul_pos Real.pi_pos hz
  linarith

lemma term (z : ℂ) (n : ℤ) : cexp (π*I*z) ^ (n^2).toNat = cexp (π*I*z*(n:ℂ)^2) := by
  rw [← Complex.exp_natCast_mul]
  congr 1
  have : (((n^2).toNat : ℕ) : ℂ) = (n:ℂ)^2 := by
    have := Int.toNat_of_nonneg (sq_nonneg n)
    exact_mod_cast congrArg (Int.cast (R := ℂ)) this
  rw [this]; ring

lemma θ_eq (z : ℂ) : θ z = ∑' n : ℤ, cexp (π*I*z*(n:ℂ)^2) := tsum_congr (term z)

lemma θ_summable {z : ℂ} (hz : 0 < z.im) : Summable fun n : ℤ => ‖cexp (π*I*z*(n:ℂ)^2)‖ := by
  refine (square_summable _ (Complex.exp_ne_zero _) (pnorm hz)).congr fun n => ?_
  rw [← term, norm_pow]

/-- nt.modforms.four-squares.proof, step 1: no zeros. -/
theorem θ_ne {z : ℂ} (hz : 0 < z.im) : θ z ≠ 0 := by
  rw [θ, product _ (Complex.exp_ne_zero _) (pnorm hz)]
  exact (product_ne_zero _ (pnorm hz)).2

lemma θ_jacobi (z : ℂ) : θ z = jacobiTheta z := by
  rw [θ_eq, jacobiTheta]
  refine tsum_congr fun n => ?_
  congr 1; ring

lemma θ_holo : DifferentiableOn ℂ θ HP := by
  rw [show θ = jacobiTheta from funext θ_jacobi]
  exact fun z hz => (differentiableAt_jacobiTheta hz).differentiableWithinAt

/-- nt.modforms.four-squares.proof, step 3: `θ(z+1) = 2θ(4z) - θ(z)`, since the even `n`
give `θ(4z)`. -/
theorem θ_one {z : ℂ} (hz : 0 < z.im) : θ (z+1) = 2 * θ (4*z) - θ z := by
  have s1 : Summable fun n : ℤ => cexp (π*I*z*(n:ℂ)^2) := (θ_summable hz).of_norm
  have h4 : 0 < (4*z).im := by simpa using hz
  have s2 : HasSum (fun n : ℤ => if Even n then cexp (π*I*z*(n:ℂ)^2) else 0) (θ (4*z)) := by
    have i : Function.Injective fun n : ℤ => 2*n := fun a b h => by simpa using h
    refine (i.hasSum_iff fun n hn => ?_).mp ?_
    · rw [ite_eq_right]
      rintro ⟨k,rfl⟩
      exact hn ⟨k, by ring⟩
    · rw [θ_eq]
      convert (θ_summable h4).of_norm.hasSum using 2 with n
      simp only [Function.comp_apply, even_two_mul, ite_true]
      congr 1; push_cast; ring
  rw [θ_eq z, θ_eq (z+1), ← (s2.mul_left 2).tsum_eq, ← (s2.mul_left 2).summable.tsum_sub s1]
  refine tsum_congr fun n => ?_
  have e : cexp (π*I*(z+1)*(n:ℂ)^2) = cexp (π*I*z*(n:ℂ)^2) * cexp (π*I*(n:ℂ)^2) := by
    rw [← Complex.exp_add]; congr 1; ring
  rw [e]
  split_ifs with q
  · obtain ⟨k,rfl⟩ := q
    have : cexp (π*I*((k+k : ℤ):ℂ)^2) = 1 := by
      rw [Complex.exp_eq_one_iff]
      exact ⟨2*k^2, by push_cast; ring⟩
    rw [this]; ring
  · obtain ⟨k,rfl⟩ := Int.not_even_iff_odd.mp q
    have : cexp (π*I*((2*k+1 : ℤ):ℂ)^2) = -1 := by
      rw [← Complex.exp_pi_mul_I]
      rw [Complex.exp_eq_exp_iff_exists_int]
      exact ⟨2*k^2+2*k, by push_cast; ring⟩
    rw [this]; ring

/-- nt.modforms.four-squares.proof, step 1: the period `2`. -/
theorem θ_two (z : ℂ) : θ (z+2) = θ z := by
  unfold θ
  congr 3
  rw [show (π*I*(z+2) : ℂ) = π*I*z + 2*π*I by ring, Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]

/-- nt.modforms.four-squares.proof, step 1: the inversion, from the formula for `z = it`. -/
theorem θ_inv {z : ℂ} (hz : 0 < z.im) : θ (-1/z) = (z/I)^(1/2 : ℂ) * θ z := by
  have im {w : ℂ} (hw : w ∈ HP) : -1/w ∈ HP := by
    have := (UpperHalfPlane.mk w hw).im_inv_neg_coe_pos
    change 0 < (-1/w).im
    rwa [neg_div, one_div, ← inv_neg]
  refine HalfPlane.eq_of_axis (f := fun w => θ (-1/w)) (g := fun w => (w/I)^(1/2 : ℂ) * θ w)
    ?_ ?_ (fun t ht => ?_) hz
  · refine θ_holo.comp (fun w hw => ?_) fun w hw => im hw
    have : w ≠ 0 := by rintro rfl; simp [HP] at hw
    exact ((differentiableAt_const _).div differentiableAt_id this).differentiableWithinAt
  · refine DifferentiableOn.mul (fun w hw => ?_) θ_holo
    refine (DifferentiableAt.cpow_const (by fun_prop) (Or.inl ?_)).differentiableWithinAt
    have hw' : 0 < w.im := hw
    simpa [div_I] using hw'
  · have r (s : ℝ) : θ (I*s) = (GammaFunction.Theta.theta s : ℂ) := by
      rw [θ_eq, GammaFunction.Theta.theta, ofReal_tsum]
      refine tsum_congr fun n => ?_
      rw [GammaFunction.Theta.g, ofReal_exp]
      congr 1
      push_cast
      linear_combination (π:ℂ)*s*(n:ℂ)^2 * I_sq
    have q : (t : ℂ) ≠ 0 := by exact_mod_cast ht.ne'
    have e1 : -1/(I*t) = I * ((1/t : ℝ) : ℂ) := by
      push_cast
      field_simp
      rw [I_sq]
    have e2 : (I*t/I : ℂ) = t := by field_simp
    have v := GammaFunction.Theta.inversion (one_div_pos.mpr ht)
    rw [e1, e2, r, r, v, one_div_one_div, Real.sqrt_div zero_le_one, Real.sqrt_one,
      one_div_one_div, ofReal_mul, Real.sqrt_eq_rpow, ofReal_cpow ht.le]
    push_cast
    rfl

/-- nt.modforms.four-squares.proof, step 1: the fourth power. -/
theorem θ_inv4 {z : ℂ} (hz : 0 < z.im) : θ (-1/z)^4 = -z^2 * θ z^4 := by
  rw [θ_inv hz, mul_pow, ← cpow_nat_mul]
  congr 1
  rw [show ((4:ℕ):ℂ) * (1/2) = ((2:ℕ):ℂ) by norm_num, cpow_natCast, div_pow, I_sq]
  ring

/-- The number of the representations of `n` as a sum of four squares of integers. -/
def r4 (n : ℕ) : ℕ :=
  {v : ℤ × ℤ × ℤ × ℤ | v.1^2 + v.2.1^2 + v.2.2.1^2 + v.2.2.2^2 = (n : ℤ)}.ncard

/-- nt.modforms.four-squares.proof, the idea: `θ⁴ = ∑ r₄(n) pⁿ`. -/
theorem θ_four {z : ℂ} (hz : 0 < z.im) :
    HasSum (fun n : ℕ => (r4 n : ℂ) * cexp (π*I*z)^n) (θ z^4) := by
  let f := fun n : ℤ => cexp (π*I*z) ^ (n^2).toNat
  have s1 : Summable fun n => ‖f n‖ := by
    refine (square_summable _ (Complex.exp_ne_zero _) (pnorm hz)).congr fun n => ?_
    rw [norm_pow]
  have s2 := s1.mul_norm s1
  have s3 := s1.mul_norm s2
  have s4 := s1.mul_norm s3
  have e : θ z^4 = ∑' v : ℤ × ℤ × ℤ × ℤ, f v.1 * (f v.2.1 * (f v.2.2.1 * f v.2.2.2)) := by
    rw [← tsum_mul_tsum_of_summable_norm s1 s3, ← tsum_mul_tsum_of_summable_norm s1 s2,
      ← tsum_mul_tsum_of_summable_norm s1 s1]
    change (∑' n, f n)^4 = _
    ring
  let N := fun v : ℤ × ℤ × ℤ × ℤ => (v.1^2 + v.2.1^2 + v.2.2.1^2 + v.2.2.2^2).toNat
  have h := s4.of_norm.hasSum.tsum_fiberwise N
  rw [e]
  suffices q : (fun n : ℕ => (r4 n : ℂ) * cexp (π*I*z)^n) = _ by rw [q]; exact h
  funext n
  have t (b : N ⁻¹' {n}) : f b.val.1 * (f b.val.2.1 * (f b.val.2.2.1 * f b.val.2.2.2)) =
      cexp (π*I*z)^n := by
    have hb : N b.val = n := b.property
    simp only [f, ← pow_add]
    congr 1
    refine Eq.trans ?_ hb
    simp only [N]
    have := sq_nonneg b.val.1
    have := sq_nonneg b.val.2.1
    have := sq_nonneg b.val.2.2.1
    have := sq_nonneg b.val.2.2.2
    omega
  have st : {v : ℤ × ℤ × ℤ × ℤ | v.1^2 + v.2.1^2 + v.2.2.1^2 + v.2.2.2^2 = (n : ℤ)} = N ⁻¹' {n} := by
    ext v
    simp only [Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_singleton_iff, N]
    have := sq_nonneg v.1
    have := sq_nonneg v.2.1
    have := sq_nonneg v.2.2.1
    have := sq_nonneg v.2.2.2
    omega
  rw [tsum_congr t, tsum_const, nsmul_eq_mul, r4, st, ← Nat.card_coe_set_eq]

/-- The filter `Im z → ∞`. -/
abbrev up : Filter ℂ := comap Complex.im atTop

/-- Split a sum over the integers into the even and the odd ones. -/
lemma split {f : ℤ → ℂ} {a b : ℂ} (ha : HasSum (fun m => f (2*m)) a)
    (hb : HasSum (fun m => f (2*m+1)) b) : HasSum f (a+b) := by
  have i : Function.Injective fun m : ℤ => 2*m := fun x y h => by simpa using h
  have j : Function.Injective fun m : ℤ => 2*m+1 := fun x y h => by simpa using h
  refine (i.hasSum_range_iff.mpr ha).add_isCompl ?_ (j.hasSum_range_iff.mpr hb)
  convert Int.isCompl_even_odd using 1
  · ext n; simp [even_iff_exists_two_mul]
  · ext n; simp [Odd]

/-- nt.modforms.four-squares.proof, step 3: the odd `n` give `θ(z/4) - θ(z) = 2e^(πiz/4) + ⋯`. -/
theorem odd_part {z : ℂ} (hz : 0 < z.im) :
    θ (z/4) - θ z = cexp (π*I*z/4) * ∑' m : ℤ, cexp (π*I*z*((m:ℂ)^2+m)) := by
  have h4 : 0 < (z/4).im := by simpa using hz
  have s := (θ_summable h4).of_norm
  have ev : Summable fun m : ℤ => cexp (π*I*(z/4)*((2*m : ℤ):ℂ)^2) :=
    s.comp_injective fun a b h => by simpa using h
  have od : Summable fun m : ℤ => cexp (π*I*(z/4)*((2*m+1 : ℤ):ℂ)^2) :=
    s.comp_injective fun a b h => by simpa using h
  rw [θ_eq (z/4), (split (f := fun n : ℤ => cexp (π*I*(z/4)*(n:ℂ)^2)) ev.hasSum od.hasSum).tsum_eq, θ_eq z, ← tsum_mul_left]
  have a : ∑' m : ℤ, cexp (π*I*(z/4)*((2*m : ℤ):ℂ)^2) = ∑' n : ℤ, cexp (π*I*z*(n:ℂ)^2) := by
    refine tsum_congr fun m => ?_
    congr 1; push_cast; ring
  rw [a, add_sub_cancel_left]
  refine tsum_congr fun m => ?_
  rw [← Complex.exp_add]
  congr 1; push_cast; ring

lemma odd_limit : Tendsto (fun z : ℂ => ∑' m : ℤ, cexp (π*I*z*((m:ℂ)^2+m))) up (𝓝 2) := by
  let g := fun m : ℤ => if m = 0 ∨ m = -1 then (1:ℂ) else 0
  have hg : ∑' m, g m = 2 := by
    rw [tsum_eq_sum (s := {0,-1}) (fun m hm => by simp at hm; simp [g, hm])]
    rw [Finset.sum_pair (by decide)]
    norm_num [g]
  rw [← hg]
  have nm (z : ℂ) (m : ℤ) : ‖cexp (π*I*z*((m:ℂ)^2+m))‖ = Real.exp (-(π*z.im)*((m:ℝ)^2+m)) := by
    rw [Complex.norm_exp]
    congr 1
    have : π*I*z*((m:ℂ)^2+m) = (((m:ℝ)^2+m : ℝ):ℂ)*(π*I*z) := by push_cast; ring
    rw [this, re_ofReal_mul]
    simp
    ring
  have nn (m : ℤ) : (0:ℝ) ≤ (m:ℝ)^2+m := by
    have : 0 ≤ m^2+m := by
      rcases le_or_gt 0 m with h|h
      · positivity
      · nlinarith
    exact_mod_cast this
  refine tendsto_tsum_of_dominated_convergence
    (bound := fun m : ℤ => Real.exp (π/2) * Real.exp (-(π/2)*(m:ℝ)^2))
    ((Poisson.one_dim (by positivity)).mul_left _) (fun m => ?_) ?_
  · by_cases q : m = 0 ∨ m = -1
    · have : ((m:ℂ)^2+m) = 0 := by rcases q with rfl|rfl <;> norm_num
      simp only [this, mul_zero, Complex.exp_zero, g, q, ite_true]
      exact tendsto_const_nhds
    · simp only [g, q, ite_false]
      rw [tendsto_zero_iff_norm_tendsto_zero]
      simp only [nm]
      have pos : 0 < (m:ℝ)^2+m := by
        refine lt_of_le_of_ne (nn m) fun e => q ?_
        have : m*(m+1) = 0 := by
          have : (m:ℝ)*(m+1) = 0 := by linarith
          exact_mod_cast this
        rcases mul_eq_zero.mp this with h|h
        · exact Or.inl h
        · exact Or.inr (by omega)
      refine Real.tendsto_exp_atBot.comp ?_
      have t : Tendsto (fun z : ℂ => (π*((m:ℝ)^2+m)) * z.im) up atTop :=
        tendsto_comap.const_mul_atTop (mul_pos Real.pi_pos pos)
      refine (tendsto_neg_atTop_atBot.comp t).congr fun z => ?_
      simp only [Function.comp_apply]; ring
  · filter_upwards [preimage_mem_comap (Ici_mem_atTop (1:ℝ))] with z hz m
    have hz' : 1 ≤ z.im := hz
    rw [nm, ← Real.exp_add]
    apply Real.exp_le_exp.mpr
    have a := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hz' Real.pi_pos.le) (nn m)
    have b := mul_nonneg Real.pi_pos.le (sq_nonneg ((m:ℝ)+1))
    nlinarith

/-- `θ → 1`. -/
lemma θ_limit : Tendsto θ up (𝓝 1) := by
  have := isBigO_at_im_infty_jacobiTheta_sub_one.trans_tendsto (by
    have t : Tendsto (fun z : ℂ => π * z.im) up atTop := tendsto_comap.const_mul_atTop Real.pi_pos
    refine (Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp t)).congr fun z => ?_
    simp [Function.comp_apply])
  have h := this.add_const 1
  simp only [sub_add_cancel, zero_add] at h
  rwa [show θ = jacobiTheta from funext θ_jacobi]

/-- nt.modforms.four-squares.proof, step 3: the theta function near `1`. -/
theorem θ_near {z : ℂ} (hz : 0 < z.im) : θ (1-1/z)^4 =
    -z^2 * (cexp (π*I*z) * (∑' m : ℤ, cexp (π*I*z*((m:ℂ)^2+m)))^4) := by
  have h4 : 0 < (z/4).im := by simpa using hz
  have hn : 0 < (-1/z).im := by
    have := (UpperHalfPlane.mk z hz).im_inv_neg_coe_pos
    rwa [neg_div, one_div, ← inv_neg]
  have half : (z/4/I)^(1/2 : ℂ) = (1/2) * (z/I)^(1/2 : ℂ) := by
    have a : (((1/4 : ℝ) : ℂ)).arg = 0 := arg_ofReal_of_nonneg (by norm_num)
    have b : (((1/4 : ℝ) : ℂ))^(1/2 : ℂ) = 1/2 := by
      rw [show (1/2 : ℂ) = ((1/2 : ℝ) : ℂ) by push_cast; rfl, ← ofReal_cpow (by norm_num),
        ← Real.sqrt_eq_rpow, show (1/4 : ℝ) = (1/2)^2 by norm_num, Real.sqrt_sq (by norm_num)]
    rw [show z/4/I = ((1/4 : ℝ) : ℂ) * (z/I) by push_cast; ring,
      mul_cpow (by rw [a, zero_add]; exact arg_mem_Ioc _), b]
  have e : θ (1-1/z) = (z/I)^(1/2 : ℂ) * (θ (z/4) - θ z) := by
    rw [show 1-1/z = -1/z+1 by ring, θ_one hn, show 4*(-1/z) = -1/(z/4) by field_simp,
      θ_inv h4, θ_inv hz, half]
    ring
  rw [e, odd_part hz, mul_pow, mul_pow, ← cpow_nat_mul, ← Complex.exp_natCast_mul]
  rw [show ((4:ℕ):ℂ) * (1/2) = ((2:ℕ):ℂ) by norm_num, cpow_natCast, div_pow, I_sq,
    show ((4:ℕ):ℂ) * (π*I*z/4) = π*I*z by push_cast; ring]
  ring

end
end Arche.Lessons.ModularForms.FourSquaresTheta
