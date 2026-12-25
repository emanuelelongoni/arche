import Arche.Lessons.First.W8Whole.GaussianTable

/-! # The directions of the grid points -/

namespace Arche.Lessons.Next.N1Gaussian.Directions
open Arche.Gauss Complex ComplexConjugate
open Arche.Lessons.First.W8Whole.GaussianTable (star_prime not_associated InList step4_exists)

/-- The prime numbers `p ≡ 1` modulo `4`. -/
abbrev P1 := {p : ℕ // p.Prime ∧ p % 4 = 1}

/-- A choice of a Gaussian integer of norm `p` for each prime number `p ≡ 1` modulo `4`. -/
def NormChoice (π : P1 → G) : Prop := ∀ p, (π p).norm = (p : ℕ)

/-- One number is a positive real number times the other. -/
def SameDir (z w : ℂ) : Prop := ∃ t : ℝ, 0 < t ∧ z = t * w

/-- The product `(1+i)^e ∏ π_p^{n_p}` in the complex numbers. -/
noncomputable def product (π : P1 → G) (e : ℤ) (n : P1 →₀ ℤ) : ℂ :=
  (1 + I) ^ e * n.prod fun p k => (π p : ℂ) ^ k

namespace SameDir
theorem refl (z : ℂ) : SameDir z z := ⟨1, one_pos, by simp⟩
theorem of_eq {z w : ℂ} (h : z = w) : SameDir z w := h ▸ refl z
theorem symm {z w : ℂ} : SameDir z w → SameDir w z := by
  rintro ⟨t, ht, rfl⟩
  have : (t : ℂ) ≠ 0 := by exact_mod_cast ht.ne'
  exact ⟨t⁻¹, inv_pos.mpr ht, by push_cast; field_simp⟩
theorem trans {x y z : ℂ} : SameDir x y → SameDir y z → SameDir x z := by
  rintro ⟨s, hs, rfl⟩ ⟨t, ht, rfl⟩
  exact ⟨s * t, mul_pos hs ht, by push_cast; ring⟩
theorem mul {x y z w : ℂ} : SameDir x y → SameDir z w → SameDir (x * z) (y * w) := by
  rintro ⟨s, hs, rfl⟩ ⟨t, ht, rfl⟩
  exact ⟨s * t, mul_pos hs ht, by push_cast; ring⟩
theorem inv {x y : ℂ} : SameDir x y → SameDir x⁻¹ y⁻¹ := by
  rintro ⟨s, hs, rfl⟩
  exact ⟨s⁻¹, inv_pos.mpr hs, by push_cast; rw [mul_inv]⟩
theorem pow {x y : ℂ} (h : SameDir x y) (m : ℕ) : SameDir (x ^ m) (y ^ m) := by
  obtain ⟨s, hs, rfl⟩ := h
  exact ⟨s ^ m, pow_pos hs m, by push_cast; rw [mul_pow]⟩
theorem zpow {x y : ℂ} (h : SameDir x y) (m : ℤ) : SameDir (x ^ m) (y ^ m) := by
  obtain ⟨s, hs, rfl⟩ := h
  exact ⟨s ^ m, zpow_pos hs m, by push_cast; rw [mul_zpow]⟩
theorem pos {t : ℝ} (ht : 0 < t) : SameDir t 1 := ⟨t, ht, by simp⟩
end SameDir

theorem one_add_I_ne : (1 + I : ℂ) ≠ 0 := fun h => by simpa using congrArg re h
theorem sq_one_add_I : (1 + I : ℂ) ^ 2 = 2 * I := by linear_combination I_sq
theorem four_one_add_I : (1 + I : ℂ) ^ 4 = -4 := by
  rw [show 4 = 2 * 2 from rfl, pow_mul, sq_one_add_I]; linear_combination 4 * I_sq
theorem eight_one_add_I : (1 + I : ℂ) ^ 8 = 16 := by
  rw [show 8 = 4 * 2 from rfl, pow_mul, four_one_add_I]; norm_num

section
variable {π : P1 → G} (hπ : NormChoice π)
include hπ

theorem norm_pi (p : P1) : N (π p) = p := by simp [N, hπ p]
theorem pi_prime (p : P1) : Prime (π p) := normPrime (by rw [norm_pi hπ]; exact p.2.1)
theorem pi_mul (p : P1) : ((p : ℕ) : G) = π p * star (π p) := by rw [← conjugate, norm_pi hπ]
theorem pi_ne (p : P1) : (π p : ℂ) ≠ 0 :=
  fun h => (pi_prime hπ p).ne_zero (GaussianInt.toComplex_eq_zero.mp h)
theorem pi_mul_conj (p : P1) : (π p : ℂ) * conj (π p : ℂ) = (p : ℕ) := by
  have := congrArg GaussianInt.toComplex (pi_mul hπ p)
  rw [map_natCast, map_mul, GaussianInt.toComplex_star] at this
  exact this.symm

/-- `π̄_p` has the direction of `π_p^{-1}`. -/
theorem conj_dir (p : P1) : SameDir (conj (π p : ℂ)) (π p : ℂ)⁻¹ :=
  ⟨(p : ℕ), by exact_mod_cast p.2.1.pos, by
    have := pi_ne hπ p
    have := pi_mul_conj hπ p
    push_cast
    field_simp
    linear_combination this⟩

theorem product_add (e e' : ℤ) (n n' : P1 →₀ ℤ) :
    product π (e + e') (n + n') = product π e n * product π e' n' := by
  classical
  unfold product
  rw [zpow_add₀ one_add_I_ne, Finsupp.prod_add_index' (by simp)
    (fun p a b => zpow_add₀ (pi_ne hπ p) a b)]
  ring

omit hπ in
theorem product_zero : product π 0 0 = 1 := by simp [product]
omit hπ in
theorem product_left (e : ℤ) : product π e 0 = (1 + I) ^ e := by simp [product]
omit hπ in
theorem product_single (p : P1) (k : ℤ) :
    product π 0 (Finsupp.single p k) = (π p : ℂ) ^ k := by simp [product]

theorem product_neg (e : ℤ) (n : P1 →₀ ℤ) : product π (-e) (-n) = (product π e n)⁻¹ := by
  refine eq_inv_of_mul_eq_one_left ?_
  rw [← product_add hπ, neg_add_cancel, neg_add_cancel, product_zero]

theorem product_ne (e : ℤ) (n : P1 →₀ ℤ) : product π e n ≠ 0 := fun h => by
  have := product_add hπ e (-e) n (-n)
  rw [add_neg_cancel, add_neg_cancel, product_zero, h, zero_mul] at this
  exact one_ne_zero this

theorem product_pow (e : ℤ) (n : P1 →₀ ℤ) (m : ℕ) :
    product π (m * e) ((m : ℤ) • n) = product π e n ^ m := by
  induction m with
  | zero => simp [product_zero]
  | succ m ih =>
    rw [pow_succ, ← ih, ← product_add hπ]
    push_cast
    rw [add_mul, one_mul, add_smul, one_smul]

/-- Step 1: the exponent `e` matters only modulo `8`. -/
theorem product_mod (e : ℤ) (n : P1 →₀ ℤ) : SameDir (product π e n) (product π (e % 8) n) := by
  have h : product π (8 * (e / 8)) 0 = ((16 ^ (e / 8) : ℝ) : ℂ) := by
    rw [product_left, zpow_mul]
    have : (1 + I : ℂ) ^ (8 : ℤ) = 16 := by exact_mod_cast eight_one_add_I
    rw [this]; push_cast; rfl
  refine ⟨16 ^ (e / 8), by positivity, ?_⟩
  rw [← h, ← product_add hπ, zero_add, Int.mul_ediv_add_emod]

/-- Step 1: each Gaussian prime has the direction of a product. -/
theorem prime_dir {ρ : G} (hρ : Prime ρ) :
    ∃ z : G, Associated ρ z ∧ ∃ e n, SameDir (z : ℂ) (product π e n) := by
  classical
  let π' : ℕ → G := fun p => if h : p.Prime ∧ p % 4 = 1 then π ⟨p, h⟩ else 0
  have ch : Arche.Lessons.First.W8Whole.GaussianTable.Choice π' := fun p hp h => by
    simp only [π', dite_eq_left (And.intro hp h)]
    exact ⟨pi_prime hπ _, pi_mul hπ ⟨p, hp, h⟩⟩
  obtain ⟨q, ⟨hq, d⟩, -⟩ := onePrime hρ
  obtain ⟨z, hz, -, a⟩ := step4_exists ch hρ hq d
  refine ⟨z, a, ?_⟩
  rcases hz with rfl | ⟨p, hp, h, rfl⟩ | ⟨p, hp, h, rfl | rfl⟩
  · exact ⟨1, 0, .of_eq (by simp [product_left, i, GaussianInt.toComplex_def])⟩
  · refine ⟨0, 0, (p : ℝ), by exact_mod_cast hp.pos, by simp [product_zero]⟩
  · simp only [π', dite_eq_left (And.intro hp h)]
    exact ⟨0, Finsupp.single ⟨p, hp, h⟩ 1, .of_eq (by rw [product_single, zpow_one])⟩
  · simp only [π', dite_eq_left (And.intro hp h)]
    refine ⟨0, Finsupp.single ⟨p, hp, h⟩ (-1), ?_⟩
    rw [product_single, zpow_neg_one, GaussianInt.toComplex_star]
    exact conj_dir hπ _

omit hπ in
/-- Step 1: the units have the directions of `(1+i)^0`, `(1+i)^2`, `(1+i)^4` and `(1+i)^6`. -/
theorem unit_dir {u : G} (hu : IsUnit u) : ∃ e : ℤ, SameDir (u : ℂ) (product π e 0) := by
  have h2 : SameDir I ((1 + I) ^ 2) := by
    rw [sq_one_add_I]; exact ⟨1 / 2, by norm_num, by push_cast; ring⟩
  have a : Associated (1 : G) u := (associated_one_iff_isUnit.mpr hu).symm
  have key : ∀ k : ℕ, SameDir (I ^ k) (product π (2 * k : ℤ) 0) := fun k => by
    rw [product_left, zpow_mul]
    exact_mod_cast h2.pow k
  rcases (Arche.Lessons.First.W8Whole.GaussianTable.associated_iff _ _).mp a with rfl | rfl | rfl | rfl
  · exact ⟨_, by simpa using key 0⟩
  · exact ⟨_, by simpa using key 2⟩
  · exact ⟨_, by simpa [i, GaussianInt.toComplex_def] using key 1⟩
  · exact ⟨_, by simpa [i, GaussianInt.toComplex_def, I_pow_three] using key 3⟩

/-- Step 1: each nonzero Gaussian integer has the direction of a product. -/
theorem step1 (w : G) (hw : w ≠ 0) : ∃ e n, SameDir (w : ℂ) (product π e n) := by
  induction w using UniqueFactorizationMonoid.induction_on_prime with
  | h₁ => exact absurd rfl hw
  | h₂ u hu => exact (unit_dir hu).imp fun e h => ⟨0, h⟩
  | h₃ a ρ ha hρ ih =>
    obtain ⟨e, n, h⟩ := ih ha
    obtain ⟨z, ⟨u, rfl⟩, e', n', h'⟩ := prime_dir hπ hρ
    obtain ⟨f, hf⟩ := unit_dir (π := π) (u⁻¹).isUnit
    refine ⟨e' + f + e, n' + 0 + n, ?_⟩
    rw [product_add hπ, product_add hπ]
    have : (ρ * a : G) = ρ * u * (u⁻¹ : Gˣ) * a := by simp
    rw [this, GaussianInt.toComplex_mul, GaussianInt.toComplex_mul]
    exact (h'.mul hf).mul h

omit hπ in
/-- The products of the `π_p` with positive and with negative exponents. -/
noncomputable def P (π : P1 → G) (n : P1 →₀ ℤ) : G := ∏ p ∈ n.support, π p ^ (n p).toNat
omit hπ in
noncomputable def Q (π : P1 → G) (n : P1 →₀ ℤ) : G := ∏ p ∈ n.support, π p ^ (-n p).toNat

theorem product_eq (e : ℤ) (n : P1 →₀ ℤ) :
    product π e n = (1 + I) ^ e * (P π n : ℂ) / (Q π n : ℂ) := by
  rw [product, mul_div_assoc, P, Q, map_prod, map_prod, ← Finset.prod_div_distrib]
  congr 1
  refine Finset.prod_congr rfl fun p _ => ?_
  rw [map_pow, map_pow, ← zpow_natCast, ← zpow_natCast, ← zpow_sub₀ (pi_ne hπ p)]
  congr 1
  omega

theorem Q_ne (n : P1 →₀ ℤ) : (Q π n : ℂ) ≠ 0 := by
  rw [Q, map_prod]
  exact Finset.prod_ne_zero_iff.mpr fun p _ => by rw [map_pow]; exact pow_ne_zero _ (pi_ne hπ p)

/-- Step 2: the fourth power removes `1+i`, and a real number equals its conjugate. -/
theorem step2 {e : ℤ} {n : P1 →₀ ℤ} (h : SameDir (product π e n) 1) :
    P π n ^ 4 * star (Q π n) ^ 4 = star (P π n) ^ 4 * Q π n ^ 4 := by
  obtain ⟨t, ht, h⟩ := h
  rw [mul_one, product_eq hπ] at h
  have q0 := Q_ne hπ n
  have q1 : conj (Q π n : ℂ) ≠ 0 := by simpa using q0
  have e4 : ((1 + I : ℂ) ^ e) ^ 4 = (((-4 : ℝ) ^ e : ℝ) : ℂ) := by
    rw [← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul]
    push_cast
    rw [← four_one_add_I]; norm_cast
  have r0 : (((-4 : ℝ) ^ e : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.mpr (zpow_ne_zero e (by norm_num))
  have real : (P π n : ℂ) ^ 4 / (Q π n : ℂ) ^ 4 = ((t ^ 4 / (-4 : ℝ) ^ e : ℝ) : ℂ) := by
    rw [ofReal_div, ofReal_pow, ← h, eq_div_iff r0, ← e4]
    ring
  have c := congrArg conj real
  rw [conj_ofReal, ← real, map_div₀, map_pow, map_pow,
    div_eq_div_iff (pow_ne_zero _ q1) (pow_ne_zero _ q0)] at c
  apply GaussianInt.toComplex_injective
  simp only [map_mul, map_pow, GaussianInt.toComplex_star]
  exact c.symm

/-- Step 3, for positive exponents. -/
theorem step3_pos {e : ℤ} {n : P1 →₀ ℤ} (h : SameDir (product π e n) 1) (p : P1) : ¬ 0 < n p := by
  intro pos
  have hp := pi_prime hπ p
  have left : π p ∣ P π n := by
    have : p ∈ n.support := Finsupp.mem_support_iff.mpr pos.ne'
    exact (dvd_pow_self _ (by omega)).trans
      (Finset.dvd_prod_of_mem (fun p => π p ^ (n p).toNat) this)
  -- a prime over `q` that `π p` divides has `q = p`
  have same : ∀ q : P1, π p ∣ ((q : ℕ) : G) → q = p := fun q d =>
    Subtype.ext ((onePrime hp).unique ⟨q.2.1, d⟩ ⟨p.2.1, pi_mul hπ p ▸ dvd_mul_right _ _⟩)
  have d := step2 hπ h ▸ (dvd_pow left four_ne_zero).mul_right (star (Q π n) ^ 4)
  rcases hp.dvd_or_dvd d with d | d
  · have d := hp.dvd_of_dvd_pow d
    rw [P, star_prod] at d
    obtain ⟨q, -, d⟩ := _root_.Prime.exists_mem_finset_dvd hp d
    rw [star_pow] at d
    have d := hp.dvd_of_dvd_pow d
    obtain rfl := same q (pi_mul hπ q ▸ d.mul_left _)
    exact not_associated q.2.1 q.2.2 hp (norm_pi hπ q)
      (hp.associated_of_dvd (star_prime hp) d)
  · have d := hp.dvd_of_dvd_pow d
    rw [Q] at d
    obtain ⟨q, -, d⟩ := _root_.Prime.exists_mem_finset_dvd hp d
    have neg : n q < 0 := by
      by_contra c
      rw [show (-n q).toNat = 0 by omega, pow_zero] at d
      exact hp.not_isUnit (isUnit_of_dvd_one d)
    have d := hp.dvd_of_dvd_pow d
    obtain rfl := same q (pi_mul hπ q ▸ d.mul_right _)
    omega

/-- Step 3: all exponents `n_p` are `0`. For negative ones `P` and `Q` are exchanged. -/
theorem step3 {e : ℤ} {n : P1 →₀ ℤ} (h : SameDir (product π e n) 1) : n = 0 := by
  ext p
  have a := step3_pos hπ h p
  have b := step3_pos hπ (e := -e) (n := -n) (by
    rw [product_neg hπ]; simpa using h.inv) p
  simp only [neg_apply] at b
  simp only [zero_apply]
  omega

omit hπ in
theorem one_add_I_polar : (1 + I : ℂ) = (√2 : ℝ) * exp ((Real.pi / 4 : ℝ) * I) := by
  rw [exp_mul_I, ← ofReal_cos, ← ofReal_sin, Real.cos_pi_div_four, Real.sin_pi_div_four]
  have : ((√2 : ℝ) : ℂ) * (√2 : ℝ) = 2 := by
    rw [← ofReal_mul, Real.mul_self_sqrt (by norm_num)]; norm_num
  push_cast at this ⊢
  linear_combination (-(1 + I) / 2) * this

omit hπ in
/-- A complex number `exp (iθ)` has the direction of `1` only if `θ` is a multiple of `2π`. -/
theorem exp_dir {θ : ℝ} (h : SameDir (exp (θ * I)) 1) : ∃ k : ℤ, θ = k * (2 * Real.pi) := by
  obtain ⟨t, ht, h⟩ := h
  have t1 : t = 1 := by
    have := congrArg norm h
    rwa [norm_exp_ofReal_mul_I, mul_one, norm_real, Real.norm_of_nonneg ht.le, eq_comm] at this
  rw [t1, ofReal_one, mul_one, exp_eq_one_iff] at h
  obtain ⟨k, h⟩ := h
  refine ⟨k, ?_⟩
  have : (θ : ℂ) = ((k * (2 * Real.pi) : ℝ) : ℂ) := by
    push_cast
    exact mul_right_cancel₀ I_ne_zero (by rw [h]; ring)
  exact_mod_cast this

omit hπ in
/-- Step 4: the angle of `(1+i)^e` is `e` times an eighth of a turn. -/
theorem one_add_I_dir (e : ℤ) : SameDir ((1 + I) ^ e) (exp ((e * (Real.pi / 4) : ℝ) * I)) := by
  refine ⟨√2 ^ e, by positivity, ?_⟩
  rw [one_add_I_polar, mul_zpow, ← exp_intCast_mul]
  push_cast
  ring_nf

theorem step4 {e : ℤ} {n : P1 →₀ ℤ} : SameDir (product π e n) 1 ↔ n = 0 ∧ 8 ∣ e := by
  constructor
  · intro h
    obtain rfl := step3 hπ h
    rw [product_left] at h
    obtain ⟨k, hk⟩ := exp_dir ((one_add_I_dir e).symm.trans h)
    refine ⟨rfl, k, ?_⟩
    have := Real.pi_ne_zero
    have : (e : ℝ) = 8 * k := by field_simp at hk; linarith
    exact_mod_cast this
  · rintro ⟨rfl, k, rfl⟩
    have := product_mod hπ (8 * k) 0
    rwa [Int.mul_emod_right, product_zero] at this

theorem same_iff {e e' : ℤ} {n n' : P1 →₀ ℤ} :
    SameDir (product π e n) (product π e' n') ↔ n = n' ∧ 8 ∣ e - e' := by
  have q : product π (e - e') (n - n') = product π e n * (product π e' n')⁻¹ := by
    rw [sub_eq_add_neg, sub_eq_add_neg, product_add hπ, product_neg hπ]
  rw [← sub_eq_zero (a := n), ← step4 hπ, q]
  have ne := product_ne hπ e' n'
  constructor
  · intro h
    simpa [ne] using h.mul (.refl (product π e' n')⁻¹)
  · intro h
    simpa [ne] using h.mul (.refl (product π e' n'))

/-- Part (a). -/
theorem part_a (w : G) (hw : w ≠ 0) :
    ∃! x : Fin 8 × (P1 →₀ ℤ), SameDir (w : ℂ) (product π (x.1 : ℕ) x.2) := by
  obtain ⟨e, n, h⟩ := step1 hπ w hw
  have h := h.trans (product_mod hπ e n)
  refine ⟨(⟨(e % 8).toNat, by omega⟩, n), ?_, ?_⟩
  · simpa [Int.emod_nonneg] using h
  · rintro ⟨f, m⟩ h'
    obtain ⟨rfl, d⟩ := (same_iff hπ).mp (h'.symm.trans h)
    ext1
    · apply Fin.ext
      have := f.2
      simp only at d ⊢
      omega
    · rfl
end

/-! ## The group of directions -/

/-- The positive real numbers among the nonzero complex numbers. -/
def Pos : Subgroup ℂˣ where
  carrier := {z | SameDir z 1}
  one_mem' := .refl 1
  mul_mem' {a b} ha hb := by simpa using SameDir.mul ha hb
  inv_mem' {a} ha := by simpa using SameDir.inv ha

/-- The direction of a complex number `z ≠ 0`: its class modulo the positive real numbers. -/
noncomputable def dir (z : ℂ) (h : z ≠ 0) : ℂˣ ⧸ Pos := QuotientGroup.mk (Units.mk0 z h)

theorem dir_eq {z w : ℂ} (hz : z ≠ 0) (hw : w ≠ 0) : dir z hz = dir w hw ↔ SameDir z w := by
  rw [dir, dir, eq_comm, QuotientGroup.eq]
  change SameDir (((Units.mk0 w hw)⁻¹ * Units.mk0 z hz : ℂˣ) : ℂ) 1 ↔ _
  constructor
  · intro h; have := h.mul (.refl w)
    rwa [Units.val_mul, Units.val_inv_eq_inv_val, Units.val_mk0, Units.val_mk0, one_mul,
      mul_right_comm, inv_mul_cancel₀ hw, one_mul] at this
  · intro h; simpa [hw, mul_comm] using h.mul (.refl w⁻¹)

theorem dir_mul {z w : ℂ} (hz : z ≠ 0) (hw : w ≠ 0) :
    dir z hz * dir w hw = dir (z * w) (mul_ne_zero hz hw) := by
  rw [dir, dir, dir, ← QuotientGroup.mk_mul, Units.mk0_mul]

theorem coe_ne {w : G} (hw : w ≠ 0) : (w : ℂ) ≠ 0 := fun h => hw (GaussianInt.toComplex_eq_zero.mp h)

/-- The directions of the nonzero Gaussian integers. The inverse is the direction of the conjugate. -/
def directions : Subgroup (ℂˣ ⧸ Pos) where
  carrier := {d | ∃ (w : G) (h : w ≠ 0), d = dir w (coe_ne h)}
  one_mem' := ⟨1, one_ne_zero, by simp [dir]⟩
  mul_mem' := by
    rintro _ _ ⟨a, ha, rfl⟩ ⟨b, hb, rfl⟩
    exact ⟨a * b, mul_ne_zero ha hb, by simp only [dir_mul, map_mul]⟩
  inv_mem' := by
    rintro _ ⟨a, ha, rfl⟩
    have h : star a ≠ 0 := star_ne_zero.mpr ha
    refine ⟨star a, h, inv_eq_of_mul_eq_one_right ?_⟩
    have o : dir 1 one_ne_zero = 1 := by simp [dir]
    rw [dir_mul, ← o, dir_eq, GaussianInt.toComplex_star, mul_conj]
    exact .pos (normSq_pos.mpr (coe_ne ha))

section
variable {π : P1 → G} (hπ : NormChoice π)
include hπ

/-- Steps 4 and 5: the exponents add when directions are multiplied, and `e` counts modulo `8`. -/
theorem part_b : ∃ φ : Multiplicative (ZMod 8 × (P1 →₀ ℤ)) ≃* directions,
    ∀ (e : ℤ) (n : P1 →₀ ℤ),
      (φ (.ofAdd ((e : ZMod 8), n)) : ℂˣ ⧸ Pos) = dir (product π e n) (product_ne hπ e n) := by
  have rep : ∀ e : ZMod 8, ((e.cast : ℤ) : ZMod 8) = e := fun e => ZMod.intCast_zmod_cast e
  let f : ZMod 8 × (P1 →₀ ℤ) → ℂˣ ⧸ Pos := fun x => dir (product π x.1.cast x.2) (product_ne hπ _ _)
  have hf : ∀ (e : ℤ) n, f (e, n) = dir (product π e n) (product_ne hπ e n) := fun e n => by
    rw [dir_eq, same_iff hπ]
    exact ⟨rfl, (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ 8).mp (rep e).symm⟩
  let F : Multiplicative (ZMod 8 × (P1 →₀ ℤ)) →* ℂˣ ⧸ Pos := MonoidHom.mk' (fun x => f x.toAdd) (by
    intro x y
    obtain ⟨⟨a, n⟩, rfl⟩ := Multiplicative.ofAdd.surjective x
    obtain ⟨⟨b, m⟩, rfl⟩ := Multiplicative.ofAdd.surjective y
    rw [← rep a, ← rep b]
    simp only [← ofAdd_add, toAdd_ofAdd, Prod.mk_add_mk, ← Int.cast_add, hf, dir_mul,
      product_add hπ])
  have inj : Function.Injective F := by
    intro x y h
    obtain ⟨⟨a, n⟩, rfl⟩ := Multiplicative.ofAdd.surjective x
    obtain ⟨⟨b, m⟩, rfl⟩ := Multiplicative.ofAdd.surjective y
    obtain ⟨en, d⟩ := (same_iff hπ).mp ((dir_eq _ _).mp h)
    simp only [toAdd_ofAdd] at en d
    subst en
    rw [← rep a, ← rep b, (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ 8).mpr d]
  have ran : F.range = directions := by
    ext d
    constructor
    · rintro ⟨x, rfl⟩
      obtain ⟨⟨a, n⟩, rfl⟩ := Multiplicative.ofAdd.surjective x
      have gen : ∀ (z : G) (hz : z ≠ 0) (k : ℤ), dir ((z : ℂ) ^ k)
          (zpow_ne_zero _ (coe_ne hz)) ∈ directions := fun z hz k => by
        have : dir ((z : ℂ) ^ k) (zpow_ne_zero _ (coe_ne hz)) = dir z (coe_ne hz) ^ k := by
          rw [dir, dir, ← QuotientGroup.mk_zpow]; congr 1; ext; simp
        rw [this]
        exact zpow_mem (show dir z (coe_ne hz) ∈ directions from ⟨z, hz, rfl⟩) k
      have i0 : (1 + i : G) ≠ 0 := by decide
      have ic : ((1 + i : G) : ℂ) = 1 + I := by simp [i, GaussianInt.toComplex_def]
      suffices ∀ e : ℤ, ∀ n : P1 →₀ ℤ, dir (product π e n) (product_ne hπ e n) ∈ directions from
        this a.cast n
      intro e n
      induction n using Finsupp.induction with
      | zero => simpa only [product_left, ic] using gen (1 + i) i0 e
      | single_add p k n _ _ ih =>
        have := mul_mem (gen (π p) (pi_prime hπ p).ne_zero k) ih
        rw [dir_mul] at this
        convert this using 2
        rw [← product_single, ← product_add hπ, zero_add]
    · rintro ⟨w, hw, rfl⟩
      obtain ⟨e, n, h⟩ := step1 hπ w hw
      exact ⟨.ofAdd ((e : ZMod 8), n), (hf e n).trans ((dir_eq _ _).mpr h.symm)⟩
  exact ⟨(MonoidHom.ofInjective inj).trans (MulEquiv.subgroupCongr ran), fun e n => hf e n⟩

omit hπ in
/-- Step 6, first half: the angle is a rational multiple of `π` exactly if a power is positive. -/
theorem step6 {w : ℂ} (hw : w ≠ 0) :
    (∃ q : ℚ, arg w = q * Real.pi) ↔ ∃ m : ℕ, 1 ≤ m ∧ SameDir (w ^ m) 1 := by
  have pw : ∀ m : ℕ, SameDir (w ^ m) (exp ((m * arg w : ℝ) * I)) := fun m => by
    refine ⟨‖w‖ ^ m, by positivity, ?_⟩
    conv_lhs => rw [← norm_mul_exp_arg_mul_I w, mul_pow, ← exp_natCast_mul]
    push_cast; ring_nf
  constructor
  · rintro ⟨q, hq⟩
    refine ⟨2 * q.den, by have := q.pos; omega, (pw _).trans (.of_eq ?_)⟩
    rw [exp_eq_one_iff]
    refine ⟨q.num, ?_⟩
    have : (q : ℂ) * q.den = q.num := by exact_mod_cast q.mul_den_eq_num
    rw [hq]; push_cast
    linear_combination (2 * Real.pi * I) * this
  · rintro ⟨m, hm, h⟩
    obtain ⟨k, hk⟩ := exp_dir ((pw m).symm.trans h)
    refine ⟨2 * k / m, ?_⟩
    have : (m : ℝ) ≠ 0 := by positivity
    push_cast
    field_simp
    linarith

/-- Part (c). -/
theorem part_c (a b : ℤ) (h : ¬ (a = 0 ∧ b = 0)) :
    (∃ q : ℚ, arg (a + b * I) = q * Real.pi) ↔ a = 0 ∨ b = 0 ∨ |a| = |b| := by
  let w : G := ⟨a, b⟩
  have hw : w ≠ 0 := fun e => h (by simpa [w, Zsqrtd.ext_iff] using e)
  have cw : (w : ℂ) = a + b * I := GaussianInt.toComplex_def' a b
  rw [← cw, step6 (coe_ne hw)]
  obtain ⟨e, n, hd⟩ := step1 hπ w hw
  have pw : ∀ m : ℕ, SameDir ((w : ℂ) ^ m) 1 ↔ (m : ℤ) • n = 0 ∧ 8 ∣ (m : ℤ) * e := fun m => by
    rw [← step4 hπ, product_pow hπ]
    exact ⟨(hd.pow m).symm.trans, (hd.pow m).trans⟩
  constructor
  · rintro ⟨m, hm, hp⟩
    obtain rfl : n = 0 := (smul_eq_zero.mp ((pw m).mp hp).1).resolve_left (by omega)
    -- `w` has the direction of a power of `1+i`
    obtain ⟨t, ht, e1⟩ := hd.trans (product_mod hπ e 0)
    rw [cw, product_left] at e1
    have : e % 8 = 0 ∨ e % 8 = 1 ∨ e % 8 = 2 ∨ e % 8 = 3 ∨ e % 8 = 4 ∨ e % 8 = 5 ∨ e % 8 = 6 ∨
      e % 8 = 7 := by omega
    have split : ∀ k : ℕ, (1 + I : ℂ) ^ (k + 4) = -4 * (1 + I) ^ k := fun k => by
      rw [pow_add, four_one_add_I]; ring
    have cube : (1 + I : ℂ) ^ 3 = -2 + 2 * I := by
      rw [pow_succ, sq_one_add_I]; linear_combination 2 * I_sq
    have done : ∀ x y : ℝ, (a + b * I : ℂ) = t * (x + y * I) → x = 0 ∨ y = 0 ∨ x = y ∨ x = -y →
        a = 0 ∨ b = 0 ∨ |a| = |b| := by
      intro x y e1 c
      have ea : (a : ℝ) = t * x := by simpa using congrArg re e1
      have eb : (b : ℝ) = t * y := by simpa using congrArg im e1
      rcases c with rfl | rfl | rfl | rfl
      · left; simpa using ea
      · right; left; simpa using eb
      · right; right
        have : a = b := by exact_mod_cast ea.trans eb.symm
        rw [this]
      · right; right
        have : a = -b := by exact_mod_cast (show (a : ℝ) = -b by rw [ea, eb]; ring)
        rw [this, abs_neg]
    have r : ∀ k : ℕ, e % 8 = k → (a + b * I : ℂ) = t * (1 + I) ^ k := fun k hk => by
      rw [e1, hk, zpow_natCast]
    rcases this with c | c | c | c | c | c | c | c
    · exact done 1 0 (by rw [r 0 c]; simp) (by simp)
    · exact done 1 1 (by rw [r 1 c]; simp) (by simp)
    · exact done 0 2 (by rw [r 2 c, sq_one_add_I]; simp) (by simp)
    · exact done (-2) 2 (by rw [r 3 c, cube]; push_cast; ring) (by simp)
    · exact done (-4) 0 (by rw [r 4 c, four_one_add_I]; push_cast; ring) (by simp)
    · exact done (-4) (-4) (by rw [r 5 c, split 1]; push_cast; ring) (by simp)
    · exact done 0 (-8) (by rw [r 6 c, split 2, sq_one_add_I]; push_cast; ring) (by simp)
    · exact done 8 (-8) (by rw [r 7 c, split 3, cube]; push_cast; ring) (by simp)
  · -- on the axes and on the diagonals the eighth power is positive
    intro c
    refine ⟨8, by norm_num, ?_⟩
    have i8 : (I : ℂ) ^ 8 = 1 := by rw [show 8 = 4 * 2 from rfl, pow_mul, I_pow_four, one_pow]
    have p8 : ∀ x : ℤ, x ≠ 0 → ∀ s : ℝ, 0 < s → SameDir ((x : ℂ) ^ 8 * s) 1 := fun x hx s hs =>
      ⟨(x : ℝ) ^ 8 * s, by have : (x : ℝ) ≠ 0 := by exact_mod_cast hx
                           positivity, by push_cast; ring⟩
    have conj8 : (1 - I : ℂ) ^ 8 = 16 := by
      rw [show 8 = 2 * 4 from rfl, pow_mul, show (1 - I : ℂ) ^ 2 = -2 * I by
        linear_combination I_sq, mul_pow, I_pow_four]
      norm_num
    rw [cw]
    rcases c with rfl | rfl | c
    · have := p8 b (by tauto) 1 one_pos
      simpa [mul_pow, i8] using this
    · have := p8 a (by tauto) 1 one_pos
      simpa using this
    · rcases abs_eq_abs.mp c with rfl | rfl
      · have := p8 a (by tauto) 16 (by norm_num)
        rw [show (a + a * I : ℂ) = a * (1 + I) by ring, mul_pow, eight_one_add_I]
        simpa using this
      · have := p8 b (by simpa using h) 16 (by norm_num)
        rw [show (((-b : ℤ) : ℂ) + b * I : ℂ) = -(b * (1 - I)) by push_cast; ring,
          Even.neg_pow (by decide), mul_pow, conj8]
        simpa using this
end

/-- `ring.gauss.directions.proof`, with the statement `ring.gauss.directions`: a choice of the
`π_p` exists, and for every choice (a), (b), (c), the direction of `π̄_p` and the examples hold. -/
theorem directions_theorem :
    (∃ π, NormChoice π) ∧
    (∀ (z w : ℂ) (hz : z ≠ 0) (hw : w ≠ 0), (dir z hz = dir w hw ↔ SameDir z w) ∧
      dir z hz * dir w hw = dir (z * w) (mul_ne_zero hz hw)) ∧
    (∀ d, d ∈ directions ↔ ∃ (w : G) (h : w ≠ 0), d = dir w (coe_ne h)) ∧
    ∀ (π : P1 → G) (hπ : NormChoice π),
      (∀ p, dir (star (π p) : G) (coe_ne (star_ne_zero.mpr (pi_prime hπ p).ne_zero)) =
        (dir (π p) (pi_ne hπ p))⁻¹) ∧
      (∀ w : G, w ≠ 0 →
        ∃! x : Fin 8 × (P1 →₀ ℤ), SameDir (w : ℂ) (product π (x.1 : ℕ) x.2)) ∧
      (∃ φ : Multiplicative (ZMod 8 × (P1 →₀ ℤ)) ≃* directions,
        (φ (.ofAdd (1, 0)) : ℂˣ ⧸ Pos) = dir (1 + I) one_add_I_ne ∧
        (∀ p, (φ (.ofAdd (0, Finsupp.single p 1)) : ℂˣ ⧸ Pos) = dir (π p) (pi_ne hπ p)) ∧
        ∀ (e : ℤ) n, (φ (.ofAdd ((e : ZMod 8), n)) : ℂˣ ⧸ Pos) =
          dir (product π e n) (product_ne hπ e n)) ∧
      (∀ a b : ℤ, ¬ (a = 0 ∧ b = 0) →
        ((∃ q : ℚ, arg (a + b * I) = q * Real.pi) ↔ a = 0 ∨ b = 0 ∨ |a| = |b|)) ∧
      (∀ h5, π ⟨5, h5⟩ = ⟨2, 1⟩ → ((3 + I : ℂ) = (1 + I) * (2 - I) ∧
        SameDir (3 + I) (product π 1 (Finsupp.single ⟨5, h5⟩ (-1))))) ∧
      SameDir 3 1 := by
  refine ⟨?_, fun z w hz hw => ⟨dir_eq hz hw, dir_mul hz hw⟩, fun d => Iff.rfl, fun π hπ =>
    ⟨fun p => ?_, part_a hπ, ?_, part_c hπ, fun h5 e5 => ?_, 3, by norm_num, by norm_num⟩⟩
  · have : ∀ p : P1, ∃ z : G, z.norm = (p : ℕ) := fun p => by
      obtain ⟨z, -, -, n, -⟩ := Arche.Lessons.First.W8Whole.GaussianTable.step2 p.2.1 p.2.2
      exact ⟨z, by rw [← n, N, GaussianInt.abs_natCast_norm]⟩
    exact ⟨fun p => (this p).choose, fun p => (this p).choose_spec⟩
  · have : (dir (π p) (pi_ne hπ p))⁻¹ = dir (π p : ℂ)⁻¹ (inv_ne_zero (pi_ne hπ p)) := by
      rw [dir, dir, ← QuotientGroup.mk_inv]; congr 1; ext; simp
    rw [this, dir_eq, GaussianInt.toComplex_star]
    exact conj_dir hπ p
  · obtain ⟨φ, h⟩ := part_b hπ
    refine ⟨φ, ?_, fun p => ?_, h⟩
    · have := h 1 0
      simpa only [product_left, zpow_one, Int.cast_one] using this
    · have := h 0 (Finsupp.single p 1)
      simpa only [product_single, zpow_one, Int.cast_zero] using this
  · have e1 : (3 + I : ℂ) = (1 + I) * (2 - I) := by linear_combination I_sq
    refine ⟨e1, ?_⟩
    have c := conj_dir hπ ⟨5, h5⟩
    have s := product_add hπ 1 0 0 (Finsupp.single ⟨5, h5⟩ (-1))
    rw [add_zero, zero_add, product_left, product_single, zpow_one, zpow_neg_one] at s
    rw [s, e1]
    refine (SameDir.refl _).mul ?_
    rw [e5] at c ⊢
    have c2 : conj (2 : ℂ) = 2 := conj_ofNat 2
    simpa [GaussianInt.toComplex_def, ← sub_eq_add_neg, c2] using c

end Arche.Lessons.Next.N1Gaussian.Directions
