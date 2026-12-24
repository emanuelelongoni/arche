import Mathlib.Topology.Algebra.PontryaginDual
import Mathlib.Analysis.Complex.Circle
import Mathlib.Tactic
import Arche.Lessons.Padic.Expansion
import Arche.Lessons.Padic.InverseLimit

/-! Characters of the `p`-adic numbers (`nt.adeles.local-characters.proof`). The dual group of an
additive group `A` is Mathlib's `PontryaginDual` of `Multiplicative A`: the continuous
homomorphisms to the circle with the compact-open topology. -/

open Filter Topology Real FourierTransform
namespace Arche.Lessons.Adeles.LocalCharacters

noncomputable section

/-! ### The circle has no small subgroups -/

lemma far (t : ℝ) : ‖(Circle.exp t : ℂ) - 1‖ ^ 2 = 2 - 2 * Real.cos t := by
  rw [← Complex.normSq_eq_norm_sq, Circle.coe_exp, Complex.exp_mul_I, Complex.normSq_apply]
  simp only [Complex.sub_re, Complex.add_re, Complex.mul_re, Complex.I_re, Complex.I_im,
    Complex.sub_im, Complex.add_im, Complex.mul_im, Complex.one_re, Complex.one_im,
    Complex.cos_ofReal_re, Complex.cos_ofReal_im, Complex.sin_ofReal_re, Complex.sin_ofReal_im]
  nlinarith [Real.sin_sq_add_cos_sq t]

/-- Among `|φ|, 2|φ|, 4|φ|, …` the first number that is at least `π/3` is less than `2π/3`. -/
lemma power_far {t : ℝ} (h0 : t ≠ 0) (h1 : |t| < π / 3) :
    ∃ n : ℕ, 1 ≤ ‖((Circle.exp t ^ n : Circle) : ℂ) - 1‖ := by
  have ex : ∃ k : ℕ, π / 3 ≤ 2 ^ k * |t| := by
    obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt (π / 3 / |t|) (one_lt_two (α := ℝ))
    exact ⟨k, by rw [div_lt_iff₀ (abs_pos.mpr h0)] at hk; exact hk.le⟩
  classical
  let k := Nat.find ex
  have hk : π / 3 ≤ 2 ^ k * |t| := Nat.find_spec ex
  have pos : k ≠ 0 := by
    intro e
    rw [e] at hk
    linarith
  obtain ⟨j, hj⟩ := Nat.exists_eq_succ_of_ne_zero pos
  have before : 2 ^ j * |t| < π / 3 := not_le.mp (Nat.find_min ex (by omega : j < k))
  have up : 2 ^ k * |t| < 2 * (π / 3) := by rw [hj, pow_succ]; linarith
  refine ⟨2 ^ k, ?_⟩
  have e : Circle.exp t ^ (2 ^ k) = Circle.exp (2 ^ k * t) := by
    rw [← Circle.exp_nsmul]
    simp
  rw [e]
  have c : Real.cos (2 ^ k * t) ≤ 1 / 2 := by
    rw [← Real.cos_abs, abs_mul, abs_of_pos (by positivity : (0:ℝ) < 2 ^ k), ← Real.cos_pi_div_three]
    exact Real.cos_le_cos_of_nonneg_of_le_pi (by positivity) (by linarith [pi_pos]) hk
  have := far (2 ^ k * t)
  nlinarith [norm_nonneg ((Circle.exp (2 ^ k * t) : ℂ) - 1)]

/-- Every subgroup of the circle inside `{z : |z - 1| < 1}` is trivial. -/
lemma noSmallSubgroup (S : Subgroup Circle) (h : ∀ z ∈ S, ‖(z : ℂ) - 1‖ < 1) : S = ⊥ := by
  rw [Subgroup.eq_bot_iff_forall]
  intro z hz
  obtain ⟨t, rfl, ht⟩ : ∃ t, Circle.exp t = z ∧ |t| ≤ π :=
    ⟨Complex.arg z, Circle.exp_arg z, Complex.abs_arg_le_pi _⟩
  by_contra ne
  have t0 : t ≠ 0 := by rintro rfl; exact ne Circle.exp_zero
  have small : |t| < π / 3 := by
    by_contra big
    have c : Real.cos t ≤ 1 / 2 := by
      rw [← Real.cos_abs, ← Real.cos_pi_div_three]
      exact Real.cos_le_cos_of_nonneg_of_le_pi (by positivity) ht (not_lt.mp big)
    have := far t
    have := h _ hz
    nlinarith [norm_nonneg ((Circle.exp t : ℂ) - 1)]
  obtain ⟨n, hn⟩ := power_far t0 small
  exact absurd (h _ (S.pow_mem hz n)) (not_lt.mpr hn)

/-! ### The dual group and the characters `x ↦ ψ(xy)` -/

abbrev Dual (A : Type*) [AddCommGroup A] [TopologicalSpace A] := PontryaginDual (Multiplicative A)

section dual
variable {A : Type*} [AddCommGroup A] [TopologicalSpace A]

/-- The value of a character at an element of the additive group. -/
def at' (χ : Dual A) (x : A) : Circle := χ (Multiplicative.ofAdd x)

@[simp] lemma at_zero (χ : Dual A) : at' χ 0 = 1 := map_one χ
lemma at_add (χ : Dual A) (x y : A) : at' χ (x + y) = at' χ x * at' χ y := map_mul χ _ _
lemma at_neg (χ : Dual A) (x : A) : at' χ (-x) = (at' χ x)⁻¹ := map_inv χ _
lemma at_sub (χ : Dual A) (x y : A) : at' χ (x - y) = at' χ x / at' χ y := map_div χ _ _
lemma at_nsmul (χ : Dual A) (n : ℕ) (x : A) : at' χ (n • x) = at' χ x ^ n := map_pow χ _ _
lemma at_cont (χ : Dual A) : Continuous (at' χ) := (map_continuous χ).comp continuous_ofAdd
lemma at_ext {χ η : Dual A} (h : ∀ x, at' χ x = at' η x) : χ = η :=
  PontryaginDual.ext fun a => h a.toAdd

/-- A character that is near `1` on a subgroup is trivial there. -/
lemma trivialOn (χ : Dual A) (U : AddSubgroup A) (h : ∀ x ∈ U, ‖(at' χ x : ℂ) - 1‖ < 1) :
    ∀ x ∈ U, at' χ x = 1 := by
  let f : Multiplicative A →* Circle := (χ : Multiplicative A →* Circle)
  have := noSmallSubgroup ((AddSubgroup.toSubgroup U).map f) (by
    rintro _ ⟨x, hx, rfl⟩
    exact h x.toAdd hx)
  intro x hx
  have m : at' χ x ∈ (AddSubgroup.toSubgroup U).map f := ⟨Multiplicative.ofAdd x, hx, rfl⟩
  rwa [this, Subgroup.mem_bot] at m

/-- A homomorphism to the circle that is continuous at `0` is a character. -/
def ofHom (f : A → Circle) (add : ∀ x y, f (x + y) = f x * f y) (c : Continuous f) : Dual A :=
  ({ toFun := fun x => f x.toAdd
     map_one' := by
      have := add 0 0
      rw [add_zero] at this
      exact left_eq_mul.mp this
     map_mul' := fun x y => add _ _
     continuous_toFun := c.comp continuous_toAdd } : Multiplicative A →ₜ* Circle)

@[simp] lemma at_ofHom (f : A → Circle) (add c) (x : A) : at' (ofHom f add c) x = f x := rfl

/-- The neighbourhoods of the trivial character in the compact-open topology, as in the text. -/
lemma nhds_one {S : Set (Dual A)} : S ∈ 𝓝 (1 : Dual A) ↔
    ∃ C : Set A, IsCompact C ∧ ∃ e > 0, ∀ χ : Dual A,
      (∀ x ∈ C, ‖(at' χ x : ℂ) - 1‖ < e) → χ ∈ S := by
  have b := (nhds_basis_uniformity' (Metric.uniformity_basis_dist (α := Circle)
    |>.compactConvergenceUniformity (α := Multiplicative A)) (x := (1 : Dual A).toContinuousMap)).comap
      (ContinuousMonoidHom.toContinuousMap : (Multiplicative A →ₜ* Circle) → _)
  have e : 𝓝 (1 : Dual A) = comap
      (ContinuousMonoidHom.toContinuousMap : (Multiplicative A →ₜ* Circle) → _)
      (𝓝 (1 : Dual A).toContinuousMap) :=
    (ContinuousMonoidHom.isInducing_toContinuousMap _ _).nhds_eq_comap _
  refine (Filter.ext_iff.mp e S).trans (b.mem_iff.trans ?_)
  have d (z : Circle) : dist 1 z = ‖(z : ℂ) - 1‖ := by
    rw [dist_comm]
    change dist (z : ℂ) ((1 : Circle) : ℂ) = _
    rw [dist_eq_norm, Circle.coe_one]
  constructor
  · rintro ⟨⟨C, e⟩, ⟨hC, he⟩, h⟩
    refine ⟨Multiplicative.ofAdd ⁻¹' C, hC, e, he, fun χ hχ => h ?_⟩
    intro x hx
    change dist 1 (χ x) < e
    rw [d]
    exact hχ x.toAdd hx
  · rintro ⟨C, hC, e, he, h⟩
    refine ⟨⟨Multiplicative.toAdd ⁻¹' C, e⟩, ⟨hC, he⟩, fun χ hχ => h χ ?_⟩
    intro x hx
    have := hχ (Multiplicative.ofAdd x) hx
    change dist 1 (χ (Multiplicative.ofAdd x)) < e at this
    rwa [d] at this
end dual

section twist
variable {A : Type*} [CommRing A] [TopologicalSpace A] [IsTopologicalRing A]

/-- The character `x ↦ ψ(xy)`. -/
def twist (ψ : Dual A) (y : A) : Dual A :=
  ofHom (fun x => at' ψ (x * y)) (fun a b => by rw [add_mul, at_add])
    ((at_cont ψ).comp (continuous_mul_const y))

@[simp] lemma at_twist (ψ : Dual A) (y x : A) : at' (twist ψ y) x = at' ψ (x * y) := rfl

def twistHom (ψ : Dual A) : Multiplicative A →* Dual A where
  toFun y := twist ψ y.toAdd
  map_one' := at_ext fun x => by
    change at' ψ (x * 0) = 1
    rw [mul_zero, at_zero]
  map_mul' a b := at_ext fun x => by
    change at' ψ (x * (a.toAdd + b.toAdd)) = at' ψ (x * a.toAdd) * at' ψ (x * b.toAdd)
    rw [mul_add, at_add]

/-- To show that `y ↦ ψ(· y)` is a homeomorphism one compares neighbourhoods of `0` and of the
trivial character. -/
lemma homeomorph (ψ : Dual A) (ex : ∀ χ : Dual A, ∃! y, ∀ x, at' χ x = at' ψ (x * y))
    (h1 : ∀ C : Set A, IsCompact C → ∀ e > 0, ∀ᶠ y in 𝓝 (0 : A),
      ∀ x ∈ C, ‖(at' ψ (x * y) : ℂ) - 1‖ < e)
    (h2 : ∀ U ∈ 𝓝 (0 : A), ∃ C : Set A, IsCompact C ∧ ∃ e > 0,
      ∀ y, (∀ x ∈ C, ‖(at' ψ (x * y) : ℂ) - 1‖ < e) → y ∈ U) :
    ∃ F : Multiplicative A ≃ₜ* Dual A, ∀ y x : A,
      at' (F (Multiplicative.ofAdd y)) x = at' ψ (x * y) := by
  have bij : Function.Bijective (twistHom ψ) := by
    constructor
    · intro a b h
      exact (ex (twist ψ a.toAdd)).unique (fun x => rfl)
        (fun x => congrArg (fun c : Dual A => at' c x) h)
    · intro χ
      obtain ⟨y, hy, _⟩ := ex χ
      exact ⟨Multiplicative.ofAdd y, at_ext fun x => (hy x).symm⟩
  let E := MulEquiv.ofBijective (twistHom ψ) bij
  have c1 : Continuous E := by
    apply continuous_of_continuousAt_one E
    intro S hS
    rw [map_one] at hS
    obtain ⟨C, hC, e, he, h⟩ := nhds_one.mp hS
    exact (h1 C hC e he).mono fun y hy => h (twist ψ y) hy
  have c2 : Continuous E.symm := by
    apply continuous_of_continuousAt_one E.symm
    intro U hU
    rw [map_one] at hU
    obtain ⟨C, hC, e, he, h⟩ := h2 U hU
    refine nhds_one.mpr ⟨C, hC, e, he, fun χ hχ => ?_⟩
    obtain ⟨y, rfl⟩ := E.surjective χ
    change E.symm (E y) ∈ U
    rw [E.symm_apply_apply]
    exact h y.toAdd hχ
  exact ⟨{ E with continuous_toFun := c1, continuous_invFun := c2 }, fun y x => rfl⟩
end twist

/-! ### Step 1: the standard character -/
variable (p : ℕ) [hp : Fact p.Prime]

/-- `r` is a rational number whose denominator is a power of `p`, and `x - r ∈ ℤ_p`. -/
def IsPart (x : ℚ_[p]) (r : ℚ) : Prop := (∃ n : ℕ, r.den = p ^ n) ∧ ‖x - r‖ ≤ 1

variable {p}

lemma den_add {r s : ℚ} (hr : ∃ n : ℕ, r.den = p ^ n) (hs : ∃ n : ℕ, s.den = p ^ n) :
    ∃ n : ℕ, (r + s).den = p ^ n := by
  obtain ⟨a, ha⟩ := hr
  obtain ⟨b, hb⟩ := hs
  have := Rat.add_den_dvd r s
  rw [ha, hb, ← pow_add, Nat.dvd_prime_pow hp.out] at this
  exact this.imp fun _ h => h.2

omit hp in
lemma den_neg {r : ℚ} (hr : ∃ n : ℕ, r.den = p ^ n) : ∃ n : ℕ, (-r).den = p ^ n := by
  simpa using hr

lemma den_frac (a : ℤ) (n : ℕ) : ∃ k : ℕ, ((a : ℚ) / (p : ℚ) ^ n).den = p ^ k := by
  have := Rat.den_dvd a ((p : ℤ) ^ n)
  rw [show ((p : ℤ) ^ n : ℤ) = ((p ^ n : ℕ) : ℤ) by push_cast; rfl, Int.natCast_dvd_natCast,
    Nat.dvd_prime_pow hp.out] at this
  obtain ⟨k, _, hk⟩ := this
  exact ⟨k, by rw [← hk, Rat.divInt_eq_div]; push_cast; rfl⟩

/-- A rational number that lies in `ℤ_p` and whose denominator is a power of `p` is an integer. -/
lemma integer {r : ℚ} (hr : ∃ n : ℕ, r.den = p ^ n) (h : ‖(r : ℚ_[p])‖ ≤ 1) :
    ∃ m : ℤ, r = m := by
  have nd := (Padic.norm_rat_le_one_iff_padicValuation_le_one p).mp h
  rw [Rat.padicValuation_le_one_iff] at nd
  obtain ⟨n, hn⟩ := hr
  have : r.den = 1 := by
    rcases Nat.eq_zero_or_pos n with rfl | pos
    · simpa using hn
    · exact absurd (hn ▸ dvd_pow_self p pos.ne') nd
  exact ⟨r.num, (Rat.den_eq_one_iff r).mp this |>.symm⟩

/-- The part exists: the terms with negative exponents in the expansion of `x`. -/
lemma part_exists (x : ℚ_[p]) : ∃ r, IsPart p x r := by
  have nz : (p : ℚ_[p]) ≠ 0 := Nat.cast_ne_zero.mpr hp.out.ne_zero
  obtain ⟨n, hn⟩ : ∃ n : ℕ, ‖(p : ℚ_[p]) ^ n * x‖ ≤ 1 := by
    have : Tendsto (fun n : ℕ => (p : ℚ_[p]) ^ n * x) atTop (𝓝 0) := by
      simpa using (tendsto_pow_atTop_nhds_zero_of_norm_lt_one
        (Padic.norm_p_lt_one (p := p))).mul_const x
    have := this.norm.eventually (gt_mem_nhds (by simp : ‖(0 : ℚ_[p])‖ < 1))
    exact this.exists.imp fun _ => le_of_lt
  obtain ⟨d, hd⟩ := Padic.Expansion.represent (⟨_, hn⟩ : ℤ_[p])
  have s := Padic.Expansion.splitAtN d n
  refine ⟨((Padic.Expansion.pref d n : ℕ) : ℤ) / (p : ℚ) ^ n, den_frac _ _, ?_⟩
  have : x - (((Padic.Expansion.pref d n : ℕ) : ℤ) / (p : ℚ) ^ n : ℚ) =
      Padic.Expansion.val (Padic.Expansion.shift d n) := by
    rw [hd] at s
    change (p : ℚ_[p]) ^ n * x = _ at s
    push_cast
    field_simp
    linear_combination s
  rw [this]
  exact Padic.Expansion.integral _

lemma le_one_sub {a b : ℚ_[p]} (ha : ‖a‖ ≤ 1) (hb : ‖b‖ ≤ 1) : ‖a - b‖ ≤ 1 := by
  rw [sub_eq_add_neg]
  exact (Padic.nonarchimedean _ _).trans (max_le ha (by rwa [norm_neg]))

lemma value_eq {a b : ℝ} : 𝐞 a = 𝐞 b ↔ ∃ m : ℤ, a = b + m := by
  rw [Real.fourierChar_apply', Real.fourierChar_apply', Circle.exp_eq_exp]
  refine exists_congr fun m => ⟨fun h => ?_, fun h => by rw [h]; ring⟩
  have : 2 * π * (a - (b + m)) = 0 := by linear_combination h
  linarith [(mul_eq_zero.mp this).resolve_left (by positivity)]

lemma value_one {a : ℝ} : 𝐞 a = 1 ↔ ∃ m : ℤ, a = m := by
  rw [← AddChar.map_zero_eq_one 𝐞, value_eq]
  simp

lemma same_value {x : ℚ_[p]} {r s : ℚ} (hr : IsPart p x r) (hs : IsPart p x s) :
    𝐞 (r : ℝ) = 𝐞 (s : ℝ) := by
  obtain ⟨m, hm⟩ := integer (p := p) (r := r - s)
    (by rw [sub_eq_add_neg]; exact den_add hr.1 (den_neg hs.1)) (by
      have : ((r - s : ℚ) : ℚ_[p]) = (x - s) - (x - r) := by push_cast; ring
      rw [this]
      exact le_one_sub hs.2 hr.2)
  refine value_eq.mpr ⟨m, ?_⟩
  have : r = s + m := by linarith
  rw [this]; push_cast; ring

/-- `ψ_p(x) = e^{2πir}`. -/
def psiFun (x : ℚ_[p]) : Circle := 𝐞 (((part_exists x).choose : ℚ) : ℝ)

lemma psiFun_eq {x : ℚ_[p]} {r : ℚ} (h : IsPart p x r) : psiFun x = 𝐞 (r : ℝ) :=
  same_value (part_exists x).choose_spec h

lemma psiFun_add (x y : ℚ_[p]) : psiFun (x + y) = psiFun x * psiFun y := by
  obtain ⟨r, hr⟩ := part_exists x
  obtain ⟨s, hs⟩ := part_exists y
  have h : IsPart p (x + y) (r + s) := by
    refine ⟨den_add hr.1 hs.1, ?_⟩
    rw [show x + y - ((r + s : ℚ) : ℚ_[p]) = (x - r) + (y - s) by push_cast; ring]
    exact (Padic.nonarchimedean _ _).trans (max_le hr.2 hs.2)
  rw [psiFun_eq h, psiFun_eq hr, psiFun_eq hs, ← AddChar.map_add_eq_mul]
  push_cast
  rfl

lemma psiFun_one_iff (x : ℚ_[p]) : psiFun x = 1 ↔ ‖x‖ ≤ 1 := by
  obtain ⟨r, hr⟩ := part_exists x
  rw [psiFun_eq hr, value_one]
  constructor
  · rintro ⟨m, hm⟩
    have hm : r = m := by exact_mod_cast hm
    have := hr.2
    rw [hm, Rat.cast_intCast] at this
    rw [show x = (x - m) + m by ring]
    exact (Padic.nonarchimedean _ _).trans (max_le this (Padic.norm_int_le_one m))
  · intro h
    obtain ⟨m, hm⟩ := integer hr.1 (by
      rw [show (r : ℚ_[p]) = x - (x - r) by ring]
      exact le_one_sub h hr.2)
    exact ⟨m, by rw [hm]; simp⟩

/-- As the kernel is open, `ψ_p` is continuous. -/
lemma psiFun_cont : Continuous (psiFun (p := p)) := by
  rw [continuous_iff_continuousAt]
  intro x
  apply (continuousAt_const (y := psiFun x)).congr
  filter_upwards [Metric.ball_mem_nhds x one_pos] with y hy
  rw [Metric.mem_ball, dist_eq_norm] at hy
  rw [show y = x + (y - x) by ring, psiFun_add, (psiFun_one_iff _).mpr hy.le, mul_one]

variable (p) in
/-- The standard character `ψ_p`. -/
def psi : Dual ℚ_[p] := ofHom psiFun psiFun_add psiFun_cont

lemma psi_eq {x : ℚ_[p]} {r : ℚ} (h : IsPart p x r) : at' (psi p) x = 𝐞 (r : ℝ) := psiFun_eq h
lemma psi_one_iff (x : ℚ_[p]) : at' (psi p) x = 1 ↔ ‖x‖ ≤ 1 := psiFun_one_iff x

/-! ### Step 2: a character is trivial on a ball -/

variable (p) in
/-- The group `p^k ℤ_p`. -/
def ball (k : ℤ) : AddSubgroup ℚ_[p] where
  carrier := {x | ‖x‖ ≤ (p : ℝ) ^ (-k)}
  zero_mem' := by simp only [Set.mem_ofPred_eq, norm_zero]; positivity
  add_mem' ha hb := (Padic.nonarchimedean _ _).trans (max_le ha hb)
  neg_mem' h := by simpa using h

lemma mem_ball {k : ℤ} {x : ℚ_[p]} : x ∈ ball p k ↔ ‖x‖ ≤ (p : ℝ) ^ (-k) := Iff.rfl

lemma one_lt_p : (1 : ℝ) < p := by exact_mod_cast hp.out.one_lt

lemma small_radius {e : ℝ} (he : 0 < e) : ∃ n : ℕ, (p : ℝ) ^ (-(n : ℤ)) < e := by
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one he (inv_lt_one_of_one_lt₀ (one_lt_p (p := p)))
  exact ⟨n, by rwa [zpow_neg, zpow_natCast, ← inv_pow]⟩

lemma trivial_ball (χ : Dual ℚ_[p]) : ∃ k : ℤ, ∀ x ∈ ball p k, at' χ x = 1 := by
  have c : ∀ᶠ x in 𝓝 (0 : ℚ_[p]), ‖(at' χ x : ℂ) - 1‖ < 1 := by
    have : Continuous fun x => ‖(at' χ x : ℂ) - 1‖ :=
      ((continuous_subtypeVal.comp (at_cont χ)).sub continuous_const).norm
    exact this.tendsto 0 |>.eventually (gt_mem_nhds (by simp))
  obtain ⟨e, he, h⟩ := Metric.eventually_nhds_iff.mp c
  obtain ⟨n, hn⟩ := small_radius (p := p) he
  exact ⟨n, trivialOn χ _ fun x hx => h (by rw [dist_zero_right]; exact lt_of_le_of_lt hx hn)⟩

/-! ### Step 3: existence -/

lemma root_value {z : Circle} {N : ℕ} (hN : 0 < N) (h : z ^ N = 1) :
    ∃ r : ℤ, 0 ≤ r ∧ r < N ∧ z = 𝐞 ((r : ℝ) / N) := by
  have N0 : (N : ℝ) ≠ 0 := by positivity
  obtain ⟨t, rfl⟩ := Circle.exp_surjective z
  rw [← Circle.exp_nsmul, Circle.exp_eq_one] at h
  obtain ⟨m, hm⟩ := h
  rw [nsmul_eq_mul] at hm
  have e : Circle.exp t = 𝐞 ((m : ℝ) / N) := by
    rw [Real.fourierChar_apply']
    congr 1
    field_simp
    linear_combination hm
  refine ⟨m % N, Int.emod_nonneg _ (by omega), Int.emod_lt_of_pos _ (by omega), ?_⟩
  rw [e, value_eq]
  refine ⟨m / N, ?_⟩
  have := Int.emod_add_mul_ediv m N
  have : (m : ℝ) = (m % N : ℤ) + N * (m / N : ℤ) := by exact_mod_cast this.symm
  field_simp
  linear_combination this

lemma at_zsmul (χ : Dual ℚ_[p]) (n : ℤ) (x : ℚ_[p]) : at' χ (n * x) = at' χ x ^ n := by
  rw [← zsmul_eq_mul]
  exact map_zpow χ _ _

/-- Existence for a character that is trivial on `ℤ_p`: its values at the numbers `p^{-n}` are
given by compatible remainders `r_n`, and these belong to a `p`-adic integer. -/
lemma exists_unramified (χ : Dual ℚ_[p]) (h : ∀ x : ℚ_[p], ‖x‖ ≤ 1 → at' χ x = 1) :
    ∃ y : ℚ_[p], ∀ x, at' χ x = at' (psi p) (x * y) := by
  have nz : (p : ℚ_[p]) ≠ 0 := Nat.cast_ne_zero.mpr hp.out.ne_zero
  have nzr : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hp.out.ne_zero
  have root (n : ℕ) : at' χ ((p : ℚ_[p]) ^ n)⁻¹ ^ (p ^ n) = 1 := by
    rw [← at_nsmul, nsmul_eq_mul]
    push_cast
    rw [mul_inv_cancel₀ (pow_ne_zero _ nz)]
    exact h 1 (by simp)
  choose r _ _ hr using fun n => root_value (pow_pos hp.out.pos n) (root n)
  have step (n : ℕ) : ((p ^ n : ℕ) : ℤ) ∣ r (n + 1) - r n := by
    have : at' χ ((p : ℚ_[p]) ^ (n + 1))⁻¹ ^ p = at' χ ((p : ℚ_[p]) ^ n)⁻¹ := by
      rw [← at_nsmul, nsmul_eq_mul]
      congr 1
      field_simp
      ring
    rw [hr, hr, ← AddChar.map_nsmul_eq_pow, value_eq] at this
    obtain ⟨m, hm⟩ := this
    refine ⟨m, ?_⟩
    have : (r (n + 1) : ℝ) - r n = p ^ n * m := by
      rw [nsmul_eq_mul] at hm
      push_cast at hm
      have e : (p : ℝ) * (r (n + 1) / p ^ (n + 1)) = r (n + 1) / p ^ n := by
        rw [pow_succ]; field_simp
      rw [e] at hm
      field_simp at hm
      linear_combination hm
    exact_mod_cast this
  obtain ⟨y, hy⟩ := (Padic.InverseLimit.inverseLimit (p := p)).2.1.2
    ⟨fun n => (r n : ZMod (p ^ n)), fun n => by
      rw [map_intCast]
      exact ((ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).mpr (step n)).symm⟩
  have near (n : ℕ) : ‖(y : ℚ_[p]) - r n‖ ≤ ((p : ℝ) ^ n)⁻¹ := by
    have := (Padic.InverseLimit.close n y (r n : ℤ_[p])).mp (by
      rw [show Padic.InverseLimit.red p n (r n : ℤ_[p]) = (r n : ZMod (p ^ n)) from map_intCast _ _]
      exact congrFun (congrArg Subtype.val hy) n)
    rw [dist_eq_norm, Padic.InverseLimit.radius, inv_pow] at this
    simpa [← PadicInt.norm_coe] using this
  have agree (n : ℕ) : at' χ ((p : ℚ_[p]) ^ n)⁻¹ = at' (psi p) (((p : ℚ_[p]) ^ n)⁻¹ * y) := by
    have part : IsPart p (((p : ℚ_[p]) ^ n)⁻¹ * y) ((r n : ℚ) / (p : ℚ) ^ n) := by
      refine ⟨den_frac _ _, ?_⟩
      push_cast
      rw [show ((p : ℚ_[p]) ^ n)⁻¹ * y - r n / (p : ℚ_[p]) ^ n =
        ((p : ℚ_[p]) ^ n)⁻¹ * (y - r n) by ring, norm_mul, norm_inv, norm_pow, Padic.norm_p, inv_pow,
        inv_inv]
      calc _ ≤ (p : ℝ) ^ n * ((p : ℝ) ^ n)⁻¹ := by gcongr; exact near n
        _ = 1 := mul_inv_cancel₀ (pow_ne_zero _ nzr)
    rw [hr, psi_eq part]
    push_cast
    rfl
  refine ⟨y, fun x => ?_⟩
  obtain ⟨s, ⟨n, hn⟩, hs⟩ := part_exists x
  have sform : (s : ℚ_[p]) = s.num * ((p : ℚ_[p]) ^ n)⁻¹ := by
    conv_lhs => rw [← Rat.num_div_den s, hn]
    push_cast
    ring
  have split : x = s.num * ((p : ℚ_[p]) ^ n)⁻¹ + (x - s) := by rw [← sform]; ring
  have last : at' (psi p) ((x - s) * y) = 1 := by
    rw [psi_one_iff, norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) hs).trans y.2
  rw [split, at_add, h _ hs, mul_one, at_zsmul, agree, add_mul, at_add, last, mul_one, mul_assoc,
    at_zsmul]

lemma existence (χ : Dual ℚ_[p]) : ∃ y : ℚ_[p], ∀ x, at' χ x = at' (psi p) (x * y) := by
  have nz : (p : ℚ_[p]) ≠ 0 := Nat.cast_ne_zero.mpr hp.out.ne_zero
  obtain ⟨k, hk⟩ := trivial_ball χ
  obtain ⟨y, hy⟩ := exists_unramified (twist χ ((p : ℚ_[p]) ^ k)) (fun x hx => by
    rw [at_twist]
    apply hk
    rw [mem_ball, norm_mul, Padic.norm_p_zpow]
    exact mul_le_of_le_one_left (by positivity) hx)
  refine ⟨(p : ℚ_[p]) ^ (-k) * y, fun x => ?_⟩
  have := hy (x * (p : ℚ_[p]) ^ (-k))
  rw [at_twist, mul_assoc, ← zpow_add₀ nz, neg_add_cancel, zpow_zero, mul_one] at this
  rw [this, mul_assoc]

/-! ### Step 4: uniqueness -/

lemma uniqueness {y z : ℚ_[p]} (h : ∀ x, at' (psi p) (x * y) = at' (psi p) (x * z)) : y = z := by
  have nz : (p : ℚ_[p]) ≠ 0 := Nat.cast_ne_zero.mpr hp.out.ne_zero
  by_contra ne
  have d : y - z ≠ 0 := sub_ne_zero.mpr ne
  have one : at' (psi p) ((p : ℚ_[p])⁻¹) = 1 := by
    have e : (p : ℚ_[p])⁻¹ = (p * (y - z))⁻¹ * y - (p * (y - z))⁻¹ * z := by field_simp
    rw [e, at_sub, h, div_self']
  have part : IsPart p ((p : ℚ_[p])⁻¹) (((1 : ℤ) : ℚ) / (p : ℚ) ^ 1) :=
    ⟨den_frac _ _, by simp⟩
  rw [psi_eq part, value_one] at one
  obtain ⟨m, hm⟩ := one
  have hm : (1 : ℝ) = m * p := by
    have : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hp.out.ne_zero
    push_cast at hm
    field_simp at hm
    linear_combination hm
  have hm : (1 : ℤ) = m * p := by exact_mod_cast hm
  have : (p : ℤ) = 1 := Int.eq_one_of_dvd_one (by positivity) ⟨m, by linarith⟩
  exact hp.out.one_lt.ne' (by exact_mod_cast this)

/-! ### Step 5: the topology -/

lemma near_zero (C : Set ℚ_[p]) (hC : IsCompact C) (e : ℝ) (he : 0 < e) :
    ∀ᶠ y in 𝓝 (0 : ℚ_[p]), ∀ x ∈ C, ‖(at' (psi p) (x * y) : ℂ) - 1‖ < e := by
  obtain ⟨R, hR⟩ := hC.isBounded.exists_norm_le
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt R (one_lt_p (p := p))
  have pos : (0 : ℝ) < p ^ n := pow_pos (one_pos.trans one_lt_p) n
  filter_upwards [Metric.ball_mem_nhds (0 : ℚ_[p]) (inv_pos.mpr pos)] with y hy x hx
  rw [mem_ball_zero_iff] at hy
  have : at' (psi p) (x * y) = 1 := by
    rw [psi_one_iff, norm_mul]
    calc _ ≤ (p : ℝ) ^ n * ((p : ℝ) ^ n)⁻¹ := by
          gcongr
          exact (hR x hx).trans hn.le
      _ = 1 := mul_inv_cancel₀ pos.ne'
  rw [this]
  simpa using he

/-- If `|ψ_p(xy) - 1| < 1` on `p^k ℤ_p`, then `p^k y ∈ ℤ_p`. -/
lemma small_on_ball {k : ℤ} {y : ℚ_[p]}
    (h : ∀ x ∈ ball p k, ‖(at' (psi p) (x * y) : ℂ) - 1‖ < 1) : ‖y‖ ≤ (p : ℝ) ^ k := by
  have pos : (0 : ℝ) < p := one_pos.trans one_lt_p
  have := trivialOn (twist (psi p) y) (ball p k) h ((p : ℚ_[p]) ^ k)
    (by rw [mem_ball, Padic.norm_p_zpow])
  rw [at_twist, psi_one_iff, norm_mul, Padic.norm_p_zpow, zpow_neg, inv_mul_le_iff₀ (by positivity),
    mul_one] at this
  exact this

/-- nt.adeles.local-characters.proof -/
theorem localCharacters :
    (∀ x : ℚ_[p], (∃ r, IsPart p x r) ∧ ∀ r, IsPart p x r → at' (psi p) x = 𝐞 (r : ℝ)) ∧
    (∀ x : ℚ_[p], at' (psi p) x = 1 ↔ ‖x‖ ≤ 1) ∧
    (∀ χ : Dual ℚ_[p], ∃! y : ℚ_[p], ∀ x, at' χ x = at' (psi p) (x * y)) ∧
    ∃ F : Multiplicative ℚ_[p] ≃ₜ* Dual ℚ_[p], ∀ y x : ℚ_[p],
      at' (F (Multiplicative.ofAdd y)) x = at' (psi p) (x * y) := by
  have ex (χ : Dual ℚ_[p]) : ∃! y : ℚ_[p], ∀ x, at' χ x = at' (psi p) (x * y) := by
    obtain ⟨y, hy⟩ := existence χ
    exact ⟨y, hy, fun z hz => uniqueness fun x => (hz x).symm.trans (hy x)⟩
  refine ⟨fun x => ⟨part_exists x, fun r => psi_eq⟩, psi_one_iff, ex,
    homeomorph (psi p) ex near_zero fun U hU => ?_⟩
  obtain ⟨e, he, sub⟩ := Metric.mem_nhds_iff.mp hU
  obtain ⟨n, hn⟩ := small_radius (p := p) he
  refine ⟨Metric.closedBall 0 ((p : ℝ) ^ (-(-(n : ℤ)))), isCompact_closedBall _ _, 1, one_pos,
    fun y hy => sub ?_⟩
  rw [mem_ball_zero_iff]
  exact (small_on_ball (k := -n) fun x hx => hy x (by simpa using mem_ball.mp hx)).trans_lt hn

end
end Arche.Lessons.Adeles.LocalCharacters
