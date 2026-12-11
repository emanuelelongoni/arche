import Mathlib

set_option autoImplicit false

namespace Arche.Lessons.Foundations.GroupAxioms

-- grp.foundations.units-of-a-monoid.proof-invertibles-are-closed
private def TwoSidedInverse {M : Type*} [Monoid M] (a b : M) : Prop :=
  a * b = 1 ∧ b * a = 1

private def Invertibles (M : Type*) [Monoid M] :=
  {a : M // ∃ b, TwoSidedInverse a b}

private instance {M : Type*} [Monoid M] : One (Invertibles M) :=
  ⟨⟨1, 1, one_mul 1, one_mul 1⟩⟩

private instance {M : Type*} [Monoid M] : Mul (Invertibles M) where
  mul a b := ⟨a.val * b.val, by
    obtain ⟨a', ha, ha'⟩ := a.property
    obtain ⟨b', hb, hb'⟩ := b.property
    refine ⟨b' * a', ?_, ?_⟩
    · calc
        (a.val * b.val) * (b' * a') = a.val * (b.val * b') * a' := by
          simp only [mul_assoc]
        _ = 1 := by rw [hb, mul_one, ha]
    · calc
        (b' * a') * (a.val * b.val) = b' * (a' * a.val) * b.val := by
          simp only [mul_assoc]
        _ = 1 := by rw [ha', mul_one, hb']
    ⟩

theorem invertibles_group_axioms (M : Type*) [Monoid M] :
    (∀ a b c : Invertibles M, (a * b) * c = a * (b * c)) ∧
    (∀ a : Invertibles M, 1 * a = a ∧ a * 1 = a) ∧
    (∀ a : Invertibles M, ∃ b : Invertibles M, a * b = 1 ∧ b * a = 1) := by
  refine ⟨fun a b c => Subtype.ext (mul_assoc a.val b.val c.val), ?_, ?_⟩
  · intro a
    exact ⟨Subtype.ext (one_mul a.val), Subtype.ext (mul_one a.val)⟩
  · intro a
    obtain ⟨b, hab, hba⟩ := a.property
    exact ⟨⟨b, a.val, hba, hab⟩, Subtype.ext hab, Subtype.ext hba⟩

theorem invertibles_commutative {M : Type*} [CommMonoid M] (a b : Invertibles M) :
    a * b = b * a := Subtype.ext (mul_comm a.val b.val)

private theorem coprime_of_residue_inverse {n : ℕ} {a b : ℤ}
    (h : (a : ZMod n) * b = 1) : a.gcd n = 1 := by
  have heq : ((a * b : ℤ) : ZMod n) = ((1 : ℤ) : ZMod n) := by
    simpa only [Int.cast_mul, Int.cast_one] using h
  have hdvd := (ZMod.intCast_eq_intCast_iff_dvd_sub (a * b) 1 n).mp heq
  have hd := dvd_trans (Int.gcd_dvd_right a (n : ℤ)) hdvd
  have hab := dvd_mul_of_dvd_left (Int.gcd_dvd_left a (n : ℤ)) b
  have hone : ((a.gcd n : ℕ) : ℤ) ∣ 1 := by
    have := dvd_add hab hd
    rwa [add_sub_cancel] at this
  exact Int.natCast_dvd_natCast.mp hone |> Nat.dvd_one.mp

-- grp.foundations.units-mod-n-form-a-group.proof-bezout
theorem residue_unit_bezout (n : ℕ) [NeZero n] (a : ℤ) :
    IsUnit (a : ZMod n) ↔ a.gcd n = 1 := by
  constructor
  · rintro ⟨u, hu⟩
    obtain ⟨b, hb⟩ := ZMod.intCast_surjective (n := n) (↑u⁻¹ : ZMod n)
    exact coprime_of_residue_inverse (b := b) (by rw [← hu, hb, Units.mul_inv])
  · intro hgcd
    have hInt : a * a.gcdA n + (n : ℤ) * a.gcdB n = 1 := by
      rw [← Int.gcd_eq_gcd_ab, hgcd]
      rfl
    have h := congrArg (fun x : ℤ => (x : ZMod n)) hInt
    have ha : (a : ZMod n) * (a.gcdA n : ZMod n) = 1 := by
      simpa only [Int.cast_add, Int.cast_mul, Int.cast_natCast, ZMod.natCast_self,
        zero_mul, add_zero, Int.cast_one] using h
    exact ⟨⟨a, a.gcdA n, ha, (mul_comm _ _).trans ha⟩, rfl⟩

-- grp.foundations.units-mod-n-form-a-group.proof-injective-multiplication
theorem residue_unit_finite_injection (n : ℕ) [NeZero n] (a : ℤ) :
    IsUnit (a : ZMod n) ↔ a.gcd n = 1 := by
  constructor
  · rintro ⟨u, hu⟩
    by_contra hg
    let d : ℤ := a.gcd n
    have nd : d ∣ (n : ℤ) := Int.gcd_dvd_right a n
    have ad : d ∣ a := Int.gcd_dvd_left a n
    have hd0 : 0 ≤ d := by positivity
    have hn0 : 0 < (n : ℤ) := by exact_mod_cast NeZero.pos n
    have hd1 : 1 < d := by
      have hdne : d ≠ 0 := by
        intro hz
        have hzero : n = 0 := by simpa [hz] using nd
        exact NeZero.ne n hzero
      have hdone : d ≠ 1 := by
        dsimp [d]
        exact_mod_cast hg
      omega
    obtain ⟨k, hk⟩ := nd
    obtain ⟨m, hm⟩ := ad
    have hkpos : 0 < k := by
      by_contra hn
      have := mul_nonpos_of_nonneg_of_nonpos hd0 (le_of_not_gt hn)
      omega
    have hklt : k < (n : ℤ) := by
      have := mul_lt_mul_of_pos_right hd1 hkpos
      rw [one_mul, ← hk] at this
      exact this
    have hz : (k : ZMod n) ≠ 0 := by
      intro he
      have hdvd := (ZMod.intCast_zmod_eq_zero_iff_dvd k n).mp he
      have := Int.le_of_dvd hkpos hdvd
      omega
    have hmul : (a : ZMod n) * (k : ZMod n) = 0 := by
      rw [← Int.cast_mul, ZMod.intCast_zmod_eq_zero_iff_dvd]
      refine ⟨m, ?_⟩
      rw [hm, hk]
      ring
    apply hz
    rw [← hu] at hmul
    calc
      (k : ZMod n) = 1 * (k : ZMod n) := (one_mul _).symm
      _ = ((↑u⁻¹ : ZMod n) * ↑u) * (k : ZMod n) := by rw [Units.inv_mul]
      _ = 0 := by rw [mul_assoc, hmul, mul_zero]
  · intro hgcd
    have hn : (n : ℤ) ≠ 0 := by exact_mod_cast NeZero.ne n
    have hinj : Function.Injective (fun x : ZMod n => (a : ZMod n) * x) := by
      intro x y heq
      obtain ⟨r, rfl⟩ := ZMod.intCast_surjective (n := n) x
      obtain ⟨s, rfl⟩ := ZMod.intCast_surjective (n := n) y
      have hh : ((a * r : ℤ) : ZMod n) = ((a * s : ℤ) : ZMod n) := by
        simpa only [Int.cast_mul] using heq
      have hdvd := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ n).mp hh
      rw [← mul_sub] at hdvd
      have hd' : (n : ℤ) ∣ s - r := by
        refine UniqueFactorizationMonoid.dvd_of_dvd_mul_right_of_no_prime_factors hn ?_ hdvd
        intro p hpn hpa hp
        have hpg := Int.dvd_coe_gcd hpa hpn
        rw [hgcd, Int.natCast_one] at hpg
        exact hp.not_isUnit (isUnit_of_dvd_one hpg)
      exact (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ n).mpr hd'
    have hsurj := Finite.surjective_of_injective hinj
    obtain ⟨u, hu⟩ := hsurj 1
    exact ⟨⟨a, u, hu, (mul_comm _ _).trans hu⟩, rfl⟩

theorem residue_unit_count (n : ℕ) [NeZero n] :
    Fintype.card (ZMod n)ˣ = n.totient :=
  ZMod.card_units_eq_totient n

-- grp.foundations.transport-of-structure.proof-pull-each-axiom-back
def transportedMul {G X : Type*} [Group G] (f : G ≃ X) (x y : X) : X :=
  f (f.symm x * f.symm y)

theorem transport_group_axioms {G X : Type*} [Group G] (f : G ≃ X) :
    (∀ x y z, transportedMul f (transportedMul f x y) z =
      transportedMul f x (transportedMul f y z)) ∧
    (∀ x, transportedMul f (f 1) x = x ∧ transportedMul f x (f 1) = x) ∧
    (∀ x, transportedMul f (f ((f.symm x)⁻¹)) x = f 1 ∧
      transportedMul f x (f ((f.symm x)⁻¹)) = f 1) := by
  refine ⟨?_, ?_, ?_⟩
  · intro x y z
    simp only [transportedMul, Equiv.symm_apply_apply, mul_assoc]
  · intro x
    apply And.intro <;> apply f.symm.injective <;> simp [transportedMul]
  · intro x
    apply And.intro <;> apply f.symm.injective <;> simp [transportedMul]

theorem transport_mul {G X : Type*} [Group G] (f : G ≃ X) (a b : G) :
    transportedMul f (f a) (f b) = f (a * b) := by
  simp [transportedMul]

theorem transport_comm_iff {G X : Type*} [Group G] (f : G ≃ X) :
    (∀ x y, transportedMul f x y = transportedMul f y x) ↔
      ∀ a b : G, a * b = b * a := by
  constructor
  · intro h a b
    apply f.injective
    simpa only [transport_mul] using h (f a) (f b)
  · intro h x y
    exact congrArg f (h (f.symm x) (f.symm y))

theorem transport_unique {G X : Type*} [Group G] (f : G ≃ X) (op : X → X → X)
    (h : ∀ a b, op (f a) (f b) = f (a * b)) :
    op = transportedMul f := by
  funext x y
  simpa [transportedMul] using h (f.symm x) (f.symm y)

-- Finite consequence of grp.foundations.transport-of-structure
noncomputable def finiteResidueEquiv (X : Type*) [Fintype X] (x₀ : X)
    [NeZero (Fintype.card X)] : ZMod (Fintype.card X) ≃ X := by
  classical
  let f := (ZMod.finEquiv (Fintype.card X)).toEquiv.symm.trans (Fintype.equivFin X).symm
  exact f.trans (Equiv.swap (f 0) x₀)

theorem finiteResidueEquiv_zero (X : Type*) [Fintype X] (x₀ : X)
    [NeZero (Fintype.card X)] : finiteResidueEquiv X x₀ 0 = x₀ := by
  classical
  simp [finiteResidueEquiv]

theorem finite_transport_addition (X : Type*) [Fintype X] (x₀ : X)
    [NeZero (Fintype.card X)] :
    ∃ op : X → X → X,
      (∀ a b c, op (op a b) c = op a (op b c)) ∧
      (∀ a, op x₀ a = a ∧ op a x₀ = a) ∧
      (∀ a, ∃ b, op b a = x₀ ∧ op a b = x₀) := by
  let f := (Multiplicative.toAdd : Multiplicative (ZMod (Fintype.card X)) ≃
    ZMod (Fintype.card X)).trans (finiteResidueEquiv X x₀)
  have he : f 1 = x₀ := finiteResidueEquiv_zero X x₀
  obtain ⟨ha, he', hi⟩ := transport_group_axioms f
  rw [he] at he' hi
  exact ⟨transportedMul f, ha, he', fun a => ⟨f ((f.symm a)⁻¹), hi a⟩⟩

-- grp.foundations.eg-abstract-and-concrete
theorem mul_equation {G : Type*} [Group G] (a b : G) :
    a * (a⁻¹ * b) = b ∧ ∀ x, a * x = b → x = a⁻¹ * b := by
  refine ⟨?_, ?_⟩
  · rw [← mul_assoc, mul_inv_cancel, one_mul]
  · intro x h
    calc
      x = 1 * x := (one_mul x).symm
      _ = (a⁻¹ * a) * x := by rw [inv_mul_cancel]
      _ = a⁻¹ * (a * x) := mul_assoc _ _ _
      _ = a⁻¹ * b := by rw [h]

theorem equation_mul {G : Type*} [Group G] (a b : G) :
    (b * a⁻¹) * a = b ∧ ∀ x, x * a = b → x = b * a⁻¹ := by
  refine ⟨?_, ?_⟩
  · rw [mul_assoc, inv_mul_cancel, mul_one]
  · intro x h
    calc
      x = x * 1 := (mul_one x).symm
      _ = x * (a * a⁻¹) := by rw [mul_inv_cancel]
      _ = (x * a) * a⁻¹ := (mul_assoc _ _ _).symm
      _ = b * a⁻¹ := by rw [h]

-- grp.foundations.pair-two-equations
theorem fraction_equation : ∀ x : ℚ, (3/4) * x = 5/2 ↔ x = 10/3 := by
  intro x
  constructor
  · intro h
    calc
      x = ((4/3 : ℚ) * (3/4)) * x := by norm_num
      _ = (4/3 : ℚ) * ((3/4) * x) := mul_assoc _ _ _
      _ = 10/3 := by rw [h]; norm_num
  · rintro rfl; norm_num

private def cycle3 : Equiv.Perm (Fin 3) := Equiv.swap 0 1 * Equiv.swap 1 2
private def swap01 : Equiv.Perm (Fin 3) := Equiv.swap 0 1

theorem permutation_equations :
    cycle3⁻¹ * swap01 = Equiv.swap 1 2 ∧ swap01 * cycle3⁻¹ = Equiv.swap 0 2 ∧
    ∀ x, (cycle3 * x = swap01 ↔ x = Equiv.swap 1 2) ∧
      (x * cycle3 = swap01 ↔ x = Equiv.swap 0 2) := by
  have hL : cycle3⁻¹ * swap01 = Equiv.swap 1 2 := by decide
  have hR : swap01 * cycle3⁻¹ = Equiv.swap 0 2 := by decide
  refine ⟨hL, hR, fun x => ⟨?_, ?_⟩⟩
  · simpa only [hL] using
      (show cycle3 * x = swap01 ↔ x = cycle3⁻¹ * swap01 from
        ⟨(mul_equation cycle3 swap01).2 x,
          fun h => h ▸ (mul_equation cycle3 swap01).1⟩)
  · simpa only [hR] using
      (show x * cycle3 = swap01 ↔ x = swap01 * cycle3⁻¹ from
        ⟨(equation_mul cycle3 swap01).2 x,
          fun h => h ▸ (equation_mul cycle3 swap01).1⟩)

-- grp.foundations.eg-number-systems
theorem additive_number_example {K : Type*} [AddCommGroup K] (a b c : K) :
    (a + b) + c = a + (b + c) ∧ 0 + a = a ∧ a + 0 = a ∧
      a + -a = 0 ∧ -a + a = 0 ∧ a + b = b + a :=
  ⟨add_assoc _ _ _, zero_add _, add_zero _, add_neg_cancel _, neg_add_cancel _, add_comm _ _⟩

theorem nonzero_field_example {K : Type*} [Field K] {a b : K}
    (ha : a ≠ 0) (hb : b ≠ 0) :
    a * b ≠ 0 ∧ (1 : K) ≠ 0 ∧ 1/a ≠ 0 ∧ a * (1/a) = 1 ∧ (1/a) * a = 1 := by
  have h : a * (1/a) = 1 := by rw [one_div, mul_inv_cancel₀ ha]
  exact ⟨mul_ne_zero ha hb, one_ne_zero, one_div_ne_zero ha, h, (mul_comm _ _).trans h⟩

theorem zero_has_no_multiplicative_inverse {R : Type*} [NonAssocSemiring R] [Nontrivial R] :
    ¬ ∃ b : R, 0 * b = 1 := by
  rintro ⟨b, hb⟩
  exact zero_ne_one (by simpa only [zero_mul] using hb)

theorem positive_reals_example {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    0 < a * b ∧ 0 < (1 : ℝ) ∧ 0 < 1 / a ∧ ¬ (-1 : ℝ) * -1 < 0 :=
  ⟨mul_pos ha hb, zero_lt_one, one_div_pos.mpr ha, by norm_num⟩

-- grp.foundations.eg-integers-under-multiplication
theorem integer_multiplicative_units_example (a : ℤ) :
    (∃ b : ℤ, a * b = 1 ∧ b * a = 1) ↔ a = 1 ∨ a = -1 := by
  constructor
  · rintro ⟨b, hab, _⟩
    have h := congrArg Int.natAbs hab
    rw [Int.natAbs_mul] at h
    have hOne := Nat.dvd_one.mp (show a.natAbs ∣ 1 from ⟨b.natAbs, h.symm⟩)
    omega
  · rintro (rfl | rfl)
    · exact ⟨1, by decide, by decide⟩
    · exact ⟨-1, by decide, by decide⟩

-- grp.foundations.eg-trivial-group
theorem singleton_group_example (X : Type*) [Subsingleton X] (e : X) (op : X → X → X) :
    (∀ a b, op a b = e) ∧
      (∀ a b c, op (op a b) c = op a (op b c)) ∧
      (∀ a, op e a = a ∧ op a e = a ∧ op a a = e) :=
  ⟨fun _ _ => Subsingleton.elim _ _, fun _ _ _ => Subsingleton.elim _ _,
    fun _ => ⟨Subsingleton.elim _ _, Subsingleton.elim _ _, Subsingleton.elim _ _⟩⟩

-- grp.foundations.eg-residues-under-addition
theorem residue_representative_independence (n : ℕ) (a b k l : ℤ) :
    (((a + k * n : ℤ) : ZMod n) + ((b + l * n : ℤ) : ZMod n) = ↑(a + b)) ∧
    (((a + k * n : ℤ) : ZMod n) * ((b + l * n : ℤ) : ZMod n) = ↑(a * b)) := by
  constructor <;> push_cast <;> simp

theorem residue_additive_structure_example (n : ℕ) [NeZero n] (a b c : ZMod n) :
    Fintype.card (ZMod n) = n ∧ (a + b) + c = a + (b + c) ∧
      a + b = b + a ∧ a + 0 = a ∧ a + -a = 0 :=
  ⟨ZMod.card n, add_assoc _ _ _, add_comm _ _, add_zero _, add_neg_cancel _⟩

-- grp.foundations.eg-polynomials-and-rational-functions
open Polynomial in
theorem polynomial_X_has_no_inverse :
    ¬ ∃ q : ℝ[X], X * q = 1 := by
  rintro ⟨q, h⟩
  have h0 := congrArg (fun p : ℝ[X] => p.eval 0) h
  simp at h0

open Polynomial in
theorem rational_function_product_inverse {p q : ℝ[X]} (hp : p ≠ 0) (hq : q ≠ 0) :
    RatFunc.mk p q * RatFunc.mk q p = 1 := by
  rw [RatFunc.mk_eq_div, RatFunc.mk_eq_div]
  have hi : Function.Injective (algebraMap ℝ[X] (RatFunc ℝ)) :=
    IsFractionRing.injective _ _
  have hp' : algebraMap ℝ[X] (RatFunc ℝ) p ≠ 0 := by
    intro h
    apply hp
    apply hi
    rwa [map_zero]
  have hq' : algebraMap ℝ[X] (RatFunc ℝ) q ≠ 0 := by
    intro h
    apply hq
    apply hi
    rwa [map_zero]
  field_simp

-- grp.foundations.eg-bijections-of-a-set
theorem map_invertible_iff_bijective {X : Type*} (f : X → X) :
    (∃ g : X → X, g ∘ f = id ∧ f ∘ g = id) ↔ Function.Bijective f := by
  constructor
  · rintro ⟨g, hl, hr⟩
    constructor
    · intro a b hab
      calc
        a = g (f a) := (congrFun hl a).symm
        _ = g (f b) := congrArg g hab
        _ = b := congrFun hl b
    · intro y
      exact ⟨g y, congrFun hr y⟩
  · intro h
    let e := Equiv.ofBijective f h
    exact ⟨e.symm, funext e.symm_apply_apply, funext e.apply_symm_apply⟩

-- grp.foundations.eg-invertible-matrices
open scoped Matrix in
theorem invertible_matrix_example :
    let A : Matrix (Fin 2) (Fin 2) ℝ := !![1, 1; 0, 1]
    let B : Matrix (Fin 2) (Fin 2) ℝ := !![1, 0; 1, 1]
    A.det = 1 ∧ B.det = 1 ∧ A * B = !![2, 1; 1, 1] ∧ B * A = !![1, 1; 1, 2] ∧
    (Matrix.det (!![1, 2; 2, 4] : Matrix (Fin 2) (Fin 2) ℝ)) = 0 := by
  dsimp only
  refine ⟨by norm_num [Matrix.det_fin_two], by norm_num [Matrix.det_fin_two], ?_, ?_,
    by norm_num [Matrix.det_fin_two]⟩
  all_goals
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [Matrix.mul_apply, Fin.sum_univ_two]

-- grp.foundations.eg-circle-operation (first verification)
private def circle (x y : ℝ) : ℝ := x + y + x*y

theorem circle_operation_direct (x y z : ℝ) (hx : x ≠ -1) (hy : y ≠ -1) :
    circle x y ≠ -1 ∧ circle (circle x y) z = circle x (circle y z) ∧
    circle x y = circle y x ∧ circle 0 x = x ∧ circle x 0 = x ∧
    -x/(1+x) ≠ -1 ∧ circle x (-x/(1+x)) = 0 ∧ circle (-x/(1+x)) x = 0 := by
  have hx' : 1 + x ≠ 0 := by intro h; apply hx; linarith
  have hy' : 1 + y ≠ 0 := by intro h; apply hy; linarith
  have identity : circle x y + 1 = (1+x)*(1+y) := by unfold circle; ring
  have hclosed : circle x y ≠ -1 := by
    intro h
    rw [h, neg_add_cancel] at identity
    exact mul_ne_zero hx' hy' identity.symm
  have hInv : -x/(1+x) ≠ -1 := by
    intro h
    have hh := (div_eq_iff hx').mp h
    linarith
  refine ⟨hclosed, by unfold circle; ring, by unfold circle; ring,
    by simp [circle], by simp [circle], hInv, ?_, ?_⟩
  all_goals unfold circle; field_simp; ring

-- grp.foundations.eg-circle-operation (second verification)
theorem circle_translates_multiplication (s t : ℝ) :
    circle (s - 1) (t - 1) = s * t - 1 := by
  unfold circle
  ring

def circleTranslation : {x : ℝ // x ≠ 0} ≃ {x : ℝ // x ≠ -1} where
  toFun x := ⟨x.val - 1, by intro h; exact x.property (by linarith)⟩
  invFun x := ⟨x.val + 1, by intro h; exact x.property (by linarith)⟩
  left_inv x := Subtype.ext (by dsimp; ring)
  right_inv x := Subtype.ext (by dsimp; ring)

theorem circleTranslation_mul (s t : {x : ℝ // x ≠ 0}) :
    circle (circleTranslation s).val (circleTranslation t).val =
      (circleTranslation ⟨s.val*t.val, mul_ne_zero s.property t.property⟩).val :=
  circle_translates_multiplication s.val t.val

-- grp.foundations.eg-symmetric-difference
open scoped symmDiff in
theorem symmetric_difference_example {X : Type*} (A B C : Set X) :
    (A ∆ B) ∆ C = A ∆ (B ∆ C) ∧ ∅ ∆ A = A ∧ A ∆ A = ∅ ∧ A ∆ B = B ∆ A := by
  classical
  refine ⟨?_, ?_, ?_, ?_⟩
  all_goals
    ext x
    simp only [Set.mem_symmDiff, Set.mem_empty_iff_false]
    tauto

noncomputable def subsetIndicator {X : Type*} (A : Set X) (x : X) : ZMod 2 := by
  classical
  exact if x ∈ A then 1 else 0

open scoped symmDiff in
theorem indicator_symmetric_difference {X : Type*} (A B : Set X) :
    subsetIndicator (A ∆ B) = subsetIndicator A + subsetIndicator B := by
  classical
  funext x
  by_cases ha : x ∈ A <;> by_cases hb : x ∈ B <;>
    simp [subsetIndicator, Set.mem_symmDiff, ha, hb, show (1+1 : ZMod 2) = 0 by decide]

theorem subsetIndicator_bijective (X : Type*) :
    Function.Bijective (subsetIndicator (X := X)) := by
  classical
  constructor
  · intro A B h
    ext x
    have hh := congrFun h x
    by_cases ha : x ∈ A <;> by_cases hb : x ∈ B <;>
      simp_all [subsetIndicator, show (1 : ZMod 2) ≠ 0 by decide]
  · intro f
    refine ⟨{x | f x = 1}, ?_⟩
    funext x
    have h : f x = 0 ∨ f x = 1 := by
      have hh : ∀ a : ZMod 2, a = 0 ∨ a = 1 := by decide
      exact hh (f x)
    rcases h with h | h <;> simp [subsetIndicator, h, show (0 : ZMod 2) ≠ 1 by decide]

-- grp.foundations.false-every-monoid-is-a-group
theorem no_inverse_of_two_in_integers : ¬ ∃ b : ℤ, 2 * b = 1 := by omega

-- grp.foundations.false-a-finite-set-is-a-group
theorem tables_on_two_points : Fintype.card (Fin 2 → Fin 2 → Fin 2) = 16 := by
  simp

theorem two_point_group_table_forced (op : Fin 2 → Fin 2 → Fin 2) (e x : Fin 2) (hx : x ≠ e)
    (hl : ∀ a, op e a = a) (hr : ∀ a, op a e = a)
    (ha : ∀ a b c, op (op a b) c = op a (op b c))
    (inverse : ∀ a, ∃ b, op b a = e) : op x x = e := by
  obtain ⟨b, hb⟩ := inverse x
  have hn : op x x ≠ x := by
    intro h
    have hh := ha b x x
    rw [hb, hl, h, hb] at hh
    exact hx hh
  have hcases : ∀ a : Fin 2, a = e ∨ a = x := by
    fin_cases e <;> fin_cases x <;> simp_all
  exact (hcases (op x x)).resolve_right hn

-- grp.foundations.false-coprime-residues-below-n-for-every-n
theorem no_positive_representative_mod_one :
    ¬ ∃ a : ℤ, 1 ≤ a ∧ a < 1 ∧ a.gcd 1 = 1 := by omega

-- grp.foundations.false-units-of-a-structure-without-associativity
private def nonassociativeTable (x y : Fin 4) : Fin 4 :=
  if x = 0 then y else if y = 0 then x else
    if (x = 1 ∧ y = 1) ∨ (x = 2 ∧ y = 2) then 0 else 3

theorem nonassociative_invertibles_example :
    (∀ a, nonassociativeTable a 0 = a ∧ nonassociativeTable 0 a = a) ∧
    (∀ a, (∃ b, nonassociativeTable a b = 0 ∧ nonassociativeTable b a = 0) ↔ a ≠ 3) ∧
    nonassociativeTable 1 2 = 3 ∧
    nonassociativeTable (nonassociativeTable 1 1) 2 ≠
      nonassociativeTable 1 (nonassociativeTable 1 2) := by decide

end Arche.Lessons.Foundations.GroupAxioms
