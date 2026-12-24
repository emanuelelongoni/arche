import Mathlib
import Arche.Lessons.GenusTheory.SharedSigns
import Arche.Lessons.GenusTheory.Composition

/-! Which classes a congruence can separate. The field has the discriminant `D = d² - 4k < 0`, and
its ring of integers is `ℤ[ω]` with `ω² = dω - k`. -/

namespace Arche.Lessons.GenusTheory.Classes
open QuadraticAlgebra Ideal nonZeroDivisors
open Arche.Lessons.QuadraticIdeals.Forms (Form eval)
open Shared SharedSymbol SharedSigns
noncomputable section
variable {d k : ℤ}

/-- The primes that divide `D`. -/
abbrev T (d k : ℤ) := {p : ℕ // p ∈ (d ^ 2 - 4 * k).natAbs.primeFactors}

/-- The set `W(c)` of the positive integers that are coprime to `D` and are values of the form of
an ideal in the class `c`. -/
def W [Disc d k] (c : ClassGroup (R d k)) : Set ℤ :=
  {n | 0 < n ∧ IsCoprime n (d ^ 2 - 4 * k) ∧ ∃ I : (Ideal (R d k))⁰, ClassGroup.mk0 I = c ∧
    ∃ f : Form (d ^ 2 - 4 * k), Belongs f (I : Ideal (R d k)) ∧ ∃ x y : ℤ, eval f x y = n}

lemma not_dvd {n D : ℤ} (h : IsCoprime n D) {p : ℕ} (hp : p.Prime) (hd : (p : ℤ) ∣ D) :
    ¬ (p : ℤ) ∣ n := fun h' =>
  (Nat.prime_iff_prime_int.mp hp).not_isUnit (h.isUnit_of_dvd' h' hd)

lemma T_prime (p : T d k) : p.1.Prime := Nat.prime_of_mem_primeFactors p.2
lemma T_dvd (p : T d k) : (p.1 : ℤ) ∣ d ^ 2 - 4 * k := Int.natCast_dvd.mpr (Nat.dvd_of_mem_primeFactors p.2)

lemma norm_star (z : R d k) : z * star z = (nm z : R d k) := by
  apply QuadraticAlgebra.ext <;> simp [nm, norm_def] <;> ring

lemma nm_int (z : ℤ) : nm (z : R d k) = z ^ 2 := by simp [nm, norm_def]; ring

variable [hD : Disc d k]

omit hD in
lemma nm_mul (y z : R d k) : nm (y * z) = nm y * nm z := map_mul _ _ _

/-- The values of the form of an ideal are the numbers `N(α)/N(I)` with `α ∈ I`. -/
lemma values_iff {I : Ideal (R d k)} {f : Form (d ^ 2 - 4 * k)} (h : Belongs f I) (n : ℤ) :
    (∃ x y : ℤ, eval f x y = n) ↔ ∃ α ∈ I, nm α = absNorm I * n := by
  have p : (absNorm I : ℤ) ≠ 0 := by exact_mod_cast (absNorm_pos h.ne_bot).ne'
  obtain ⟨α, β, hb, e⟩ := h
  constructor
  · rintro ⟨x, y, rfl⟩
    exact ⟨_, (hb.1 _).mpr ⟨x, y, rfl⟩, e x y⟩
  · rintro ⟨γ, hγ, eγ⟩
    obtain ⟨x, y, rfl⟩ := (hb.1 _).mp hγ
    exact ⟨x, y, mul_left_cancel₀ p ((e x y).symm.trans eγ)⟩

/-- Ideals of one class have the same values. -/
lemma values_class {I J : (Ideal (R d k))⁰} (h : ClassGroup.mk0 I = ClassGroup.mk0 J) {n : ℤ}
    (hn : ∃ α ∈ (I : Ideal (R d k)), nm α = absNorm (I : Ideal (R d k)) * n) :
    ∃ α ∈ (J : Ideal (R d k)), nm α = absNorm (J : Ideal (R d k)) * n := by
  obtain ⟨x, y, hx, hy, e⟩ := ClassGroup.mk0_eq_mk0_iff.mp h
  obtain ⟨α, hα, eα⟩ := hn
  have m : x * α ∈ span {y} * (J : Ideal (R d k)) := e ▸ mul_mem_mul (mem_span_singleton_self x) hα
  obtain ⟨β, hβ, eβ⟩ := mem_span_singleton_mul.mp m
  refine ⟨β, hβ, mul_left_cancel₀ (norm_pos hy).ne' ?_⟩
  have e1 := congrArg nm eβ
  have e2 := congrArg (fun K => (absNorm K : ℤ)) e
  simp only [map_mul, Nat.cast_mul, absNorm_elem] at e2
  rw [nm_mul, nm_mul, eα] at e1
  rw [e1]; linear_combination n * e2

lemma W_iff (I : (Ideal (R d k))⁰) (n : ℤ) : n ∈ W (ClassGroup.mk0 I) ↔
    0 < n ∧ IsCoprime n (d ^ 2 - 4 * k) ∧ ∃ α ∈ (I : Ideal (R d k)), nm α = absNorm (I : Ideal (R d k)) * n := by
  constructor
  · rintro ⟨h1, h2, J, hJ, f, hf, hv⟩
    exact ⟨h1, h2, values_class hJ ((values_iff hf n).mp hv)⟩
  · rintro ⟨h1, h2, h⟩
    obtain ⟨f, hf⟩ := exists_form (I : Ideal (R d k)) (nonZeroDivisors.coe_ne_zero I)
    exact ⟨h1, h2, I, rfl, f, hf, (values_iff hf n).mpr h⟩

/-- `W(c)` contains numbers coprime to a given `m`. -/
lemma W_values (c : ClassGroup (R d k)) (m : ℕ) (hm : 1 ≤ m) : ∃ n ∈ W c, IsCoprime n m := by
  obtain ⟨I, rfl⟩ := ClassGroup.mk0_surjective c
  obtain ⟨f, hf⟩ := exists_form (I : Ideal (R d k)) (nonZeroDivisors.coe_ne_zero I)
  have D0 := hD.neg
  obtain ⟨x, y, -, p, c⟩ := Composition.values f (m * (d ^ 2 - 4 * k).natAbs)
    (Nat.mul_pos hm (by omega))
  rw [Nat.cast_mul] at c
  exact ⟨_, ⟨p, by simpa [IsCoprime.abs_right_iff] using c.of_mul_right_right, I, rfl, f, hf, x, y, rfl⟩,
    c.of_mul_right_left⟩

/-! ### Step 2 -/

/-- The norm of a number has the signs `1`. -/
lemma S_norm (η : R d k) (p : ℕ) : S (d ^ 2 - 4 * k) p (nm η) := fun {_} => by
  have D0 : ((d ^ 2 - 4 * k : ℤ) : ℚ_[p]) ≠ 0 := by exact_mod_cast hD.neg.ne
  rw [iso_iff D0]
  refine ⟨η.re + d * η.im / 2, η.im / 2, ?_⟩
  rw [norm_coord, QuadraticIdeals.Forms.N]; push_cast; ring

/-- Step 2: a residue with all signs `1` is the residue of a norm. -/
lemma norm_residue {r : ℤ} (hr : IsCoprime r (d ^ 2 - 4 * k)) (h : ∀ p : T d k, eps (d ^ 2 - 4 * k) p r = 1) :
    ∃ η : R d k, nm η ≡ r [ZMOD d ^ 2 - 4 * k] := by
  have loc (p : ℕ) (hp : p ∈ (d ^ 2 - 4 * k).natAbs.primeFactors) :
      ∃ q : ℤ × ℤ, nm (⟨q.1, q.2⟩ : R d k) ≡ r [ZMOD M (d ^ 2 - 4 * k) p] := by
    have pp : p.Prime := T_prime (⟨p, hp⟩ : T d k)
    have pd : (p : ℤ) ∣ d ^ 2 - 4 * k := T_dvd (⟨p, hp⟩ : T d k)
    have : Fact p.Prime := ⟨pp⟩
    have hs : S (d ^ 2 - 4 * k) p r := eps_one.mp (h ⟨p, hp⟩)
    have hn := not_dvd hr pp pd
    simp only [norm_coord, QuadraticIdeals.Forms.N]
    rcases shape hD.fund pp pd with ⟨h2, -⟩ | ⟨rfl, e, he, hx⟩
    · rw [S_odd hD.fund pd h2 hn] at hs
      obtain ⟨t, ht⟩ := hs
      obtain ⟨t, rfl⟩ := ZMod.intCast_surjective t
      refine ⟨(t, 0), ?_⟩
      rw [M_odd hD.fund pp pd h2, ← ZMod.intCast_eq_intCast_iff, ht]
      push_cast; ring
    · push_cast at hn
      have d2 : d % 2 = 0 := by
        by_contra hd
        have : d ^ 2 % 2 = 1 := by rw [pow_two, Int.mul_emod, show d % 2 = 1 by omega]; rfl
        omega
      obtain ⟨g, rfl⟩ : ∃ g, d = 2 * g := ⟨d / 2, by omega⟩
      have ek : e = g ^ 2 - k := by linarith
      rw [he] at hs ⊢
      rcases hx with hx | hx
      · rw [S_four (by omega) hx] at hs
        exact ⟨(1, 0), by rw [M_four hx, Int.ModEq]; norm_num; omega⟩
      · rw [S_eight (by omega) hx] at hs
        rw [M_eight hx]
        rcases hs with hs | hs
        · exact ⟨(1, 0), by rw [Int.ModEq]; norm_num; omega⟩
        · refine ⟨(1 - g, 1), ?_⟩
          rw [Int.ModEq, hs, ek]; congr 1; ring
  choose! q hq using loc
  obtain ⟨x, hx⟩ := crt _ _ (M_coprime (d ^ 2 - 4 * k)) fun p => (q p).1
  obtain ⟨y, hy⟩ := crt _ _ (M_coprime (d ^ 2 - 4 * k)) fun p => (q p).2
  refine ⟨⟨x, y⟩, of_parts hD.fund.ne_zero fun p hp => Int.ModEq.trans ?_ (hq p hp)⟩
  simp only [norm_coord, QuadraticIdeals.Forms.N]
  exact ((((hx p hp).pow 2)).add (((hx p hp).mul_left _).mul (hy p hp))).add
    (((hy p hp).pow 2).mul_left _)

/-! ### Step 3 -/

/-- `α ᾱ' ∈ I Ī = (N(I))`. -/
lemma mul_star_mem {I : Ideal (R d k)} (hI : I ≠ ⊥) {α α' : R d k} (h : α ∈ I) (h' : α' ∈ I) :
    ∃ η : R d k, α * star α' = (absNorm I : ℤ) * η := by
  obtain ⟨f, α₀, β₀, hb, e⟩ := exists_form I hI
  obtain ⟨t, ht⟩ := parity f
  have e1 := e 1 0
  have e2 := e 0 1
  have e3 := e 1 1
  simp only [Int.cast_one, Int.cast_zero, one_mul, zero_mul, add_zero, zero_add, eval] at e1 e2 e3
  norm_num at e1 e2 e3
  have det := hb.det
  -- the product of the basis elements
  have key : β₀ * star α₀ = ((absNorm I : ℤ) : R d k) * ⟨t, 1⟩ := by
    rw [← orient] at det
    apply QuadraticAlgebra.ext
    · rw [ht] at e3
      simp only [norm_def] at e1 e2 e3
      simp at det e3 ⊢
      apply mul_left_cancel₀ (two_ne_zero' ℤ)
      linear_combination e3 - e1 - e2 - d * det
    · rw [det]; simp
  have key' : α₀ * star β₀ = ((absNorm I : ℤ) : R d k) * star ⟨t, 1⟩ := by
    have := congrArg star key
    rwa [star_mul, star_star, star_mul, star_intCast, mul_comm (star _)] at this
  obtain ⟨x, y, rfl⟩ := (hb.1 α).mp h
  obtain ⟨u, v, rfl⟩ := (hb.1 α').mp h'
  have n1 := norm_star α₀
  have n2 := norm_star β₀
  rw [e1] at n1
  rw [e2] at n2
  refine ⟨x * u * f.a + y * v * f.c + y * u * ⟨t, 1⟩ + x * v * star ⟨t, 1⟩, ?_⟩
  simp only [star_add, star_mul, star_intCast]
  push_cast at n1 n2 key key' ⊢
  linear_combination (x * u : R d k) * n1 + (y * v : R d k) * n2 + (y * u : R d k) * key +
    (x * v : R d k) * key'

lemma eps_mul' {n n' : ℤ} (hn : IsCoprime n (d ^ 2 - 4 * k)) (hn' : IsCoprime n' (d ^ 2 - 4 * k)) (p : T d k) :
    eps (d ^ 2 - 4 * k) p (n * n') = eps (d ^ 2 - 4 * k) p n * eps (d ^ 2 - 4 * k) p n' :=
  eps_mul hD.fund (T_prime p) (T_dvd p) (not_dvd hn (T_prime p) (T_dvd p))
    (not_dvd hn' (T_prime p) (T_dvd p))

lemma eps_congr {n n' : ℤ} (hn : IsCoprime n (d ^ 2 - 4 * k)) (h : n ≡ n' [ZMOD d ^ 2 - 4 * k]) (p : T d k) :
    eps (d ^ 2 - 4 * k) p n = eps (d ^ 2 - 4 * k) p n' := by
  exact eps_of_iff (S_congr hD.fund (T_prime p) (T_dvd p) (not_dvd hn (T_prime p) (T_dvd p))
    (h.of_dvd (part_dvd _ _)))

lemma cop_congr {n n' D : ℤ} (hn : IsCoprime n D) (h : n ≡ n' [ZMOD D]) : IsCoprime n' D := by
  obtain ⟨t, ht⟩ := h.dvd
  rw [show n' = n + D * t by linarith]; exact hn.add_mul_left_left t

/-- Two members of `W(c)` have the same signs. -/
lemma same_signs {c : ClassGroup (R d k)} {n n' : ℤ} (h : n ∈ W c) (h' : n' ∈ W c) (p : T d k) :
    eps (d ^ 2 - 4 * k) p n = eps (d ^ 2 - 4 * k) p n' := by
  obtain ⟨I, rfl⟩ := ClassGroup.mk0_surjective c
  obtain ⟨-, c1, α, hα, e⟩ := (W_iff I n).mp h
  obtain ⟨-, c2, α', hα', e'⟩ := (W_iff I n').mp h'
  have I0 := nonZeroDivisors.coe_ne_zero I
  obtain ⟨η, hη⟩ := mul_star_mem I0 hα hα'
  have p0 : (absNorm (I : Ideal (R d k)) : ℤ) ≠ 0 := by exact_mod_cast (absNorm_pos I0).ne'
  -- `nn' = N(η)`
  have key : n * n' = nm η := by
    have := congrArg nm hη
    have st : nm (star α') = nm α' := by simp [nm, norm_def]; ring
    rw [nm_mul, nm_mul, nm_int, st, e, e'] at this
    apply mul_left_cancel₀ (pow_ne_zero 2 p0)
    linear_combination this
  have one : eps (d ^ 2 - 4 * k) p (n * n') = 1 := by rw [key, eps_one]; exact S_norm η p
  rw [eps_mul' c1 c2] at one
  exact (mul_eq_one_iff_eq_inv.mp one).trans (Int.units_inv_eq_self _)

/-- The residues of `W(c)`. -/
lemma coset {c : ClassGroup (R d k)} {n r : ℤ} (h : n ∈ W c) (hr : IsCoprime r (d ^ 2 - 4 * k))
    (hs : ∀ p : T d k, eps (d ^ 2 - 4 * k) p r = eps (d ^ 2 - 4 * k) p n) : ∃ n' ∈ W c, n' ≡ r [ZMOD d ^ 2 - 4 * k] := by
  obtain ⟨I, rfl⟩ := ClassGroup.mk0_surjective c
  obtain ⟨pn, c1, α, hα, e⟩ := (W_iff I n).mp h
  obtain ⟨u, v, huv⟩ := c1
  have hs' : n * (u * r) ≡ r [ZMOD d ^ 2 - 4 * k] :=
    (Int.modEq_iff_dvd.mpr ⟨v * r, by linear_combination -r * huv⟩)
  have c2 : IsCoprime (n * (u * r)) (d ^ 2 - 4 * k) := cop_congr hr hs'.symm
  obtain ⟨η, hη⟩ := norm_residue c2.of_mul_left_right fun p => by
    have := eps_congr c2 hs' p
    rw [eps_mul' c2.of_mul_left_left c2.of_mul_left_right, hs p] at this
    exact mul_eq_left.mp this
  have res : n * nm η ≡ r [ZMOD d ^ 2 - 4 * k] := (hη.mul_left n).trans hs'
  have cη : IsCoprime (nm η) (d ^ 2 - 4 * k) := cop_congr c2.of_mul_left_right hη.symm
  have η0 : η ≠ 0 := by
    rintro rfl
    have u0 : IsUnit (d ^ 2 - 4 * k) := isCoprime_zero_left.mp (by simpa [nm] using cη)
    have := hD.neg
    have := hD.fund.1
    rcases Int.isUnit_iff.mp u0 with h | h <;> omega
  refine ⟨n * nm η, (W_iff I _).mpr ⟨mul_pos pn (norm_pos η0), cop_congr hr res.symm, α * η,
    mul_mem_right _ _ hα, ?_⟩, res⟩
  rw [nm_mul, e]; ring

/-- Products of members of `W(c)` and `W(c')` are in `W(cc')`. -/
lemma W_mul {c c' : ClassGroup (R d k)} {n n' : ℤ} (h : n ∈ W c) (h' : n' ∈ W c') :
    n * n' ∈ W (c * c') := by
  obtain ⟨p1, c1, I, rfl, f, hf, x, y, rfl⟩ := h
  obtain ⟨p2, c2, J, rfl, g, hg, u, v, rfl⟩ := h'
  obtain ⟨h, hh⟩ := exists_form ((I * J : (Ideal (R d k))⁰) : Ideal (R d k))
    (nonZeroDivisors.coe_ne_zero _)
  obtain ⟨p, q, e⟩ := Composition.general hf hg (h := h) hh
  exact ⟨mul_pos p1 p2, c1.mul_left c2, I * J, map_mul _ _ _, h, hh, _, _, (e x y u v).symm⟩

/-- The signs of a class. -/
def chi : ClassGroup (R d k) →* (T d k → ℤˣ) := MonoidHom.mk'
  (fun c p => eps (d ^ 2 - 4 * k) p (W_values c 1 le_rfl).choose) fun c c' => funext fun p => by
    have h := (W_values c 1 le_rfl).choose_spec.1
    have h' := (W_values c' 1 le_rfl).choose_spec.1
    rw [Pi.mul_apply, ← eps_mul' h.2.1 h'.2.1]
    exact same_signs (W_values (c * c') 1 le_rfl).choose_spec.1 (W_mul h h') p

lemma chi_eq {c : ClassGroup (R d k)} {n : ℤ} (h : n ∈ W c) (p : T d k) :
    eps (d ^ 2 - 4 * k) p n = chi c p := same_signs h (W_values c 1 le_rfl).choose_spec.1 p

/-! ### Conjugate ideals -/

/-- The conjugate ideal. -/
def conj (I : Ideal (R d k)) : Ideal (R d k) := I.map (starRingAut : R d k ≃+* R d k)

omit hD in
lemma mem_conj {I : Ideal (R d k)} {z : R d k} : z ∈ conj I ↔ star z ∈ I := by
  rw [conj, mem_map_of_equiv]
  constructor
  · rintro ⟨x, hx, rfl⟩; simpa using hx
  · exact fun h => ⟨star z, h, by simp⟩

lemma absNorm_conj (I : Ideal (R d k)) : absNorm (conj I) = absNorm I := by
  rw [absNorm_apply, absNorm_apply, Submodule.cardQuot_apply, Submodule.cardQuot_apply]
  exact (Nat.card_congr (quotientEquiv I (conj I) starRingAut rfl).toEquiv).symm

lemma mul_conj {I : Ideal (R d k)} (h : I ≠ ⊥) : I * conj I = span {((absNorm I : ℤ) : R d k)} := by
  have p := absNorm_pos h
  refine eq_of_le (mul_le.mpr fun α hα β hβ => ?_) ?_ ?_
  · obtain ⟨η, e⟩ := mul_star_mem h hα (mem_conj.mp hβ)
    rw [star_star] at e
    exact mem_span_singleton.mpr ⟨η, e⟩
  · have := absNorm_elem ((absNorm I : ℤ) : R d k)
    rw [nm_int] at this
    rw [map_mul, absNorm_conj]
    exact_mod_cast (by rw [this]; push_cast; ring :
      ((absNorm I * absNorm I : ℕ) : ℤ) = absNorm (span {((absNorm I : ℤ) : R d k)}))
  · rw [Ne, span_singleton_eq_bot]
    intro e
    have := congrArg re e
    simp at this; exact h this

lemma absNorm_mem' (I : Ideal (R d k)) : ((absNorm I : ℤ) : R d k) ∈ I := by
  exact_mod_cast absNorm_mem I

/-! ### Step 4 -/

lemma mk0_principal {I J : (Ideal (R d k))⁰} {z : R d k} (h : (I : Ideal (R d k)) * J = span {z}) :
    ClassGroup.mk0 I * ClassGroup.mk0 J = 1 := by
  rw [← map_mul, ClassGroup.mk0_eq_one_iff]
  change ((I : Ideal (R d k)) * J).IsPrincipal
  rw [h]; exact ⟨⟨z, rfl⟩⟩

/-- Step 4, first half: a member of `W(c)` is the norm of an ideal of the class `c⁻¹`. -/
lemma as_norm {c : ClassGroup (R d k)} {n : ℤ} (h : n ∈ W c) :
    ∃ J : (Ideal (R d k))⁰, ClassGroup.mk0 J = c⁻¹ ∧ (absNorm (J : Ideal (R d k)) : ℤ) = n := by
  obtain ⟨I, rfl⟩ := ClassGroup.mk0_surjective c
  obtain ⟨pn, -, α, hα, e⟩ := (W_iff I n).mp h
  have I0 := nonZeroDivisors.coe_ne_zero I
  have p0 : (0 : ℤ) < absNorm (I : Ideal (R d k)) := by exact_mod_cast absNorm_pos I0
  obtain ⟨J, hJ⟩ := dvd_iff_le.mpr ((span_singleton_le_iff_mem _).mpr hα)
  have α0 : α ≠ 0 := by
    rintro rfl
    have := mul_pos p0 pn
    rw [← e] at this; simp [nm] at this
  have J0 : J ≠ 0 := by
    rintro rfl
    rw [mul_zero, zero_eq_bot, span_singleton_eq_bot] at hJ; exact α0 hJ
  refine ⟨⟨J, mem_nonZeroDivisors_of_ne_zero J0⟩, ?_, ?_⟩
  · exact eq_inv_of_mul_eq_one_right (mk0_principal hJ.symm)
  · have := congrArg (fun K => (absNorm K : ℤ)) hJ
    simp only [map_mul, Nat.cast_mul, absNorm_elem, e] at this
    exact (mul_left_cancel₀ p0.ne' this).symm

/-- A prime ideal contains a prime number `p`, and its norm is `p` or `p²`. -/
lemma prime_norm {P : Ideal (R d k)} (hP : P.IsPrime) (h0 : P ≠ ⊥) :
    ∃ p : ℕ, p.Prime ∧ ((p : ℤ) : R d k) ∈ P ∧ (absNorm P = p ∨ absNorm P = p ^ 2) := by
  have ex (n : ℕ) : n ≠ 0 → ((n : ℤ) : R d k) ∈ P → ∃ p : ℕ, p.Prime ∧ ((p : ℤ) : R d k) ∈ P := by
    induction n using induction_on_primes with
    | zero => simp
    | one => intro _ h; exact absurd ((eq_top_iff_one P).mpr (by simpa using h)) hP.ne_top
    | prime_mul p n hp ih =>
      intro hn h
      push_cast at h
      rcases hP.mem_or_mem h with h | h
      · exact ⟨p, hp, by push_cast; exact h⟩
      · exact ih (by rintro rfl; simp at hn) (by push_cast; exact h)
  obtain ⟨p, hp, hm⟩ := ex _ (absNorm_pos h0).ne' (absNorm_mem' P)
  refine ⟨p, hp, hm, ?_⟩
  have dv := absNorm_dvd_absNorm_of_le ((span_singleton_le_iff_mem _).mpr hm)
  have e := absNorm_elem ((p : ℤ) : R d k)
  rw [nm_int] at e
  rw [show absNorm (span {((p : ℤ) : R d k)}) = p ^ 2 by exact_mod_cast e,
    Nat.dvd_prime_pow hp] at dv
  obtain ⟨i, hi, e⟩ := dv
  interval_cases i
  · exact absurd (absNorm_eq_one_iff.mp (by simpa using e)) hP.ne_top
  · left; simpa using e
  · right; exact e

/-- If a prime ideal has the prime norm `p`, then `ω` has a residue `t` in `ℤ/p`, and `p` divides
`N(ω-t)`. -/
lemma root {P : Ideal (R d k)} {p : ℕ} (hp : p.Prime) (h : absNorm P = p) :
    ∃ t : ℤ, (p : ℤ) ∣ t ^ 2 - d * t + k := by
  have P0 : P ≠ ⊥ := by rintro rfl; simp at h; exact hp.ne_zero h.symm
  have : Finite (R d k ⧸ P) := Ring.HasFiniteQuotients.finiteQuotient P0
  have : Fintype (R d k ⧸ P) := Fintype.ofFinite _
  have card : Fintype.card (R d k ⧸ P) = p := by
    rw [← Nat.card_eq_fintype_card, ← h, absNorm_apply, Submodule.cardQuot_apply]
  let e := ZMod.ringEquivOfPrime (R d k ⧸ P) hp card
  obtain ⟨a, ha⟩ := e.surjective (Ideal.Quotient.mk P ⟨0, 1⟩)
  obtain ⟨t, rfl⟩ := ZMod.intCast_surjective a
  rw [map_intCast, ← map_intCast (Ideal.Quotient.mk P), Ideal.Quotient.eq] at ha
  refine ⟨t, ?_⟩
  have m : ((t ^ 2 - d * t + k : ℤ) : R d k) ∈ P := by
    have := P.mul_mem_right (star ((t : R d k) - ⟨0, 1⟩)) ha
    rw [norm_star, norm_coord, QuadraticIdeals.Forms.N] at this
    convert this using 2
    simp; ring
  have : e ((t ^ 2 - d * t + k : ℤ) : ZMod p) = 0 := by
    rw [map_intCast, ← map_intCast (Ideal.Quotient.mk P)]; exact Ideal.Quotient.eq_zero_iff_mem.mpr m
  rw [map_eq_zero_iff e e.injective] at this
  exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp this

lemma not_isUnit_ne {P : Ideal (R d k)} (h : Prime P) : P.IsPrime ∧ P ≠ ⊥ :=
  ⟨isPrime_of_prime h, h.ne_zero⟩

/-- `D` is a square modulo `p`, and `D ≡ 1` modulo `8` if `p = 2 ∤ D`. -/
lemma residue {p : ℕ} {t : ℤ} (h : (p : ℤ) ∣ t ^ 2 - d * t + k) :
    IsSquare ((d ^ 2 - 4 * k : ℤ) : ZMod p) ∧ (p = 2 → (d ^ 2 - 4 * k) % 2 = 1 → (d ^ 2 - 4 * k) % 8 = 1) := by
  constructor
  · refine ⟨((2 * t - d : ℤ) : ZMod p), ?_⟩
    rw [← Int.cast_mul, ZMod.intCast_eq_intCast_iff_dvd_sub]
    rw [show (2 * t - d) * (2 * t - d) - (d ^ 2 - 4 * k) = 4 * (t ^ 2 - d * t + k) by ring]
    exact h.mul_left 4
  · rintro rfl o
    push_cast at h
    have d1 : d % 2 = 1 := by
      by_contra hd
      have : d ^ 2 % 2 = 0 := by rw [pow_two, Int.mul_emod, show d % 2 = 0 by omega]; rfl
      omega
    obtain ⟨a, rfl⟩ : ∃ a, d = 2 * a + 1 := ⟨d / 2, by omega⟩
    have ev (x : ℤ) : x * (x + 1) % 2 = 0 := by
      rcases Int.emod_two_eq_zero_or_one x with h | h <;> simp [Int.mul_emod, Int.add_emod, h]
    have e1 : t ^ 2 - (2 * a + 1) * t + k = t * (t + 1) - 2 * ((a + 1) * t) + k := by ring
    have e2 : (2 * a + 1) ^ 2 - 4 * k = 4 * (a * (a + 1)) + 1 - 4 * k := by ring
    have := ev t
    have := ev a
    rw [e1] at h
    rw [e2]; omega

/-- Step 4, second half: the symbols at the places that do not divide `D`. -/
lemma elsewhere (v : ℕ) [hv : Fact v.Prime] (hvD : ¬ (v : ℤ) ∣ d ^ 2 - 4 * k) (J : Ideal (R d k)) :
    J ≠ ⊥ → Iso ℚ_[v] ((absNorm J : ℤ) : ℚ_[v]) (d ^ 2 - 4 * k : ℤ) := by
  have D0 : ((d ^ 2 - 4 * k : ℤ) : ℚ_[v]) ≠ 0 := by exact_mod_cast hD.neg.ne
  induction J using UniqueFactorizationMonoid.induction_on_prime with
  | h₁ => exact fun h => absurd rfl h
  | h₂ x hx =>
    intro _
    rw [Ideal.isUnit_iff.mp hx]; exact iso_square_left (s := 1) (by simp)
  | h₃ a P ha hP ih =>
    intro _
    rw [map_mul, Nat.cast_mul, Int.cast_mul]
    refine Iso.mul D0 ?_ (ih ha)
    obtain ⟨h1, h2⟩ := not_isUnit_ne hP
    obtain ⟨p, hp, -, e | e⟩ := prime_norm h1 h2
    swap
    · rw [e]; exact iso_square_left (s := (p : ℚ_[v])) (by push_cast; ring)
    obtain ⟨t, ht⟩ := root hp e
    obtain ⟨sq, r8⟩ := residue ht
    rw [e]
    by_cases pv : p = v
    · subst pv
      -- `D` is a square in `ℚ_p`
      by_cases p2 : p = 2
      · subst p2
        obtain ⟨s, hs⟩ := square_two _ (r8 rfl (by push_cast at hvD; omega))
        exact iso_square (s := (s : ℚ_[2])) (by exact_mod_cast congrArg Subtype.val hs)
      · obtain ⟨s, hs⟩ := square_odd p2 _ (int_unit hvD) (by rw [map_intCast]; exact sq)
        exact iso_square (s := (s : ℚ_[p])) (by exact_mod_cast congrArg Subtype.val hs)
    · have pv' : ¬ (v : ℤ) ∣ (p : ℤ) := fun h =>
        pv ((Nat.prime_dvd_prime_iff_eq hv.out hp).mp (by exact_mod_cast h)).symm
      by_cases v2 : v = 2
      · subst v2
        push_cast at hvD pv'
        exact iso_two_odd (by omega) (by have := hD.fund.1; omega)
      · exact iso_units v2 pv' hvD

/-- The relation between the signs of the norm of an ideal, from the product formula. -/
lemma relation (J : Ideal (R d k)) : J ≠ ⊥ → IsCoprime (absNorm J : ℤ) (d ^ 2 - 4 * k) →
    ∏ p : T d k, eps (d ^ 2 - 4 * k) p (absNorm J : ℤ) = 1 := by
  induction J using UniqueFactorizationMonoid.induction_on_prime with
  | h₁ => exact fun h => absurd rfl h
  | h₂ x hx =>
    intro _ _
    rw [Ideal.isUnit_iff.mp hx]
    refine Finset.prod_eq_one fun p _ => eps_one.mpr fun {_} => iso_square_left (s := 1) (by simp)
  | h₃ a P ha hP ih =>
    intro _ c
    rw [map_mul, Nat.cast_mul] at c ⊢
    simp only [eps_mul' c.of_mul_left_left c.of_mul_left_right, Finset.prod_mul_distrib]
    rw [ih ha c.of_mul_left_right, mul_one]
    obtain ⟨h1, h2⟩ := not_isUnit_ne hP
    have c := c.of_mul_left_left
    obtain ⟨p, hp, -, e | e⟩ := prime_norm h1 h2 <;> rw [e] at c ⊢
    swap
    · exact Finset.prod_eq_one fun q _ => eps_one.mpr fun {_} =>
        iso_square_left (s := (p : ℚ_[q])) (by push_cast; ring)
    obtain ⟨t, ht⟩ := root hp e
    obtain ⟨sq, r8⟩ := residue ht
    apply Units.ext
    rw [Units.coe_prod, Finset.prod_coe_sort _ fun q => (eps (d ^ 2 - 4 * k) q (p : ℤ) : ℤ)]
    by_cases p2 : p = 2
    · subst p2
      have o : (d ^ 2 - 4 * k) % 2 = 1 := by
        have := not_dvd c.symm Nat.prime_two dvd_rfl
        push_cast at this; omega
      exact product_two hD.fund hD.neg (r8 rfl o)
    · have : Fact p.Prime := ⟨hp⟩
      rw [product hD.fund hD.neg (hp.eq_two_or_odd.resolve_left p2) fun q hq hd => not_dvd c hq hd,
        ← jacobiSym.legendreSym.to_jacobiSym]
      refine (legendreSym.eq_one_iff p ?_).mpr sq
      rw [Ne, ZMod.intCast_zmod_eq_zero_iff_dvd]
      exact fun h => not_dvd c hp h dvd_rfl

/-! ### Step 5 -/

lemma chi_prod (c : ClassGroup (R d k)) : ∏ p, chi c p = 1 := by
  obtain ⟨n, hn, -⟩ := W_values c 1 le_rfl
  obtain ⟨J, -, e⟩ := as_norm hn
  simp only [← chi_eq hn, ← e]
  exact relation _ (nonZeroDivisors.coe_ne_zero J) (e ▸ hn.2.1)

/-- Every family of signs with the product `1` belongs to a prime ideal. -/
lemma chi_surj (s : T d k → ℤˣ) (hs : ∏ p, s p = 1) : ∃ c : ClassGroup (R d k), chi c = s := by
  classical
  -- a residue with these signs
  have loc (p : ℕ) (hp : p ∈ (d ^ 2 - 4 * k).natAbs.primeFactors) :
      ∃ n : ℤ, ¬ (p : ℤ) ∣ n ∧ eps (d ^ 2 - 4 * k) p n = s ⟨p, hp⟩ :=
    eps_both hD.fund (T_prime (⟨p, hp⟩ : T d k)) (T_dvd (⟨p, hp⟩ : T d k)) _
  choose! g hg using loc
  obtain ⟨r, hr⟩ := crt _ _ (M_coprime (d ^ 2 - 4 * k)) g
  have cr : IsCoprime r (d ^ 2 - 4 * k) := by
    rw [Int.isCoprime_iff_gcd_eq_one]
    by_contra h
    obtain ⟨p, hp, hd⟩ := Nat.exists_prime_and_dvd h
    have h1 : (p : ℤ) ∣ r := (Int.natCast_dvd_natCast.mpr hd).trans (Int.gcd_dvd_left _ _)
    have h2 : (p : ℤ) ∣ d ^ 2 - 4 * k := (Int.natCast_dvd_natCast.mpr hd).trans (Int.gcd_dvd_right _ _)
    have m : p ∈ (d ^ 2 - 4 * k).natAbs.primeFactors := Nat.mem_primeFactors.mpr
      ⟨hp, Int.natCast_dvd.mp h2, by have := hD.neg; omega⟩
    exact (hg p m).1 (((hr p m).of_dvd (p_dvd_M m)).dvd_iff.mp h1)
  -- a prime number in it
  obtain ⟨l, l2, hl, el⟩ := Nat.forall_exists_prime_gt_and_zmodEq 2 (q := (d ^ 2 - 4 * k).natAbs) (a := r)
    (by have := hD.neg; omega) (by simpa [IsCoprime.abs_right_iff] using cr)
  have el : (l : ℤ) ≡ r [ZMOD d ^ 2 - 4 * k] := by
    rw [Int.modEq_iff_dvd] at el ⊢; exact Int.natAbs_dvd.mp el
  have cl : IsCoprime (l : ℤ) (d ^ 2 - 4 * k) := cop_congr cr el.symm
  have sg (p : T d k) : eps (d ^ 2 - 4 * k) p l = s p := by
    have e1 := S_congr hD.fund (T_prime p) (T_dvd p) (not_dvd cl (T_prime p) (T_dvd p))
      ((el.of_dvd (part_dvd _ _)).trans (hr p p.2))
    rw [← (hg p p.2).2]; exact eps_of_iff e1
  have : Fact l.Prime := ⟨hl⟩
  have lo : l % 2 = 1 := hl.eq_two_or_odd.resolve_left (by omega)
  have ld : ¬ (l : ℤ) ∣ d ^ 2 - 4 * k := fun h => not_dvd cl hl h dvd_rfl
  -- `D` is a square modulo `l`
  have sq : IsSquare ((d ^ 2 - 4 * k : ℤ) : ZMod l) := by
    rw [← legendreSym.eq_one_iff l (by rwa [Ne, ZMod.intCast_zmod_eq_zero_iff_dvd]),
      jacobiSym.legendreSym.to_jacobiSym,
      ← product hD.fund hD.neg lo fun q hq hd => not_dvd cl hq hd,
      ← Finset.prod_coe_sort _ fun q => (eps (d ^ 2 - 4 * k) q (l : ℤ) : ℤ)]
    have := congrArg (Units.val) hs
    rw [Units.coe_prod, Units.val_one] at this
    simpa only [sg] using this
  obtain ⟨u, hu⟩ := sq
  obtain ⟨u, rfl⟩ := ZMod.intCast_surjective u
  -- the ideal of norm `l`
  obtain ⟨t, ht⟩ : ∃ t : ℤ, (l : ℤ) ∣ t ^ 2 + d * t + k := by
    obtain ⟨j, hj⟩ : ∃ j : ℤ, (l : ℤ) + 1 = 2 * j := ⟨((l : ℤ) + 1) / 2, by omega⟩
    refine ⟨(u - d) * j, ?_⟩
    have h4 : (l : ℤ) ∣ 4 * (((u - d) * j) ^ 2 + d * ((u - d) * j) + k) := by
      rw [← Int.cast_mul, ZMod.intCast_eq_intCast_iff_dvd_sub] at hu
      obtain ⟨w, hw⟩ := hu
      refine ⟨w + (u - d) ^ 2 * (l + 2) + 2 * d * (u - d), ?_⟩
      have : 4 * (((u - d) * j) ^ 2 + d * ((u - d) * j) + k) =
        (u - d) ^ 2 * (2 * j) ^ 2 + 2 * d * (u - d) * (2 * j) + 4 * k := by ring
      rw [this, ← hj]; linear_combination hw
    refine (IsCoprime.dvd_of_dvd_mul_left ?_ h4)
    exact Nat.isCoprime_iff_coprime.mpr (Nat.Coprime.pow_right 2 (Nat.coprime_two_right.mpr
      (Nat.odd_iff.mpr lo)) : Nat.Coprime l (2 ^ 2))
  obtain ⟨c, hc⟩ := ht
  let f : Form (d ^ 2 - 4 * k) := ⟨l, 2 * t + d, c, by exact_mod_cast hl.pos, by linear_combination 4 * hc⟩
  obtain ⟨b1, b2, -, b3⟩ := lattice f ⟨t, 1⟩ rfl rfl
  have bel : Belongs f (span {(f.a : R d k), ⟨t, 1⟩}) := ⟨_, _, b1, fun x y => by rw [b2]; exact b3 x y⟩
  let P : (Ideal (R d k))⁰ := ⟨_, mem_nonZeroDivisors_of_ne_zero bel.ne_bot⟩
  have mem : (l : ℤ) ∈ W (ClassGroup.mk0 P) :=
    ⟨by exact_mod_cast hl.pos, cl, P, rfl, f, bel, 1, 0, by simp [eval, f]⟩
  exact ⟨_, funext fun p => by rw [← chi_eq mem, sg]⟩

/-! ### Step 6 -/

omit hD in
lemma square_aux {G : Type*} [CommGroup G] (p a q b : G) (h : IsSquare (p * q⁻¹))
    (s : IsSquare (a * b⁻¹)) : IsSquare (p * a * (q * b)⁻¹) := by
  rw [mul_inv, mul_mul_mul_comm]; exact h.mul s

/-- Ideals of the same norm differ by a square. The prime factors are compared one by one: if `P`
divides `A`, then `P` or its conjugate divides `B`. -/
lemma equal_norms (n : ℕ) : ∀ A B : (Ideal (R d k))⁰, absNorm (A : Ideal (R d k)) = n →
    absNorm (B : Ideal (R d k)) = n → IsSquare (ClassGroup.mk0 A * (ClassGroup.mk0 B)⁻¹) := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro A B hA hB
  have A0 := nonZeroDivisors.coe_ne_zero A
  have B0 := nonZeroDivisors.coe_ne_zero B
  by_cases one : (A : Ideal (R d k)) = ⊤
  · have : (B : Ideal (R d k)) = ⊤ := by
      rw [← absNorm_eq_one_iff, hB, ← hA, absNorm_eq_one_iff, one]
    rw [show A = B from Subtype.ext (one.trans this.symm), mul_inv_cancel]; exact IsSquare.one
  obtain ⟨P, hP, le⟩ := exists_le_maximal _ one
  have P0 : P ≠ ⊥ := by rintro rfl; exact A0 (le_bot_iff.mp le)
  obtain ⟨A', eA⟩ := dvd_iff_le.mpr le
  have cP0 : conj P ≠ ⊥ := by
    intro h; have := absNorm_conj P
    rw [h, absNorm_bot] at this; exact (absNorm_pos P0).ne this
  have A0' : A' ≠ 0 := by rintro rfl; rw [mul_zero] at eA; exact A0 eA
  let p : (Ideal (R d k))⁰ := ⟨P, mem_nonZeroDivisors_of_ne_zero P0⟩
  let q : (Ideal (R d k))⁰ := ⟨conj P, mem_nonZeroDivisors_of_ne_zero cP0⟩
  let a : (Ideal (R d k))⁰ := ⟨A', mem_nonZeroDivisors_of_ne_zero A0'⟩
  have cA : ClassGroup.mk0 A = ClassGroup.mk0 p * ClassGroup.mk0 a := by
    rw [← map_mul]; exact congrArg _ (Subtype.ext eA)
  have N1 : 1 < absNorm P := by
    have := absNorm_pos P0
    have : absNorm P ≠ 1 := fun h => hP.ne_top (absNorm_eq_one_iff.mp h)
    omega
  -- division of `B` by a prime ideal of the same norm
  have step (Q : (Ideal (R d k))⁰) (hQ : absNorm (Q : Ideal (R d k)) = absNorm P)
      (hB' : (B : Ideal (R d k)) ≤ Q) : ∃ b : (Ideal (R d k))⁰,
      ClassGroup.mk0 B = ClassGroup.mk0 Q * ClassGroup.mk0 b ∧
      IsSquare (ClassGroup.mk0 a * (ClassGroup.mk0 b)⁻¹) := by
    obtain ⟨B', eB⟩ := dvd_iff_le.mpr hB'
    have B0' : B' ≠ 0 := by rintro rfl; rw [mul_zero] at eB; exact B0 eB
    let b : (Ideal (R d k))⁰ := ⟨B', mem_nonZeroDivisors_of_ne_zero B0'⟩
    have n1 : absNorm P * absNorm A' = n := by rw [← map_mul, ← eA, hA]
    have n2 : absNorm P * absNorm B' = n := by rw [← hQ, ← map_mul, ← eB, hB]
    refine ⟨b, by rw [← map_mul]; exact congrArg _ (Subtype.ext eB), ih (absNorm A') ?_ a b rfl ?_⟩
    · have := absNorm_pos A0'
      rw [← n1]; nlinarith
    · exact (Nat.eq_of_mul_eq_mul_left (by omega) (n1.trans n2.symm)).symm
  -- `B B̄ = (N(B))` lies in `P`
  have inP : (B : Ideal (R d k)) * conj B ≤ P := by
    rw [mul_conj B0, span_singleton_le_iff_mem, hB, ← hA]; exact le (absNorm_mem' _)
  rcases hP.isPrime.mul_le.mp inP with h | h
  · obtain ⟨b, e, s⟩ := step p rfl h
    rw [cA, e]
    exact square_aux _ _ _ _ (by rw [mul_inv_cancel]; exact IsSquare.one) s
  · obtain ⟨b, e, s⟩ := step q (absNorm_conj P) fun z hz =>
      mem_conj.mpr (h (mem_conj.mpr (by rwa [star_star])))
    have pq : ClassGroup.mk0 p * ClassGroup.mk0 q = 1 := mk0_principal (I := p) (J := q) (mul_conj P0)
    have inv : (ClassGroup.mk0 q)⁻¹ = ClassGroup.mk0 p := inv_eq_of_mul_eq_one_left pq
    rw [cA, e]
    exact square_aux _ _ _ _ (by rw [inv]; exact IsSquare.mul_self _) s

/-! ### Step 7 -/

/-- The kernel consists of the squares. -/
lemma kernel (c : ClassGroup (R d k)) : chi c = 1 ↔ IsSquare c := by
  constructor
  swap
  · rintro ⟨b, rfl⟩
    funext p; rw [map_mul]; exact Int.units_mul_self _
  intro h
  obtain ⟨n, hn, -⟩ := W_values c 1 le_rfl
  obtain ⟨J, hJ, e⟩ := as_norm hn
  have J0 := nonZeroDivisors.coe_ne_zero J
  -- all symbols are `1`
  have sol : Iso ℚ n (d ^ 2 - 4 * k : ℤ) := by
    refine legendre _ n (d ^ 2 - 4 * k) hn.1.ne' hD.neg.ne rfl (fun p _ => ?_) (iso_real (by exact_mod_cast hn.1))
    by_cases pd : (p : ℤ) ∣ d ^ 2 - 4 * k
    · have m : p ∈ (d ^ 2 - 4 * k).natAbs.primeFactors := Nat.mem_primeFactors.mpr
        ⟨Fact.out, Int.natCast_dvd.mp pd, by have := hD.neg; omega⟩
      have : eps (d ^ 2 - 4 * k) p n = 1 := by rw [chi_eq hn ⟨p, m⟩, h]; rfl
      exact eps_one.mp this
    · rw [← e]; exact elsewhere p pd _ J0
  -- integers `x ≠ 0`, `y`, `z` with `z² = nx² + Dy²`
  obtain ⟨x, y, z, x0, eq⟩ : ∃ x y z : ℤ, x ≠ 0 ∧ z ^ 2 = n * x ^ 2 + (d ^ 2 - 4 * k) * y ^ 2 := by
    obtain ⟨x, y, z, ne, eq⟩ := sol
    have x0 : x ≠ 0 := by
      rintro rfl
      have neg : ((d ^ 2 - 4 * k : ℤ) : ℚ) < 0 := by exact_mod_cast hD.neg
      have hy : y = 0 := by
        by_contra hy
        have := mul_neg_of_neg_of_pos neg (pow_pos (abs_pos.mpr hy) 2)
        rw [sq_abs] at this
        nlinarith [sq_nonneg z]
      subst hy
      exact ne ⟨rfl, rfl, by simpa using eq⟩
    refine ⟨x.num * y.den * z.den, y.num * x.den * z.den, z.num * x.den * y.den, by simp [x0], ?_⟩
    have dx : (x.den : ℚ) ≠ 0 := by simp
    have dy : (y.den : ℚ) ≠ 0 := by simp
    have dz : (z.den : ℚ) ≠ 0 := by simp
    rw [← Rat.num_div_den x, ← Rat.num_div_den y, ← Rat.num_div_den z] at eq
    field_simp at eq
    have : ((z.num * x.den * y.den : ℤ) : ℚ) ^ 2 = n * ((x.num * y.den * z.den : ℤ) : ℚ) ^ 2 +
        ((d ^ 2 - 4 * k : ℤ) : ℚ) * ((y.num * x.den * z.den : ℤ) : ℚ) ^ 2 := by
      push_cast at eq ⊢; linear_combination eq
    exact_mod_cast this
  -- `δ = z + y√D` has the norm `x²n`
  let δ : R d k := ⟨z - d * y, 2 * y⟩
  have nδ : nm δ = x ^ 2 * n := by
    rw [norm_coord, QuadraticIdeals.Forms.N]; linear_combination eq
  have δ0 : δ ≠ 0 := by
    intro h; rw [h] at nδ
    have := mul_pos (sq_pos_of_ne_zero x0) hn.1
    rw [← nδ] at this; simp [nm] at this
  have X0 : ((x : ℤ) : R d k) ≠ 0 := by
    intro h; exact x0 (by simpa using congrArg re h)
  let X : (Ideal (R d k))⁰ := ⟨span {((x : ℤ) : R d k)},
    mem_nonZeroDivisors_of_ne_zero (by simpa using X0)⟩
  let Δ : (Ideal (R d k))⁰ := ⟨span {δ}, mem_nonZeroDivisors_of_ne_zero (by simpa using δ0)⟩
  have cX : ClassGroup.mk0 X = 1 := (ClassGroup.mk0_eq_one_iff _).mpr ⟨⟨_, rfl⟩⟩
  have cΔ : ClassGroup.mk0 Δ = 1 := (ClassGroup.mk0_eq_one_iff _).mpr ⟨⟨_, rfl⟩⟩
  have key := equal_norms _ (X * J) Δ rfl (by
    have h1 : (absNorm (span {δ}) : ℤ) = absNorm (span {((x : ℤ) : R d k)}) * absNorm (J : Ideal (R d k)) := by
      rw [absNorm_elem, absNorm_elem, nm_int, e, nδ]
    rw [Submonoid.coe_mul, map_mul]; exact_mod_cast h1)
  rw [map_mul, cX, cΔ, one_mul, inv_one, mul_one, hJ] at key
  exact isSquare_inv.mp key

/-- The number of families of signs with the product `1`. -/
lemma count : Nat.card {s : T d k → ℤˣ // ∏ p, s p = 1} = 2 ^ ((d ^ 2 - 4 * k).natAbs.primeFactors.card - 1) := by
  classical
  let π : (T d k → ℤˣ) →* ℤˣ := ⟨⟨fun s => ∏ p, s p, by simp⟩, fun s t => Finset.prod_mul_distrib⟩
  have ne : (d ^ 2 - 4 * k).natAbs.primeFactors.Nonempty := by
    rw [Nat.nonempty_primeFactors]
    have := hD.neg
    have := hD.fund.1
    omega
  obtain ⟨q, hq⟩ := ne
  have surj : Function.Surjective π := fun s =>
    ⟨Pi.mulSingle ⟨q, hq⟩ s, by
      change ∏ p, (Pi.mulSingle (⟨q, hq⟩ : T d k) s : T d k → ℤˣ) p = s
      simp⟩
  have h := π.ker.card_mul_index
  rw [Subgroup.index_ker, MonoidHom.range_eq_top.mpr surj] at h
  have c1 : Nat.card (⊤ : Subgroup ℤˣ) = 2 := by
    rw [Subgroup.card_top, Nat.card_eq_fintype_card, Fintype.card_units_int]
  have c2 : Nat.card (T d k → ℤˣ) = 2 ^ (d ^ 2 - 4 * k).natAbs.primeFactors.card := by
    rw [Nat.card_eq_fintype_card, Fintype.card_fun, Fintype.card_units_int, Fintype.card_coe]
  rw [c1, c2] at h
  have pos : 0 < (d ^ 2 - 4 * k).natAbs.primeFactors.card := Finset.card_pos.mpr ⟨q, hq⟩
  obtain ⟨j, hj⟩ : ∃ j, (d ^ 2 - 4 * k).natAbs.primeFactors.card = j + 1 := ⟨_, (Nat.succ_pred pos.ne').symm⟩
  rw [hj, pow_succ] at h
  rw [hj, Nat.add_sub_cancel]
  exact Nat.eq_of_mul_eq_mul_right two_pos h

/-! ### Step 8 -/

lemma other_modulus {c c' : ClassGroup (R d k)} (h : chi c = chi c') {m : ℕ} (hm : 1 ≤ m) {n : ℤ}
    (hn : n ∈ W c) : ∃ n' ∈ W c', n' ≡ n [ZMOD m] := by
  obtain ⟨b, hb⟩ := (kernel (c⁻¹ * c')).mp (by rw [map_mul, map_inv, h, inv_mul_cancel])
  have hc : c' = c * (b * b) := by rw [← hb, mul_inv_cancel_left]
  have D0 := hD.neg
  -- an ideal `B` of the class `b` whose norm `N` is coprime to `mD`
  obtain ⟨N, hN, cN⟩ := W_values b⁻¹ m hm
  obtain ⟨B, eB, nB⟩ := as_norm hN
  rw [inv_inv] at eB
  obtain ⟨I, rfl⟩ := ClassGroup.mk0_surjective c
  obtain ⟨pn, c1, α, hα, e⟩ := (W_iff I n).mp hn
  obtain ⟨u, v, huv⟩ := cN.mul_right hN.2.1
  have red : (u * N) ^ 2 * n ≡ n [ZMOD m * (d ^ 2 - 4 * k)] := by
    have : u * N ≡ 1 [ZMOD m * (d ^ 2 - 4 * k)] := Int.modEq_iff_dvd.mpr ⟨v, by linear_combination -huv⟩
    simpa using (this.pow 2).mul_right n
  have u0 : u * N ≠ 0 := by
    intro h0
    rw [h0, zero_add] at huv
    have un : IsUnit (d ^ 2 - 4 * k) := isUnit_of_dvd_one ⟨v * m, by linear_combination -huv⟩
    have := hD.fund.1
    rcases Int.isUnit_iff.mp un with h | h <;> omega
  have cl : ClassGroup.mk0 (I * (B * B)) = c' := by rw [map_mul, map_mul, eB]; exact hc.symm ▸ rfl
  refine ⟨(u * N) ^ 2 * n, cl ▸ (W_iff _ _).mpr ⟨by positivity, ?_, ((u * N ^ 2 : ℤ) : R d k) * α, ?_, ?_⟩,
    red.of_dvd (dvd_mul_right _ _)⟩
  · exact cop_congr c1 (red.of_dvd (dvd_mul_left _ _)).symm
  · have NB : (N : R d k) ∈ (B : Ideal (R d k)) := by rw [← nB]; exact absNorm_mem' _
    rw [show ((u * N ^ 2 : ℤ) : R d k) * α = α * ((N * N) * u) by push_cast; ring]
    exact mul_mem_mul hα (mul_mem_right _ _ (mul_mem_mul NB NB))
  · rw [nm_mul, nm_int, e]
    simp only [Submonoid.coe_mul, map_mul, Nat.cast_mul, nB]
    ring

/-- nt.genus.classes.proof. -/
theorem classes :
    -- `W(c)` does not depend on the ideal and its form, and is not empty
    (∀ (I : (Ideal (R d k))⁰) (f : Form (d ^ 2 - 4 * k)), Belongs f (I : Ideal (R d k)) → ∀ n : ℤ,
      n ∈ W (ClassGroup.mk0 I) ↔ 0 < n ∧ IsCoprime n (d ^ 2 - 4 * k) ∧ ∃ x y : ℤ, eval f x y = n) ∧
    (∀ c : ClassGroup (R d k), (W c).Nonempty) ∧
    -- (a)
    (∀ p : T d k, ∀ n n' : ℤ, IsCoprime n (d ^ 2 - 4 * k) → n ≡ n' [ZMOD d ^ 2 - 4 * k] →
      eps (d ^ 2 - 4 * k) p n = eps (d ^ 2 - 4 * k) p n') ∧
    (∀ p : T d k, ∀ n : ℤ, IsCoprime n (d ^ 2 - 4 * k) →
      (p.1 ≠ 2 → (eps (d ^ 2 - 4 * k) p n = 1 ↔ IsSquare (n : ZMod p.1))) ∧
      (p.1 = 2 → ∀ e : ℤ, d ^ 2 - 4 * k = 4 * e → (e % 2 = 1 → (eps (d ^ 2 - 4 * k) p n = 1 ↔ n ≡ 1 [ZMOD 4])) ∧
        (8 ∣ d ^ 2 - 4 * k → (eps (d ^ 2 - 4 * k) p n = 1 ↔ n ≡ 1 [ZMOD 8] ∨ n ≡ 1 - e [ZMOD 8])))) ∧
    ∃ χ : ClassGroup (R d k) →* (T d k → ℤˣ),
      -- (b)
      (∀ c, ∀ n ∈ W c, ∀ p : T d k, eps (d ^ 2 - 4 * k) p n = χ c p) ∧
      (∀ c, ∀ r : ℤ, IsCoprime r (d ^ 2 - 4 * k) →
        ((∃ n ∈ W c, r ≡ n [ZMOD d ^ 2 - 4 * k]) ↔ ∀ p : T d k, eps (d ^ 2 - 4 * k) p r = χ c p)) ∧
      -- (c)
      (∀ c, χ c = 1 ↔ IsSquare c) ∧
      (∀ s, (∃ c, χ c = s) ↔ ∏ p, s p = 1) ∧
      -- the genera
      (∀ c c', χ c = χ c' ↔ IsSquare (c⁻¹ * c')) ∧
      Nat.card (Set.range χ) = 2 ^ ((d ^ 2 - 4 * k).natAbs.primeFactors.card - 1) ∧
      (∀ c c', Nonempty ({x // χ x = χ c} ≃ {x // χ x = χ c'})) ∧
      -- (d)
      ∀ c c', χ c = χ c' → ∀ m : ℕ, 1 ≤ m → ∀ n ∈ W c, IsCoprime n m →
        ∃ n' ∈ W c', n' ≡ n [ZMOD m] := by
  refine ⟨fun I f hf n => ?_, fun c => ?_, fun p n n' h e => eps_congr h e p, fun p n h => ⟨fun h2 => ?_,
    fun h2 e he => ?_⟩, chi, fun c n h p => chi_eq h p, fun c r hr => ⟨?_, fun h => ?_⟩, kernel,
    fun s => ⟨?_, chi_surj s⟩, fun c c' => ?_, ?_, fun c c' => ⟨?_⟩,
    fun c c' h m hm n hn _ => other_modulus h hm hn⟩
  · rw [W_iff, values_iff hf]
  · obtain ⟨n, h, -⟩ := W_values c 1 le_rfl; exact ⟨n, h⟩
  · have : Fact p.1.Prime := ⟨T_prime p⟩
    rw [eps_one, S_odd hD.fund (T_dvd p) h2 (not_dvd h (T_prime p) (T_dvd p))]
  · have o := not_dvd h (T_prime p) (T_dvd p)
    have f := hD.fund.2.1 e he
    rw [h2] at o ⊢
    rw [eps_one, he]
    push_cast at o
    exact ⟨fun he' => S_four (by omega) (by omega), fun h8 => S_eight (by omega) (by omega)⟩
  · rintro ⟨n, hn, e⟩ p
    rw [eps_congr hr e, chi_eq hn]
  · obtain ⟨n, hn, -⟩ := W_values c 1 le_rfl
    obtain ⟨n', hn', e⟩ := coset hn hr fun p => (h p).trans (chi_eq hn p).symm
    exact ⟨n', hn', e.symm⟩
  · rintro ⟨c, rfl⟩; exact chi_prod c
  · rw [← kernel, map_mul, map_inv, inv_mul_eq_one]
  · rw [← count (d := d) (k := k)]
    exact Nat.card_congr (Equiv.subtypeEquivRight fun s =>
      ⟨by rintro ⟨c, rfl⟩; exact chi_prod c, chi_surj s⟩)
  · exact (Equiv.mulLeft (c' * c⁻¹)).subtypeEquiv fun x => by
      rw [Equiv.coe_mulLeft, map_mul, map_mul, map_inv, mul_assoc, mul_eq_left, inv_mul_eq_one,
        eq_comm]

end
end Arche.Lessons.GenusTheory.Classes
