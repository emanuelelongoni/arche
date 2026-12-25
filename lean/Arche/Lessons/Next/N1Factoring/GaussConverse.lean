import Mathlib.NumberTheory.Zsqrtd.Basic
import Mathlib.RingTheory.Polynomial.Content
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.Tactic

/-!
# Gauss's lemma holds only with unique factorisation
-/

namespace Arche.Lessons.Next.N1Factoring.GaussConverse

open Polynomial

/-- Every nonzero nonunit is a product of irreducible elements. -/
def Factors (D : Type*) [CommRing D] : Prop :=
  ∀ a : D, a ≠ 0 → ¬ IsUnit a → ∃ s : Multiset D, (∀ q ∈ s, Irreducible q) ∧ s.prod = a

/-- (a): the product of two primitive polynomials is primitive. -/
def Gauss (D : Type*) [CommRing D] : Prop :=
  ∀ f g : D[X], f.IsPrimitive → g.IsPrimitive → (f * g).IsPrimitive

section General

variable {D : Type*} [CommRing D] [IsDomain D]

omit [IsDomain D] in
/-- Step 1. If the irreducible `q` does not divide `a`, then `q X + a` is primitive. -/
theorem primitive_line {q a : D} (hq : Irreducible q) (ha : ¬ q ∣ a) :
    (C q * X + C a).IsPrimitive := by
  intro r hr
  rw [C_dvd_iff_dvd_coeff] at hr
  have h1 : r ∣ q := by simpa using hr 1
  have h0 : r ∣ a := by simpa using hr 0
  obtain ⟨u, hu⟩ := h1
  rcases hq.isUnit_or_isUnit hu with h | h
  · exact h
  · -- `r` is `q` times a unit
    exact absurd ((h.dvd_mul_right.1 (dvd_of_eq hu)).trans h0) ha

omit [IsDomain D] in
/-- Step 1. Under (a) every irreducible element is prime. -/
theorem prime_of_gauss (hG : Gauss D) {q : D} (hq : Irreducible q) : Prime q := by
  refine ⟨hq.ne_zero, hq.not_isUnit, fun a b hab => ?_⟩
  by_contra hcon
  obtain ⟨ha, hb⟩ := not_or.1 hcon
  refine hq.not_isUnit (hG _ _ (primitive_line hq ha) (primitive_line hq hb) q ?_)
  have h : (C q * X + C a) * (C q * X + C b) =
      C q * (C q * X ^ 2 + C (a + b) * X) + C (a * b) := by
    rw [C_add, C_mul]; ring
  rw [h]
  exact dvd_add (dvd_mul_right _ _) (C_dvd_iff_dvd_coeff _ _ |>.2 fun i => by
    rw [coeff_C]; split_ifs
    · exact hab
    · exact dvd_zero q)

/-- (a) implies (b): factorisations into irreducible elements are factorisations into primes. -/
theorem unique_of_gauss (hF : Factors D) (hG : Gauss D) : UniqueFactorizationMonoid D := by
  refine UniqueFactorizationMonoid.of_exists_prime_factors fun a ha => ?_
  by_cases hu : IsUnit a
  · exact ⟨0, by simp, by simpa using (associated_one_iff_isUnit.2 hu).symm⟩
  · obtain ⟨s, hs, rfl⟩ := hF a ha hu
    exact ⟨s, fun q hq => prime_of_gauss hG (hs q hq), Associated.refl _⟩

omit [IsDomain D] in
/-- (b) implies (a), the cited lemma of Gauss. -/
theorem gauss_of_unique [UniqueFactorizationMonoid D] : Gauss D := by
  classical
  let _ : StrongNormalizationMonoid D := UniqueFactorizationMonoid.strongNormalizationMonoid
  let _ : NormalizedGCDMonoid D := UniqueFactorizationMonoid.toNormalizedGCDMonoid D
  exact fun f g hf hg => hf.mul hg

end General

/-! ## The ring of the numbers `a + b w` with `w² = -5` -/

/-- The ring `D = {a + b w}` of the example. -/
abbrev D := ℤ√(-5)

/-- `w = i √5`. -/
abbrev w : D := ⟨0, 1⟩

theorem w_sq : w * w = -5 := by ext <;> simp

theorem norm_eq (x : D) : x.norm = x.re ^ 2 + 5 * x.im ^ 2 := by
  rw [Zsqrtd.norm_def]; ring

theorem isUnit_of_norm {x : D} (h : x.norm = 1) : IsUnit x :=
  (Zsqrtd.norm_eq_one_iff' (by norm_num) x).1 h

theorem norm_pos {x : D} (h : x ≠ 0) : 0 < x.norm :=
  lt_of_le_of_ne (Zsqrtd.norm_nonneg (by norm_num) x) fun h' =>
    h ((Zsqrtd.norm_eq_zero_iff (by norm_num) x).1 h'.symm)

instance : IsDomain D := by
  have : NoZeroDivisors D := ⟨fun {x y} h => by
    by_contra hcon
    obtain ⟨hx, hy⟩ := not_or.1 hcon
    have h1 := mul_pos (norm_pos hx) (norm_pos hy)
    rw [← Zsqrtd.norm_mul, h, Zsqrtd.norm_zero] at h1
    exact lt_irrefl _ h1⟩
  have : Nontrivial D := ⟨0, 1, fun h => by simpa using congrArg Zsqrtd.re h⟩
  exact NoZeroDivisors.to_isDomain D

/-- No element has the norm `2`. -/
theorem norm_ne_two (x : D) : x.norm ≠ 2 := by
  rw [norm_eq]
  intro h
  have h1 : x.im = 0 := by
    by_contra h0
    have : 1 ≤ x.im ^ 2 := Int.add_one_le_iff.2 (lt_of_le_of_ne (sq_nonneg _) (pow_ne_zero 2 h0).symm)
    nlinarith [sq_nonneg x.re]
  rw [h1] at h
  have h2 : x.re ≤ 1 := by nlinarith
  have h3 : -1 ≤ x.re := by nlinarith
  interval_cases x.re <;> omega

/-- Step 2. Factorisations exist in `D`, by induction on the norm. -/
theorem factors : Factors D := by
  have key : ∀ (n : ℕ) (a : D), a.norm.natAbs = n → a ≠ 0 → ¬ IsUnit a →
      ∃ s : Multiset D, (∀ q ∈ s, Irreducible q) ∧ s.prod = a := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro a hn h0 hu
      by_cases ha : Irreducible a
      · exact ⟨{a}, by simpa using ha, by simp⟩
      obtain ⟨x, y, hxy, hx, hy⟩ : ∃ x y, a = x * y ∧ ¬ IsUnit x ∧ ¬ IsUnit y := by
        by_contra! hcon
        exact ha ⟨hu, fun x y h => or_iff_not_imp_left.2 (hcon x y h)⟩
      subst hxy
      have hx0 := left_ne_zero_of_mul h0
      have hy0 := right_ne_zero_of_mul h0
      have px := norm_pos hx0
      have py := norm_pos hy0
      have hx1 : x.norm ≠ 1 := fun h => hx (isUnit_of_norm h)
      have hy1 : y.norm ≠ 1 := fun h => hy (isUnit_of_norm h)
      rw [Zsqrtd.norm_mul] at hn
      have lx : x.norm < x.norm * y.norm := by nlinarith [show 2 ≤ y.norm by omega]
      have ly : y.norm < x.norm * y.norm := by nlinarith [show 2 ≤ x.norm by omega]
      obtain ⟨s, hs, hs'⟩ := ih _ (by omega) x rfl hx0 hx
      obtain ⟨t, ht, ht'⟩ := ih _ (by omega) y rfl hy0 hy
      exact ⟨s + t, fun q hq => (Multiset.mem_add.1 hq).elim (hs q) (ht q),
        by rw [Multiset.prod_add, hs', ht']⟩
  exact fun a => key _ a rfl

/-- Step 2. An element whose norm divides `4` and `6` is a unit. -/
theorem isUnit_of_dvd {r : D} (h4 : r.norm ∣ 4) (h6 : r.norm ∣ 6) : IsUnit r := by
  have h2 : r.norm ∣ 2 := by simpa using dvd_sub h6 h4
  have h0 : 0 ≤ r.norm := Zsqrtd.norm_nonneg (by norm_num) r
  have h3 := Int.le_of_dvd (by norm_num) h2
  have hne := norm_ne_two r
  have hz : r.norm ≠ 0 := fun h => by rw [h] at h2; norm_num at h2
  exact isUnit_of_norm (by omega)

theorem norm_dvd {r x : D} (h : r ∣ x) : r.norm ∣ x.norm := by
  obtain ⟨y, rfl⟩ := h; exact ⟨_, Zsqrtd.norm_mul r y⟩

/-- Step 2. `2 X + c` is primitive if `c` has the norm `6`. -/
theorem primitive_two {c : D} (hc : c.norm = 6) : (C 2 * X + C c : D[X]).IsPrimitive := by
  intro r hr
  rw [C_dvd_iff_dvd_coeff] at hr
  have h1 : r ∣ 2 := by simpa using hr 1
  have h0 : r ∣ c := by simpa using hr 0
  exact isUnit_of_dvd (by simpa [norm_eq] using norm_dvd h1) (hc ▸ norm_dvd h0)

/-- `f = 2 X² + 2 X + 3`. -/
noncomputable def f : D[X] := C 2 * X ^ 2 + C 2 * X + C 3

/-- Step 2. The product, `(2 X + 1)² + 5 = 2 f`. -/
theorem product : (C 2 * X + C (1 + w)) * (C 2 * X + C (1 - w)) = C 2 * f := by
  have hw : C w * C w = (-5 : D[X]) := by rw [← C_mul, w_sq, C_neg, show (C (5 : D) : D[X]) = 5 from map_ofNat C 5]
  have h2 : (C 2 : D[X]) = 2 := map_ofNat C 2
  have h3 : (C 3 : D[X]) = 3 := map_ofNat C 3
  rw [f, C_add, C_sub, C_1, h2, h3]
  linear_combination -hw

theorem not_gauss : ¬ Gauss D := fun h => by
  have h1 := h _ _ (primitive_two (c := 1 + w) (by simp [norm_eq]))
    (primitive_two (c := 1 - w) (by simp [norm_eq])) 2 (by rw [product]; exact dvd_mul_right _ _)
  have h2 := (Zsqrtd.norm_eq_one_iff' (by norm_num) (2 : D)).2 h1
  simp [norm_eq] at h2

theorem f_coeff : f.coeff 0 = 3 ∧ f.coeff 1 = 2 ∧ f.coeff 2 = 2 := by
  refine ⟨?_, ?_, ?_⟩ <;> simp [f, coeff_X, coeff_C]

theorem f_degree : f.natDegree = 2 := natDegree_quadratic (by
  intro h; simpa using congrArg Zsqrtd.re h)

/-- Step 3. `f` has no zero in `D`: the zeros are `(-1 ± w) / 2`. -/
theorem f_no_root (x : D) : f.eval x ≠ 0 := by
  intro h
  have h1 : (2 * x + 1) * (2 * x + 1) = w * w := by
    simp only [f, eval_add, eval_mul, eval_C, eval_pow, eval_X] at h
    rw [w_sq]; linear_combination 2 * h
  -- so `2 x + 1 = ± w`, and `±w - 1` is not divisible by `2`
  rcases mul_self_eq_mul_self_iff.1 h1 with h2 | h2
  · have := congrArg Zsqrtd.re h2
    simp at this; omega
  · have := congrArg Zsqrtd.re h2
    simp at this; omega

/-- Step 3. A constant factor of `f` divides `2` and `3`, so it is a unit. -/
theorem f_const {g h : D[X]} (hgh : f = g * h) (hg : g.natDegree = 0) : IsUnit g := by
  rw [eq_C_of_natDegree_eq_zero hg] at hgh ⊢
  have h1 := (C_dvd_iff_dvd_coeff _ _).1 (Dvd.intro _ hgh.symm)
  obtain ⟨c0, -, c2⟩ := f_coeff
  have h3 := h1 0
  have h2 := h1 2
  rw [c0] at h3
  rw [c2] at h2
  refine isUnit_C.2 (isUnit_of_dvd_one ?_)
  have := dvd_sub h3 h2
  rwa [show (3 - 2 : D) = 1 by norm_num] at this

/-- Step 3. A linear factor of `f` does not have a unit as its first coefficient. -/
theorem f_lead {g h : D[X]} (hgh : f = g * h) (hg : g.natDegree = 1) (hu : IsUnit (g.coeff 1)) :
    False := by
  obtain ⟨v, hv⟩ := hu.exists_right_inv
  apply f_no_root (-(v * g.coeff 0))
  have h1 : g.eval (-(v * g.coeff 0)) = 0 := by
    have h2 (x : D) : g.eval x = g.coeff 1 * x + g.coeff 0 := by
      have := congrArg (eval x) (eq_X_add_C_of_natDegree_le_one hg.le)
      rwa [eval_add, eval_mul, eval_C, eval_X, eval_C] at this
    rw [h2]
    linear_combination (-(g.coeff 0)) * hv
  rw [hgh, eval_mul, h1, zero_mul]

/-- Step 3. -/
theorem f_irreducible : Irreducible f := by
  refine ⟨fun h => by have := natDegree_eq_zero_of_isUnit h; rw [f_degree] at this; omega,
    fun g h hgh => ?_⟩
  have hf0 : f ≠ 0 := fun h => by have := f_degree; rw [h, natDegree_zero] at this; omega
  have hd := f_degree
  rw [hgh] at hf0 hd
  rw [natDegree_mul (left_ne_zero_of_mul hf0) (right_ne_zero_of_mul hf0)] at hd
  by_cases hg : g.natDegree = 0
  · exact Or.inl (f_const hgh hg)
  by_cases hh : h.natDegree = 0
  · exact Or.inr (f_const (hgh.trans (mul_comm g h)) hh)
  exfalso
  have g1 : g.natDegree = 1 := by omega
  have h1 : h.natDegree = 1 := by omega
  -- `a c = 2`
  have hac : g.coeff 1 * h.coeff 1 = 2 := by
    have := coeff_mul_degree_add_degree g h
    rw [leadingCoeff, leadingCoeff, g1, h1, ← hgh] at this
    rw [← this]; exact f_coeff.2.2
  have hn := congrArg Zsqrtd.norm hac
  rw [Zsqrtd.norm_mul, show (2 : D).norm = 4 by simp [norm_eq]] at hn
  have ha := Zsqrtd.norm_nonneg (by norm_num) (g.coeff 1)
  have hle : (g.coeff 1).norm ≤ 4 := Int.le_of_dvd (by norm_num) ⟨_, hn.symm⟩
  have hne := norm_ne_two (g.coeff 1)
  have hcases : (g.coeff 1).norm = 1 ∨ (h.coeff 1).norm = 1 := by
    generalize (g.coeff 1).norm = a at *
    generalize (h.coeff 1).norm = c at *
    interval_cases a <;> omega
  rcases hcases with hu | hu
  · exact f_lead hgh g1 (isUnit_of_norm hu)
  · exact f_lead (hgh.trans (mul_comm g h)) h1 (isUnit_of_norm hu)

/-- Step 3. Over the field of fractions `f` is a product of two linear polynomials, with the zeros
`(-1 - w) / 2` and `(-1 + w) / 2`. -/
theorem f_splits (K : Type*) [Field K] [Algebra D K] [IsFractionRing D K] :
    f.map (algebraMap D K) = (C 2 * X + C (1 + algebraMap D K w)) *
      (X + C ((1 - algebraMap D K w) / 2)) := by
  have h2 : (2 : K) ≠ 0 := by
    rw [← map_ofNat (algebraMap D K) 2]
    refine (map_ne_zero_iff _ (IsFractionRing.injective D K)).2 fun h => ?_
    simpa using congrArg Zsqrtd.re h
  have hw : algebraMap D K w * algebraMap D K w = -5 := by
    rw [← map_mul, w_sq, map_neg, map_ofNat]
  set z := algebraMap D K w
  have e1 : (2 : K) * ((1 - z) / 2) + (1 + z) = 2 := by field_simp; ring
  have e0 : (1 + z) * ((1 - z) / 2) = 3 := by field_simp; linear_combination -hw
  have e1' := congrArg (C : K → K[X]) e1
  have e0' := congrArg (C : K → K[X]) e0
  simp only [C_add, C_mul] at e1' e0'
  simp only [f, Polynomial.map_add, Polynomial.map_mul, Polynomial.map_C, Polynomial.map_pow,
    map_X, C_add]
  simp only [map_ofNat] at e1' e0' ⊢
  linear_combination (-X) * e1' - e0'

/-- ring.factoring.gauss-converse.proof: the equivalence of (a) and (b) in a domain with
factorisations, and the example `D = ℤ[i √5]`, where both fail. -/
theorem gauss_converse :
    (∀ (D : Type*) [CommRing D] [IsDomain D], Factors D →
      (Gauss D ↔ UniqueFactorizationMonoid D)) ∧
    (Factors D ∧ ¬ Gauss D ∧ ¬ UniqueFactorizationMonoid D) ∧
    ((C 2 * X + C (1 + w) : D[X]).IsPrimitive ∧ (C 2 * X + C (1 - w) : D[X]).IsPrimitive ∧
      (C 2 * X + C (1 + w)) * (C 2 * X + C (1 - w)) =
        C 2 * (C 2 * X ^ 2 + C 2 * X + C 3 : D[X])) ∧
    Irreducible (C 2 * X ^ 2 + C 2 * X + C 3 : D[X]) ∧
    ∀ (K : Type*) [Field K] [Algebra D K] [IsFractionRing D K], ∃ g h : K[X],
      g.natDegree = 1 ∧ h.natDegree = 1 ∧
      (C 2 * X ^ 2 + C 2 * X + C 3 : D[X]).map (algebraMap D K) = g * h := by
  refine ⟨fun D _ _ hF => ⟨unique_of_gauss hF, fun h => gauss_of_unique⟩,
    ⟨factors, not_gauss, fun h => not_gauss gauss_of_unique⟩,
    ⟨primitive_two (by simp [norm_eq]), primitive_two (by simp [norm_eq]), product⟩,
    f_irreducible, fun K _ _ _ => ⟨_, _, ?_, natDegree_X_add_C _, f_splits K⟩⟩
  refine natDegree_linear ?_
  rw [← map_ofNat (algebraMap D K) 2]
  refine (map_ne_zero_iff _ (IsFractionRing.injective D K)).2 fun h => ?_
  simpa using congrArg Zsqrtd.re h

end Arche.Lessons.Next.N1Factoring.GaussConverse
