import Arche.Lessons.LocalClassFields.ReciprocityHomomorphism
import Arche.Lessons.LocalFields.LubinTateGroup
import Mathlib.RingTheory.PowerSeries.Expand
import Mathlib.Topology.Algebra.Valued.ValuedField

/-!
# Two uniformisers and one group

Certificate for `nt.lcf.change-uniformiser.proof`.
-/
set_option linter.unusedSectionVars false

universe u

namespace Arche.Lessons.LocalClassFields.ChangeUniformiser

open Arche.Lessons.LocalFields.LubinTateSeries Arche.Lessons.LocalFields.LubinTateGroup

/-! ### Step 1: equations over the integers of the completion -/

/-- What the proof uses about the integers `O` of `K`, the integers `A` of the completion of `K^ur`,
and the Frobenius map `φ` of `A`. -/
structure Coeff (O A : Type*) [CommRing O] [CommRing A] [Algebra O A] (π : O) (q : ℕ)
    (φ : A →+* A) : Prop where
  lift : Lift π q
  fix : ∀ a, φ (algebraMap O A a) = algebraMap O A a
  inj : Function.Injective (algebraMap O A)
  dvd : ∀ a, algebraMap O A π ∣ algebraMap O A a → π ∣ a
  cancel : ∀ a : A, algebraMap O A π * a = 0 → a = 0
  sep : ∀ a : A, (∀ n, algebraMap O A π ^ n ∣ a) → a = 0
  lim : ∀ s : ℕ → A, (∀ n, algebraMap O A π ^ n ∣ s (n + 1) - s n) →
    ∃ y, ∀ n, algebraMap O A π ^ n ∣ y - s n
  limO : ∀ s : ℕ → O, (∀ n, π ^ n ∣ s (n + 1) - s n) → ∃ y, ∀ n, π ^ n ∣ y - s n
  frob : ∀ a, algebraMap O A π ∣ φ a - a ^ q
  solve : ∀ c, ∃ a, algebraMap O A π ∣ a ^ q - a - c
  solve_unit : ∀ c, IsUnit c → ∃ a, IsUnit a ∧ algebraMap O A π ∣ a ^ (q - 1) - c
  unit_of : ∀ a b, IsUnit a → algebraMap O A π ∣ b - a → IsUnit b
  fixed : ∀ a, algebraMap O A π ∣ a ^ q - a → ∃ b : O, algebraMap O A π ∣ a - algebraMap O A b

section Step1

variable {O A : Type*} [CommRing O] [CommRing A] [Algebra O A] {π : O} {q : ℕ} {φ : A →+* A}
variable (h : Coeff O A π q φ)
include h

theorem φ_pi_pow (n : ℕ) (a : A) :
    φ (algebraMap O A π ^ n * a) = algebraMap O A π ^ n * φ a := by
  rw [map_mul, map_pow, h.fix]

theorem φ_dvd {n : ℕ} {a : A} (ha : algebraMap O A π ^ n ∣ a) : algebraMap O A π ^ n ∣ φ a := by
  obtain ⟨b, rfl⟩ := ha; rw [φ_pi_pow h]; exact dvd_mul_right _ _

/-- `φ(a) - a = c` has a solution. -/
theorem exists_sub (c : A) : ∃ a, φ a - a = c := by
  have h1 (c : A) : ∃ r d, c - (φ r - r) = algebraMap O A π * d := by
    obtain ⟨r, hr⟩ := h.solve c
    obtain ⟨d, hd⟩ := hr
    obtain ⟨d', hd'⟩ := h.frob r
    exact ⟨r, -d - d', by linear_combination -hd - hd'⟩
  choose r d hrd using h1
  let cc : ℕ → A := fun n => d^[n] c
  let s : ℕ → A := fun n => ∑ i ∈ Finset.range n, algebraMap O A π ^ i * r (cc i)
  have hs (n : ℕ) : c - (φ (s n) - s n) = algebraMap O A π ^ n * cc n := by
    induction n with
    | zero => simp [s, cc]
    | succ n ih =>
      have e1 : s (n + 1) = s n + algebraMap O A π ^ n * r (cc n) := Finset.sum_range_succ _ _
      have e2 : cc (n + 1) = d (cc n) := Function.iterate_succ_apply' _ _ _
      have e3 := hrd (cc n)
      rw [e1, map_add, φ_pi_pow h, e2, pow_succ]
      linear_combination ih + algebraMap O A π ^ n * e3
  obtain ⟨y, hy⟩ := h.lim s fun n => by
    have e1 : s (n + 1) = s n + algebraMap O A π ^ n * r (cc n) := Finset.sum_range_succ _ _
    rw [e1, add_sub_cancel_left]; exact dvd_mul_right _ _
  refine ⟨y, (sub_eq_zero.1 (h.sep _ fun n => ?_)).symm⟩
  have e : c - (φ y - y) = (c - (φ (s n) - s n)) - (φ (y - s n) - (y - s n)) := by
    rw [map_sub]; ring
  rw [e, hs]
  exact dvd_sub (dvd_mul_right _ _) (dvd_sub (φ_dvd h (hy n)) (hy n))

/-- `φ(a) = c a` has a unit as a solution, for a unit `c`. -/
theorem exists_unit {c : A} (hc : IsUnit c) : ∃ a, IsUnit a ∧ φ a = c * a := by
  have hq := h.lift.two_le
  let P (n : ℕ) (a : A) := IsUnit a ∧ algebraMap O A π ^ (n + 1) ∣ c * a - φ a
  have h0 : ∃ a, P 0 a := by
    obtain ⟨a, ha, d, hd⟩ := h.solve_unit c hc
    obtain ⟨d', hd'⟩ := h.frob a
    refine ⟨a, ha, -(a * d) - d', ?_⟩
    have e : a ^ q = a ^ (q - 1) * a := by rw [← pow_succ]; congr 1; omega
    rw [e] at hd'
    rw [zero_add, pow_one]
    linear_combination -a * hd - hd'
  have hstep (n : ℕ) (a : {a // P n a}) :
      ∃ b : {b // P (n + 1) b}, algebraMap O A π ^ (n + 1) ∣ b.1 - a.1 := by
    obtain ⟨a, ha, d, hd⟩ := a
    obtain ⟨z, hz⟩ := (hc.mul ha).exists_right_inv
    obtain ⟨x, hx⟩ := exists_sub h (d * z)
    have e : c * (a * (1 + algebraMap O A π ^ (n + 1) * x)) -
        φ (a * (1 + algebraMap O A π ^ (n + 1) * x)) =
        algebraMap O A π ^ (n + 2) * (algebraMap O A π ^ n * d * φ x) := by
      rw [map_mul, map_add, map_one, φ_pi_pow h]
      have e1 : φ a = c * a - algebraMap O A π ^ (n + 1) * d := by rw [← hd]; ring
      have e2 : φ x = x + d * z := by rw [← hx]; ring
      rw [e1, e2]
      linear_combination (-(algebraMap O A π ^ (n + 1) * d)) * hz
    have hd1 : algebraMap O A π ^ (n + 1) ∣ a * (1 + algebraMap O A π ^ (n + 1) * x) - a :=
      ⟨a * x, by ring⟩
    exact ⟨⟨_, h.unit_of a _ ha ((dvd_pow_self _ (by omega)).trans hd1), _, e⟩, hd1⟩
  choose nx hnx using hstep
  obtain ⟨a0, ha0⟩ := h0
  let s : ∀ n, {a // P n a} := fun n => Nat.rec ⟨a0, ha0⟩ nx n
  obtain ⟨y, hy⟩ := h.lim (fun n => (s n).1) fun n =>
    (pow_dvd_pow _ (Nat.le_succ n)).trans (hnx n (s n))
  refine ⟨y, h.unit_of _ y (s 1).2.1 (by simpa using hy 1), ?_⟩
  refine (sub_eq_zero.1 (h.sep _ fun n => ?_)).symm
  have e : c * y - φ y = (c * (s n).1 - φ (s n).1) + (c * (y - (s n).1) - φ (y - (s n).1)) := by
    rw [map_sub]; ring
  rw [e]
  exact dvd_add ((pow_dvd_pow _ (Nat.le_succ n)).trans (s n).2.2)
    (dvd_sub ((hy n).mul_left c) (φ_dvd h (hy n)))

/-- An element with `φ(a) = a` is in `O`. -/
theorem mem_of_fix {a : A} (ha : φ a = a) : ∃ b, algebraMap O A b = a := by
  have h1 (a : {a // φ a = a}) : ∃ (b : O) (d : {a // φ a = a}),
      a.1 = algebraMap O A b + algebraMap O A π * d.1 := by
    obtain ⟨a, ha⟩ := a
    obtain ⟨b, d, hd⟩ := h.fixed a (by
      obtain ⟨e, he⟩ := h.frob a
      rw [ha] at he; exact ⟨-e, by linear_combination -he⟩)
    refine ⟨b, ⟨d, sub_eq_zero.1 (h.cancel _ ?_)⟩, by linear_combination hd⟩
    have e1 := congrArg φ hd
    rw [map_sub, map_mul, h.fix, h.fix, ha] at e1
    linear_combination hd - e1
  choose b d hbd using h1
  let aa : ℕ → {a // φ a = a} := fun n => d^[n] ⟨a, ha⟩
  let s : ℕ → O := fun n => ∑ i ∈ Finset.range n, π ^ i * b (aa i)
  have hs (n : ℕ) : a - algebraMap O A (s n) = algebraMap O A π ^ n * (aa n).1 := by
    induction n with
    | zero => simp [s, aa]
    | succ n ih =>
      have e1 : s (n + 1) = s n + π ^ n * b (aa n) := Finset.sum_range_succ _ _
      have e2 : aa (n + 1) = d (aa n) := Function.iterate_succ_apply' _ _ _
      have e3 := hbd (aa n)
      rw [e1, e2, map_add, map_mul, map_pow]
      linear_combination ih + algebraMap O A π ^ n * e3
  obtain ⟨y, hy⟩ := h.limO s fun n => by
    have e1 : s (n + 1) = s n + π ^ n * b (aa n) := Finset.sum_range_succ _ _
    rw [e1, add_sub_cancel_left]; exact dvd_mul_right _ _
  refine ⟨y, (sub_eq_zero.1 (h.sep _ fun n => ?_)).symm⟩
  have e : a - algebraMap O A y = (a - algebraMap O A (s n)) - algebraMap O A (y - s n) := by
    rw [map_sub]; ring
  rw [e, hs]
  refine dvd_sub (dvd_mul_right _ _) ?_
  obtain ⟨z, hz⟩ := hy n
  rw [hz, map_mul, map_pow]; exact dvd_mul_right _ _

end Step1

/-! ### Series, one coefficient after the other -/

section Series

open PowerSeries

variable {A : Type*} [CommRing A]

/-- An equation `D(θ) = y` with an additive map `D` that respects the degrees can be solved if it can
be solved in each degree. -/
theorem solve_series (D : A⟦X⟧ →+ A⟦X⟧) (N : ℕ) (hD : ∀ n g, X ^ n ∣ g → X ^ n ∣ D g)
    (hs : ∀ n, N ≤ n → ∀ c, ∃ b, X ^ (n + 1) ∣ D (C b * X ^ n) - C c * X ^ n) {y : A⟦X⟧}
    (hy : X ^ N ∣ y) : ∃ θ, X ^ N ∣ θ ∧ D θ = y := by
  have step (m : ℕ) (θ : {θ // X ^ (N + m) ∣ y - D θ}) :
      ∃ θ' : {θ // X ^ (N + (m + 1)) ∣ y - D θ}, X ^ (N + m) ∣ θ'.1 - θ.1 := by
    obtain ⟨θ, g, hg⟩ := θ
    obtain ⟨b, hb⟩ := hs (N + m) (Nat.le_add_right _ _) (constantCoeff g)
    refine ⟨⟨θ + C b * X ^ (N + m), ?_⟩, by rw [add_sub_cancel_left]; exact dvd_mul_left _ _⟩
    have h1 : X ∣ g - C (constantCoeff g) := by rw [X_dvd_iff]; simp
    obtain ⟨g', hg'⟩ := h1
    have e : y - D (θ + C b * X ^ (N + m)) = X ^ (N + m + 1) * g' -
        (D (C b * X ^ (N + m)) - C (constantCoeff g) * X ^ (N + m)) := by
      rw [map_add]; linear_combination hg + X ^ (N + m) * hg'
    rw [e]
    exact dvd_sub (dvd_mul_right _ _) hb
  choose nx hnx using step
  let s : ∀ m, {θ // X ^ (N + m) ∣ y - D θ} := fun m =>
    Nat.rec ⟨0, by simpa using hy⟩ nx m
  have hst (m n : ℕ) (h : m ≤ n) : X ^ (N + m) ∣ (s n).1 - (s m).1 := by
    induction n, h using Nat.le_induction with
    | base => simp
    | succ n h ih =>
      have := dvd_add ((pow_dvd_pow _ (by omega)).trans (hnx n (s n))) ih
      rwa [sub_add_sub_cancel] at this
  let θ : A⟦X⟧ := PowerSeries.mk fun n => coeff n (s (n + 1)).1
  have hθ (m : ℕ) : X ^ (N + m) ∣ θ - (s m).1 := by
    rw [X_pow_dvd_iff]
    intro n hn
    rw [map_sub, coeff_mk]
    rcases le_total m (n + 1) with h | h
    · rw [← map_sub]; exact X_pow_dvd_iff.1 (hst _ _ h) n hn
    · rw [← neg_sub, ← map_sub, X_pow_dvd_iff.1 (hst _ _ h) n (by omega), neg_zero]
  refine ⟨θ, by simpa [s] using hθ 0, ?_⟩
  refine (sub_eq_zero.1 (PowerSeries.ext fun n => ?_)).symm
  have h1 : X ^ (N + (n + 1)) ∣ y - D θ := by
    have e : y - D θ = (y - D (s (n + 1)).1) - D (θ - (s (n + 1)).1) := by rw [map_sub]; ring
    rw [e]; exact dvd_sub (s (n + 1)).2 (hD _ _ (hθ _))
  rw [X_pow_dvd_iff.1 h1 n (by omega), map_zero]

/-- Series without constant term may be inserted. -/
theorem hs {a : A⟦X⟧} (ha : constantCoeff a = 0) : HasSubst a := HasSubst.of_constantCoeff_zero' ha

theorem subst_dvd {a : A⟦X⟧} (ha : constantCoeff a = 0) {n : ℕ} {g : A⟦X⟧} (hg : X ^ n ∣ g) :
    X ^ n ∣ subst a g := by
  obtain ⟨g, rfl⟩ := hg
  rw [subst_mul (hs ha), subst_pow (hs ha), subst_X (hs ha)]
  exact (pow_dvd_pow_of_dvd (X_dvd_iff.2 ha) n).mul_right _

theorem const_subst {a b : A⟦X⟧} (ha : constantCoeff a = 0) (hb : constantCoeff b = 0) :
    constantCoeff (subst a b) = 0 := by
  have := subst_dvd ha (n := 1) (g := b) (by rw [pow_one]; exact X_dvd_iff.2 hb)
  rw [pow_one] at this; exact X_dvd_iff.1 this

/-- `a = a_1 X + ⋯`. -/
theorem split {a : A⟦X⟧} (ha : constantCoeff a = 0) : X ^ 2 ∣ a - C (coeff 1 a) * X := by
  rw [X_pow_dvd_iff]
  intro m hm
  interval_cases m
  · simpa using ha
  · simp

/-- The power `(a_1 X + ⋯)^n` starts with `a_1^n X^n`. -/
theorem pow_split {a : A⟦X⟧} (ha : constantCoeff a = 0) (n : ℕ) :
    X ^ (n + 1) ∣ a ^ n - C (coeff 1 a ^ n) * X ^ n := by
  obtain ⟨g, hg⟩ := split ha
  have h1 : a = X * (C (coeff 1 a) + X * g) := by linear_combination hg
  have h2 : X ∣ (C (coeff 1 a) + X * g) ^ n - C (coeff 1 a) ^ n := by
    refine (Dvd.intro g ?_).trans (sub_dvd_pow_sub_pow _ _ n)
    ring
  obtain ⟨g', hg'⟩ := h2
  refine ⟨g', ?_⟩
  conv_lhs => rw [h1]
  rw [mul_pow, map_pow]
  have h3 : coeff 1 (X * (C (coeff 1 a) + X * g)) = coeff 1 a := by rw [← h1]
  rw [h3]
  linear_combination X ^ n * hg'

theorem coeff_one_subst {a b : A⟦X⟧} (ha : constantCoeff a = 0) (hb : constantCoeff b = 0) :
    coeff 1 (subst a b) = coeff 1 b * coeff 1 a := by
  have h1 := subst_dvd ha (split hb)
  rw [subst_sub (hs ha), subst_mul (hs ha), subst_X (hs ha), subst_C] at h1
  have h2 := X_pow_dvd_iff.1 h1 1 (by omega)
  rw [map_sub, sub_eq_zero] at h2
  rw [h2]
  exact coeff_C_mul _ _ _

theorem subst_assoc {a b f : A⟦X⟧} (ha : constantCoeff a = 0) (hb : constantCoeff b = 0) :
    subst a (subst b f) = subst (subst a b) f := subst_comp_subst_apply (hs hb) (hs ha) f

theorem subst_X_right {a : A⟦X⟧} (ha : constantCoeff a = 0) : subst a (X : A⟦X⟧) = a :=
  subst_X (hs ha)

theorem subst_X_left (f : A⟦X⟧) : subst (X : A⟦X⟧) f = f :=
  congrFun (MvPowerSeries.subst_self (σ := Unit) (R := A)) f

theorem map_subst' {B : Type*} [CommRing B] {a : A⟦X⟧} (ha : constantCoeff a = 0) (κ : A →+* B)
    (f : A⟦X⟧) : map κ (subst a f) = subst (map κ a) (map κ f) := map_subst (hs ha) f

theorem const_map {B : Type*} [CommRing B] {a : A⟦X⟧} (ha : constantCoeff a = 0) (κ : A →+* B) :
    constantCoeff (map κ a) = 0 := by
  rw [← coeff_zero_eq_constantCoeff_apply, coeff_map, coeff_zero_eq_constantCoeff_apply, ha,
    map_zero]

/-- A series with a unit as linear coefficient has a left inverse for the composition. -/
theorem exists_left_inverse {θ : A⟦X⟧} (h0 : constantCoeff θ = 0) (h1 : IsUnit (coeff 1 θ)) :
    ∃ ρ : A⟦X⟧, constantCoeff ρ = 0 ∧ IsUnit (coeff 1 ρ) ∧ subst θ ρ = X := by
  obtain ⟨ρ, hρ, hX⟩ := solve_series (substAlgHom (hs h0)).toRingHom.toAddMonoidHom 1
    (fun n g hg => by
      change X ^ n ∣ substAlgHom (hs h0) g
      rw [coe_substAlgHom]; exact subst_dvd h0 hg)
    (fun n _ c => by
      obtain ⟨z, hz⟩ := (h1.pow n).exists_right_inv
      refine ⟨c * z, ?_⟩
      change X ^ (n + 1) ∣ substAlgHom (hs h0) (C (c * z) * X ^ n) - _
      rw [coe_substAlgHom, subst_mul (hs h0), subst_pow (hs h0), subst_X (hs h0), subst_C]
      have h2 := (pow_split h0 n).mul_left (C (c * z))
      have e : C (c * z) * C (coeff 1 θ ^ n) = C c := by
        rw [← map_mul, mul_assoc, mul_comm z, hz, mul_one]
      convert h2 using 1
      rw [mul_sub, ← mul_assoc, e]; rfl) (y := X) (by rw [pow_one])
  have hρ0 : constantCoeff ρ = 0 := by rw [pow_one] at hρ; exact X_dvd_iff.1 hρ
  have hX' : subst θ ρ = X := by
    have : substAlgHom (hs h0) ρ = X := hX
    rwa [coe_substAlgHom] at this
  refine ⟨ρ, hρ0, ?_, hX'⟩
  have h2 := coeff_one_subst h0 hρ0
  rw [hX', coeff_one_X] at h2
  exact IsUnit.of_mul_eq_one _ h2.symm

/-- The inverse series for the composition. -/
theorem exists_inverse {θ : A⟦X⟧} (h0 : constantCoeff θ = 0) (h1 : IsUnit (coeff 1 θ)) :
    ∃ ρ : A⟦X⟧, constantCoeff ρ = 0 ∧ IsUnit (coeff 1 ρ) ∧ subst θ ρ = X ∧ subst ρ θ = X := by
  obtain ⟨ρ, hρ0, hρ1, hρ⟩ := exists_left_inverse h0 h1
  obtain ⟨σ, hσ0, -, hσ⟩ := exists_left_inverse hρ0 hρ1
  refine ⟨ρ, hρ0, hρ1, hρ, ?_⟩
  have h2 : subst θ (subst ρ σ) = θ := by rw [hσ, subst_X_right h0]
  rw [subst_assoc h0 hρ0, hρ, subst_X_left] at h2
  rw [← h2, hσ]

/-! ### Step 2: the first equation -/

variable {O : Type*} [CommRing O] [Algebra O A] {π : O} {q : ℕ} {φ : A →+* A}
variable (h : Coeff O A π q φ)
include h

/-- **Step 2.** There is a series `θ_0 = εX + ⋯` with `θ_0^φ = θ_0 ∘ U`, for `U = uX + ⋯` with a
unit `u`. -/
theorem step_two {U : A⟦X⟧} (hU0 : constantCoeff U = 0) (hU1 : IsUnit (coeff 1 U)) :
    ∃ θ : A⟦X⟧, constantCoeff θ = 0 ∧ IsUnit (coeff 1 θ) ∧ map φ θ = subst U θ := by
  set u := coeff 1 U with hu
  obtain ⟨ε, hε, hφε⟩ := exists_unit h hU1
  let D : A⟦X⟧ →+ A⟦X⟧ :=
    (map φ).toAddMonoidHom - (substAlgHom (hs hU0)).toRingHom.toAddMonoidHom
  have hDa (g : A⟦X⟧) : D g = map φ g - subst U g := by
    rw [← coe_substAlgHom (hs hU0)]; rfl
  obtain ⟨θ', hθ', hD⟩ := solve_series D 2 (fun n g hg => by
      rw [hDa]
      refine dvd_sub ?_ (subst_dvd hU0 hg)
      obtain ⟨g, rfl⟩ := hg
      rw [map_mul, map_pow, map_X]; exact dvd_mul_right _ _)
    (fun n _ c => by
      obtain ⟨z, hz⟩ := ((hU1.mul hε).pow n).exists_right_inv
      obtain ⟨a, ha⟩ := exists_sub h (c * z)
      refine ⟨a * ε ^ n, ?_⟩
      have h1 : φ (a * ε ^ n) = a * ε ^ n * u ^ n + c := by
        rw [map_mul, map_pow, hφε, show φ a = a + c * z by rw [← ha]; ring]
        linear_combination c * hz
      rw [hDa, map_mul, map_pow, map_X, map_C, h1, subst_mul (hs hU0), subst_pow (hs hU0),
        subst_X (hs hU0), subst_C]
      have h2 := (pow_split hU0 n).mul_left (-C (a * ε ^ n))
      rw [← hu] at h2
      convert h2 using 1
      rw [map_add, map_mul C _ (u ^ n)]
      change _ - C (a * ε ^ n) * _ - _ = _
      ring)
    (y := -D (C ε * X)) (by
      rw [dvd_neg, hDa, map_mul, map_X, map_C, hφε, subst_mul (hs hU0), subst_X (hs hU0), subst_C]
      have h2 := (split hU0).mul_left (-C ε)
      convert h2 using 1
      rw [map_mul]
      change _ - C ε * _ = _
      ring)
  have h0 : constantCoeff θ' = 0 := X_dvd_iff.1 ((dvd_pow_self _ two_ne_zero).trans hθ')
  have h1 : coeff 1 θ' = 0 := X_pow_dvd_iff.1 hθ' 1 (by omega)
  refine ⟨C ε * X + θ', by simp [h0], by simpa [h1] using hε, ?_⟩
  have h2 : D (C ε * X + θ') = 0 := by rw [map_add, hD, add_neg_cancel]
  rw [hDa] at h2
  exact sub_eq_zero.1 h2

/-! ### Step 3: the second equation -/

/-- `θ^φ(X^q) ≡ θ(X)^q` modulo `π`. -/
theorem frob_subst (θ : A⟦X⟧) (n : ℕ) :
    algebraMap O A π ∣ coeff n (subst (X ^ q : A⟦X⟧) (map φ θ) - θ ^ q) := by
  obtain ⟨p, s, hp, hq, hpi⟩ := h.lift.power
  have hq0 : q ≠ 0 := by have := h.lift.two_le; omega
  let κ := Ideal.Quotient.mk (Ideal.span {algebraMap O A π})
  have zero (x : A) : κ x = 0 ↔ algebraMap O A π ∣ x := by
    rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]
  rcases subsingleton_or_nontrivial (A ⧸ Ideal.span {algebraMap O A π}) with _ | _
  · exact (zero _).1 (Subsingleton.elim _ _)
  have : Fact p.Prime := ⟨hp⟩
  have : CharP (A ⧸ Ideal.span {algebraMap O A π}) p :=
    (CharP.charP_iff_prime_eq_zero hp).2 (by
      have h1 := (zero (p : A)).2 (by simpa using map_dvd (algebraMap O A) hpi)
      simpa using h1)
  have hX : constantCoeff (X ^ q : A⟦X⟧) = 0 := by simp [hq0]
  rw [← zero, ← coeff_map, map_sub, map_subst' hX, map_pow, map_pow, map_X]
  have h1 : map κ (map φ θ) = map (iterateFrobenius _ p s) (map κ θ) := by
    ext n
    rw [coeff_map, coeff_map, coeff_map, coeff_map, iterateFrobenius_def, ← hq, ← map_pow,
      ← sub_eq_zero, ← map_sub]
    exact (zero _).2 (h.frob _)
  have h2 := map_iterateFrobenius_expand p hp.ne_zero (map κ θ) s
  rw [map_expand, expand_apply, ← hq] at h2
  rw [h1, h2, sub_self, map_zero]

theorem const_act {f : O⟦X⟧} (hf : IsLift π q f) (a : O) :
    constantCoeff (act h.lift hf a) = 0 := (act_linear h.lift hf a).1

theorem coeff_act {f : O⟦X⟧} (hf : IsLift π q f) (a : O) :
    coeff 1 (act h.lift hf a) = a := (act_linear h.lift hf a).2 ()

/-- **Step 3.** The series `θ` for the uniformisers `π` and `π' = uπ`, where `f ∈ 𝓕_π`, `f' ∈ 𝓕_π'`
and `[a]` belongs to `f`. -/
theorem step_three {u π' : O} (hu : IsUnit u) (hπ' : π' = u * π) (L' : Lift π' q) {f f' : O⟦X⟧}
    (hf : IsLift π q f) (hf' : IsLift π' q f') :
    ∃ θ : A⟦X⟧, constantCoeff θ = 0 ∧ IsUnit (coeff 1 θ) ∧
      map φ θ = subst (map (algebraMap O A) (act h.lift hf u)) θ ∧
      subst θ (map (algebraMap O A) f') =
        subst (map (algebraMap O A) (act h.lift hf π')) θ := by
  obtain ⟨w, hw⟩ := hu.exists_right_inv
  have hq0 : q ≠ 0 := by have := h.lift.two_le; omega
  -- the series `[a]` over `A`
  let br (a : O) : A⟦X⟧ := map (algebraMap O A) (act h.lift hf a)
  have hbr0 (a : O) : constantCoeff (br a) = 0 := const_map (const_act h hf a) _
  have hbr1 (a : O) : coeff 1 (br a) = algebraMap O A a := by
    change coeff 1 (map _ _) = _; rw [coeff_map, coeff_act h hf]
  have hbrm (a b : O) : subst (br b) (br a) = br (a * b) := by
    change _ = map _ (act h.lift hf (a * b))
    rw [act_mul]
    exact (map_subst' (const_act h hf b) _ _).symm
  have hbr1' : br 1 = X := by
    change map _ (act h.lift hf 1) = X; rw [act_one, map_X]
  have hbrφ (a : O) : map φ (br a) = br a := by
    ext n
    change coeff n (map φ (map _ _)) = coeff n (map _ _)
    rw [coeff_map, coeff_map, h.fix]
  have hbrπ : br π = map (algebraMap O A) f := by
    change map _ (act h.lift hf π) = _; rw [act_pi]
  obtain ⟨θ₀, h0, h1, h2⟩ := step_two h (hbr0 u) (by rw [hbr1]; exact hu.map _)
  obtain ⟨ρ, hρ0, hρ1, hρθ, hθρ⟩ := exists_inverse h0 h1
  -- `ρ^φ = [u]⁻¹ ∘ ρ`
  have hρφ : map φ ρ = subst ρ (br w) := by
    have e1 : subst (subst (br u) θ₀) (map φ ρ) = X := by
      rw [← h2, ← map_subst' h0, hρθ, map_X]
    have e2 : subst (subst ρ (br w)) (subst (br u) θ₀) = X := by
      rw [subst_assoc (const_subst hρ0 (hbr0 w)) (hbr0 u), ← subst_assoc hρ0 (hbr0 w), hbrm, hw,
        hbr1', subst_X_right hρ0, hθρ]
    have e3 := congrArg (subst (subst ρ (br w))) e1
    rwa [subst_assoc (const_subst hρ0 (hbr0 w)) (const_subst (hbr0 u) h0), e2, subst_X_left,
      subst_X_right (const_subst hρ0 (hbr0 w))] at e3
  -- `g = θ₀ ∘ [π'] ∘ θ₀⁻¹` has coefficients in `O`
  set g := subst ρ (subst (br π') θ₀) with hg
  have hg0 : constantCoeff g = 0 := const_subst hρ0 (const_subst (hbr0 _) h0)
  have hgφ : map φ g = g := by
    rw [hg, map_subst' hρ0, map_subst' (hbr0 _), hbrφ, h2, hρφ,
      subst_assoc (const_subst hρ0 (hbr0 w)) (hbr0 π'), subst_assoc
      (const_subst (const_subst hρ0 (hbr0 w)) (hbr0 π')) (hbr0 u),
      ← subst_assoc hρ0 (hbr0 w), ← subst_assoc hρ0 (const_subst (hbr0 w) (hbr0 π')), hbrm, hbrm]
    rw [show u * (π' * w) = π' by linear_combination π' * hw, subst_assoc hρ0 (hbr0 π')]
  choose c hc using fun n => mem_of_fix h (a := coeff n g) (by rw [← coeff_map, hgφ])
  let g₀ : O⟦X⟧ := PowerSeries.mk c
  have hg₀ : map (algebraMap O A) g₀ = g := by
    ext n; rw [coeff_map, coeff_mk, hc]
  -- `g = θ₀^φ ∘ f ∘ θ₀⁻¹ ≡ X^q`
  have hgq (n : ℕ) : algebraMap O A π ∣ coeff n (g - X ^ q) := by
    have e1 : g = subst ρ (subst (map (algebraMap O A) f) (map φ θ₀)) := by
      rw [h2, ← hbrπ, subst_assoc (hbr0 π) (hbr0 u), hbrm, ← hπ']
    have e2 : (X ^ q : A⟦X⟧) = subst ρ (θ₀ ^ q) := by
      rw [subst_pow (hs hρ0), hθρ]
    let κ := Ideal.Quotient.mk (Ideal.span {algebraMap O A π})
    have zero (x : A) : κ x = 0 ↔ algebraMap O A π ∣ x := by
      rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]
    have hf0 : constantCoeff (map (algebraMap O A) f) = 0 := by rw [← hbrπ]; exact hbr0 π
    have hX : constantCoeff (X ^ q : A⟦X⟧) = 0 := by simp [hq0]
    have e3 : map κ (map (algebraMap O A) f) = map κ (X ^ q : A⟦X⟧) := by
      ext n
      rw [coeff_map, coeff_map, coeff_map, ← sub_eq_zero, ← map_sub, zero]
      have := map_dvd (algebraMap O A) (hf.frob n)
      rw [map_sub, map_sub] at this
      convert this using 2
      rw [coeff_X_pow, coeff_X_pow]; split_ifs <;> simp
    have e4 : map κ (subst (X ^ q : A⟦X⟧) (map φ θ₀)) = map κ (θ₀ ^ q) := by
      ext n
      rw [coeff_map, coeff_map, ← sub_eq_zero, ← map_sub, zero, ← map_sub]
      exact frob_subst h θ₀ n
    rw [← zero, ← coeff_map, map_sub, e1, e2, map_subst' hρ0, map_subst' hρ0, map_subst' hf0, e3,
      ← map_subst' hX, e4, sub_self, map_zero]
  have hgL : IsLift π' q g₀ := by
    refine ⟨h.inj ?_, h.inj ?_, fun n => ?_⟩
    · rw [← coeff_map, hg₀, map_zero, coeff_zero_eq_constantCoeff_apply, hg0]
    · rw [← coeff_map, hg₀, hg, coeff_one_subst hρ0 (const_subst (hbr0 _) h0),
        coeff_one_subst (hbr0 _) h0, hbr1]
      have e1 := coeff_one_subst h0 hρ0
      rw [hρθ, coeff_one_X] at e1
      linear_combination -algebraMap O A π' * e1
    · have e1 : π ∣ coeff n (g₀ - X ^ q) := h.dvd _ (by
        rw [← coeff_map, map_sub, hg₀, map_pow, map_X]; exact hgq n)
      rw [hπ']
      exact (Units.mul_left_dvd (u := hu.unit)).2 e1
  -- `ψ` with `f' ∘ ψ = ψ ∘ g`
  obtain ⟨ψ, ⟨hψl, hψ⟩, -⟩ := existsUnique (σ := Unit) L' hf' hgL fun _ => 1
  have hψ' : subst (ψ : O⟦X⟧) f' = subst g₀ (ψ : O⟦X⟧) := by
    refine hψ.trans ?_
    rw [PowerSeries.subst]; congr 1; funext i
    exact congrFun (MvPowerSeries.subst_self (σ := Unit) (R := O)) g₀
  let ψA : A⟦X⟧ := map (algebraMap O A) (ψ : O⟦X⟧)
  have hψ0 : constantCoeff (ψ : O⟦X⟧) = 0 := hψl.1
  have hψA0 : constantCoeff ψA = 0 := const_map hψ0 _
  have hψA1 : coeff 1 ψA = 1 := by
    change coeff 1 (map _ _) = _
    rw [coeff_map, show coeff 1 (ψ : O⟦X⟧) = 1 from hψl.2 (), map_one]
  have hg₀0 : constantCoeff g₀ = 0 := (coeff_zero_eq_constantCoeff_apply _).symm.trans hgL.zero
  have hψφ : map φ ψA = ψA := by
    ext n
    change coeff n (map φ (map _ _)) = coeff n (map _ _)
    rw [coeff_map, coeff_map, h.fix]
  refine ⟨subst θ₀ ψA, const_subst h0 hψA0, ?_, ?_, ?_⟩
  · rw [coeff_one_subst h0 hψA0, hψA1, one_mul]; exact h1
  · rw [map_subst' h0, hψφ, h2]; exact (subst_assoc (hbr0 u) h0).symm
  · have e1 : subst ψA (map (algebraMap O A) f') = subst g ψA := by
      rw [← hg₀]
      refine (map_subst' hψ0 _ _).symm.trans ?_
      rw [hψ', map_subst' hg₀0]
    rw [← subst_assoc h0 hψA0, e1, subst_assoc h0 hg0]
    have e2 : subst θ₀ g = subst (br π') θ₀ := by
      rw [hg, subst_assoc h0 hρ0, hρθ, subst_X_left]
    rw [e2]; exact (subst_assoc (hbr0 π') h0).symm

end Series

/-! ### Completions -/

section Completion

open Arche.Lessons.LocalFields.Basic

/-- `(M, w')` is the **completion** of the field `(F, w)`: complete, with `F` as a dense subfield. -/
structure IsCompl {F M : Type*} [Field F] [Field M] (w : AddValuation F (WithTop ℤ))
    (w' : AddValuation M (WithTop ℤ)) (i : F →+* M) : Prop where
  val : ∀ x, w' (i x) = w x
  complete : ∀ x : ℕ → M, ToInf (fun n => w' (x (n + 1) - x n)) → ∃ y, Conv w' x y
  dense : ∀ (x : M) (m : ℤ), ∃ a, (m : WithTop ℤ) ≤ w' (x - i a)

theorem exists_completion {F : Type u} [Field F] (w : AddValuation F (WithTop ℤ))
    (hw : ∃ x, w x = ((1 : ℤ) : WithTop ℤ)) :
    ∃ (M : Type u) (_ : Field M) (w' : AddValuation M (WithTop ℤ)) (i : F →+* M),
      IsCompl w w' i := by
  let _ : Valued F (Multiplicative (WithTop ℤ)ᵒᵈ) := Valued.mk' (AddValuation.toValuation w)
  let w' : AddValuation (UniformSpace.Completion F) (WithTop ℤ) :=
    AddValuation.ofValuation (Valued.v (R := UniformSpace.Completion F))
  let i : F →+* UniformSpace.Completion F := UniformSpace.Completion.coeRingHom
  have hval (x : F) : w' (i x) = w x :=
    congrArg (fun a => OrderDual.ofDual (Multiplicative.toAdd a)) (Valued.valuedCompletion_apply x)
  have hball (x : UniformSpace.Completion F) (m : ℤ) :
      {y | (m : WithTop ℤ) ≤ w' (y - x)} ∈ nhds x := by
    obtain ⟨π, hπ⟩ := hw
    have hπ' : IsUnif w π := hπ
    have h1 : i (π ^ (m - 1)) ≠ 0 := (map_ne_zero i).2 (zpow_ne_zero _ hπ'.ne_zero)
    refine Valued.mem_nhds.2 ⟨Units.mk0 (Valued.v.restrict (i (π ^ (m - 1)))) (by
      rw [Valuation.ne_zero_iff]; exact h1), fun y hy => ?_⟩
    have h2 : w' (i (π ^ (m - 1))) < w' (y - x) := Valued.v.restrict_lt_iff.1 hy
    rw [hval, hπ'.val_zpow] at h2
    change (m : WithTop ℤ) ≤ w' (y - x)
    induction h3 : w' (y - x) using WithTop.recTopCoe with
    | top => exact le_top
    | coe a =>
      rw [h3] at h2
      exact WithTop.coe_le_coe.2 (by have := WithTop.coe_lt_coe.1 h2; omega)
  refine ⟨_, inferInstance, w', i, hval, fun x hx => ?_, fun x m => ?_⟩
  · have hc : CauchySeq x := by
      refine Valued.cauchy_iff.2 ⟨inferInstance, fun γ => ?_⟩
      obtain ⟨m, hm⟩ : ∃ m : ℤ, ∀ y, (m : WithTop ℤ) ≤ w' y →
          Valued.v.restrict y < γ.val := by
        have h0 : MonoidWithZeroHom.ValueGroup₀.embedding γ.val ≠ 0 := by simp
        obtain ⟨m, hm⟩ := WithTop.ne_top_iff_exists.1
          (show OrderDual.ofDual (Multiplicative.toAdd
            (MonoidWithZeroHom.ValueGroup₀.embedding γ.val)) ≠ ⊤ from h0)
        refine ⟨m + 1, fun y hy => (Valuation.restrict_lt_iff_lt_embedding _).2 ?_⟩
        have h1 : (m : WithTop ℤ) < w' y :=
          lt_of_lt_of_le (WithTop.coe_lt_coe.2 (lt_add_one m)) hy
        rw [hm] at h1
        exact h1
      obtain ⟨N, hN⟩ := hx m
      refine ⟨x '' Set.Ici N, Filter.image_mem_map (Filter.Ici_mem_atTop N), ?_⟩
      rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩
      have h1 := w'.map_le_sub (le_val_sub (v := w') hN hb) (le_val_sub (v := w') hN ha)
      rw [sub_sub_sub_cancel_right] at h1
      exact hm _ h1
    obtain ⟨y, hy⟩ := cauchySeq_tendsto_of_complete hc
    refine ⟨y, conv_iff_sub.2 fun m => ?_⟩
    obtain ⟨N, hN⟩ := Filter.mem_atTop_sets.1 (Filter.tendsto_def.1 hy _ (hball y m))
    exact ⟨N, hN⟩
  · obtain ⟨_, ⟨a, rfl⟩, h1⟩ :=
      UniformSpace.Completion.denseRange_coe.inter_nhds_nonempty (hball x m)
    refine ⟨a, ?_⟩
    have h2 : (m : WithTop ℤ) ≤ w' (i a - x) := h1
    rwa [AddValuation.map_sub_swap] at h2

variable {F M N : Type*} [Field F] [Field M] [Field N] {w : AddValuation F (WithTop ℤ)}
  {w' : AddValuation M (WithTop ℤ)} {i : F →+* M} (h : IsCompl w w' i)
include h

/-- A homomorphism of `F` to a complete field that multiplies the values by `e` extends to the
completion. -/
theorem IsCompl.extend {u : AddValuation N (WithTop ℤ)}
    (hu : ∀ x : ℕ → N, ToInf (fun n => u (x (n + 1) - x n)) → ∃ y, Conv u x y)
    (g : F →+* N) {e : ℕ} (he : 0 < e) (hg : ∀ x, u (g x) = e • w x) :
    ∃ g' : M →+* N, (∀ a, g' (i a) = g a) ∧ ∀ x, u (g' x) = e • w' x := by
  have hmul {a : WithTop ℤ} {m : ℤ} (hm : 0 ≤ m) (ha : (m : WithTop ℤ) ≤ a) :
      (m : WithTop ℤ) ≤ e • a := by
    induction a using WithTop.recTopCoe with
    | top =>
      obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero he.ne'
      rw [succ_nsmul, WithTop.add_top]; exact le_top
    | coe a =>
      rw [← WithTop.coe_nsmul]
      have h1 := WithTop.coe_le_coe.1 ha
      refine WithTop.coe_le_coe.2 ?_
      rw [nsmul_eq_mul]
      have h2 : (1 : ℤ) ≤ e := by exact_mod_cast he
      nlinarith
  have hinf {a : ℕ → WithTop ℤ} (ha : ToInf a) : ToInf fun n => e • a n := fun m => by
    obtain ⟨N, hN⟩ := ha (max m 0)
    exact ⟨N, fun n hn => (WithTop.coe_le_coe.2 (le_max_left m 0)).trans
      (hmul (le_max_right _ _) (hN n hn))⟩
  -- the images of a sequence with the limit `x`
  have hseq {a : ℕ → F} {x : M} (ha : Conv w' (fun n => i (a n)) x) :
      ToInf fun n => u (g (a (n + 1)) - g (a n)) := by
    have h1 : ToInf fun n => w (a (n + 1) - a n) := fun m => by
      obtain ⟨N, hN⟩ := ha m
      refine ⟨N, fun n hn => ?_⟩
      have h2 := w'.map_le_sub (hN n hn) (hN (n + 1) (by omega))
      rwa [sub_sub_sub_cancel_left, ← map_sub, h.val] at h2
    refine (hinf h1).mono fun n => ?_
    rw [← map_sub, hg]
  have happ (x : M) : ∃ a : ℕ → F, Conv w' (fun n => i (a n)) x := by
    choose a ha using fun n : ℕ => h.dense x n
    exact ⟨a, toInf_of_le ha⟩
  choose a ha using happ
  choose G hG using fun x => hu (fun n => g (a x n)) (hseq (ha x))
  have key {b : ℕ → F} {x : M} (hb : Conv w' (fun n => i (b n)) x) :
      Conv u (fun n => g (b n)) (G x) := by
    have h1 := (ha x).sub hb
    rw [sub_self] at h1
    have h2 : ToInf fun n => u (g (a x n) - g (b n)) := by
      refine (hinf (conv_iff_sub.1 h1)).mono fun n => ?_
      rw [← map_sub g, hg, sub_zero, ← map_sub, h.val]
    have h3 : Conv u (fun n => g (a x n) - g (b n)) 0 := conv_iff_sub.2 (by simpa using h2)
    simpa using (hG x).sub h3
  let g' : M →+* N :=
    { toFun := G
      map_one' := (key (b := fun _ => 1) (by simpa using conv_const (1 : M))).unique
        (by simpa using conv_const (1 : N))
      map_zero' := (key (b := fun _ => 0) (by simpa using conv_const (0 : M))).unique
        (by simpa using conv_const (0 : N))
      map_add' := fun x y => (key (b := fun n => a x n + a y n)
        (by simpa using (ha x).add (ha y))).unique (by simpa using (hG x).add (hG y))
      map_mul' := fun x y => (key (b := fun n => a x n * a y n)
        (by simpa using (ha x).mul (ha y))).unique (by simpa using (hG x).mul (hG y)) }
  refine ⟨g', fun b => (key (b := fun _ => b) (conv_const _)).unique (conv_const _), fun x => ?_⟩
  by_cases hx : x = 0
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero he.ne'
    rw [hx, map_zero, AddValuation.map_zero, AddValuation.map_zero, succ_nsmul, WithTop.add_top]
  · obtain ⟨N₁, h1⟩ := (ha x).eventually_val_eq hx
    obtain ⟨N₂, h2⟩ := (hG x).eventually_val_eq ((map_ne_zero g').2 hx)
    have h3 := h1 _ (le_max_left N₁ N₂)
    have h4 := h2 _ (le_max_right N₁ N₂)
    change u (G x) = _
    rw [← h4, hg, ← h3, h.val]

/-- Two such homomorphisms that agree on `F` are equal. -/
theorem IsCompl.ext {u : AddValuation N (WithTop ℤ)} {g g' : M →+* N} {e : ℕ} (he : 0 < e)
    (hg : ∀ x, u (g x) = e • w' x) (hg' : ∀ x, u (g' x) = e • w' x)
    (hgg : ∀ a, g (i a) = g' (i a)) : g = g' := by
  refine RingHom.ext fun x => sub_eq_zero.1 (eq_zero_of_forall u fun m => ?_)
  obtain ⟨a, ha⟩ := h.dense x (max m 0)
  have hmul {a : WithTop ℤ} (ha : ((max m 0 : ℤ) : WithTop ℤ) ≤ a) : (m : WithTop ℤ) ≤ e • a := by
    induction a using WithTop.recTopCoe with
    | top =>
      obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero he.ne'
      rw [succ_nsmul, WithTop.add_top]; exact le_top
    | coe a =>
      rw [← WithTop.coe_nsmul]
      have h1 := WithTop.coe_le_coe.1 ha
      refine WithTop.coe_le_coe.2 ?_
      rw [nsmul_eq_mul]
      have h2 : (1 : ℤ) ≤ e := by exact_mod_cast he
      have h3 := le_max_left m 0
      have h4 := le_max_right m 0
      nlinarith
  have h1 := hmul ha
  have h2 := h1
  rw [← hg] at h1
  rw [← hg'] at h2
  have h3 := u.map_le_sub h1 h2
  rwa [map_sub g, map_sub g', hgg, sub_sub_sub_cancel_right] at h3

end Completion

/-! ### The integers of the completion of `K^ur` -/

section Integers

open Arche.Lessons.LocalFields.Basic Arche.Lessons.LocalFields.Extension
  Arche.Lessons.LocalFields.ExtensionClosure Arche.Lessons.LocalFields.Unramified
  Arche.Lessons.LocalFields.Hensel Module IntermediateField Shared Shared.IsUr FrobeniusLifts
  ReciprocityHomomorphism

theorem scale_injective {e : ℕ} (he : 0 < e) : Function.Injective (scale e) := fun _ _ h =>
  le_antisymm ((scale_le_scale he).1 h.le) ((scale_le_scale he).1 h.ge)

variable {K : Type*} [Field K] {v : AddValuation K (WithTop ℤ)}

/-- On `L^ur` the valuation `e w` has integers as values, where `e` is the ramification index of
`L / K`. -/
theorem exists_intVal {L E : Type*} [Field L] [Algebra K L] [FiniteDimensional K L] [IsGalois K L]
    [Field E] [Algebra K E] [Algebra L E] [IsScalarTower K L E] [Algebra.IsAlgebraic K E]
    (hE : IsUr v L E) (hv : IsLocalField v) :
    ∃ w : AddValuation E (WithTop ℤ), ∀ x, closureVal E hv x = scale (ramIdx L hv) (w x) := by
  have h1 (x : E) : ∃ a, closureVal E hv x = scale (ramIdx L hv) a := by
    obtain ⟨m, hm, hfm, hx⟩ := hE.exists_layer hv (resDeg_pos (L := L) hv) x
    have := finite_layer hE hv hm
    have h2 := closureVal_coe hv (layer K L E v m) ⟨x, hx⟩
    rw [(layer_deg hE hv hm hfm).2] at h2
    exact ⟨_, h2⟩
  choose a ha using h1
  have he := ramIdx_pos (L := L) hv
  refine ⟨AddValuation.of a ?_ ?_ (fun x y => ?_) fun x y => ?_, ha⟩
  · apply scale_injective he
    rw [← ha, AddValuation.map_zero]; rfl
  · apply scale_injective he
    rw [← ha, AddValuation.map_one, scale_zero]
  · have h3 := (closureVal E hv).map_add x y
    rcases le_total (a x) (a y) with h | h
    · rw [min_eq_left h, ← scale_le_scale he, ← ha, ← ha]
      have h4 := (scale_le_scale he).2 h
      rw [← ha, ← ha] at h4
      rwa [min_eq_left h4] at h3
    · rw [min_eq_right h, ← scale_le_scale he, ← ha, ← ha]
      have h4 := (scale_le_scale he).2 h
      rw [← ha, ← ha] at h4
      rwa [min_eq_right h4] at h3
  · apply scale_injective he
    rw [← ha, AddValuation.map_mul, scale_add, ha, ha]

theorem ncard_pow_eq {k : Type*} [Field k] {Q : ℕ} (hQ : 1 < Q) :
    {x : k | x ^ Q = x}.Finite ∧ {x : k | x ^ Q = x}.ncard ≤ Q := by
  classical
  have h0 : (Polynomial.X ^ Q - Polynomial.X : Polynomial k) ≠ 0 :=
    Polynomial.X_pow_sub_X_ne_zero hQ
  have h1 : {x : k | x ^ Q = x} = ((Polynomial.X ^ Q - Polynomial.X : Polynomial k).roots.toFinset :
      Set k) := by
    ext x; simp [Polynomial.mem_roots h0, sub_eq_zero]
  rw [h1]
  refine ⟨Finset.finite_toSet _, ?_⟩
  rw [Set.ncard_coe_finset]
  refine (Multiset.toFinset_card_le _).trans ((Polynomial.card_roots' _).trans ?_)
  rw [Polynomial.natDegree_X_pow_sub_X hQ]

/-- A field is algebraically closed if it is a union of finite fields with `q^n` elements, one for
each `n ≥ 1`. -/
theorem exists_root_of {k : Type*} [Field k] {p s : ℕ} (hp : p.Prime) (hs : 1 < p ^ s)
    (hpk : (p : k) = 0) (h1 : ∀ x : k, ∃ n, 0 < n ∧ x ^ ((p ^ s) ^ n) = x)
    (h2 : ∀ n, 0 < n → (p ^ s) ^ n ≤ {x : k | x ^ ((p ^ s) ^ n) = x}.ncard)
    (P : Polynomial k) (hP : P.degree ≠ 0) : ∃ x, P.IsRoot x := by
  have : Fact p.Prime := ⟨hp⟩
  have : CharP k p := (CharP.charP_iff_prime_eq_zero hp).2 hpk
  let _ : Algebra (ZMod p) k := ZMod.algebra k p
  have halg : Algebra.IsAlgebraic (ZMod p) k := ⟨fun x => by
    obtain ⟨n, hn, hx⟩ := h1 x
    exact ⟨Polynomial.X ^ ((p ^ s) ^ n) - Polynomial.X,
      Polynomial.X_pow_sub_X_ne_zero (Nat.one_lt_pow hn.ne' hs), by simp [hx]⟩⟩
  have halg' : Algebra.IsAlgebraic (ZMod p) (AlgebraicClosure k) :=
    Algebra.IsAlgebraic.trans (ZMod p) k _
  obtain ⟨α, hα⟩ := IsAlgClosed.exists_aeval_eq_zero (AlgebraicClosure k) P hP
  -- `α` is in a finite field
  have hfin : FiniteDimensional (ZMod p) (ZMod p)⟮α⟯ :=
    adjoin.finiteDimensional (Algebra.IsIntegral.isIntegral α)
  have hfin' : Finite (ZMod p)⟮α⟯ := Module.finite_of_finite (ZMod p)
  let _ := Fintype.ofFinite (ZMod p)⟮α⟯
  set m := finrank (ZMod p) (ZMod p)⟮α⟯
  have hm : 0 < m := finrank_pos
  have hcard : Fintype.card (ZMod p)⟮α⟯ = p ^ m := by
    rw [Module.card_eq_pow_finrank (K := ZMod p), ZMod.card]
  have hαm : α ^ ((p ^ s) ^ m) = α := by
    have h3 := FiniteField.pow_card_pow s (AdjoinSimple.gen (ZMod p) α)
    rw [hcard, ← pow_mul, mul_comm, pow_mul] at h3
    exact congrArg Subtype.val h3
  -- all solutions of `x^(q^m) = x` are in `k`
  have hQ : 1 < (p ^ s) ^ m := Nat.one_lt_pow hm.ne' hs
  obtain ⟨hT, hTc⟩ := ncard_pow_eq (k := AlgebraicClosure k) hQ
  have h4 : algebraMap k (AlgebraicClosure k) '' {x | x ^ ((p ^ s) ^ m) = x} =
      {x | x ^ ((p ^ s) ^ m) = x} := by
    refine Set.eq_of_subset_of_ncard_le ?_ ?_ hT
    · rintro _ ⟨x, hx, rfl⟩
      exact (map_pow _ _ _).symm.trans (congrArg _ hx)
    · rw [Set.ncard_image_of_injective _ (algebraMap k (AlgebraicClosure k)).injective]
      exact hTc.trans (h2 m hm)
  have h5 : α ∈ algebraMap k (AlgebraicClosure k) '' {x | x ^ ((p ^ s) ^ m) = x} := h4 ▸ hαm
  obtain ⟨x, -, rfl⟩ := h5
  refine ⟨x, (algebraMap k (AlgebraicClosure k)).injective ?_⟩
  rw [map_zero, ← hα, Polynomial.aeval_algebraMap_apply]; simp

/-- Divisibility by powers of a uniformiser. -/
theorem pow_dvd_iff {F : Type*} [Field F] {w : AddValuation F (WithTop ℤ)} {π : 𝒪 w}
    (hπ : IsUnif w (π : F)) {n : ℕ} {x : 𝒪 w} :
    π ^ n ∣ x ↔ ((n : ℤ) : WithTop ℤ) ≤ w (x : F) := by
  rw [← hπ.mem_𝔭_pow, hπ.𝔭_pow_eq_span, Ideal.mem_span_singleton]

theorem dvd_iff_red {F : Type*} [Field F] {w : AddValuation F (WithTop ℤ)} {π : 𝒪 w}
    (hπ : IsUnif w (π : F)) {x : 𝒪 w} : π ∣ x ↔ red w x = 0 := by
  rw [red_eq_zero, mem_𝔭]
  have := pow_dvd_iff hπ (n := 1) (x := x)
  rwa [pow_one] at this

/-- Completeness of the integers. -/
theorem exists_lim {F : Type*} [Field F] {w : AddValuation F (WithTop ℤ)} {π : 𝒪 w}
    (hπ : IsUnif w (π : F))
    (hc : ∀ x : ℕ → F, ToInf (fun n => w (x (n + 1) - x n)) → ∃ y, Conv w x y)
    (s : ℕ → 𝒪 w) (hs : ∀ n, π ^ n ∣ s (n + 1) - s n) : ∃ y, ∀ n, π ^ n ∣ y - s n := by
  have h1 (n : ℕ) : ((n : ℤ) : WithTop ℤ) ≤ w ((s (n + 1) : F) - s n) := (pow_dvd_iff hπ).1 (hs n)
  obtain ⟨y, hy⟩ := hc (fun n => (s n : F)) (toInf_of_le h1)
  exact ⟨⟨y, hy.nonneg fun n => (s n).2⟩, fun n => (pow_dvd_iff hπ).2 (hy.le_val_sub fun k hk =>
    le_trans (WithTop.coe_le_coe.2 (by omega)) (h1 k))⟩

variable {E : Type*} [Field E] [Algebra K E] [Algebra.IsAlgebraic K E] (hE : IsUr v K E)
  (hv : IsLocalField v)

theorem ramIdx_self (hv : IsLocalField v) : ramIdx K hv = 1 :=
  Nat.eq_one_of_mul_eq_one_right (by rw [← finrank_eq K hv, finrank_self])

theorem resDeg_self (hv : IsLocalField v) : resDeg K hv = 1 :=
  Nat.eq_one_of_mul_eq_one_left (by rw [← finrank_eq K hv, finrank_self])

/-- `w` is the valuation of `K^ur` that extends `v`, with integral values. -/
def IsExt (hv : IsLocalField v) (w : AddValuation E (WithTop ℤ)) : Prop :=
  ∀ x, closureVal E hv x = scale 1 (w x)

variable {hv} {w : AddValuation E (WithTop ℤ)} (hw : IsExt hv w)
variable {M : Type*} [Field M] {w' : AddValuation M (WithTop ℤ)} {i : E →+* M}
  (hM : IsCompl w w' i)

include hw in
theorem IsExt.map_base (c : K) : w (algebraMap K E c) = v c := by
  apply scale_injective one_pos
  rw [← hw, closureVal_algebraMap]
  simp [scale]

include hw in
theorem IsExt.val_coe (N : IntermediateField K E) [FiniteDimensional K N] (hN : ramIdx N hv = 1)
    (x : N) : w (x : E) = extVal N hv x := by
  apply scale_injective one_pos
  rw [← hw, closureVal_coe hv N, hN]

/-- The map `𝒪_K → 𝒪` to the integers of the completion. -/
def intMap : 𝒪 v →+* 𝒪 w' :=
  ((i.comp (algebraMap K E)).comp (𝒪 v).subtype).codRestrict _ fun c => by
    change 0 ≤ w' (i (algebraMap K E c))
    rw [hM.val, hw.map_base]; exact c.2

theorem coe_intMap (c : 𝒪 v) :
    (intMap hw hM c : M) = i (algebraMap K E c) := rfl

theorem val_intMap (c : 𝒪 v) : w' (intMap hw hM c : M) = v (c : K) := by
  rw [coe_intMap, hM.val, hw.map_base]

/-- A homomorphism that preserves the values acts on the integers. -/
def intEnd (Φ : M →+* M) (hΦ : ∀ x, w' (Φ x) = w' x) : 𝒪 w' →+* 𝒪 w' :=
  (Φ.comp (𝒪 w').subtype).codRestrict _ fun c => by
    change 0 ≤ w' (Φ c); rw [hΦ]; exact c.2

theorem coe_intEnd (Φ : M →+* M) (hΦ : ∀ x, w' (Φ x) = w' x) (c : 𝒪 w') :
    (intEnd Φ hΦ c : M) = Φ c := rfl

include hE hw in
/-- Every integer of `K^ur` is congruent to an element `t` with `t^(q^n) = t` for some `n`. -/
theorem exists_teich {a : E} (ha : 0 ≤ w a) :
    ∃ n, 0 < n ∧ ∃ t ∈ fixSet E v n, ((1 : ℤ) : WithTop ℤ) ≤ w (a - t) := by
  obtain ⟨m, hm, hfm, hx⟩ := hE.exists_layer hv (resDeg_pos (L := K) hv) a
  have := finite_layer hE hv hm
  obtain ⟨h1, h2⟩ := layer_deg hE hv hm hfm
  rw [ramIdx_self] at h2
  have h3 := hw.val_coe (layer K K E v m) h2
  obtain ⟨b, ⟨hb, hbm⟩, -⟩ := existsUnique_teich (isLocalField_ext (L := layer K K E v m) hv)
    ⟨⟨a, hx⟩, by change 0 ≤ extVal (layer K K E v m) hv ⟨a, hx⟩; rw [← h3]; exact ha⟩
  rw [mem_teich, resCard_ext, h1] at hb
  refine ⟨m, hm, b, congrArg Subtype.val hb, ?_⟩
  rw [w.map_sub_swap]
  have h4 := h3 (b - ⟨a, hx⟩)
  exact h4 ▸ hbm

include hE hw in
/-- Different elements `t` with `t^(q^n) = t` are not congruent. -/
theorem teich_unique {n : ℕ} (hn : 0 < n) {t t' : E} (ht : t ∈ fixSet E v n)
    (ht' : t' ∈ fixSet E v n) (h : ((1 : ℤ) : WithTop ℤ) ≤ w (t - t')) : t = t' := by
  have := finite_unramExt hE.full hv hn
  obtain ⟨h1, h2⟩ := unramified_unramExt hE.full hv hn
  have h3 := hw.val_coe (unramExt E v n) h2
  have h5 {t : E} (ht : t ∈ fixSet E v n) : (⟨t, subset_adjoin K _ ht⟩ : unramExt E v n) ∈
      teich (extVal (unramExt E v n) hv) := by
    rw [mem_teich, resCard_ext, h1]; exact Subtype.ext ht
  have hN := isLocalField_ext (L := unramExt E v n) hv
  let x : 𝒪 (extVal (unramExt E v n) hv) := ⟨_, teich_subset hN (h5 ht)⟩
  let x' : 𝒪 (extVal (unramExt E v n) hv) := ⟨_, teich_subset hN (h5 ht')⟩
  have e : x = x' := (existsUnique_teich hN x).unique
    ⟨h5 ht, by rw [sub_self]; exact Ideal.zero_mem _⟩ ⟨h5 ht', by
      have h7 := h3 (⟨t', subset_adjoin K _ ht'⟩ - ⟨t, subset_adjoin K _ ht⟩)
      rw [w.map_sub_swap] at h
      exact le_of_le_of_eq h h7⟩
  exact congrArg (fun y : 𝒪 (extVal (unramExt E v n) hv) => ((y : unramExt E v n) : E)) e

/-- The objects of the statement exist for every `E = K^ur`: the valuation `w`, a completion
`(M, w')`, and the extension `Φ` of the Frobenius automorphism to `M`. -/
theorem exists_data {E : Type u} [Field E] [Algebra K E] [Algebra.IsAlgebraic K E]
    (hE : IsUr v K E) (hv : IsLocalField v) (φ : E ≃ₐ[K] E) :
    ∃ (w : AddValuation E (WithTop ℤ)) (_ : IsExt hv w) (M : Type u) (_ : Field M)
      (w' : AddValuation M (WithTop ℤ)) (i : E →+* M) (_ : IsCompl w w' i) (Φ : M →+* M),
      (∀ a, Φ (i a) = i (φ a)) ∧ ∀ x, w' (Φ x) = w' x := by
  obtain ⟨w, hw⟩ := exists_intVal hE hv
  rw [ramIdx_self] at hw
  have hw' : IsExt hv w := hw
  obtain ⟨π, hπ⟩ := hv.exists_unif
  obtain ⟨M, _, w', i, hM⟩ := exists_completion w ⟨algebraMap K E π, (hw'.map_base π).trans hπ⟩
  obtain ⟨Φ, h1, h2⟩ := hM.extend hM.complete (i.comp (φ : E →+* E)) one_pos (fun x => by
    rw [one_smul, RingHom.comp_apply, hM.val]
    apply scale_injective one_pos
    rw [← hw', ← hw']; exact w_map hv φ x)
  exact ⟨w, hw', M, _, w', i, hM, Φ, h1, fun x => by rw [h2, one_smul]⟩

/-! ### The residue field -/

include hE hw hM

/-- Every class of the residue field of the completion is that of a `t` with `t^(q^n) = t`. -/
theorem approx (y : 𝒪 w') : ∃ n, 0 < n ∧ ∃ t ∈ fixSet E v n, ∃ ht : 0 ≤ w' (i t),
    red w' y = red w' ⟨i t, ht⟩ := by
  obtain ⟨a, ha⟩ := hM.dense (y : M) 1
  have ha0 : 0 ≤ w a := by
    rw [← hM.val]
    have := w'.map_le_sub y.2 ((pos_of_one_le ha).le)
    rwa [sub_sub_cancel] at this
  obtain ⟨n, hn, t, ht, hat⟩ := exists_teich hE hw ha0
  rw [← hM.val, map_sub] at hat
  have h1 := w'.map_le_add ha hat
  rw [sub_add_sub_cancel] at h1
  have h2 : 0 ≤ w' (i t) := by
    have := w'.map_le_sub y.2 ((pos_of_one_le h1).le)
    rwa [sub_sub_cancel] at this
  exact ⟨n, hn, t, ht, h2, (red_eq w').2 h1⟩

theorem fixSet_nonneg {n : ℕ} (hn : 0 < n) {t : E} (ht : t ∈ fixSet E v n) : 0 ≤ w' (i t) := by
  rw [hM.val]
  rcases (mem_fixSet_iff hv).1 ht with rfl | h1
  · rw [w.map_zero]; exact le_top
  · exact (val_eq_zero_of_pow (v := w)
      (Nat.sub_pos_of_lt (one_lt_pow_resCard hv hn)).ne' h1).ge

/-- **The residue field is algebraically closed.** -/
theorem residue_closed (P : Polynomial (Res w')) (hP : P.degree ≠ 0) : ∃ x, P.IsRoot x := by
  obtain ⟨s, hs, hq⟩ := exists_resCard_eq_pow hv
  have hpk : ((resChar v : ℕ) : Res w') = 0 := by
    have h1 : red v (resChar v : 𝒪 v) = 0 := by
      rw [map_natCast]; exact CharP.cast_eq_zero (R := Res v) (p := ringChar (Res v))
    have h2 : red w' (intMap hw hM (resChar v : 𝒪 v)) = 0 := by
      rw [red_eq_zero, mem_𝔭] at h1 ⊢
      rw [val_intMap]; exact h1
    simpa using h2
  refine exists_root_of hv.prime_resChar (s := s) (hq ▸ hv.one_lt_resCard) hpk (fun x => ?_)
    (fun n hn => ?_) P hP
  · obtain ⟨y, rfl⟩ := red_surjective w' x
    obtain ⟨n, hn, t, ht, h0, hyt⟩ := approx hE hw hM y
    refine ⟨n, hn, ?_⟩
    rw [hyt, ← map_pow, ← hq]
    refine congrArg _ (Subtype.ext ?_)
    rw [Subring.coe_pow, ← map_pow]
    exact congrArg i ht
  · rw [← hq]
    have hfin := (ncard_pow_eq (k := Res w') (one_lt_pow_resCard hv hn)).1
    refine (hE.full n hn).symm.le.trans ?_
    refine Set.ncard_le_ncard_of_injOn (fun t => if h : 0 ≤ w' (i t) then red w' ⟨i t, h⟩ else 0)
      (fun t ht => ?_) (fun t ht t' ht' htt => ?_) hfin
    · have h0 := fixSet_nonneg hE hw hM hn ht
      change (if h : 0 ≤ w' (i t) then red w' ⟨i t, h⟩ else 0) ^ _ = dite _ _ _
      rw [dite_eq_left h0, ← map_pow]
      refine congrArg _ (Subtype.ext ?_)
      rw [Subring.coe_pow, ← map_pow]
      exact congrArg i ht
    · change dite _ _ _ = dite _ _ _ at htt
      rw [dite_eq_left (fixSet_nonneg hE hw hM hn ht), dite_eq_left (fixSet_nonneg hE hw hM hn ht'),
        red_eq] at htt
      refine teich_unique hE hw hn ht ht' ?_
      rw [← hM.val, map_sub]; exact htt

variable {π : 𝒪 v} (hπ : IsUnif v (π : K)) {φ : E ≃ₐ[K] E} (hφ : IsFrob v φ 1)
  {Φ : M →+* M} (hΦi : ∀ a, Φ (i a) = i (φ a)) (hΦ : ∀ x, w' (Φ x) = w' x)
include hπ hφ hΦi

/-- **Step 1** applies to the integers of the completion. -/
theorem coeff_completion : letI := (intMap hw hM).toAlgebra
    Coeff (𝒪 v) (𝒪 w') π (resCard v) (intEnd Φ hΦ) := by
  let _ := (intMap hw hM).toAlgebra
  have hϖ : IsUnif w' ((algebraMap (𝒪 v) (𝒪 w') π : 𝒪 w') : M) :=
    (val_intMap hw hM π).trans hπ
  have hq := hv.one_lt_resCard
  have hrpow {a b : 𝒪 w'} : algebraMap (𝒪 v) (𝒪 w') π ∣ a - b ↔ red w' a = red w' b := by
    rw [dvd_iff_red hϖ, map_sub, sub_eq_zero]
  have hun {a : 𝒪 w'} : IsUnit a ↔ red w' a ≠ 0 := by
    rw [isUnit_iff_not_mem, ← red_eq_zero]
  refine
    { lift := lift_integers hv hπ
      fix := fun a => Subtype.ext ?_
      inj := fun a b hab => Subtype.ext ?_
      dvd := fun a ha => ?_
      cancel := fun a ha => ?_
      sep := fun a ha => Subtype.ext (eq_zero_of_forall w' fun m => ?_)
      lim := exists_lim hϖ hM.complete
      limO := exists_lim hπ hv.complete
      frob := fun a => ?_
      solve := fun c => ?_
      solve_unit := fun c hc => ?_
      unit_of := fun a b ha hab => ?_
      fixed := fun a ha => ?_ }
  · change Φ (i (algebraMap K E a)) = i (algebraMap K E a)
    rw [hΦi, φ.commutes]
  · exact (algebraMap K E).injective (i.injective (congrArg Subtype.val hab))
  · have h1 := pow_dvd_iff hϖ (n := 1) (x := algebraMap (𝒪 v) (𝒪 w') a)
    have h2 := pow_dvd_iff hπ (n := 1) (x := a)
    rw [pow_one] at h1 h2
    rw [h2, ← val_intMap hw hM a]; exact h1.1 ha
  · exact (mul_eq_zero.1 ha).resolve_left fun h0 => hϖ.ne_zero (by rw [h0]; rfl)
  · exact (WithTop.coe_le_coe.2 (Int.self_le_toNat m)).trans ((pow_dvd_iff hϖ).1 (ha m.toNat))
  · obtain ⟨n, hn, t, ht, h0, hat⟩ := approx hE hw hM a
    rw [hrpow, map_pow, hat, ← map_pow]
    have h1 := (red_eq w').1 hat
    have h2 : red w' (intEnd Φ hΦ a) = red w' (intEnd Φ hΦ ⟨i t, h0⟩) := by
      rw [red_eq, ← map_sub, mem_𝔭, coe_intEnd, hΦ]; exact h1
    rw [h2]
    refine congrArg _ (Subtype.ext ?_)
    rw [coe_intEnd, Subring.coe_pow]
    change Φ (i t) = i t ^ _
    rw [hΦi, hφ n hn t ht, map_pow, pow_one]
  · obtain ⟨x, hx⟩ := residue_closed hE hw hM
      (Polynomial.X ^ resCard v - Polynomial.X - Polynomial.C (red w' c)) (by
        rw [sub_sub, Polynomial.degree_sub_eq_left_of_degree_lt] 
        · rw [Polynomial.degree_X_pow]; exact_mod_cast (by omega : resCard v ≠ 0)
        · rw [Polynomial.degree_X_pow, Polynomial.degree_X_add_C]; exact_mod_cast hq)
    obtain ⟨a, rfl⟩ := red_surjective w' x
    refine ⟨a, hrpow.2 ?_⟩
    simpa [sub_eq_zero] using hx
  · have hc0 := hun.1 hc
    obtain ⟨x, hx⟩ := residue_closed hE hw hM
      (Polynomial.X ^ (resCard v - 1) - Polynomial.C (red w' c)) (by
        rw [Polynomial.degree_X_pow_sub_C (by omega)]
        exact_mod_cast (by omega : resCard v - 1 ≠ 0))
    obtain ⟨a, rfl⟩ := red_surjective w' x
    have h1 : red w' a ^ (resCard v - 1) = red w' c := by simpa [sub_eq_zero] using hx
    refine ⟨a, hun.2 fun h0 => hc0 ?_, hrpow.2 (by rw [map_pow, h1])⟩
    rw [← h1, h0, zero_pow (by omega)]
  · rw [hun] at ha ⊢
    rwa [hrpow.1 hab]
  · obtain ⟨n, hn, t, ht, h0, hat⟩ := approx hE hw hM a
    rw [hrpow, map_pow, hat, ← map_pow, red_eq] at ha
    have h1 : t ^ resCard v = t := by
      refine teich_unique hE hw hn ?_ ht ?_
      · rw [mem_fixSet] at ht ⊢; rw [← pow_mul, mul_comm, pow_mul, ht]
      · rw [← hM.val, map_sub, map_pow]; exact ha
    have h2 : t ∈ unramExt E v 1 := subset_adjoin K _ (by rw [mem_fixSet, pow_one]; exact h1)
    rw [finrank_eq_one_iff.1 (finrank_unramExt hE.full hv one_pos)] at h2
    obtain ⟨b, rfl⟩ := IntermediateField.mem_bot.1 h2
    refine ⟨⟨b, ?_⟩, hrpow.2 hat⟩
    rw [mem_𝒪, ← hw.map_base, ← hM.val]; exact h0

omit hπ in
/-- **`nt.lcf.change-uniformiser.proof`.** Let `E = K^ur` with its valuation `w`, let `(M, w')` be its
completion, and let `Φ` be the extension of the Frobenius automorphism `φ`. For the uniformisers `π`
and `π' = uπ` of `K` and the series `[a]` that belong to `f = πX + X^q` there is a series
`θ = εX + ⋯` over the integers of `M` with a unit `ε`, `θ^Φ = θ ∘ [u]` and `f' ∘ θ = θ ∘ [π']`,
where `f' = π'X + X^q`. -/
theorem changeUniformiser (hπ : IsUnif v (π : K)) {π' u : 𝒪 v} (hu : IsUnit u) (hπ' : π' = u * π) :
    let f := example_binomial (π := π) hv.one_lt_resCard
    ∃ θ : PowerSeries (𝒪 w'), PowerSeries.constantCoeff θ = 0 ∧ IsUnit (PowerSeries.coeff 1 θ) ∧
      PowerSeries.map (intEnd Φ hΦ) θ =
        PowerSeries.subst (PowerSeries.map (intMap hw hM) (act (lift_integers hv hπ) f u)) θ ∧
      PowerSeries.subst θ (PowerSeries.C (intMap hw hM π') * PowerSeries.X +
          PowerSeries.X ^ resCard v : PowerSeries (𝒪 w')) =
        PowerSeries.subst (PowerSeries.map (intMap hw hM) (act (lift_integers hv hπ) f π')) θ := by
  intro f
  let _ := (intMap hw hM).toAlgebra
  have hπ'' : IsUnif v (π' : K) := by
    rw [IsUnif, hπ', Subring.coe_mul, AddValuation.map_mul, (isUnit_iff v).1 hu, hπ, zero_add]
  obtain ⟨θ, h1, h2, h3, h4⟩ := step_three (coeff_completion hE hw hM hπ hφ hΦi hΦ) hu hπ'
    (lift_integers hv hπ'') f (example_binomial (π := π') hv.one_lt_resCard)
  refine ⟨θ, h1, h2, h3, ?_⟩
  rw [map_add, map_mul, map_pow, PowerSeries.map_X, PowerSeries.map_C] at h4
  exact h4

end Integers

end Arche.Lessons.LocalClassFields.ChangeUniformiser
