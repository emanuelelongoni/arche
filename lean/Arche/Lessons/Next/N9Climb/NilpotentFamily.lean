import Arche.Lessons.Depth.Associated
import Mathlib.Algebra.DualNumber
import Mathlib.Algebra.Algebra.Subalgebra.Lattice
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.RingTheory.Adjoin.Basic
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.RingTheory.Nilpotent.Basic
import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.Tactic

/-!
# Operators as an ideal of zero divisors

Certificate for `x.ring.climb.nilpotent-family.solution`.
-/

set_option autoImplicit false

namespace Arche.Lessons.Next.N9Climb.NilpotentFamily

section quotient

open Polynomial

/-- The ideal `(X², 5X)`. -/
noncomputable def J : Ideal ℤ[X] := Ideal.span {X ^ 2, C 5 * X}

/-- The ring `ℤ[X]/(X², 5X)`. -/
abbrev R : Type := ℤ[X] ⧸ J

/-- The class of `X`. -/
noncomputable def x : R := Ideal.Quotient.mk J X

theorem xx : x * x = 0 := by
  rw [x, ← map_mul, Ideal.Quotient.eq_zero_iff_mem, ← sq]
  exact Ideal.subset_span (by simp)

theorem five_x : 5 * x = 0 := by
  have : (5 : R) = Ideal.Quotient.mk J (C 5) := (map_ofNat _ 5).symm
  rw [x, this, ← map_mul, Ideal.Quotient.eq_zero_iff_mem]
  exact Ideal.subset_span (by simp)

/-- The class of a polynomial is `c + dX` with its first two coefficients `c` and `d`. -/
theorem mk_eq (f : ℤ[X]) :
    Ideal.Quotient.mk J f = (f.coeff 0 : R) + (f.coeff 1 : R) * x := by
  induction f using Polynomial.induction_on' with
  | add f g hf hg =>
    rw [map_add, hf, hg]
    simp only [coeff_add]
    push_cast
    ring
  | monomial n a =>
    rw [← C_mul_X_pow_eq_monomial, map_mul, map_pow, ← x]
    have ha : Ideal.Quotient.mk J (C a) = (a : R) := by simp
    rw [ha]
    match n with
    | 0 =>
      rw [pow_zero, pow_zero, mul_one, mul_one, coeff_C_zero, coeff_C, ite_eq_right one_ne_zero]
      simp
    | 1 => simp
    | n + 2 =>
      have : x ^ (n + 2) = 0 := by rw [pow_add, sq, xx, mul_zero]
      have c0 : (C a * X ^ (n + 2)).coeff 0 = 0 := by
        rw [coeff_C_mul, coeff_X_pow, ite_eq_right (by omega), mul_zero]
      have c1 : (C a * X ^ (n + 2)).coeff 1 = 0 := by
        rw [coeff_C_mul, coeff_X_pow, ite_eq_right (by omega), mul_zero]
      rw [this, c0, c1]
      simp

theorem J_le_zero : J ≤ RingHom.ker (evalRingHom (0 : ℤ)) := by
  refine Ideal.span_le.mpr ?_
  rintro f (rfl | rfl) <;> simp [RingHom.mem_ker]

/-- The map `c + dX ↦ c` to `ℤ`. -/
noncomputable def constant : R →+* ℤ := Ideal.Quotient.lift J _ J_le_zero

theorem constant_eq (c d : ℤ) : constant ((c : R) + (d : R) * x) = c := by
  have hx : constant x = 0 := (Ideal.Quotient.lift_mk _ _ _).trans (by simp)
  rw [map_add, map_mul, map_intCast, map_intCast, hx]
  simp

theorem J_le_dual : J ≤ RingHom.ker
    (eval₂RingHom (Int.castRingHom (DualNumber (ZMod 5))) DualNumber.eps) := by
  refine Ideal.span_le.mpr ?_
  rintro f (rfl | rfl)
  · simp [RingHom.mem_ker, sq]
  · change eval₂ _ _ _ = 0
    rw [eval₂_mul, eval₂_C, eval₂_X]
    refine TrivSqZeroExt.ext ?_ ?_
    · simp
    · simp
      decide

/-- The map to the elements `c + dε` over `ℤ/5`, with `ε² = 0`, in which `d` is visible. -/
noncomputable def dual : R →+* DualNumber (ZMod 5) := Ideal.Quotient.lift J _ J_le_dual

theorem dual_eq (c d : ℤ) : (dual ((c : R) + (d : R) * x)).snd = (d : ZMod 5) := by
  have hx : dual x = DualNumber.eps := (Ideal.Quotient.lift_mk _ _ _).trans (by simp)
  rw [map_add, map_mul, map_intCast, map_intCast, hx]
  simp

/-- `c + dX = 0` if and only if `c = 0` and `5` divides `d`. -/
theorem eq_zero_iff (c d : ℤ) : (c : R) + (d : R) * x = 0 ↔ c = 0 ∧ (5 : ℤ) ∣ d := by
  constructor
  · intro h
    have h1 := constant_eq c d
    have h2 := dual_eq c d
    rw [h, map_zero] at h1 h2
    exact ⟨h1.symm, (ZMod.intCast_zmod_eq_zero_iff_dvd d 5).mp h2.symm⟩
  · rintro ⟨rfl, e, rfl⟩
    push_cast
    linear_combination (e : R) * five_x

theorem x_ne : x ≠ 0 := fun h => by
  have := (eq_zero_iff 0 1).mp (by simpa using h)
  omega

/-- Every element is `c + dX` with `d ∈ {0, 1, 2, 3, 4}` in exactly one way. -/
theorem normal (r : R) : ∃! p : ℤ × Fin 5, r = (p.1 : R) + ((p.2 : ℕ) : R) * x := by
  obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective r
  have hd := Int.emod_add_mul_ediv (f.coeff 1) 5
  obtain ⟨m, hm⟩ := Int.eq_ofNat_of_zero_le (Int.emod_nonneg (f.coeff 1) (by norm_num : (5 : ℤ) ≠ 0))
  have hm5 : m < 5 := by have := Int.emod_lt_of_pos (f.coeff 1) (by norm_num : (0 : ℤ) < 5); omega
  refine ⟨(f.coeff 0, ⟨m, hm5⟩), ?_, ?_⟩
  · change _ = (f.coeff 0 : R) + (m : R) * x
    rw [mk_eq, ← hd, hm]
    push_cast
    linear_combination ((f.coeff 1 / 5 : ℤ) : R) * five_x
  · rintro ⟨c, d⟩ h
    change _ = (c : R) + ((d : ℕ) : R) * x at h
    rw [mk_eq] at h
    have := (eq_zero_iff (f.coeff 0 - c) (f.coeff 1 - (d : ℕ))).mp (by
      push_cast
      linear_combination h)
    refine Prod.ext ?_ (Fin.ext ?_)
    · change c = f.coeff 0
      omega
    · change (d : ℕ) = m
      have := d.2
      omega

/-- `(c + dX)X = cX`, and this is `0` if and only if `5` divides `c`. -/
theorem mul_x_iff (c d : ℤ) : ((c : R) + (d : R) * x) * x = 0 ↔ (5 : ℤ) ∣ c := by
  have h : ((c : R) + (d : R) * x) * x = ((0 : ℤ) : R) + (c : R) * x := by
    push_cast
    linear_combination (d : R) * xx
  rw [h, eq_zero_iff]
  simp

/-- If `5` does not divide `c`, only `0` kills `c + dX`. -/
theorem regular {c d : ℤ} (hc : ¬ (5 : ℤ) ∣ c) {s : R} (h : ((c : R) + (d : R) * x) * s = 0) :
    s = 0 := by
  obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective s
  rw [mk_eq] at h ⊢
  generalize f.coeff 0 = c' at *
  generalize f.coeff 1 = d' at *
  have h1 := (eq_zero_iff (c * c') (c * d' + d * c')).mp (by
    push_cast
    linear_combination h - (d : R) * d' * xx)
  have hc0 : c ≠ 0 := fun h0 => hc (h0 ▸ dvd_zero _)
  have hc' : c' = 0 := (mul_eq_zero.mp h1.1).resolve_left hc0
  subst hc'
  refine (eq_zero_iff 0 d').mpr ⟨rfl, ?_⟩
  have h5 : (5 : ℤ) ∣ c * d' := by simpa using h1.2
  exact ((by norm_num : Prime (5 : ℤ)).dvd_or_dvd h5).resolve_left hc

/-- The class of `f` is killed by an element other than `0` if and only if `5` divides the constant
term of `f`. -/
theorem killed_iff (f : ℤ[X]) :
    (∃ s : R, s ≠ 0 ∧ Ideal.Quotient.mk J f * s = 0) ↔ (5 : ℤ) ∣ f.coeff 0 := by
  rw [mk_eq]
  constructor
  · rintro ⟨s, hs, h⟩
    by_contra hc
    exact hs (regular hc h)
  · exact fun h => ⟨x, x_ne, (mul_x_iff _ _).mpr h⟩

/-- These elements form the ideal `(5, X)`. -/
theorem mem_ideal_iff (f : ℤ[X]) :
    Ideal.Quotient.mk J f ∈ Ideal.span {(5 : R), x} ↔ (5 : ℤ) ∣ f.coeff 0 := by
  rw [Ideal.mem_span_pair]
  constructor
  · rintro ⟨a, b, h⟩
    rw [← mul_x_iff (f.coeff 0) (f.coeff 1), ← mk_eq, ← h]
    linear_combination a * five_x + b * xx
  · rintro ⟨e, he⟩
    refine ⟨(e : R), (f.coeff 1 : R), ?_⟩
    rw [mk_eq, he]
    push_cast
    ring

end quotient

section operators

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]

/-- A nilpotent operator on `V ≠ 0` kills a vector other than `0`: if it were injective, so would be
all its powers. -/
theorem nilpotent_kills [Nontrivial V] {S : Module.End K V} (hS : IsNilpotent S) :
    ∃ v : V, v ≠ 0 ∧ S v = 0 := by
  by_contra no
  push Not at no
  have inj : Function.Injective S := (injective_iff_map_eq_zero S).mpr fun v hv =>
    by_contra fun h => no v h hv
  obtain ⟨n, hn⟩ := hS
  have injn : Function.Injective (S ^ n) := by
    rw [FunLike.coe_pow_eq_iterate]
    exact inj.iterate n
  obtain ⟨v, hv⟩ := exists_ne (0 : V)
  exact hv (injn (by simp [hn]))

/-- Step 2. Commuting nilpotent operators on a space of finite dimension kill a common vector. -/
theorem common [Module.Finite K V] [Nontrivial V] {ι : Type*} (T : ι → Module.End K V)
    (nil : ∀ i, IsNilpotent (T i)) (comm : ∀ i j, Commute (T i) (T j)) :
    ∃ v : V, v ≠ 0 ∧ ∀ i, T i v = 0 := by
  -- the ring of all polynomials in the operators
  let A : Subalgebra K (Module.End K V) := Algebra.adjoin K (Set.range T)
  have hA : IsMulCommutative A := Algebra.isMulCommutative_adjoin K (by
    rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩ -
    exact comm i j)
  let _ : CommRing A := { (inferInstance : Ring A) with mul_comm := hA.is_comm.comm }
  have : Module.Finite K A := inferInstanceAs (Module.Finite K (Subalgebra.toSubmodule A))
  have : IsNoetherianRing A := isNoetherian_of_tower K inferInstance
  have : Module.Finite A V := Module.Finite.of_restrictScalars_finite K A V
  let t : ι → A := fun i => ⟨T i, Algebra.subset_adjoin ⟨i, rfl⟩⟩
  have tnil : ∀ i, IsNilpotent (t i) := fun i => by
    obtain ⟨n, hn⟩ := nil i
    exact ⟨n, Subtype.ext hn⟩
  -- every element of the ideal that they generate is nilpotent
  have inil : ∀ a ∈ Ideal.span (Set.range t), IsNilpotent a := by
    intro a ha
    induction ha using Submodule.span_induction with
    | mem a ha => obtain ⟨i, rfl⟩ := ha; exact tnil i
    | zero => exact IsNilpotent.zero
    | add a b _ _ ha hb => exact (Commute.all a b).isNilpotent_add ha hb
    | smul s a _ ha => exact (Commute.all s a).isNilpotent_mul_left ha
  -- so it consists of zero divisors on `V`
  obtain ⟨v, hv, h⟩ := (Depth.Associated.associated (R := A) (M := V)).2.2.1
    (Ideal.span (Set.range t)) fun a ha reg => by
      obtain ⟨n, hn⟩ := inil a ha
      obtain ⟨w, hw, hw0⟩ := nilpotent_kills (S := (a : Module.End K V)) ⟨n, congrArg Subtype.val hn⟩
      exact hw (reg (hw0.trans (smul_zero a).symm))
  exact ⟨v, hv, fun i => h (t i) (Ideal.subset_span ⟨i, rfl⟩)⟩

end operators

section matrices

open Matrix

variable (K : Type*) [Field K]

/-- The operator of the first matrix. -/
noncomputable def T₁ : Module.End K (Fin 2 → K) := Matrix.toLin' !![0, 1; 0, 0]
/-- The operator of the second matrix. -/
noncomputable def T₂ : Module.End K (Fin 2 → K) := Matrix.toLin' !![0, 0; 1, 0]

theorem T₁_apply (v : Fin 2 → K) : T₁ K v = ![v 1, 0] := by
  ext i; fin_cases i <;> simp [T₁, Matrix.mulVec, dotProduct, Fin.sum_univ_two]

theorem T₂_apply (v : Fin 2 → K) : T₂ K v = ![0, v 0] := by
  ext i; fin_cases i <;> simp [T₂, Matrix.mulVec, dotProduct, Fin.sum_univ_two]

theorem T₁_sq : T₁ K ^ 2 = 0 := by
  refine LinearMap.ext fun v => ?_
  rw [sq, mul_apply_eq_comp, T₁_apply, T₁_apply]
  ext i; fin_cases i <;> simp

theorem T₂_sq : T₂ K ^ 2 = 0 := by
  refine LinearMap.ext fun v => ?_
  rw [sq, mul_apply_eq_comp, T₂_apply, T₂_apply]
  ext i; fin_cases i <;> simp

/-- `T₁` kills only the multiples of `e₁`. -/
theorem T₁_ker (v : Fin 2 → K) : T₁ K v = 0 ↔ ∃ a : K, v = a • ![1, 0] := by
  rw [T₁_apply]
  constructor
  · intro h
    have h1 : v 1 = 0 := by simpa using congrFun h 0
    exact ⟨v 0, by ext i; fin_cases i <;> simp [h1]⟩
  · rintro ⟨a, rfl⟩
    ext i; fin_cases i <;> simp

/-- `T₂` kills only the multiples of `e₂`. -/
theorem T₂_ker (v : Fin 2 → K) : T₂ K v = 0 ↔ ∃ a : K, v = a • ![0, 1] := by
  rw [T₂_apply]
  constructor
  · intro h
    have h1 : v 0 = 0 := by simpa using congrFun h 1
    exact ⟨v 1, by ext i; fin_cases i <;> simp [h1]⟩
  · rintro ⟨a, rfl⟩
    ext i; fin_cases i <;> simp

/-- Step 3. The two operators kill no common vector other than `0`. -/
theorem no_common {v : Fin 2 → K} (h1 : T₁ K v = 0) (h2 : T₂ K v = 0) : v = 0 := by
  obtain ⟨a, rfl⟩ := (T₁_ker K v).mp h1
  obtain ⟨b, hb⟩ := (T₂_ker K _).mp h2
  have : a = 0 := by simpa using congrFun hb 0
  rw [this, zero_smul]

end matrices

universe u v w

open Polynomial in
/-- Certificate for `x.ring.climb.nilpotent-family.solution`. -/
theorem nilpotent_family :
    -- (a) the normal form, the elements in question, their ideal, and the common partner
    ((∀ r : R, ∃! p : ℤ × Fin 5, r = (p.1 : R) + ((p.2 : ℕ) : R) * x) ∧
      (∀ f : ℤ[X], (∃ s : R, s ≠ 0 ∧ Ideal.Quotient.mk J f * s = 0) ↔ (5 : ℤ) ∣ f.coeff 0) ∧
      {r : R | ∃ s : R, s ≠ 0 ∧ r * s = 0} = (Ideal.span {(5 : R), x} : Set R) ∧
      x ≠ 0 ∧ ∀ r ∈ Ideal.span {(5 : R), x}, r * x = 0) ∧
    -- (b) commuting nilpotent operators
    (∀ (K : Type u) (V : Type v) [Field K] [AddCommGroup V] [Module K V] [Module.Finite K V]
      [Nontrivial V] (ι : Type w) (T : ι → Module.End K V), (∀ i, IsNilpotent (T i)) →
      (∀ i j, Commute (T i) (T j)) → ∃ v : V, v ≠ 0 ∧ ∀ i, T i v = 0) ∧
    -- (c) two operators that do not commute, over every field
    (∀ (K : Type u) [Field K], IsNilpotent (T₁ K) ∧ IsNilpotent (T₂ K) ∧
      (∀ v, T₁ K v = 0 ↔ ∃ a : K, v = a • ![1, 0]) ∧
      (∀ v, T₂ K v = 0 ↔ ∃ a : K, v = a • ![0, 1]) ∧
      ¬ ∃ v : Fin 2 → K, v ≠ 0 ∧ T₁ K v = 0 ∧ T₂ K v = 0) := by
  refine ⟨⟨normal, killed_iff, ?_, x_ne, ?_⟩, fun K V _ _ _ _ _ ι T => common T,
    fun K _ => ⟨⟨2, T₁_sq K⟩, ⟨2, T₂_sq K⟩, T₁_ker K, T₂_ker K, ?_⟩⟩
  · ext r
    obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective r
    exact (killed_iff f).trans (mem_ideal_iff f).symm
  · intro r hr
    obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective r
    rw [mk_eq]
    exact (mul_x_iff _ _).mpr ((mem_ideal_iff f).mp hr)
  · rintro ⟨v, hv, h1, h2⟩
    exact hv (no_common K h1 h2)

end Arche.Lessons.Next.N9Climb.NilpotentFamily
