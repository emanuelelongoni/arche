import Mathlib.RingTheory.Polynomial.Nilpotent
import Mathlib.FieldTheory.AxGrothendieck
import Mathlib.RingTheory.Jacobson.Ring
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
Certificates for claims of the long inquiry on ideal points (batch IP2).
-/

namespace Arche.Lessons.Claims.IP2

/-- `generic`: finitely many equations and inequations between whole numbers. -/
theorem generic (E N : Finset ℤ) :
    ((∀ e ∈ E, e = 0) → (∀ m ∈ N, m ≠ 0) →
      {p : ℕ | p.Prime ∧ ¬ ((∀ e ∈ E, (p : ℤ) ∣ e) ∧ ∀ m ∈ N, ¬ (p : ℤ) ∣ m)}.Finite) ∧
    ({p : ℕ | p.Prime ∧ (∀ e ∈ E, (p : ℤ) ∣ e) ∧ ∀ m ∈ N, ¬ (p : ℤ) ∣ m}.Infinite →
      (∀ e ∈ E, e = 0) ∧ ∀ m ∈ N, m ≠ 0) := by
  constructor
  · intro hE hN
    have hfin : (⋃ m ∈ N, {p : ℕ | p ∣ m.natAbs}).Finite := by
      refine Set.Finite.biUnion N.finite_toSet fun m hm => ?_
      have hm0 : m.natAbs ≠ 0 := Int.natAbs_ne_zero.2 (hN m hm)
      exact (Set.finite_Iic m.natAbs).subset fun p hp =>
        Nat.le_of_dvd (Nat.pos_of_ne_zero hm0) hp
    refine hfin.subset fun p ⟨_, hp⟩ => ?_
    by_contra h
    apply hp
    refine ⟨fun e he => by rw [hE e he]; exact dvd_zero _, fun m hm hd => h ?_⟩
    exact Set.mem_biUnion hm (Int.natCast_dvd.1 hd)
  · intro hinf
    constructor
    · intro e he
      by_contra h0
      have h0' : e.natAbs ≠ 0 := Int.natAbs_ne_zero.2 h0
      apply hinf
      exact (Set.finite_Iic e.natAbs).subset fun p hp =>
        Nat.le_of_dvd (Nat.pos_of_ne_zero h0') (Int.natCast_dvd.1 (hp.2.1 e he))
    · intro m hm h0
      obtain ⟨p, hp⟩ := hinf.nonempty
      exact hp.2.2 m hm (by rw [h0]; exact dvd_zero _)

open MvPolynomial in
/-- A polynomial in two letters in which the first letter occurs has infinitely many zeros. -/
theorem zeros_of_degreeOf_zero (g : MvPolynomial (Fin 2) ℂ) (h : degreeOf 0 g ≠ 0) :
    {v : Fin 2 → ℂ | eval v g = 0}.Infinite := by
  set P := finSuccEquiv ℂ 1 g with hP
  have hdeg : P.natDegree ≠ 0 := by rw [hP, natDegree_finSuccEquiv]; exact h
  have hP0 : P ≠ 0 := fun h0 => hdeg (by rw [h0, Polynomial.natDegree_zero])
  have hlc : P.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.2 hP0
  have hgood : {a : ℂ | eval (fun _ : Fin 1 => a) P.leadingCoeff ≠ 0}.Infinite := by
    set e := (uniqueAlgEquiv ℂ PUnit.{1}) with he
    set l := rename (fun _ : Fin 1 => PUnit.unit) P.leadingCoeff with hl
    have hl0 : l ≠ 0 := by
      intro h0
      apply hlc
      have hinj : Function.Injective (fun _ : Fin 1 => PUnit.unit) := fun a b _ =>
        Subsingleton.elim a b
      exact (rename_injective _ hinj) (by rw [← hl, h0, map_zero])
    have hq : e l ≠ 0 := fun h0 => hl0 (e.injective (by rw [h0, map_zero]))
    have hfin := Polynomial.finite_setOfPred_isRoot hq
    refine (hfin.infinite_compl).mono fun a ha => ?_
    intro h0
    apply ha
    show (e l).eval a = 0
    have key : ∀ r : MvPolynomial PUnit ℂ, (e r).eval a = eval (fun _ => a) r := by
      intro r
      induction r using MvPolynomial.induction_on with
      | C c => simp [he]
      | add p q hp hq => simp [hp, hq]
      | mul_X p i hp => simp [← hp, he]
    rw [key, hl, eval_rename]
    exact h0
  have hex : ∀ a ∈ {a : ℂ | eval (fun _ : Fin 1 => a) P.leadingCoeff ≠ 0},
      ∃ y : ℂ, eval (Fin.cons y (fun _ : Fin 1 => a) : Fin 2 → ℂ) g = 0 := by
    intro a ha
    set Q := P.map (eval (fun _ : Fin 1 => a)) with hQ
    have hQdeg : Q.natDegree = P.natDegree :=
      Polynomial.natDegree_map_of_leadingCoeff_ne_zero _ ha
    have : Q.degree ≠ 0 := by
      intro h0
      apply hdeg
      rw [← hQdeg]
      exact Polynomial.natDegree_eq_of_degree_eq_some h0
    obtain ⟨y, hy⟩ := IsAlgClosed.exists_root Q this
    refine ⟨y, ?_⟩
    rw [eval_eq_eval_mv_eval']
    exact hy
  choose! y hy using hex
  have : Set.InjOn (fun a => (Fin.cons (y a) (fun _ : Fin 1 => a) : Fin 2 → ℂ))
      {a : ℂ | eval (fun _ : Fin 1 => a) P.leadingCoeff ≠ 0} := by
    intro a _ b _ hab
    exact congrFun hab (1 : Fin 2)
  refine (hgood.image this).mono ?_
  rintro v ⟨a, ha, rfl⟩
  exact hy a ha

open MvPolynomial in
/-- A polynomial in two letters that is not constant has infinitely many zeros. -/
theorem infinitely_many_zeros (g : MvPolynomial (Fin 2) ℂ) (h : ∀ c, g ≠ C c) :
    {v : Fin 2 → ℂ | eval v g = 0}.Infinite := by
  have hdeg : ∃ i : Fin 2, degreeOf i g ≠ 0 := by
    by_contra hc
    push Not at hc
    apply h (g.coeff 0)
    apply totalDegree_eq_zero_iff_eq_C.1
    rw [← Nat.le_zero, totalDegree]
    refine Finset.sup_le fun m hm => ?_
    have : m = 0 := by
      ext i
      exact Nat.le_zero.1 (le_of_le_of_eq (monomial_le_degreeOf i hm) (hc i))
    simp [this]
  obtain ⟨i, hi⟩ := hdeg
  set σ : Fin 2 ≃ Fin 2 := Equiv.swap i 0 with hσ
  have hi' : degreeOf 0 (rename σ g) ≠ 0 := by
    have := degreeOf_rename_of_injective (p := g) σ.injective i
    have h0 : σ i = 0 := by simp [hσ]
    rw [h0] at this
    rw [this]; exact hi
  have := zeros_of_degreeOf_zero _ hi'
  have hinj : Set.InjOn (fun v : Fin 2 → ℂ => v ∘ σ) {v | eval v (rename σ g) = 0} := by
    intro a _ b _ hab
    funext j
    simpa using congrFun hab (σ.symm j)
  refine (this.image hinj).mono ?_
  rintro w ⟨v, hv, rfl⟩
  simpa [eval_rename] using hv

open MvPolynomial in
/-- `hole`: a fraction with a value everywhere but perhaps at the origin is a polynomial, and a
polynomial in two letters that is not constant has infinitely many zeros. -/
theorem hole :
    (∀ f g : MvPolynomial (Fin 2) ℂ, g ≠ 0 →
      (∀ a b : ℂ, ¬ (a = 0 ∧ b = 0) → ∃ f₁ g₁ : MvPolynomial (Fin 2) ℂ,
        f * g₁ = f₁ * g ∧ eval ![a, b] g₁ ≠ 0) → g ∣ f) ∧
    (∀ g : MvPolynomial (Fin 2) ℂ, (∀ c, g ≠ C c) →
      {v : Fin 2 → ℂ | eval v g = 0}.Infinite) := by
  refine ⟨fun f g hg H => ?_, infinitely_many_zeros⟩
  let := UniqueFactorizationMonoid.toGCDMonoid (MvPolynomial (Fin 2) ℂ)
  obtain ⟨f', g', hf, hg', hu⟩ := extract_gcd f g
  have hrel : IsRelPrime g' f' := (gcd_isUnit_iff_isRelPrime.1 hu).symm
  have hd0 : gcd f g ≠ 0 := fun h0 => hg (by rw [hg', h0, zero_mul])
  have hunit : IsUnit g' := by
    by_cases hc : ∃ c, g' = C c
    · obtain ⟨c, hc⟩ := hc
      have hc0 : c ≠ 0 := by
        rintro rfl
        apply hg
        rw [hg', hc, map_zero, mul_zero]
      rw [hc]
      exact (isUnit_iff_ne_zero.2 hc0).map C
    · exfalso
      push Not at hc
      have hinf := infinitely_many_zeros g' hc
      obtain ⟨v, hv, hv0⟩ := (hinf.sdiff (Set.finite_singleton (0 : Fin 2 → ℂ))).nonempty
      have hab : ¬ (v 0 = 0 ∧ v 1 = 0) := by
        rintro ⟨h0, h1⟩
        apply hv0
        rw [Set.mem_singleton_iff]
        funext j
        fin_cases j <;> assumption
      obtain ⟨f₁, g₁, heq, hne⟩ := H (v 0) (v 1) hab
      have hvv : ![v 0, v 1] = v := by
        funext j; fin_cases j <;> rfl
      rw [hvv] at hne
      have h1 : f' * g₁ = f₁ * g' := by
        apply mul_left_cancel₀ hd0
        calc gcd f g * (f' * g₁) = f * g₁ := by rw [← mul_assoc, ← hf]
          _ = f₁ * g := heq
          _ = gcd f g * (f₁ * g') := by rw [mul_left_comm, ← hg']
      have h2 : g' ∣ g₁ := by
        apply hrel.dvd_of_dvd_mul_left
        rw [h1]
        exact dvd_mul_left _ _
      obtain ⟨k, hk⟩ := h2
      apply hne
      rw [hk, map_mul, hv, zero_mul]
  have : g' ∣ f' := hunit.dvd
  calc g = gcd f g * g' := hg'
    _ ∣ gcd f g * f' := mul_dvd_mul_left _ this
    _ = f := hf.symm

open Polynomial in
/-- `closed-line`: the only functions on the line with a point at infinity are the constants. -/
theorem closed_line {K : Type*} [Field K] [Infinite K] (p q : K[X])
    (h : ∀ x : K, x ≠ 0 → p.eval x = q.eval x⁻¹) :
    ∃ c : K, p = C c ∧ q = C c := by
  have hne : {x : K | x ≠ 0}.Infinite := (Set.finite_singleton (0 : K)).infinite_compl
  have key : X ^ q.natDegree * p = reflect q.natDegree q := by
    apply eq_of_infinite_eval_eq
    refine hne.mono ?_
    intro x (hx : x ≠ 0)
    have : Invertible x⁻¹ := invertibleOfNonzero (inv_ne_zero hx)
    have h' := eval₂_reflect_mul_pow (RingHom.id K) x⁻¹ q.natDegree q le_rfl
    rw [invOf_eq_inv, inv_inv] at h'
    change (X ^ q.natDegree * p).eval x = (reflect q.natDegree q).eval x
    change (reflect q.natDegree q).eval x * x⁻¹ ^ q.natDegree = q.eval x⁻¹ at h'
    rw [eval_mul, eval_pow, eval_X, h x hx, ← h', mul_comm, mul_assoc, ← mul_pow,
      inv_mul_cancel₀ hx, one_pow, mul_one]
  have hp : p.natDegree = 0 := by
    by_cases hp0 : p = 0
    · rw [hp0, natDegree_zero]
    have h1 : (X ^ q.natDegree * p).natDegree = q.natDegree + p.natDegree := by
      rw [natDegree_mul (pow_ne_zero _ X_ne_zero) hp0, natDegree_X_pow]
    have h2 : (reflect q.natDegree q).natDegree ≤ q.natDegree := by
      refine (natDegree_reflect_le).trans ?_
      rw [max_self]
    rw [← key, h1] at h2
    omega
  obtain ⟨c, hc⟩ := natDegree_eq_zero.1 hp
  refine ⟨c, hc.symm, ?_⟩
  apply eq_of_infinite_eval_eq
  refine hne.mono ?_
  intro y (hy : y ≠ 0)
  have := h y⁻¹ (inv_ne_zero hy)
  rw [inv_inv, ← hc] at this
  show q.eval y = (C c).eval y
  rw [eval_C] at this ⊢
  exact this.symm

open Polynomial in
/-- `units`: the polynomials with an inverse. -/
theorem units {R : Type*} [CommRing R] (f : R[X]) :
    IsUnit f ↔ IsUnit (f.coeff 0) ∧ ∀ i, 1 ≤ i → IsNilpotent (f.coeff i) := by
  rw [isUnit_iff_coeff_isUnit_isNilpotent]
  simp only [Nat.one_le_iff_ne_zero]

/-- `enough-places`: a polynomial with whole coefficients that vanishes at all whole numbers. -/
theorem enough_places {σ : Type*} [Finite σ] (p : MvPolynomial σ ℤ)
    (h : ∀ v : σ → ℤ, MvPolynomial.eval v p = 0) : p = 0 :=
  MvPolynomial.funext fun v => by rw [h v, map_zero]

/-- `adjugate-twice`: the adjugate of the adjugate. -/
theorem adjugate_twice {R : Type*} [CommRing R] (n : ℕ) (hn : 2 ≤ n)
    (A : Matrix (Fin n) (Fin n) R) :
    A.adjugate.adjugate = A.det ^ (n - 2) • A := by
  have := Matrix.adjugate_adjugate A (by rw [Fintype.card_fin]; omega)
  rwa [Fintype.card_fin] at this

/-- `finite-field`: a field that is finitely generated as a ring is finite. -/
theorem finite_field {K : Type*} [Field K] (s : Finset K)
    (hs : Subring.closure (s : Set K) = ⊤) : Finite K := by
  have hft : Algebra.FiniteType ℤ K := by
    refine ⟨⟨s, ?_⟩⟩
    rw [eq_top_iff]
    intro x _
    have : Subring.closure (s : Set K) ≤ (Algebra.adjoin ℤ (s : Set K)).toSubring :=
      Subring.closure_le.2 Algebra.subset_adjoin
    rw [hs] at this
    exact this (Subring.mem_top x)
  have : IsJacobsonRing ℤ := by
    rw [isJacobsonRing_iff_prime_eq]
    intro P hP
    by_cases h0 : P = ⊥
    · subst h0
      rw [eq_bot_iff]
      intro x hx
      obtain ⟨z, hz⟩ := Ideal.mem_jacobson_iff.1 hx x
      rw [Ideal.mem_bot] at hz
      have hu : z * (x * x + 1) = 1 := by linear_combination hz
      rcases Int.eq_one_or_neg_one_of_mul_eq_one' hu with ⟨_, h1⟩ | ⟨_, h1⟩
      · have : x * x = 0 := by omega
        simpa using this
      · nlinarith [mul_self_nonneg x]
    · have := IsPrime.to_maximal_ideal h0
      exact Ideal.jacobson_eq_self_of_isMaximal
  have hfin : Module.Finite ℤ K := finite_of_finite_type_of_isJacobsonRing ℤ K
  have hchar : ringChar K ≠ 0 := by
    intro h0
    have : CharP K 0 := h0 ▸ ringChar.charP K
    have : CharZero K := CharP.charP_to_charZero K
    have hinj : Function.Injective (algebraMap ℤ K) := by
      rw [algebraMap_int_eq]; exact Int.cast_injective
    exact Int.not_isField
      (isField_of_isIntegral_of_isField (R := ℤ) (S := K) hinj (Field.toIsField K))
  have : NeZero (ringChar K) := ⟨hchar⟩
  let : Algebra (ZMod (ringChar K)) K := ZMod.algebra K (ringChar K)
  have : Module.Finite (ZMod (ringChar K)) K :=
    Module.Finite.of_restrictScalars_finite ℤ (ZMod (ringChar K)) K
  exact Module.finite_of_finite (ZMod (ringChar K))

/-- `no-gap`: an injective polynomial map of complex space is surjective. -/
theorem no_gap (n : ℕ) (_hn : 1 ≤ n) (F : Fin n → MvPolynomial (Fin n) ℂ)
    (h : Function.Injective fun v i => MvPolynomial.eval v (F i)) :
    Function.Surjective fun v i => MvPolynomial.eval v (F i) :=
  ax_grothendieck_univ F h

end Arche.Lessons.Claims.IP2
