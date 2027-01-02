import Arche.Lessons.Next.N9Climb.Retract
import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Algebra.Ring.Aut
import Mathlib.Tactic

/-!
# Three yes, one no

Certificate for `x.ring.climb.parts.solution`.  Parts (a) and (d) use `ring.climb.retract`.
-/

set_option autoImplicit false

namespace Arche.Lessons.Next.N9Climb.Parts

open Arche.Lessons.Next.N9Climb.Retract

section EvenDegrees

open MvPolynomial

variable (K : Type*) [Field K]

/-- The degree of the monomial `x^(m 0) y^(m 1)` is even. -/
def IsEven (m : Fin 2 →₀ ℕ) : Prop := Even (m 0 + m 1)

/-- (a) The polynomials in `K[x, y]` in which only monomials of even degree occur. -/
def EvenPart : Subring (MvPolynomial (Fin 2) K) where
  carrier := {f | ∀ m, f.coeff m ≠ 0 → IsEven m}
  zero_mem' := fun m hm => absurd rfl hm
  one_mem' := by
    classical
    intro m hm
    rw [MvPolynomial.coeff_one] at hm
    have : m = 0 := by
      by_contra h
      exact hm (ite_eq_right h)
    subst this
    exact ⟨0, rfl⟩
  add_mem' := by
    intro f g hf hg m hm
    rw [AddMonoidAlgebra.coeff_add, add_apply] at hm
    by_cases h : f.coeff m = 0
    · exact hg m fun h' => hm (by rw [h, h', add_zero])
    · exact hf m h
  neg_mem' := by
    intro f hf m hm
    rw [AddMonoidAlgebra.coeff_neg, neg_apply] at hm
    exact hf m fun h => hm (by rw [h, neg_zero])
  mul_mem' := by
    classical
    intro f g hf hg m hm
    rw [MvPolynomial.coeff_mul] at hm
    obtain ⟨p, hp, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hm
    have h₁ := hf p.1 (left_ne_zero_of_mul hne)
    have h₂ := hg p.2 (right_ne_zero_of_mul hne)
    rw [Finset.mem_antidiagonal] at hp
    rw [← hp, IsEven, add_apply, add_apply, add_add_add_comm]
    exact h₁.add h₂

variable {K}

theorem mem_evenPart (f : MvPolynomial (Fin 2) K) :
    f ∈ EvenPart K ↔ ∀ m, f.coeff m ≠ 0 → IsEven m :=
  Iff.rfl

open Classical in
/-- The sum of the terms of even degree of `f`. -/
noncomputable def evenTerms (f : MvPolynomial (Fin 2) K) : MvPolynomial (Fin 2) K :=
  ∑ m ∈ f.support with IsEven m, monomial m (f.coeff m)

open Classical in
theorem coeff_evenTerms (f : MvPolynomial (Fin 2) K) (m : Fin 2 →₀ ℕ) :
    (evenTerms f).coeff m = if IsEven m then f.coeff m else 0 := by
  rw [evenTerms, MvPolynomial.coeff_sum]
  simp only [coeff_monomial]
  rw [Finset.sum_ite_eq]
  by_cases h : IsEven m <;> by_cases h' : f.coeff m = 0 <;> simp [h, h']

variable (K) in
/-- The projection of (a). -/
noncomputable def evenProj : MvPolynomial (Fin 2) K →+ EvenPart K where
  toFun f := ⟨evenTerms f, (mem_evenPart _).mpr fun m hm => by
    classical
    rw [coeff_evenTerms] at hm
    by_contra h
    exact hm (ite_eq_right h)⟩
  map_zero' := Subtype.ext (by simp [evenTerms])
  map_add' f g := Subtype.ext (by
    classical
    ext m
    change (evenTerms (f + g)).coeff m = (evenTerms f + evenTerms g).coeff m
    simp only [AddMonoidAlgebra.coeff_add, add_apply, coeff_evenTerms]
    split_ifs <;> simp)

/-- If `a` has only terms of even degree, then the terms of even degree of `a f` are those of
`a ρ(f)`. -/
theorem evenProj_isProjection : IsProjection (EvenPart K) (evenProj K) := by
  classical
  constructor
  · apply Subtype.ext
    ext m
    change (evenTerms 1).coeff m = (1 : MvPolynomial (Fin 2) K).coeff m
    rw [coeff_evenTerms]
    split_ifs with h
    · rfl
    · by_contra h'
      exact h ((mem_evenPart _).mp (EvenPart K).one_mem m fun e => h' e.symm)
  · intro a f
    apply Subtype.ext
    ext m
    change (evenTerms ((a : MvPolynomial (Fin 2) K) * f)).coeff m = ((a : MvPolynomial (Fin 2) K) * evenTerms f).coeff m
    rw [coeff_evenTerms, MvPolynomial.coeff_mul, MvPolynomial.coeff_mul]
    have key : ∀ p ∈ Finset.antidiagonal m, (a : MvPolynomial (Fin 2) K).coeff p.1 ≠ 0 →
        (IsEven p.2 ↔ IsEven m) := by
      intro p hp ha
      have h₁ : IsEven p.1 := (mem_evenPart _).mp a.2 p.1 ha
      rw [Finset.mem_antidiagonal] at hp
      rw [← hp]
      simp only [IsEven, add_apply] at h₁ ⊢
      rw [add_add_add_comm, Nat.even_add (n := p.2 0 + p.2 1)]
      tauto
    split_ifs with h
    · refine Finset.sum_congr rfl fun p hp => ?_
      by_cases ha : (a : MvPolynomial (Fin 2) K).coeff p.1 = 0
      · rw [ha, zero_mul, zero_mul]
      · rw [coeff_evenTerms, ite_eq_left ((key p hp ha).mpr h)]
    · refine (Finset.sum_eq_zero fun p hp => ?_).symm
      by_cases ha : (a : MvPolynomial (Fin 2) K).coeff p.1 = 0
      · rw [ha, zero_mul]
      · rw [coeff_evenTerms, ite_eq_right fun h' => h ((key p hp ha).mp h'), mul_zero]

/-- Step 1. The ring in (a) is Noetherian. -/
theorem evenPart_noetherian : IsNoetherianRing (EvenPart K) :=
  (retract (evenProj K) evenProj_isProjection).1

end EvenDegrees

section TwoPoints

open Polynomial

variable (K : Type*) [Field K]

/-- (b) The polynomials with `f(0) = f(1)`. -/
def EqualValues : Subring K[X] where
  carrier := {f | f.eval 0 = f.eval 1}
  zero_mem' := by simp
  one_mem' := by simp
  add_mem' := by
    intro f g (hf : _ = _) (hg : _ = _)
    change (f + g).eval 0 = (f + g).eval 1
    rw [eval_add, eval_add, hf, hg]
  neg_mem' := by
    intro f (hf : _ = _)
    change (-f).eval 0 = (-f).eval 1
    rw [eval_neg, eval_neg, hf]
  mul_mem' := by
    intro f g (hf : _ = _) (hg : _ = _)
    change (f * g).eval 0 = (f * g).eval 1
    rw [eval_mul, eval_mul, hf, hg]

/-- `u = x(x - 1)`. -/
noncomputable def u : K[X] := X * (X - 1)

/-- `v = x u`. -/
noncomputable def v : K[X] := X * u K

/-- The map `K[s, t] → K[x]` with `s ↦ u` and `t ↦ v`.  Its image is `K[u, v]`. -/
noncomputable def uv : MvPolynomial (Fin 2) K →ₐ[K] K[X] := MvPolynomial.aeval ![u K, v K]

variable {K}

/-- `K[u, v] ⊆ B`. -/
theorem uv_mem (p : MvPolynomial (Fin 2) K) : uv K p ∈ EqualValues K := by
  induction p using MvPolynomial.induction_on with
  | C a =>
    change (uv K _).eval 0 = (uv K _).eval 1
    simp [uv]
  | add p q hp hq =>
    rw [map_add]
    exact (EqualValues K).add_mem hp hq
  | mul_X p i hp =>
    rw [map_mul]
    refine (EqualValues K).mul_mem hp ?_
    change (uv K _).eval 0 = (uv K _).eval 1
    fin_cases i <;> simp [uv, u, v]

/-- As `x² = u + x`, every `g` is `p(u) + x q(u)`. -/
theorem two_parts (g : K[X]) : ∃ p q : K[X], g = p.comp (u K) + X * q.comp (u K) := by
  induction g using Polynomial.induction_on' with
  | add f g hf hg =>
    obtain ⟨p, q, h⟩ := hf
    obtain ⟨p', q', h'⟩ := hg
    refine ⟨p + p', q + q', ?_⟩
    rw [add_comp, add_comp]
    linear_combination h + h'
  | monomial n a =>
    induction n with
    | zero => exact ⟨C a, 0, by simp⟩
    | succ n ih =>
      obtain ⟨p, q, h⟩ := ih
      refine ⟨X * q, p + q, ?_⟩
      rw [← monomial_mul_X, h, mul_comp, X_comp, add_comp]
      have : (X : K[X]) ^ 2 = u K + X := by rw [u]; ring
      linear_combination q.comp (u K) * this

/-- A polynomial in `u` is in the image of `K[s, t]`. -/
theorem comp_u (p : K[X]) : uv K (Polynomial.aeval (MvPolynomial.X 0) p) = p.comp (u K) := by
  rw [← Polynomial.aeval_algHom_apply, comp_eq_aeval]
  simp [uv]

/-- `B ⊆ K[u, v]`. -/
theorem mem_uv (f : K[X]) (hf : f ∈ EqualValues K) : ∃ p, uv K p = f := by
  have h₀ : (f - C (f.eval 0)).eval 0 = 0 := by simp
  have h₁ : (f - C (f.eval 0)).eval 1 = 0 := by
    have : f.eval 0 = f.eval 1 := hf
    simp [this]
  obtain ⟨g₁, hg₁⟩ := dvd_iff_isRoot.mpr h₀
  have h₂ : g₁.eval 1 = 0 := by
    rw [hg₁] at h₁
    simpa using h₁
  obtain ⟨g, hg⟩ := dvd_iff_isRoot.mpr h₂
  have hfg : f = C (f.eval 0) + u K * g := by
    have : f - C (f.eval 0) = (X - C 0) * ((X - C 1) * g) := by rw [← hg]; exact hg₁
    rw [C_0, C_1] at this
    rw [u]
    linear_combination this
  obtain ⟨p, q, hpq⟩ := two_parts g
  refine ⟨MvPolynomial.C (f.eval 0) + MvPolynomial.X 0 * Polynomial.aeval (MvPolynomial.X 0) p +
    MvPolynomial.X 1 * Polynomial.aeval (MvPolynomial.X 0) q, ?_⟩
  have e₀ : uv K (MvPolynomial.X 0) = u K := by simp [uv]
  have e₁ : uv K (MvPolynomial.X 1) = X * u K := by simp [uv, v]
  have e₂ : uv K (MvPolynomial.C (f.eval 0)) = C (f.eval 0) := by simp [uv]
  rw [map_add, map_add, map_mul, map_mul, comp_u, comp_u, e₀, e₁, e₂]
  conv_rhs => rw [hfg, hpq]
  ring

/-- Step 2. The ring in (b) is Noetherian, as the image of `K[s, t]`. -/
theorem equalValues_noetherian : IsNoetherianRing (EqualValues K) :=
  isNoetherianRing_of_surjective (MvPolynomial (Fin 2) K) (EqualValues K)
    ((uv K).toRingHom.codRestrict (EqualValues K) uv_mem) fun f => by
      obtain ⟨p, hp⟩ := mem_uv f.1 f.2
      exact ⟨p, Subtype.ext hp⟩

end TwoPoints

section IntegerConstant

open Polynomial

/-- (c) The polynomials in `ℚ[x]` whose constant term is an integer. -/
noncomputable def IntegerConstant : Subring ℚ[X] := (Int.castRingHom ℚ).range.comap (constantCoeff (R := ℚ))

theorem mem_integerConstant (f : ℚ[X]) : f ∈ IntegerConstant ↔ ∃ z : ℤ, (z : ℚ) = f.coeff 0 :=
  Iff.rfl

/-- The element `x / 2ⁿ`. -/
noncomputable def half (n : ℕ) : IntegerConstant :=
  ⟨C (1 / 2 ^ n) * X, (mem_integerConstant _).mpr ⟨0, by simp⟩⟩

theorem half_eq (n : ℕ) : half n = 2 * half (n + 1) := by
  apply Subtype.ext
  change C (1 / 2 ^ n : ℚ) * X = 2 * (C (1 / 2 ^ (n + 1)) * X)
  have : (1 / 2 ^ n : ℚ) = 2 * (1 / 2 ^ (n + 1)) := by rw [pow_succ]; field_simp
  rw [this, C_mul, show (C 2 : ℚ[X]) = 2 from rfl]
  ring

/-- `x / 2ⁿ⁺¹` is not a multiple of `x / 2ⁿ`, because `1/2` is not in the ring. -/
theorem half_notMem (n : ℕ) : half (n + 1) ∉ Ideal.span {half n} := by
  intro h
  obtain ⟨f, hf⟩ := Ideal.mem_span_singleton.mp h
  have hf' : C (1 / 2 ^ (n + 1) : ℚ) * X = C (1 / 2 ^ n) * X * (f : ℚ[X]) := congrArg Subtype.val hf
  have hhalf : (f : ℚ[X]) = C (1 / 2) := by
    have h0 : (C (1 / 2 ^ n) * X : ℚ[X]) ≠ 0 :=
      mul_ne_zero (C_ne_zero.mpr (by positivity)) X_ne_zero
    apply mul_left_cancel₀ h0
    rw [← hf', pow_succ, mul_right_comm, ← C_mul]
    congr 2
    field_simp
  obtain ⟨z, hz⟩ := (mem_integerConstant _).mp f.2
  rw [hhalf, coeff_C_zero] at hz
  have : (2 * z : ℚ) = 1 := by rw [hz]; norm_num
  have : 2 * z = 1 := by exact_mod_cast this
  omega

/-- Step 3. The ring in (c) is not Noetherian. -/
theorem integerConstant_not : ¬ IsNoetherianRing IntegerConstant := by
  intro h
  obtain ⟨n, hn⟩ := monotone_stabilizes_iff_noetherian.mpr h
    ⟨fun n => Ideal.span {half n}, monotone_nat_of_le_succ fun n =>
      (Ideal.span_singleton_le_iff_mem _).mpr
        (Ideal.mem_span_singleton.mpr ⟨2, by rw [half_eq n, mul_comm]⟩)⟩
  have : Ideal.span {half n} = Ideal.span {half (n + 1)} := hn (n + 1) (Nat.le_succ n)
  exact half_notMem n (this ▸ Ideal.mem_span_singleton_self _)

end IntegerConstant

section Averages

variable {S : Type*} [CommRing S] (G : Subgroup (S ≃+* S))

/-- (d) The ring `S^G` of the elements that all of `G` leaves fixed. -/
def Fixed : Subring S where
  carrier := {s | ∀ σ ∈ G, σ s = s}
  zero_mem' := fun σ _ => map_zero σ
  one_mem' := fun σ _ => map_one σ
  add_mem' := fun ha hb σ hσ => by rw [map_add, ha σ hσ, hb σ hσ]
  neg_mem' := fun ha σ hσ => by rw [map_neg, ha σ hσ]
  mul_mem' := fun ha hb σ hσ => by rw [map_mul, ha σ hσ, hb σ hσ]

variable [Fintype G]

/-- An automorphism in `G` only permutes the terms of the sum. -/
theorem sum_fixed (s : S) (τ : S ≃+* S) (hτ : τ ∈ G) :
    τ (∑ σ : G, (σ : S ≃+* S) s) = ∑ σ : G, (σ : S ≃+* S) s := by
  rw [map_sum]
  exact Fintype.sum_equiv (Equiv.mulLeft (⟨τ, hτ⟩ : G)) _ _ fun σ => rfl

/-- The inverse `r` of `|G|` is fixed. -/
theorem inverse_fixed {n : ℕ} {r : S} (hr : (n : S) * r = 1) (τ : S ≃+* S) : τ r = r := by
  have h : (n : S) * τ r = 1 := by rw [← map_natCast τ n, ← map_mul, hr, map_one]
  calc τ r = (n * r) * τ r := by rw [hr, one_mul]
    _ = r * (n * τ r) := by ring
    _ = r := by rw [h, mul_one]

/-- The average over `G`. -/
noncomputable def average (r : S) (hr : (Fintype.card G : S) * r = 1) : S →+ Fixed G where
  toFun s := ⟨r * ∑ σ : G, (σ : S ≃+* S) s, fun τ hτ => by
    rw [map_mul, inverse_fixed hr, sum_fixed G s τ hτ]⟩
  map_zero' := Subtype.ext (by simp)
  map_add' s t := Subtype.ext (by simp [Finset.sum_add_distrib, mul_add])

theorem average_isProjection (r : S) (hr : (Fintype.card G : S) * r = 1) :
    IsProjection (Fixed G) (average G r hr) := by
  constructor
  · apply Subtype.ext
    change r * ∑ σ : G, (σ : S ≃+* S) 1 = 1
    simp only [map_one, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
    rw [mul_comm, hr]
  · intro a s
    apply Subtype.ext
    change r * ∑ σ : G, (σ : S ≃+* S) (a * s) = a * (r * ∑ σ : G, (σ : S ≃+* S) s)
    have : ∀ σ : G, (σ : S ≃+* S) (a * s) = a * (σ : S ≃+* S) s := fun σ => by
      rw [map_mul, a.2 σ σ.2]
    rw [Finset.sum_congr rfl fun σ _ => this σ, ← Finset.mul_sum]
    ring

end Averages

/-- Step 4. The ring in (d) is Noetherian. -/
theorem fixed_noetherian {S : Type*} [CommRing S] [IsNoetherianRing S] (G : Subgroup (S ≃+* S))
    [Finite G] (hG : IsUnit (Nat.card G : S)) : IsNoetherianRing (Fixed G) := by
  have := Fintype.ofFinite G
  rw [Nat.card_eq_fintype_card] at hG
  obtain ⟨r, hr⟩ := hG.exists_right_inv
  exact (retract (average G r hr) (average_isProjection G r hr)).1

universe u₁ u₂

/-- `x.ring.climb.parts.solution`: the rings in (a) and (b) are Noetherian, the ring in (c) is not,
and in (d) the ring `S^G` is Noetherian. -/
theorem parts :
    (∀ (K : Type u₁) [Field K], IsNoetherianRing (EvenPart K)) ∧
    (∀ (K : Type u₁) [Field K], IsNoetherianRing (EqualValues K)) ∧
    ¬ IsNoetherianRing IntegerConstant ∧
    ∀ (S : Type u₂) [CommRing S] [IsNoetherianRing S] (G : Subgroup (S ≃+* S)) [Finite G],
      IsUnit (Nat.card G : S) → IsNoetherianRing (Fixed G) :=
  ⟨fun _ _ => evenPart_noetherian, fun _ _ => equalValues_noetherian, integerConstant_not,
    fun _ _ _ G _ hG => fixed_noetherian G hG⟩

end Arche.Lessons.Next.N9Climb.Parts
