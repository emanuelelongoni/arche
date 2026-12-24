import Arche.Lessons.ExactSequences.Projective
import Mathlib.RingTheory.ClassGroup.Basic
import Mathlib.RingTheory.DedekindDomain.Factorization
import Mathlib.Tactic

/-!
# The sum of two ideals of a Dedekind domain

Steps 1 and 2 of ring.projective.dedekind.proof: nonzero ideals are projective, and
`I ⊕ J ≅ R ⊕ IJ`.
-/

open Module nonZeroDivisors

namespace Arche.Lessons.MissingAlgebra.Modules.TwoIdeals

universe u

section
variable {R : Type u} [CommRing R] [IsDedekindDomain R]

/-- The nonzero ideals. -/
abbrev NZ (R : Type u) [CommRing R] := (Ideal R)⁰

lemma ne (I : NZ R) : (I : Ideal R) ≠ ⊥ := mem_nonZeroDivisors_iff_ne_zero.mp I.2

/-- The class of an ideal, written additively. -/
noncomputable def cl (I : NZ R) : Additive (ClassGroup R) := Additive.ofMul (ClassGroup.mk0 I)

lemma cl_mul (I J : NZ R) : cl (I * J) = cl I + cl J := by
  rw [cl, map_mul]; rfl

/-! ### Step 1 -/

/-- Step 1. A nonzero ideal is projective: with `∑ a_i b_i = 1` it is a summand of `Rⁿ`. -/
lemma ideal_projective (I : NZ R) : Module.Projective R (I : Ideal R) := by
  classical
  let K := FractionRing R
  let J : FractionalIdeal R⁰ K := ((I : Ideal R) : FractionalIdeal R⁰ K)
  have J0 : J ≠ 0 := FractionalIdeal.coeIdeal_ne_zero.mpr (ne I)
  have one : (1 : K) ∈ (J * J⁻¹ : FractionalIdeal R⁰ K) := by
    rw [mul_inv_cancel₀ J0]; exact FractionalIdeal.one_mem_one R⁰
  -- `1 = ∑ a_i b_i` with `a_i ∈ I` and `b_i ∈ I⁻¹`.
  have one : (1 : K) ∈ (J : Submodule R K) * (J⁻¹ : FractionalIdeal R⁰ K) := by
    rwa [← FractionalIdeal.coeToSubmodule_mul]
  obtain ⟨n, a, b, ha, hb, e⟩ : ∃ (n : ℕ) (a b : Fin n → K), (∀ i, a i ∈ (J : Submodule R K)) ∧
      (∀ i, b i ∈ ((J⁻¹ : FractionalIdeal R⁰ K) : Submodule R K)) ∧ ∑ i, a i * b i = 1 := by
    refine Submodule.mul_induction_on' (C := fun r _ => ∃ (n : ℕ) (a b : Fin n → K),
      (∀ i, a i ∈ (J : Submodule R K)) ∧
      (∀ i, b i ∈ ((J⁻¹ : FractionalIdeal R⁰ K) : Submodule R K)) ∧ ∑ i, a i * b i = r)
      (fun a ha b hb => ⟨1, fun _ => a, fun _ => b, fun _ => ha, fun _ => hb, by simp⟩) ?_ one
    rintro x - y - ⟨n, a, b, ha, hb, rfl⟩ ⟨m, a', b', ha', hb', rfl⟩
    refine ⟨n + m, Fin.append a a', Fin.append b b', fun i => ?_, fun i => ?_, ?_⟩
    · refine Fin.addCases (fun i => ?_) (fun i => ?_) i <;> simp [ha, ha']
    · refine Fin.addCases (fun i => ?_) (fun i => ?_) i <;> simp [hb, hb']
    · simp [Fin.sum_univ_add]
  have pre (i : Fin n) : ∃ c : (I : Ideal R), algebraMap R K c = a i := by
    obtain ⟨c, hc, e⟩ := (FractionalIdeal.mem_coeIdeal R⁰).mp (ha i)
    exact ⟨⟨c, hc⟩, e⟩
  choose c hc using pre
  have int (i : Fin n) (x : (I : Ideal R)) : ∃ r : R, algebraMap R K r = algebraMap R K x * b i := by
    have : algebraMap R K x * b i ∈ (J * J⁻¹ : FractionalIdeal R⁰ K) :=
      FractionalIdeal.mul_mem_mul (FractionalIdeal.mem_coeIdeal_of_mem R⁰ x.2) (hb i)
    rw [mul_inv_cancel₀ J0] at this
    exact (FractionalIdeal.mem_one_iff R⁰).mp this
  choose r hr using int
  have inj := IsFractionRing.injective R K
  -- The maps `x ↦ (x b_i)` and `(r_i) ↦ ∑ r_i a_i`.
  let s : (I : Ideal R) →ₗ[R] Fin n → R :=
    { toFun := fun x i => r i x
      map_add' := fun x y => funext fun i => inj (by simp [hr, add_mul])
      map_smul' := fun t x => funext fun i => inj (by simp [hr, mul_assoc]) }
  let p : (Fin n → R) →ₗ[R] (I : Ideal R) := Fintype.linearCombination R c
  refine Module.Projective.of_split s p (LinearMap.ext fun x => Subtype.ext (inj ?_))
  have : algebraMap R K (∑ i, r i x * (c i : R)) = algebraMap R K x := by
    rw [map_sum, ← mul_one (algebraMap R K x), ← e, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_mul, hr, hc]; ring
  simpa [p, s, Fintype.linearCombination_apply] using this

/-! ### Step 2 -/

omit [IsDedekindDomain R] in
/-- A surjection onto the ring splits, by our certificate of mod.exact.projective. -/
lemma split {B : Type u} [AddCommGroup B] [Module R B] (g : B →ₗ[R] R)
    (hg : Function.Surjective g) : Nonempty (B ≃ₗ[R] R × LinearMap.ker g) := by
  have c := ExactSequences.Projective.certificate R R
  have ex := LinearMap.exact_subtype_ker_map g
  obtain ⟨s, hs⟩ := c.2.1 (c.2.2.2 ⟨PUnit, inferInstance, inferInstance, inferInstance⟩)
    (LinearMap.ker g).subtype g (LinearMap.ker g).subtype_injective ex hg
  exact ⟨(ex.splitSurjectiveEquiv (LinearMap.ker g).subtype_injective ⟨s, hs⟩).val.trans
    (LinearEquiv.prodComm R _ _)⟩

omit [IsDedekindDomain R] in
/-- Step 2 for `I + J = R`: the kernel of `(x, y) ↦ x - y` is `I ∩ J = IJ`. -/
lemma coprime {I J : Ideal R} (h : I ⊔ J = ⊤) : Nonempty ((I × J) ≃ₗ[R] R × (I * J : Ideal R)) := by
  let g : (I × J) →ₗ[R] R := I.subtype.comp (LinearMap.fst R I J) -
    J.subtype.comp (LinearMap.snd R I J)
  have hg (x : I × J) : g x = x.1 - x.2 := rfl
  have onto : Function.Surjective g := by
    intro r
    obtain ⟨x, hx, y, hy, e⟩ := Submodule.mem_sup.mp (h ▸ Submodule.mem_top : r ∈ I ⊔ J)
    exact ⟨(⟨x, hx⟩, ⟨-y, J.neg_mem hy⟩), by rw [hg]; simpa using e⟩
  have cap : I ⊓ J = I * J := by
    refine le_antisymm ?_ Ideal.mul_le_inf
    calc I ⊓ J = (I ⊓ J) * (I ⊔ J) := by rw [h, Ideal.mul_top]
      _ = (I ⊓ J) * I ⊔ (I ⊓ J) * J := Ideal.mul_sup _ _ _
      _ ≤ I * J := sup_le (by rw [mul_comm]; exact Ideal.mul_mono_right inf_le_right)
          (Ideal.mul_mono_left inf_le_left)
  let k : LinearMap.ker g ≃ₗ[R] (I ⊓ J : Ideal R) :=
    { toFun := fun x => ⟨x.1.1, x.1.1.2, by
        have : (x.1.1 : R) = x.1.2 := sub_eq_zero.mp x.2
        rw [this]; exact x.1.2.2⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      invFun := fun z => ⟨(⟨z, z.2.1⟩, ⟨z, z.2.2⟩), sub_self (z : R)⟩
      left_inv := fun x => Subtype.ext (Prod.ext rfl (Subtype.ext (sub_eq_zero.mp x.2)))
      right_inv := fun _ => rfl }
  obtain ⟨e⟩ := split g onto
  exact ⟨e.trans ((LinearEquiv.refl R R).prodCongr (k.trans (LinearEquiv.ofEq _ _ cap)))⟩

/-- `aI = bJ` with `a, b ≠ 0` gives `I ≅ J`. -/
lemma scale {I J : Ideal R} {a b : R} (ha : a ≠ 0) (hb : b ≠ 0)
    (h : Ideal.span {a} * I = Ideal.span {b} * J) : Nonempty (I ≃ₗ[R] J) := by
  have m {c : R} (hc : c ≠ 0) (L : Ideal R) :
      Nonempty (L ≃ₗ[R] (Ideal.span {c} * L : Ideal R)) := by
    refine ⟨(Submodule.equivMapOfInjective (LinearMap.mulLeft R c)
      (mul_right_injective₀ hc) L).trans (LinearEquiv.ofEq _ _ (Submodule.ext fun x => ?_))⟩
    rw [Ideal.mem_span_singleton_mul]; rfl
  obtain ⟨e⟩ := m ha I
  obtain ⟨f⟩ := m hb J
  exact ⟨e.trans ((LinearEquiv.ofEq _ _ h).trans f.symm)⟩

/-- Ideals in one class are isomorphic modules. -/
lemma iso_of_cl {I J : NZ R} (h : cl I = cl J) : Nonempty ((I : Ideal R) ≃ₗ[R] (J : Ideal R)) := by
  obtain ⟨a, b, ha, hb, e⟩ := ClassGroup.mk0_eq_mk0_iff.mp (Additive.ofMul.injective h)
  exact scale ha hb e

/-- Step 2. For nonzero ideals `I ⊕ J ≅ R ⊕ IJ`. -/
lemma product (I J : NZ R) :
    Nonempty ((I.1 × J.1) ≃ₗ[R] R × (I * J).1) := by
  by_cases top : (I : Ideal R) = ⊤
  · exact coprime (by rw [top, top_sup_eq])
  -- `J J' = (c)`.
  obtain ⟨c, hc, c0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot (ne J)
  obtain ⟨J', hJ'⟩ := Ideal.dvd_iff_le.mpr ((Ideal.span_singleton_le_iff_mem _).mpr hc)
  have J'0 : J' ≠ ⊥ := by
    rintro rfl
    rw [Ideal.mul_bot, Ideal.span_singleton_eq_bot] at hJ'
    exact c0 hJ'
  -- `(b) = J' L` with `I + L = R`, by the lemma on two generators.
  obtain ⟨b, hb⟩ := IsDedekindDomain.exists_sup_span_eq (I := J' * I.1) (J := J') Ideal.mul_le_left
    (mul_ne_zero J'0 (ne I))
  obtain ⟨L, hL⟩ := Ideal.dvd_iff_le.mpr (hb ▸ le_sup_right : Ideal.span {b} ≤ J')
  have IL : (I : Ideal R) ⊔ L = ⊤ := by
    rw [hL, ← Ideal.mul_sup] at hb
    exact mul_left_cancel₀ J'0 (hb.trans (Ideal.mul_top J').symm)
  have b0 : b ≠ 0 := by
    rintro rfl
    have : L = ⊥ := by
      rw [Ideal.span_singleton_eq_bot.mpr rfl] at hL
      exact (mul_eq_zero.mp hL.symm).resolve_left J'0
    rw [this, sup_bot_eq] at IL
    exact top IL
  -- `c L = b J`, so `L ≅ J` and `IL ≅ IJ`.
  have key : Ideal.span {c} * L = Ideal.span {b} * J := by rw [hJ', hL]; ring
  obtain ⟨f⟩ := scale c0 b0 key
  obtain ⟨g⟩ := scale (I := I.1 * L) (J := I.1 * J.1) c0 b0 (by
    rw [mul_left_comm, key, mul_left_comm])
  obtain ⟨e⟩ := coprime IL
  exact ⟨((LinearEquiv.refl R _).prodCongr f.symm).trans
    (e.trans ((LinearEquiv.refl R R).prodCongr g))⟩

end

end Arche.Lessons.MissingAlgebra.Modules.TwoIdeals
