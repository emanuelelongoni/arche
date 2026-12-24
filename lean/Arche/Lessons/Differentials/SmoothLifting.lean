import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.Algebra.Module.Projective
import Mathlib.RingTheory.FinitePresentation
import Mathlib.Tactic
import Arche.Lessons.Differentials.Sequences
import Arche.Lessons.Differentials.KaehlerSymbols

/-!
# When every homomorphism can be lifted

Certificate of `ring.differentials.smooth-lifting.proof`.
-/

namespace Arche.Lessons.Differentials.SmoothLifting

open Arche.Lessons.Differentials KaehlerDifferential TensorProduct MvPolynomial Sequences

universe u w

variable {R : Type u} [CommRing R] {n : ℕ} (I : Ideal (MvPolynomial (Fin n) R))

section Delta

/-- The vector of the classes of `∂ᵢ g` in the free module with the basis `dx₁, …, dxₙ`. -/
noncomputable def grad (g : MvPolynomial (Fin n) R) : Fin n → MvPolynomial (Fin n) R ⧸ I :=
  fun i => Ideal.Quotient.mk I (pderiv i g)

/-- `B ⊗ Ω[P⁄R] = ⨁ B dxᵢ`, where `1 ⊗ dg` corresponds to `∑ ∂ᵢg dxᵢ`. -/
theorem exists_coordinates :
    ∃ e : (MvPolynomial (Fin n) R ⧸ I) ⊗[MvPolynomial (Fin n) R] Ω[MvPolynomial (Fin n) R⁄R]
        ≃ₗ[MvPolynomial (Fin n) R ⧸ I] (Fin n → MvPolynomial (Fin n) R ⧸ I),
      ∀ g, e (1 ⊗ₜ D R _ g) = grad I g := by
  let D₀ : Derivation R (MvPolynomial (Fin n) R) (Fin n → MvPolynomial (Fin n) R ⧸ I) :=
    Derivation.mk'
      { toFun := grad I
        map_add' := fun g h => by funext i; simp only [grad, map_add, Pi.add_apply]
        map_smul' := fun a g => by
          funext i; simp only [grad, Derivation.map_smul, Pi.smul_apply]; rfl } fun g h => by
      funext i
      change Ideal.Quotient.mk I (pderiv i (g * h)) = _
      simp only [Derivation.leibniz, smul_eq_mul, map_add, map_mul]
      rfl
  obtain ⟨l, hl, hlu⟩ := oneD_universal R I _ D₀
  have hl' (g : MvPolynomial (Fin n) R) : l (1 ⊗ₜ D R _ g) = grad I g := hl g
  let k : (Fin n → MvPolynomial (Fin n) R ⧸ I) →ₗ[MvPolynomial (Fin n) R ⧸ I]
      (MvPolynomial (Fin n) R ⧸ I) ⊗[MvPolynomial (Fin n) R] Ω[MvPolynomial (Fin n) R⁄R] :=
    Fintype.linearCombination _ fun i => 1 ⊗ₜ D R _ (X i)
  have hk (g : MvPolynomial (Fin n) R) : k (grad I g) = 1 ⊗ₜ D R _ g := by
    refine (Fintype.linearCombination_apply _ _ _).trans ?_
    refine Eq.trans ?_ (KaehlerSymbols.derivation_eq_sum (oneD R I) g).symm
    exact Finset.sum_congr rfl fun i _ =>
      algebraMap_smul (MvPolynomial (Fin n) R ⧸ I) (pderiv i g) _
  have h1 : k ∘ₗ l = LinearMap.id := by
    exact (oneD_universal R I _ (oneD R I)).unique
      (fun g => by rw [LinearMap.comp_apply, hl', hk]; rfl) (fun g => rfl)
  have h2 : l ∘ₗ k = LinearMap.id := by
    refine LinearMap.pi_ext' fun i => LinearMap.ext_ring ?_
    have hX : grad I (X i) = Pi.single i 1 := by
      funext j
      rcases eq_or_ne j i with rfl | hj
      · rw [grad, pderiv_X_self, map_one, Pi.single_eq_same]
      · rw [grad, pderiv_X_of_ne hj.symm, map_zero, Pi.single_eq_of_ne hj]
    change l (k (Pi.single i 1)) = Pi.single i 1
    rw [← hX, hk, hl']
  exact ⟨LinearEquiv.ofLinearMap l k h2 h1, hl'⟩

/-- The identification of `B ⊗ Ω[P⁄R]` with the free module. -/
noncomputable def coordinates := (exists_coordinates I).choose

theorem coordinates_apply (g : MvPolynomial (Fin n) R) :
    coordinates I (1 ⊗ₜ D R _ g) = grad I g := (exists_coordinates I).choose_spec g

/-- The map `δ : I/I² → ⨁ B dxᵢ` with `δ(f) = ∑ ∂ᵢf dxᵢ`. -/
noncomputable def jac : I.Cotangent →ₗ[MvPolynomial (Fin n) R ⧸ I]
    (Fin n → MvPolynomial (Fin n) R ⧸ I) :=
  (coordinates I).toLinearMap ∘ₗ delta R I

theorem jac_apply (f : I) (i : Fin n) :
    jac I (I.toCotangent f) i = Ideal.Quotient.mk I (pderiv i (f : MvPolynomial (Fin n) R)) :=
  congrFun (coordinates_apply I f) i

theorem leftInverse_iff :
    (∃ r : (Fin n → MvPolynomial (Fin n) R ⧸ I) →ₗ[MvPolynomial (Fin n) R ⧸ I] I.Cotangent,
      r ∘ₗ jac I = LinearMap.id) ↔
    ∃ r : (MvPolynomial (Fin n) R ⧸ I) ⊗[MvPolynomial (Fin n) R] Ω[MvPolynomial (Fin n) R⁄R]
      →ₗ[MvPolynomial (Fin n) R ⧸ I] I.Cotangent, r ∘ₗ delta R I = LinearMap.id := by
  constructor
  · rintro ⟨r, hr⟩
    exact ⟨r ∘ₗ (coordinates I).toLinearMap, hr⟩
  · rintro ⟨r, hr⟩
    refine ⟨r ∘ₗ (coordinates I).symm.toLinearMap, LinearMap.ext fun t => ?_⟩
    change r ((coordinates I).symm (coordinates I (delta R I t))) = t
    rw [LinearEquiv.symm_apply_apply]
    exact LinearMap.congr_fun hr t

end Delta

section Splitting

/-- The kernel `I/I²` of `P/I² → P/I` has the square `0`. -/
theorem ker_toQuot_sq {P : Type u} [CommRing P] [Algebra R P] (I : Ideal P) :
    (RingHom.ker (toQuot R I).toRingHom) ^ 2 = ⊥ := by
  refine eq_bot_iff.2 ((pow_two (RingHom.ker (toQuot R I).toRingHom)).le.trans
    (Ideal.mul_le.2 fun x hx y hy => ?_))
  obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective x
  obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective y
  have hx' : x ∈ I := Ideal.Quotient.eq_zero_iff_mem.1 hx
  have hy' : y ∈ I := Ideal.Quotient.eq_zero_iff_mem.1 hy
  rw [Ideal.mem_bot, ← map_mul, Ideal.Quotient.eq_zero_iff_mem, pow_two]
  exact Ideal.mul_mem_mul hx' hy'

/-- If `B` is formally smooth, a surjection `p : Q → B` whose kernel has the square `0` has a
section: the identity of `B = Q/N` has a lifting. -/
theorem section_of_surjective {Q B : Type u} [CommRing Q] [CommRing B] [Algebra R Q] [Algebra R B]
    (p : Q →ₐ[R] B) (hp : Function.Surjective p) (hN : (RingHom.ker p.toRingHom) ^ 2 = ⊥)
    (h : Smooth'.{u, u, u} R B) : ∃ s : B →ₐ[R] Q, p.comp s = AlgHom.id R B := by
  let e : (Q ⧸ RingHom.ker p.toRingHom) ≃ₐ[R] B := Ideal.quotientKerAlgEquivOfSurjective hp
  have he (x : Q) : e (Ideal.Quotient.mk _ x) = p x := rfl
  obtain ⟨s, hs⟩ := h _ _ hN e.symm.toAlgHom
  refine ⟨s, AlgHom.ext fun b => ?_⟩
  have h1 := congrArg e (hs b)
  rw [he] at h1
  exact h1.trans (e.apply_symm_apply b)

/-- Step 1: lift the identity of `B` to `P/I²`. This is a section. -/
theorem section_of_smooth {P : Type u} [CommRing P] [Algebra R P] (I : Ideal P)
    (h : Smooth'.{u, u, u} R (P ⧸ I)) :
    ∃ s : (P ⧸ I) →ₐ[R] (P ⧸ I ^ 2), (toQuot R I).comp s = AlgHom.id R (P ⧸ I) :=
  section_of_surjective (toQuot R I) (fun c => by
    obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective c
    exact ⟨Ideal.Quotient.mk _ b, toQuot_mk R I b⟩) (ker_toQuot_sq I) h

/-- Step 1: if `δ` has a left inverse, `0 → I/I² → ⨁ B dxᵢ → Ω → 0` is exact and splits, so `Ω`
is a direct summand of a free module. -/
theorem projective_of_leftInverse
    (r : (MvPolynomial (Fin n) R ⧸ I) ⊗[MvPolynomial (Fin n) R] Ω[MvPolynomial (Fin n) R⁄R]
      →ₗ[MvPolynomial (Fin n) R ⧸ I] I.Cotangent) (hr : r ∘ₗ delta R I = LinearMap.id) :
    Module.Projective (MvPolynomial (Fin n) R ⧸ I) Ω[(MvPolynomial (Fin n) R ⧸ I)⁄R] := by
  obtain ⟨hex, hsur⟩ := quotient_exact R I
  have : Module.Projective (MvPolynomial (Fin n) R ⧸ I)
      ((MvPolynomial (Fin n) R ⧸ I) ⊗[MvPolynomial (Fin n) R] Ω[MvPolynomial (Fin n) R⁄R]) :=
    Module.Projective.of_equiv (coordinates I).symm
  set p := mapBaseChange R (MvPolynomial (Fin n) R) (MvPolynomial (Fin n) R ⧸ I)
  let q := LinearMap.id - delta R I ∘ₗ r
  have hq : LinearMap.ker p ≤ LinearMap.ker q := by
    intro x hx
    obtain ⟨t, rfl⟩ := (hex x).1 hx
    have : r (delta R I t) = t := LinearMap.congr_fun hr t
    change delta R I t - delta R I (r (delta R I t)) = 0
    rw [this, sub_self]
  let i := (LinearMap.ker p).liftQ q hq ∘ₗ (p.quotKerEquivOfSurjective hsur).symm.toLinearMap
  refine Module.Projective.of_split i p (LinearMap.ext fun y => ?_)
  obtain ⟨x, rfl⟩ := hsur y
  have hx : (p.quotKerEquivOfSurjective hsur).symm (p x) = Submodule.Quotient.mk x := by
    rw [LinearEquiv.symm_apply_eq]; rfl
  change p ((LinearMap.ker p).liftQ q hq ((p.quotKerEquivOfSurjective hsur).symm (p x))) = p x
  rw [hx, Submodule.liftQ_apply]
  change p (x - delta R I (r x)) = p x
  rw [map_sub, (hex _).2 ⟨r x, rfl⟩, sub_zero]

/-- **Step 2**: a left inverse gives liftings. -/
theorem smooth_of_leftInverse
    (r : (MvPolynomial (Fin n) R ⧸ I) ⊗[MvPolynomial (Fin n) R] Ω[MvPolynomial (Fin n) R⁄R]
      →ₗ[MvPolynomial (Fin n) R ⧸ I] I.Cotangent) (hr : r ∘ₗ delta R I = LinearMap.id) :
    Smooth'.{u, u, w} R (MvPolynomial (Fin n) R ⧸ I) := by
  intro C _ _ N hN φ
  choose c hc using fun i => Ideal.Quotient.mk_surjective (φ (Ideal.Quotient.mk I (X i)))
  let χ : MvPolynomial (Fin n) R →ₐ[R] C := aeval c
  let φP : MvPolynomial (Fin n) R →ₐ[R] C ⧸ N := φ.comp (Ideal.Quotient.mkₐ R I)
  have hχ (g : MvPolynomial (Fin n) R) : Ideal.Quotient.mk N (χ g) = φP g := by
    have : (Ideal.Quotient.mkₐ R N).comp χ = φP := MvPolynomial.algHom_ext fun i => by
      rw [AlgHom.comp_apply, aeval_X]; exact hc i
    exact AlgHom.congr_fun this g
  have hχI (f : MvPolynomial (Fin n) R) (hf : f ∈ I) : χ f ∈ N := by
    rw [← Ideal.Quotient.eq_zero_iff_mem, hχ]
    exact (congrArg φ (Ideal.Quotient.eq_zero_iff_mem.2 hf)).trans (map_zero φ)
  -- the map `I/I² → N` that `χ` gives
  choose t ht using fun f : I => SquareZero.exists_incl hN φP (hχI f f.2)
  let χI : I →ₗ[MvPolynomial (Fin n) R] SquareZero.Small hN φP :=
    { toFun := t
      map_add' := fun f g => SquareZero.incl_injective hN φP (by
        rw [map_add, ht, ht, ht, Submodule.coe_add, map_add])
      map_smul' := fun g f => SquareZero.incl_injective hN φP (by
        rw [RingHom.id_apply, SquareZero.incl_smul hN φP g (χ g) (hχ g), ht, ht,
          Submodule.coe_smul, smul_eq_mul, map_mul]) }
  have hχI' (f : I) : SquareZero.incl hN φP (χI f) = χ f := ht f
  let χb : I.Cotangent →ₗ[MvPolynomial (Fin n) R] SquareZero.Small hN φP :=
    Ideal.Cotangent.lift χI fun f g => SquareZero.incl_injective hN φP (by
      rw [hχI', map_zero]
      change χ (f.1 * g.1) = 0
      rw [map_mul]
      exact mul_eq_zero_of_sq hN (hχI f f.2) (hχI g g.2))
  -- the derivation `D(g) = χ̄(r(∑ ∂ᵢg dxᵢ))`
  let D₀ : Derivation R (MvPolynomial (Fin n) R) (SquareZero.Small hN φP) :=
    (χb ∘ₗ r.restrictScalars (MvPolynomial (Fin n) R)).compDer (oneD R I)
  have hD (f : MvPolynomial (Fin n) R) (hf : f ∈ I) : SquareZero.incl hN φP (D₀ f) = χ f := by
    have h1 : r (1 ⊗ₜ D R _ f) = I.toCotangent ⟨f, hf⟩ :=
      LinearMap.congr_fun hr (I.toCotangent ⟨f, hf⟩)
    change SquareZero.incl hN φP (χb (r (1 ⊗ₜ D R _ f))) = _
    rw [h1]
    exact hχI' ⟨f, hf⟩
  obtain ⟨χ', hχ'lift, hχ'⟩ := (SquareZero.lifts_iff hN φP χ hχ).1 (-D₀)
  have h0 (f : MvPolynomial (Fin n) R) (hf : f ∈ I) : χ' f = 0 := by
    rw [hχ', neg_apply, map_neg, hD f hf, add_neg_cancel]
  refine ⟨Ideal.Quotient.liftₐ I χ' h0, fun b => ?_⟩
  obtain ⟨g, rfl⟩ := Ideal.Quotient.mk_surjective b
  exact hχ'lift g

end Splitting

section Minors

variable {S : Type*} [CommRing S] {c : ℕ}

/-- The adjugate matrix of `J_T`, filled up with rows `0`, is `Q_T` with `J Q_T = det(J_T) 1`. -/
theorem exists_rightInverse_minor (J : Matrix (Fin c) (Fin n) S) (T : Fin c → Fin n) :
    ∃ Q : Matrix (Fin n) (Fin c) S, J * Q = (J.submatrix id T).det • 1 := by
  let E : Matrix (Fin n) (Fin c) S := Matrix.of fun i l => if i = T l then 1 else 0
  have hE : J * E = J.submatrix id T := by
    ext j l
    simp [E, Matrix.mul_apply]
  exact ⟨E * (J.submatrix id T).adjugate, by
    rw [← Matrix.mul_assoc, hE, Matrix.mul_adjugate]⟩

/-- If the minors generate the ring, `J` has a right inverse. The sets of `c` columns are the
increasing maps `T` from `c` indices to `n`. -/
theorem exists_rightInverse (J : Matrix (Fin c) (Fin n) S)
    (h : Ideal.span (Set.range fun T : Fin c ↪o Fin n => (J.submatrix id T).det) = ⊤) :
    ∃ Q : Matrix (Fin n) (Fin c) S, J * Q = 1 := by
  have : Finite (Fin c ↪o Fin n) := 
    Finite.of_injective (fun T : Fin c ↪o Fin n => (T : Fin c → Fin n)) DFunLike.coe_injective
  have := Fintype.ofFinite (Fin c ↪o Fin n)
  obtain ⟨a, ha⟩ := Ideal.mem_span_range_iff_exists_fun.1 ((Ideal.eq_top_iff_one _).1 h)
  choose Q hQ using fun T : Fin c ↪o Fin n => exists_rightInverse_minor J T
  refine ⟨∑ T, a T • Q T, ?_⟩
  rw [Matrix.mul_sum]
  simp_rw [Matrix.mul_smul, hQ, smul_smul]
  rw [← Finset.sum_smul, ha, one_smul]

/-- `g(c + m) = g(c) + ∑ ∂ᵢg(c) mᵢ` if the products of the `mᵢ` are `0`. -/
theorem taylor {C : Type w} [CommRing C] [Algebra R C] (a m : Fin n → C)
    (hm : ∀ i j, m i * m j = 0) (g : MvPolynomial (Fin n) R) :
    aeval (a + m) g = aeval a g + ∑ i, aeval a (pderiv i g) * m i := by
  induction g using MvPolynomial.induction_on with
  | C r => simp
  | add p q hp hq =>
    simp only [map_add, add_mul, Finset.sum_add_distrib, hp, hq]; ring
  | mul_X p k hp =>
    have h1 : (∑ i, aeval a (pderiv i p) * m i) * m k = 0 := by
      rw [Finset.sum_mul]
      exact Finset.sum_eq_zero fun i _ => by rw [mul_assoc, hm, mul_zero]
    have h2 : ∑ i, aeval a (pderiv i (p * X k)) * m i =
        aeval a p * m k + a k * ∑ i, aeval a (pderiv i p) * m i := by
      simp only [Derivation.leibniz, smul_eq_mul, map_add, map_mul, aeval_X, add_mul,
        Finset.sum_add_distrib, Finset.mul_sum, mul_assoc]
      congr 1
      rw [Finset.sum_eq_single k]
      · rw [pderiv_X_self, map_one, one_mul]
      · intro i _ hi
        rw [pderiv_X_of_ne hi.symm, map_zero, zero_mul, mul_zero]
      · exact fun h => absurd (Finset.mem_univ k) h
    rw [map_mul, map_mul, aeval_X, aeval_X, hp, h2, Pi.add_apply]
    linear_combination h1

/-- **Step 3**: if `I = (f₁, …, f_c)` and the `c` by `c` minors of `(∂ᵢf_j)` generate `B`, then
`B` is formally smooth. -/
theorem smooth_of_minors (f : Fin c → MvPolynomial (Fin n) R) (hI : I = Ideal.span (Set.range f))
    (h : Ideal.span (Set.range fun T : Fin c ↪o Fin n =>
      ((Matrix.of fun j i => Ideal.Quotient.mk I (pderiv i (f j))).submatrix id T).det) = ⊤) :
    Smooth'.{u, u, w} R (MvPolynomial (Fin n) R ⧸ I) := by
  obtain ⟨Q, hQ⟩ := exists_rightInverse _ h
  intro C _ _ N hN φ
  choose a ha using fun i => Ideal.Quotient.mk_surjective (φ (Ideal.Quotient.mk I (X i)))
  have hχ (g : MvPolynomial (Fin n) R) :
      Ideal.Quotient.mk N (aeval a g) = φ (Ideal.Quotient.mk I g) := by
    have : (Ideal.Quotient.mkₐ R N).comp (aeval a) = φ.comp (Ideal.Quotient.mkₐ R I) :=
      MvPolynomial.algHom_ext fun i => by rw [AlgHom.comp_apply, aeval_X]; exact ha i
    exact AlgHom.congr_fun this g
  let e : Fin c → C := fun j => aeval a (f j)
  have he (j : Fin c) : e j ∈ N := by
    have hf : f j ∈ I := by rw [hI]; exact Ideal.subset_span (Set.mem_range_self j)
    rw [← Ideal.Quotient.eq_zero_iff_mem, hχ, Ideal.Quotient.eq_zero_iff_mem.2 hf, map_zero]
  choose Q' hQ' using fun i k => Ideal.Quotient.mk_surjective (φ (Q i k))
  let m : Fin n → C := fun i => -∑ k, Q' i k * e k
  have hm (i : Fin n) : m i ∈ N :=
    neg_mem (sum_mem fun k _ => Ideal.mul_mem_left _ _ (he k))
  -- the matrix of the `∂ᵢf_j(a)` times `Q'` is `1` modulo `N`
  have hJQ (j k : Fin c) :
      (∑ i, aeval a (pderiv i (f j)) * Q' i k) - (1 : Matrix (Fin c) (Fin c) C) j k ∈ N := by
    rw [← Ideal.Quotient.eq, map_sum]
    have h1 := congrArg φ (congrFun (congrFun hQ j) k)
    rw [Matrix.mul_apply, map_sum] at h1
    simp only [map_mul, Matrix.of_apply] at h1
    simp only [map_mul, hχ, hQ', h1, Matrix.one_apply]
    split_ifs
    · rw [map_one, map_one]
    · rw [map_zero, map_zero]
  have hroot (j : Fin c) : aeval (a + m) (f j) = 0 := by
    rw [taylor a m (fun i i' => mul_eq_zero_of_sq hN (hm i) (hm i')) (f j)]
    have h2 : ∑ i, aeval a (pderiv i (f j)) * m i =
        -∑ k, (∑ i, aeval a (pderiv i (f j)) * Q' i k) * e k := by
      simp only [m, mul_neg, Finset.sum_neg_distrib, Finset.mul_sum, Finset.sum_mul, mul_assoc]
      rw [Finset.sum_comm]
    have h3 : ∑ k, (∑ i, aeval a (pderiv i (f j)) * Q' i k) * e k = e j := by
      have h4 (k : Fin c) : (∑ i, aeval a (pderiv i (f j)) * Q' i k) * e k =
          (1 : Matrix (Fin c) (Fin c) C) j k * e k := by
        rw [← sub_eq_zero, ← sub_mul]
        exact mul_eq_zero_of_sq hN (hJQ j k) (he k)
      simp only [h4, Matrix.one_apply, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq,
        Finset.mem_univ, ite_true]
    rw [h2, h3]
    exact add_neg_cancel _
  have h0 (g : MvPolynomial (Fin n) R) (hg : g ∈ I) : aeval (R := R) (a + m) g = 0 := by
    have hle : I ≤ RingHom.ker (aeval (R := R) (a + m)).toRingHom := by
      rw [hI]
      refine Ideal.span_le.2 ?_
      rintro _ ⟨j, rfl⟩
      exact hroot j
    exact hle hg
  refine ⟨Ideal.Quotient.liftₐ I (aeval (a + m)) h0, fun b => ?_⟩
  obtain ⟨g, rfl⟩ := Ideal.Quotient.mk_surjective b
  have : (Ideal.Quotient.mkₐ R N).comp (aeval (a + m)) = φ.comp (Ideal.Quotient.mkₐ R I) :=
    MvPolynomial.algHom_ext fun i => by
      rw [AlgHom.comp_apply, aeval_X, Pi.add_apply, map_add]
      have h5 : Ideal.Quotient.mkₐ R N (m i) = 0 := Ideal.Quotient.eq_zero_iff_mem.2 (hm i)
      rw [h5, add_zero]
      exact ha i
  exact AlgHom.congr_fun this g

end Minors

/-- The certificate of `ring.differentials.smooth-lifting.proof`: parts (a) and (b), for
`B = R[x₁, …, xₙ]/I`. -/
theorem certificate (R : Type u) [CommRing R] (n : ℕ) (I : Ideal (MvPolynomial (Fin n) R)) :
    (∀ (f : I) (i : Fin n), jac I (I.toCotangent f) i =
      Ideal.Quotient.mk I (pderiv i (f : MvPolynomial (Fin n) R))) ∧
    (Smooth'.{u, u, u} R (MvPolynomial (Fin n) R ⧸ I) ↔
      ∃ r : (Fin n → MvPolynomial (Fin n) R ⧸ I) →ₗ[MvPolynomial (Fin n) R ⧸ I] I.Cotangent,
        r ∘ₗ jac I = LinearMap.id) ∧
    ((∃ r : (Fin n → MvPolynomial (Fin n) R ⧸ I) →ₗ[MvPolynomial (Fin n) R ⧸ I] I.Cotangent,
        r ∘ₗ jac I = LinearMap.id) → Smooth'.{u, u, w} R (MvPolynomial (Fin n) R ⧸ I)) ∧
    (Smooth'.{u, u, u} R (MvPolynomial (Fin n) R ⧸ I) →
      Module.Projective (MvPolynomial (Fin n) R ⧸ I) Ω[(MvPolynomial (Fin n) R ⧸ I)⁄R]) ∧
    (∀ (c : ℕ) (f : Fin c → MvPolynomial (Fin n) R), I = Ideal.span (Set.range f) →
      Ideal.span (Set.range fun T : Fin c ↪o Fin n =>
        ((Matrix.of fun j i => Ideal.Quotient.mk I (pderiv i (f j))).submatrix id T).det) = ⊤ →
      Smooth'.{u, u, w} R (MvPolynomial (Fin n) R ⧸ I) ∧
        Algebra.FinitePresentation R (MvPolynomial (Fin n) R ⧸ I)) := by
  have h1 (h : Smooth'.{u, u, u} R (MvPolynomial (Fin n) R ⧸ I)) :=
    (leftInverse_iff_section R I).2 (section_of_smooth I h)
  refine ⟨jac_apply I, ⟨fun h => (leftInverse_iff I).2 (h1 h), fun h => ?_⟩, fun h => ?_,
    fun h => ?_, fun c f hI h => ⟨smooth_of_minors I f hI h, ?_⟩⟩
  · obtain ⟨r, hr⟩ := (leftInverse_iff I).1 h
    exact smooth_of_leftInverse I r hr
  · obtain ⟨r, hr⟩ := (leftInverse_iff I).1 h
    exact smooth_of_leftInverse I r hr
  · obtain ⟨r, hr⟩ := h1 h
    exact projective_of_leftInverse I r hr
  · refine Algebra.FinitePresentation.quotient ?_
    rw [hI]
    exact Submodule.fg_span (Set.finite_range f)

end Arche.Lessons.Differentials.SmoothLifting
