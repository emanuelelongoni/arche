import Mathlib.FieldTheory.PrimitiveElement
import Mathlib.LinearAlgebra.Matrix.Rank
import Arche.Lessons.CommutativeRings.Zariski
import Arche.Lessons.Differentials.Cotangent
import Arche.Lessons.Differentials.Etale
import Arche.Lessons.Differentials.KaehlerSymbols
import Arche.Lessons.Differentials.Separable
import Arche.Lessons.Differentials.Sequences
import Arche.Lessons.Differentials.SmoothRegular

namespace Arche.Lessons.Differentials.Jacobian
open Module IsLocalRing Sequences KaehlerSymbols SmoothRegular
open scoped KaehlerDifferential TensorProduct

universe u

/-! ### Step 1: the cotangent space and the differentials -/

section Step1
variable {K A : Type u} [Field K] [CommRing A] [Algebra K A] [Algebra.FiniteType K A]
  (M : Ideal A) [hM : M.IsMaximal]

/-- The residue field is finite over `K`. -/
lemma finite_residue : Module.Finite K (A ⧸ M) := by
  let _ : Field (A ⧸ M) := Ideal.Quotient.field M
  exact CommutativeRings.Zariski.byNormalisation K (A ⧸ M)

/-- `L = K(γ)` with a separable `γ`; the simple root `γ` of its minimal polynomial lifts to
`A/M²`. So the identity of `L` has a lifting `L → A/M²`. -/
lemma exists_section (hs : ∀ z : A ⧸ M, IsSeparable K z) :
    ∃ s : (A ⧸ M) →ₐ[K] (A ⧸ M ^ 2), (toQuot K M).comp s = AlgHom.id K (A ⧸ M) := by
  let _ : Field (A ⧸ M) := Ideal.Quotient.field M
  have := finite_residue (K := K) M
  have : Algebra.IsSeparable K (A ⧸ M) := ⟨hs⟩
  let pb := Field.powerBasisOfFiniteOfSeparable K (A ⧸ M)
  let h := minpoly K pb.gen
  let q := toQuot K M
  have hq : Function.Surjective q := fun z => by
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective z
    exact ⟨Ideal.Quotient.mk _ x, toQuot_mk K M x⟩
  let N : Ideal (A ⧸ M ^ 2) := RingHom.ker (q : (A ⧸ M ^ 2) →+* (A ⧸ M))
  have hN : N ^ 2 = ⊥ := by
    rw [eq_bot_iff, pow_two N, Ideal.mul_le]
    intro x hx y hy
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective x
    obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective y
    have hx' : x ∈ M := Ideal.Quotient.eq_zero_iff_mem.mp hx
    have hy' : y ∈ M := Ideal.Quotient.eq_zero_iff_mem.mp hy
    rw [Ideal.mem_bot, ← map_mul, Ideal.Quotient.eq_zero_iff_mem, pow_two]
    exact Ideal.mul_mem_mul hx' hy'
  obtain ⟨a, ha⟩ := hq pb.gen
  have ev (p : Polynomial K) (c : A ⧸ M ^ 2) :
      (p.map (algebraMap K (A ⧸ M ^ 2))).eval c = Polynomial.aeval c p :=
    Polynomial.eval_map_algebraMap p c
  have hqa (p : Polynomial K) (c : A ⧸ M ^ 2) : q (Polynomial.aeval c p) = Polynomial.aeval (q c) p :=
    (Polynomial.aeval_algHom_apply q c p).symm
  obtain ⟨b, ⟨hb, hb0⟩, -⟩ := Etale.existsUnique_root (h.map (algebraMap K (A ⧸ M ^ 2))) a
    (N := N) one_le_two hN
    (by
      change q _ = 0
      rw [ev, hqa, ha, minpoly.aeval])
    (by
      let e := RingHom.quotientKerEquivOfSurjective (f := (q : (A ⧸ M ^ 2) →+* (A ⧸ M))) hq
      refine (MulEquiv.isUnit_map e).mp ?_
      change IsUnit (q _)
      rw [Polynomial.derivative_map, ev, hqa, ha]
      exact ((hs pb.gen).aeval_derivative_ne_zero (minpoly.aeval K pb.gen)).isUnit)
  have hqb : q b = pb.gen := by
    have : q (b - a) = 0 := hb
    rw [map_sub, sub_eq_zero] at this
    rw [this, ha]
  rw [ev] at hb0
  refine ⟨pb.lift b hb0, pb.algHom_ext ?_⟩
  rw [AlgHom.comp_apply, pb.lift_gen]
  exact hqb

/-- Step 1: `δ : M/M² → L ⊗ Ω[A⁄K]` is an isomorphism. -/
theorem step1 (hs : ∀ z : A ⧸ M, IsSeparable K z) : Function.Bijective (delta K M) := by
  constructor
  · obtain ⟨r, hr⟩ := (leftInverse_iff_section K M).mpr (exists_section M hs)
    exact Function.LeftInverse.injective (g := r) fun x => LinearMap.congr_fun hr x
  · intro y
    let _ : Field (A ⧸ M) := Ideal.Quotient.field M
    have h0 : Subsingleton (Ω[(A ⧸ M)⁄K]) := Separable.step1 hs
    exact ((quotient_exact K M).1 y).mp (Subsingleton.elim _ _)

end Step1

/-! ### Step 2: the rank -/

section Step2

/-- Let `W` be the quotient of `A ^ n` by the rows of a matrix. Then `L ⊗ W` is the quotient of
`L ^ n` by the span of the rows over `L`. -/
theorem presentation {A L : Type*} [CommRing A] [Field L] [Algebra A L] {n m : ℕ}
    (r : Fin m → Fin n → A) :
    finrank L (L ⊗[A] ((Fin n → A) ⧸ Submodule.span A (Set.range r))) +
      (Matrix.of fun j i => algebraMap A L (r j i)).rank = n := by
  classical
  let N := Submodule.span A (Set.range r)
  let J : Matrix (Fin m) (Fin n) L := Matrix.of fun j i => algebraMap A L (r j i)
  let R : Submodule L (Fin n → L) := Submodule.span L (Set.range J.row)
  let x (i : Fin n) : L ⊗[A] ((Fin n → A) ⧸ N) := 1 ⊗ₜ N.mkQ (Pi.single i 1)
  let U : (Fin n → L) →ₗ[L] L ⊗[A] ((Fin n → A) ⧸ N) := Fintype.linearCombination _ x
  have hU (c) : U c = ∑ i, c i • x i := Fintype.linearCombination_apply _ _ _
  have hD (v : Fin n → A) : (1 : L) ⊗ₜ[A] N.mkQ v = U fun i => algebraMap A L (v i) := by
    conv_lhs => rw [pi_eq_sum_univ' v]
    rw [hU, map_sum, TensorProduct.tmul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_smul, TensorProduct.tmul_smul, algebraMap_smul]
  have sur : LinearMap.range U = ⊤ := by
    rw [eq_top_iff]
    rintro z -
    induction z using TensorProduct.inductionOn with
    | add y z hy hz => exact add_mem hy hz
    | tmul c w =>
      obtain ⟨v, rfl⟩ := N.mkQ_surjective w
      have : c ⊗ₜ[A] N.mkQ v = c • ((1 : L) ⊗ₜ[A] N.mkQ v) := by
        rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
      rw [this, hD]
      exact Submodule.smul_mem _ _ ⟨_, rfl⟩
  -- the map back
  let red : (Fin n → A) →ₗ[A] (Fin n → L) := LinearMap.compLeft (Algebra.linearMap A L) (Fin n)
  let w : ((Fin n → A) ⧸ N) →ₗ[A] (Fin n → L) ⧸ R :=
    N.liftQ ((R.mkQ.restrictScalars A).comp red) (by
      rw [Submodule.span_le]
      rintro _ ⟨j, rfl⟩
      exact (Submodule.Quotient.mk_eq_zero R).mpr (Submodule.subset_span ⟨j, rfl⟩))
  let V : L ⊗[A] ((Fin n → A) ⧸ N) →ₗ[L] (Fin n → L) ⧸ R := w.liftBaseChange _
  have hV (v : Fin n → A) : V (1 ⊗ₜ N.mkQ v) = R.mkQ fun i => algebraMap A L (v i) := by
    rw [LinearMap.liftBaseChange_one_tmul]; rfl
  have hVU : V.comp U = R.mkQ := by
    refine LinearMap.pi_ext' fun i => LinearMap.ext_ring ?_
    have h1 : (LinearMap.single L (fun _ => L) i) 1 =
        fun k => algebraMap A L ((Pi.single i 1 : Fin n → A) k) := by
      funext k
      by_cases hk : k = i
      · subst hk; simp
      · simp [hk]
    rw [LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.comp_apply, h1, ← hD, hV]
  have hker : LinearMap.ker U = R := by
    refine le_antisymm (fun c hc => ?_) (Submodule.span_le.mpr ?_)
    · have := LinearMap.congr_fun hVU c
      rw [LinearMap.comp_apply, LinearMap.mem_ker.mp hc, map_zero] at this
      exact (Submodule.Quotient.mk_eq_zero R).mp this.symm
    · rintro _ ⟨j, rfl⟩
      change U (fun i => algebraMap A L (r j i)) = 0
      have : N.mkQ (r j) = 0 :=
        (Submodule.Quotient.mk_eq_zero N).mpr (Submodule.subset_span ⟨j, rfl⟩)
      rw [← hD, this, TensorProduct.tmul_zero]
  have h := U.finrank_range_add_finrank_ker
  rw [sur, finrank_top, hker, Matrix.finrank_span_range_row, finrank_fin_fun] at h
  exact h

/-- The rank of a matrix over `K` does not change in a larger field. -/
lemma rank_extension {K L : Type*} [Field K] [Field L] [Algebra K L] {n m : ℕ}
    (r : Fin m → Fin n → K) :
    (Matrix.of fun j i => algebraMap K L (r j i)).rank = (Matrix.of r).rank := by
  have h1 := presentation (L := L) r
  have h2 := presentation (L := K) r
  rw [Module.finrank_baseChange] at h1 h2
  have h3 : (Matrix.of fun j i => algebraMap K K (r j i)) = Matrix.of r := rfl
  rw [h3] at h2
  omega

/-- `L ⊗ Ω[A⁄K]` has the dimension `n - ρ`: by `ring.differentials.kaehler` (b) the module
`Ω[A⁄K]` is the quotient of `A ^ n` by the rows of the matrix. -/
theorem step2 {K : Type u} [Field K] {n m : ℕ} (f : Fin m → MvPolynomial (Fin n) K)
    (M : Ideal (PolyQuot f)) [hM : M.IsMaximal] :
    finrank (PolyQuot f ⧸ M) ((PolyQuot f ⧸ M) ⊗[PolyQuot f] Ω[PolyQuot f⁄K]) +
      (jacobian f M).rank = n := by
  let _ : Field (PolyQuot f ⧸ M) := Ideal.Quotient.field M
  obtain ⟨e, -⟩ := poly_equiv f
  rw [(e.baseChange (PolyQuot f) (PolyQuot f ⧸ M) _ _).finrank_eq]
  exact presentation (L := PolyQuot f ⧸ M) fun j => grad f (f j)

end Step2

/-! ### Step 3: regularity -/

section Step3
variable {K : Type u} [Field K] {n m : ℕ} (f : Fin m → MvPolynomial (Fin n) K)

/-- The conclusion of the criterion at `M`: `dim M/M² = n - ρ`, `ρ ≤ n - dim A_M`, and `A_M` is
regular exactly if `ρ = n - dim A_M`. -/
def Criterion (M : Ideal (PolyQuot f)) [M.IsMaximal] : Prop :=
  finrank (PolyQuot f ⧸ M) M.Cotangent + (jacobian f M).rank = n ∧
  ∃ d : ℕ, ringKrullDim (Localization.AtPrime M) = (d : WithBot ℕ∞) ∧
    (jacobian f M).rank + d ≤ n ∧
    (IsRegularLocalRing (Localization.AtPrime M) ↔ (jacobian f M).rank + d = n)

theorem step3 (M : Ideal (PolyQuot f)) [M.IsMaximal]
    (hs : ∀ z : PolyQuot f ⧸ M, IsSeparable K z) : Criterion f M := by
  have h1 : finrank (PolyQuot f ⧸ M) M.Cotangent + (jacobian f M).rank = n := by
    rw [(LinearEquiv.ofBijective (delta K M) (step1 M hs)).finrank_eq]
    exact step2 f M
  have : IsNoetherianRing (Localization.AtPrime M) :=
    IsLocalization.isNoetherianRing M.primeCompl _ inferInstance
  obtain ⟨d, hd⟩ := Cotangent.exists_dim (Localization.AtPrime M)
  have h2 := Regular.dim_le (R := Localization.AtPrime M)
  have h3 := Regular.dim_eq_iff (R := Localization.AtPrime M)
  rw [← Cotangent.finrank_eq M, hd] at h2 h3
  have h2' : d ≤ finrank (PolyQuot f ⧸ M) M.Cotangent := by exact_mod_cast h2
  refine ⟨h1, d, hd, by omega, ?_⟩
  rw [Regular.regular_iff, ← h3, Nat.cast_inj]
  omega

/-- `M` consists of the classes of the polynomials that vanish at `a`, the field `A/M` is `K`, and
the rank is that of the matrix of the values `∂ᵢf_j(a)`. -/
def AtPoint (a : Fin n → K) (M : Ideal (PolyQuot f)) : Prop :=
  (∀ g : MvPolynomial (Fin n) K,
    Ideal.Quotient.mk (Ideal.span (Set.range f)) g ∈ M ↔ MvPolynomial.eval a g = 0) ∧
  Function.Bijective (algebraMap K (PolyQuot f ⧸ M) : K →+* PolyQuot f ⧸ M) ∧
  (jacobian f M).rank =
    (Matrix.of fun j i => MvPolynomial.eval a (MvPolynomial.pderiv i (f j))).rank

/-- ring.differentials.jacobian.proof -/
theorem certificate :
    -- a separable residue field
    (∀ (M : Ideal (PolyQuot f)) [M.IsMaximal], (∀ z : PolyQuot f ⧸ M, IsSeparable K z) →
      Criterion f M) ∧
    -- a perfect field
    ((∀ (E : Type u) [Field E] [Algebra K E] [FiniteDimensional K E] (z : E), IsSeparable K z) →
      ∀ (M : Ideal (PolyQuot f)) [M.IsMaximal], Criterion f M) ∧
    -- a point with coordinates in `K`
    (∀ a : Fin n → K, (∀ j, MvPolynomial.eval a (f j) = 0) →
      ∃ (M : Ideal (PolyQuot f)) (_ : M.IsMaximal),
        AtPoint f a M ∧
        Criterion f M) := by
  refine ⟨fun M _ hs => step3 f M hs, fun hK M _ => step3 f M ?_, fun a ha => ?_⟩
  · let _ : Field (PolyQuot f ⧸ M) := Ideal.Quotient.field M
    have := finite_residue (K := K) M
    exact hK (PolyQuot f ⧸ M)
  · let ev : PolyQuot f →+* K := Ideal.Quotient.lift _ (MvPolynomial.eval a) fun g hg => by
      have : Ideal.span (Set.range f) ≤ RingHom.ker (MvPolynomial.eval a) :=
        Ideal.span_le.mpr (by rintro _ ⟨j, rfl⟩; exact ha j)
      exact this hg
    have hev (g) : ev (Ideal.Quotient.mk _ g) = MvPolynomial.eval a g := rfl
    have sur : Function.Surjective ev := fun c =>
      ⟨Ideal.Quotient.mk _ (.C c), by rw [hev, MvPolynomial.eval_C]⟩
    let M := RingHom.ker ev
    have hM : M.IsMaximal := RingHom.ker_isMaximal_of_surjective ev sur
    -- the class of `b` in `A/M` is its value
    have val (b : PolyQuot f) : Ideal.Quotient.mk M b = algebraMap K (PolyQuot f ⧸ M) (ev b) := by
      have h0 : b - Ideal.Quotient.mk _ (.C (ev b)) ∈ M := by
        rw [RingHom.mem_ker, map_sub, hev, MvPolynomial.eval_C, sub_self]
      exact Ideal.Quotient.eq.mpr h0
    have bij : Function.Bijective (algebraMap K (PolyQuot f ⧸ M)) := by
      have : Nontrivial (PolyQuot f ⧸ M) := Ideal.Quotient.nontrivial_iff.mpr hM.ne_top
      refine ⟨(algebraMap K (PolyQuot f ⧸ M)).injective, fun z => ?_⟩
      obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective z
      exact ⟨_, (val b).symm⟩
    refine ⟨M, hM, ⟨fun g => Iff.rfl, bij, ?rank⟩, step3 f M fun z => ?sep⟩
    case rank =>
      let _ : Field (PolyQuot f ⧸ M) := Ideal.Quotient.field M
      have : jacobian f M = Matrix.of fun j i => algebraMap K (PolyQuot f ⧸ M)
          (MvPolynomial.eval a (MvPolynomial.pderiv i (f j))) := by
        ext j i; exact val _
      rw [this]
      exact rank_extension fun j i => MvPolynomial.eval a (MvPolynomial.pderiv i (f j))
    case sep =>
      obtain ⟨c, rfl⟩ := bij.2 z
      exact isSeparable_algebraMap c

end Step3
end Arche.Lessons.Differentials.Jacobian
