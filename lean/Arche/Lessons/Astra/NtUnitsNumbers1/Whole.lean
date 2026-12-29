import Arche.Lessons.Astra.NtUnitsNumbers1.Shared
import Arche.Lessons.First.W8Whole.Index
import Arche.Lessons.NumberFieldUnits.Integers

namespace Arche.Lessons.Astra.NtUnitsNumbers1.Whole
noncomputable section
open _root_.MeasureTheory Set Filter Topology Function Metric
open scoped Real ENNReal
open Arche.Lessons.Astra.NtUnitsNumbers1.Shared
open NumberField NumberField.InfinitePlace Module
open scoped IntermediateField nonZeroDivisors
open Arche.Lessons.First.W8Whole.TraceForm
open Arche.Lessons.First.W8Whole.IntegralBasis
open Arche.Lessons.First.W8Whole.Index
open Arche.Lessons.NumberFieldUnits.Integers

/-! Step 1. Compute the trace determinant first, before identifying the integral basis. -/

theorem powerDisc : disc B = -972 := by
  have T : gram B = !![3, 0, 0; 0, 0, 18; 0, 18, 0] := by
    have p0 : (1:K) = el 1 0 0 := by simp [el]
    have p1 : t = el 0 1 0 := by simp [el]
    have p2 : t^2 = el 0 0 1 := by simp [el]
    have p3 : t^3 = el 6 0 0 := by rw [t_cube]; simp [el]
    have p4 : t^4 = el 0 6 0 := by rw [pow_succ, t_cube]; simp [el]
    ext i j
    simp only [gram, Matrix.of_apply, B_apply, ← pow_add]
    fin_cases i <;> fin_cases j <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
      Nat.reduceAdd, pow_zero, pow_one] <;>
      first
        | (rw [p0, trace_el]; norm_num)
        | (rw [p2, trace_el]; norm_num)
        | (rw [p3, trace_el]; norm_num)
        | (rw [p4, trace_el]; norm_num)
        | (rw [p1, trace_el]; norm_num)
  rw [disc, T, Matrix.det_fin_three]
  norm_num

/-- Successively remove the factors p, p² and p³, writing 6 = pq with p ∤ q. -/
lemma normDiv {p q a b c n : ℤ} (hp : Prime p) (hq : ¬p ∣ q) (e : p*q = 6)
    (h : a^3+6*b^3+36*c^3-18*a*b*c = p^3*n) : p ∣ a ∧ p ∣ b ∧ p ∣ c := by
  have H : a^3+p*q*b^3+(p*q)^2*c^3-3*(p*q)*a*b*c = p^3*n := by
    rw [e]; linear_combination h
  obtain ⟨A, rfl⟩ := hp.dvd_of_dvd_pow (show p ∣ a^3 from
    ⟨p^2*n-q*b^3-p*q^2*c^3+3*q*a*b*c, by linear_combination H⟩)
  have hb : p ∣ q*b^3 := by
    refine ⟨p*n-p*A^3-q^2*c^3+3*q*A*b*c, ?_⟩
    apply mul_left_cancel₀ hp.ne_zero
    linear_combination H
  obtain ⟨D, rfl⟩ := hp.dvd_of_dvd_pow ((hp.dvd_or_dvd hb).resolve_left hq)
  have hc : p ∣ q^2*c^3 := by
    refine ⟨n-A^3-p*q*D^3+3*q*A*D*c, ?_⟩
    apply mul_left_cancel₀ (pow_ne_zero 2 hp.ne_zero)
    linear_combination H
  exact ⟨dvd_mul_right _ _, dvd_mul_right _ _,
    hp.dvd_of_dvd_pow ((hp.dvd_or_dvd hc).resolve_left fun h => hq (hp.dvd_of_dvd_pow h))⟩

lemma primeOfDisc {p : ℕ} (hp : p.Prime) {z : ℤ} (dz : disc B = (p : ℚ)^2*z) :
    p = 2 ∨ p = 3 := by
  rw [powerDisc] at dz
  have E : (-972:ℤ) = (p:ℤ)^2*z := by exact_mod_cast dz
  have D : p ∣ 2^2*3^5 := by
    rw [← Int.natCast_dvd_natCast]
    exact ⟨-(p:ℤ)*z, by push_cast; linear_combination -E⟩
  rcases hp.dvd_mul.mp D with h|h
  · exact .inl (((Nat.dvd_prime Nat.prime_two).mp (hp.dvd_of_dvd_pow h)).resolve_left hp.ne_one)
  · exact .inr (((Nat.dvd_prime Nat.prime_three).mp (hp.dvd_of_dvd_pow h)).resolve_left hp.ne_one)

lemma basisIntegral (i : Fin 3) : IsIntegral ℤ (B i) := by
  rw [B_apply]
  exact τ.isIntegral_coe.pow _

lemma coord (x : Fin 3 → ℤ) :
    ∑ i, x i • B i = el (x 0) (x 1) (x 2) := by
  simp [Fin.sum_univ_three, B_apply, el]

theorem full : combos B = wholes K := by
  have hb : IsBasis (B : Fin 3 → K) := ⟨B.linearIndependent, B.span_eq⟩
  obtain ⟨le, nz, -, -, -, primes⟩ := index degree hb basisIntegral
  refine le_antisymm le (AddSubgroup.relIndex_eq_one.mp ?_)
  by_contra h
  obtain ⟨p, hp, hd⟩ := Nat.exists_prime_and_dvd h
  obtain ⟨z, dz⟩ := primes p hp hd
  -- Apply Cauchy in the quotient. A missing integer α would give a multiple pα in M.
  obtain ⟨x, missing⟩ := exists_missing basisIntegral nz hp hd
  obtain ⟨α, hi, ho, he⟩ := missing x (by simp)
  have eq : (p : K)*α = el (x 0) (x 1) (x 2) := by
    rw [coord] at he
    simpa using he
  obtain ⟨n, hn⟩ : ∃ n : ℤ, Algebra.norm ℚ α = n :=
    ⟨_, (Algebra.coe_norm_int (⟨_, hi⟩ : 𝓞 K)).symm⟩
  have hN := congrArg (Algebra.norm ℚ) eq.symm
  rw [norm_el, map_mul, Algebra.norm_natCast, degree, hn] at hN
  have hZ : x 0^3 + 6*x 1^3 + 36*x 2^3 - 18*x 0*x 1*x 2 = (p : ℤ)^3*n := by
    exact_mod_cast hN
  have d : (p:ℤ) ∣ x 0 ∧ (p:ℤ) ∣ x 1 ∧ (p:ℤ) ∣ x 2 := by
    rcases primeOfDisc hp dz with rfl|rfl
    · exact normDiv (q := 3) Int.prime_two (by decide) (by decide) hZ
    · exact normDiv (q := 2) Int.prime_three (by decide) (by decide) hZ
  obtain ⟨⟨a, ha⟩, ⟨b, hb'⟩, ⟨c, hc⟩⟩ := d
  apply ho
  refine mem_combos.mpr ⟨![a,b,c], ?_⟩
  apply mul_left_cancel₀ (Nat.cast_ne_zero.mpr hp.ne_zero : (p : K) ≠ 0)
  rw [coord, eq, ha, hb', hc]
  simp [el]
  ring

theorem integralBasis : IsIntegralBasis (B : Fin 3 → K) :=
  isIntegralBasis_of_eq ⟨B.linearIndependent, B.span_eq⟩ full

lemma integers {z : K} (hz : IsIntegral ℤ z) : ∃ a b c : ℤ, z = el a b c := by
  obtain ⟨x, hx, -⟩ := integralBasis.2 z hz
  exact ⟨_, _, _, hx.trans (coord x)⟩

lemma integerForm (z : 𝓞 K) : ∃ a b c : ℤ, z = a + b*τ + c*τ^2 := by
  obtain ⟨a, b, c, h⟩ := integers z.isIntegral_coe
  refine ⟨a, b, c, RingOfIntegers.ext ?_⟩
  refine h.trans ?_
  simp [el, τ_coe]

/-- The basis `1, θ, θ²` of `𝓞` over `ℤ`. -/
noncomputable def W : Basis (Fin 3) ℤ (𝓞 K) :=
  Basis.mk (v := fun i : Fin 3 => τ^(i:ℕ)) (by
    rw [Fintype.linearIndependent_iff]
    intro g hg i
    simp only [Fin.sum_univ_three, zsmul_eq_mul] at hg
    have := congrArg (fun z : 𝓞 K => (z : K)) hg
    have E : el (g 0) (g 1) (g 2) = el 0 0 0 := by
      simp only [el]
      simpa [τ_coe] using this
    have R := congrArg (fun z => B.repr z i) E
    simp only [B_repr] at R
    fin_cases i <;> simpa using R) (by
    rintro z -
    obtain ⟨a, b, c, rfl⟩ := integerForm z
    have m (i : Fin 3) : τ^(i:ℕ) ∈ Submodule.span ℤ (Set.range fun i : Fin 3 => τ^(i:ℕ)) :=
      Submodule.subset_span ⟨i, rfl⟩
    have := add_mem (add_mem (Submodule.smul_mem _ a (m 0)) (Submodule.smul_mem _ b (m 1)))
      (Submodule.smul_mem _ c (m 2))
    simpa using this)



theorem discriminant : discr K = -972 := by
  have D := intTraces_cast (fun i => W i)
  rw [determinantDiscr W] at D
  have e : (fun i => ((W i : 𝓞 K) : K)) = (B : Fin 3 → K) := by
    funext i
    rw [W, Basis.mk_apply, B_apply]
    simp [τ_coe]
  rw [e] at D
  have : ((discr K : ℤ) : ℚ) = -972 := D.trans powerDisc
  exact_mod_cast this
def powers : PowerBasis ℤ (𝓞 K) where
  gen := τ
  dim := 3
  basis := W
  basis_eq_pow i := by rw [W, Basis.mk_apply]

lemma norm_int (a b c : ℤ) :
    Algebra.norm ℤ ((a : 𝓞 K) + b*τ + c*τ^2) = a^3+6*b^3+36*c^3-18*a*b*c := by
  have E := Algebra.coe_norm_int ((a : 𝓞 K) + (b : 𝓞 K)*τ + (c : 𝓞 K)*τ^2 : 𝓞 K)
  have e : (((a : 𝓞 K) + b*τ + c*τ^2 : 𝓞 K) : K) = el a b c := by simp [el, τ_coe]
  rw [e, norm_el] at E
  exact_mod_cast E

/-- `ℤ[θ]`, as a subring of `ℝ`. -/
noncomputable abbrev Z : Subalgebra ℤ ℝ := Algebra.adjoin ℤ {θ}

/-- The inclusion of `𝓞` in `ℝ`. -/
noncomputable def incl : 𝓞 K →ₐ[ℤ] ℝ :=
  ((algebraMap K ℝ).comp (algebraMap (𝓞 K) K)).toIntAlgHom

lemma incl_injective : Function.Injective incl :=
  Subtype.val_injective.comp RingOfIntegers.coe_injective

lemma incl_range : incl.range = Z := by
  have hθ : incl τ = θ := rfl
  apply le_antisymm
  · rintro _ ⟨z, rfl⟩
    obtain ⟨a, b, c, rfl⟩ := integerForm z
    have m : θ ∈ Z := Algebra.self_mem_adjoin_singleton ℤ θ
    change incl _ ∈ Z
    rw [map_add, map_add, map_mul, map_mul, map_pow, hθ, map_intCast, map_intCast, map_intCast]
    exact add_mem (add_mem (intCast_mem _ _) (mul_mem (intCast_mem _ _) m))
      (mul_mem (intCast_mem _ _) (pow_mem m 2))
  · exact Algebra.adjoin_le (Set.singleton_subset_iff.mpr ⟨τ, hθ⟩)

/-- `ℤ[θ]` is the ring of integers. -/
noncomputable def iso : 𝓞 K ≃ₐ[ℤ] Z :=
  (AlgEquiv.ofInjective incl incl_injective).trans (Subalgebra.equivOfEq _ _ incl_range)

theorem whole (z : ℝ) : z ∈ Z ↔ z ∈ K ∧ IsIntegral ℤ z := by
  constructor
  · intro hz
    have : z ∈ incl.range := by rw [incl_range]; exact hz
    obtain ⟨w, rfl⟩ := this
    exact ⟨(w : K).2, w.isIntegral.map incl⟩
  · rintro ⟨hK, int⟩
    have int' : IsIntegral ℤ (⟨z, hK⟩ : K) := (isIntegral_algHom_iff
      ((algebraMap K ℝ).toIntAlgHom) Subtype.val_injective).mp int
    have : z ∈ incl.range := ⟨⟨_, int'⟩, rfl⟩
    rw [incl_range] at this
    exact this

end
end Arche.Lessons.Astra.NtUnitsNumbers1.Whole

