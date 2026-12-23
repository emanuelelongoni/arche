import Mathlib

noncomputable section
namespace Arche.Lessons.Characters.Average
open Representation Finset Module
open scoped Classical

open Polynomial ComplexConjugate

variable {I : Type*} [Fintype I] [Nonempty I]
def torsion (x : ℂ) := ∃ k : ℕ, 0 < k ∧ x^k = 1

lemma unitNorm {x : ℂ} (h : torsion x) : ‖x‖ = 1 := by
  obtain ⟨k,hk,e⟩ := h
  exact Complex.norm_eq_one_of_pow_eq_one e hk.ne'

lemma bound (z : I → ℂ) (hz : ∀ i, torsion (z i)) (a : ℂ)
    (e : ∑ i, z i = Fintype.card I * a) : ‖a‖ ≤ 1 := by
  have h := norm_sum_le univ z
  rw [e, norm_mul, Complex.norm_natCast] at h
  simp_rw [fun i => unitNorm (hz i)] at h
  apply le_of_mul_le_mul_left _ (show (0:ℝ) < Fintype.card I by positivity)
  simpa using h

-- Extend the embedding to all algebraic numbers in ℂ, hence to every summand.
lemma conjugates (z : I → ℂ) (hz : ∀ i, torsion (z i)) (a : ℂ)
    (e : ∑ i, z i = Fintype.card I * a) (ha : IsIntegral ℤ a)
    (b : ℂ) (hb : aeval b (minpoly ℚ a) = 0) : IsIntegral ℤ b ∧ ‖b‖ ≤ 1 := by
  let K := algebraicClosure ℚ ℂ
  let x : K := ⟨a,mem_algebraicClosure_iff.mpr (ha.tower_top (A := ℚ)).isAlgebraic⟩
  have hint (i : I) : IsIntegral ℚ (z i) := by
    obtain ⟨k,hk,h⟩ := hz i
    exact IsIntegral.of_pow hk (by rw [h]; exact isIntegral_one)
  let w (i : I) : K := ⟨z i,mem_algebraicClosure_iff.mpr (hint i).isAlgebraic⟩
  have em : ∑ i, w i = Fintype.card I * x := by
    apply K.val.injective
    rw [map_sum,map_mul,map_natCast]
    exact e
  have hmin : minpoly ℚ a = minpoly ℚ x := minpoly.algHom_eq K.val K.val.injective x
  rw [hmin] at hb
  obtain ⟨φ,hφ⟩ := IntermediateField.exists_algHom_of_splits_of_aeval
    (fun s : K => ⟨Algebra.IsIntegral.isIntegral s, IsAlgClosed.splits _⟩) hb
  rw [← hφ]
  constructor
  · have hx : IsIntegral ℤ x := (isIntegral_algebraMap_iff (B := ℂ)).mp ha
    exact hx.map φ
  · apply bound (fun i => φ (w i))
    · intro i
      obtain ⟨k,hk,h⟩ := hz i
      have hw : w i ^ k = 1 := K.val.injective (by rw [map_pow,map_one]; exact h)
      exact ⟨k,hk,by rw [← map_pow, hw, map_one]⟩
    · rw [← map_sum,em,map_mul,map_natCast]

lemma productBound (s : Multiset ℂ) (h : ∀ b ∈ s, ‖b‖ ≤ 1) : ‖s.prod‖ ≤ 1 := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons x s ih =>
    rw [Multiset.prod_cons,norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) (h x (by simp))).trans
      (ih fun b hb => h b (by simp [hb]))

lemma small (z : I → ℂ) (hz : ∀ i, torsion (z i)) (a : ℂ)
    (e : ∑ i, z i = Fintype.card I * a) (ha : IsIntegral ℤ a) (hlt : ‖a‖ < 1) :
    a = 0 := by
  let p := minpoly ℚ a
  let f := p.map (algebraMap ℚ ℂ)
  have hi : IsIntegral ℚ a := ha.tower_top
  have hm : f.Monic := (minpoly.monic hi).map _
  have mem (b : ℂ) : b ∈ f.roots ↔ aeval b p = 0 := by
    rw [mem_roots hm.ne_zero, IsRoot.def,eval_map_algebraMap]
  obtain ⟨s,hs⟩ := Multiset.exists_cons_of_mem ((mem a).mpr (minpoly.aeval _ _))
  have hs' : ‖s.prod‖ ≤ 1 := by
    apply productBound
    intro b hb
    exact (conjugates z hz a e ha b ((mem b).mp (by rw [hs]; simp [hb]))).2
  have hsmall : ‖f.coeff 0‖ < 1 := by
    rw [(IsAlgClosed.splits f).coeff_zero_eq_prod_roots_of_monic hm,hs,
      Multiset.prod_cons,norm_mul,norm_pow,norm_neg,norm_one,one_pow,one_mul,norm_mul]
    exact lt_of_le_of_lt (mul_le_of_le_one_right (norm_nonneg _) hs') hlt
  by_contra hn
  have hne := minpoly.coeff_zero_ne_zero hi hn
  unfold f p at hsmall
  rw [coeff_map] at hsmall
  rw [minpoly.isIntegrallyClosed_eq_field_fractions' ℚ ha,coeff_map] at hne hsmall
  simp at hne hsmall
  exact (not_lt.mpr (by exact_mod_cast Int.one_le_abs hne)) hsmall

omit [Nonempty I] in
lemma equality (z : I → ℂ) (hz : ∀ i, torsion (z i)) (a : ℂ)
    (e : ∑ i, z i = Fintype.card I * a) (ha : ‖a‖ = 1) : ∀ i, z i = a := by
  have h1 : a * conj a = 1 := by rw [Complex.mul_conj, ← Complex.sq_norm, ha]; simp
  let u (i : I) := z i * conj a
  have hu (i : I) : ‖u i‖ = 1 := by simp [u,unitNorm (hz i),ha]
  have hsum : ∑ i, (u i).re = ∑ _i : I, (1 : ℝ) := by
    rw [← Complex.re_sum]
    simp [u,← sum_mul,e,mul_assoc,h1]
  have hall := (sum_eq_sum_iff_of_le (s := univ) (f := fun i => (u i).re)
    (g := fun _ => (1:ℝ)) (fun i _ => (Complex.re_le_norm _).trans_eq (hu i))).mp hsum
  intro i
  have hr := hall i (mem_univ i)
  have him := Complex.sq_norm (u i)
  rw [hu,Complex.normSq_apply,hr] at him
  have he : u i = 1 := Complex.ext hr (by simp; nlinarith)
  exact mul_right_cancel₀ (right_ne_zero_of_mul_eq_one h1) (he.trans h1.symm)

/-- grp.chars.average.proof. An integral mean vanishes or all terms equal that mean. -/
theorem average (z : I → ℂ) (hz : ∀ i, torsion (z i)) (a : ℂ)
    (e : ∑ i, z i = Fintype.card I * a) (ha : IsIntegral ℤ a) :
    a = 0 ∨ ∀ i, z i = a := by
  rcases (bound z hz a e).lt_or_eq with h|h
  · exact Or.inl (small z hz a e ha h)
  · exact Or.inr (equality z hz a e h)
