import Arche.Lessons.Astra.NtClassOneTheLastOne1.Shared

namespace Arche.Lessons.Astra.NtClassOneTheLastOne1.Cubic
noncomputable section
open _root_.MeasureTheory Set Filter Topology Function Metric
open scoped Real ENNReal
open Arche.Lessons.Astra.NtClassOneTheLastOne1.Shared
open Polynomial IntermediateField

variable {j : ℤ}

def realF (j : ℤ) (x : ℝ) := (x-16)^3 - (j:ℝ)*x

lemma increasing (hj : (j:ℝ) < -15^3) : StrictMono (realF j) := by
  apply strictMono_of_deriv_pos
  intro x
  have hd := (((hasDerivAt_id' x).sub_const 16).pow 3).sub ((hasDerivAt_id' x).const_mul (j:ℝ))
  rw [show deriv (realF j) x = _ from hd.deriv]
  norm_num
  nlinarith [sq_nonneg (x-16)]

theorem real_root (hj : (j:ℝ) < -15^3) :
    ∃ t : ℝ, (t-16)^3 = (j:ℝ)*t ∧ 0 < t ∧ t < 1 ∧ ∀ x : ℝ, (x-16)^3 = (j:ℝ)*x → x = t := by
  have hm := increasing hj
  have ha : realF j 0 < 0 := by norm_num [realF]
  have hb : 0 < realF j 1 := by unfold realF; linarith
  obtain ⟨t,_,ht⟩ := intermediate_value_Icc zero_le_one
    (show ContinuousOn (realF j) (Icc 0 1) by unfold realF; fun_prop)
    (show (0:ℝ) ∈ Icc (realF j 0) (realF j 1) from ⟨ha.le,hb.le⟩)
  refine ⟨t, sub_eq_zero.mp ht, hm.lt_iff_lt.mp (ht.symm ▸ ha), ?_, fun x hx =>
    hm.injective ((sub_eq_zero.mpr hx).trans ht.symm)⟩
  exact hm.lt_iff_lt.mp (ht.symm ▸ hb)

lemma degree (j : ℤ) : (cubic (R := ℚ) j).natDegree = 3 := by unfold cubic; compute_degree!

lemma monic (R : Type*) [CommRing R] [Nontrivial R] (j : ℤ) : (cubic (R := R) j).Monic := by
  unfold cubic
  monicity!

lemma root_iff {x : ℂ} : aeval x (cubic (R := ℚ) j) = 0 ↔ (x-16)^3 = (j:ℂ)*x := by
  simp [cubic, sub_eq_zero]

theorem irreducible (hj : (j:ℝ) < -15^3) : Irreducible (cubic (R := ℚ) j) := by
  refine irreducible_of_degree_le_three_of_not_isRoot (by rw [degree]; decide) fun q hq => ?_
  have eq : (q-16)^3 = (j:ℚ)*q := by simpa [IsRoot, cubic, sub_eq_zero] using hq
  have hi : aeval q (cubic (R := ℤ) j) = 0 := by
    simp [cubic, map_ofNat (aeval (R := ℤ) q) 16, eq]
  obtain ⟨m,hm,_⟩ := exists_integer_of_is_root_of_monic (monic ℤ j) hi
  have hmq : q = (m:ℚ) := by simpa using hm
  obtain ⟨t,_,ht0,ht1,hu⟩ := real_root hj
  have hqt := hu q (by exact_mod_cast eq)
  rw [hmq, Rat.cast_intCast] at hqt
  rw [← hqt] at ht0 ht1
  have a : (0:ℤ) < m := by exact_mod_cast ht0
  have b : m < 1 := by exact_mod_cast ht1
  omega

lemma minimal (hj : (j:ℝ) < -15^3) {x : ℂ} (e : (x-16)^3 = (j:ℂ)*x) :
    minpoly ℚ x = cubic j :=
  (minpoly.eq_of_irreducible_of_monic (irreducible hj) (root_iff.mpr e) (monic ℚ j)).symm

lemma integral {x : ℂ} (e : (x-16)^3 = (j:ℂ)*x) : IsIntegral ℚ x :=
  ⟨cubic j, monic ℚ j, root_iff.mpr e⟩

lemma rank (hj : (j:ℝ) < -15^3) {x : ℂ} (e : (x-16)^3 = (j:ℂ)*x) :
    Module.finrank ℚ ℚ⟮x⟯ = 3 := by
  rw [adjoin.finrank (integral e), minimal hj e, degree]

lemma norm_gen (hj : (j:ℝ) < -15^3) {x : ℂ} (e : (x-16)^3 = (j:ℂ)*x) :
    Algebra.norm ℚ (AdjoinSimple.gen ℚ x) = 2^12 := by
  have hn := Algebra.PowerBasis.norm_gen_eq_coeff_zero_minpoly (adjoin.powerBasis (integral e))
  change Algebra.norm ℚ (AdjoinSimple.gen ℚ x) =
    (-1)^(minpoly ℚ x).natDegree * (minpoly ℚ (AdjoinSimple.gen ℚ x)).coeff 0 at hn
  rw [minpoly_gen, minimal hj e, degree] at hn
  rw [hn, coeff_zero_eq_eval_zero]
  norm_num [cubic]

lemma no_prime_square {p : ℕ} (h : p.Prime) (r : ℚ) : (p:ℚ) ≠ r^2 := by
  intro he
  have hr : (p:ℝ) = (r:ℝ)^2 := by exact_mod_cast he
  apply h.irrational_sqrt
  refine ⟨|r|, ?_⟩
  rw [hr, Real.sqrt_sq_eq_abs, Rat.cast_abs]

/-- If a square root of the fourth power were purely imaginary in
L(√-p), writing it as y√-p would contradict the norm of the generator. -/
theorem norm_obstruction {p : ℕ} (h : p.Prime) (hj : (j:ℝ) < -15^3) {x y : ℂ}
    (e : (x-16)^3 = (j:ℂ)*x) (hy : y ∈ ℚ⟮x⟯) (he : x = (p:ℂ)^2 * y^4) : False := by
  let l := ℚ⟮x⟯
  let v : l := ⟨y,hy⟩
  have hv : AdjoinSimple.gen ℚ x = (p:l)^2 * v^4 := by
    apply Subtype.ext
    simpa [v] using he
  let _ : FiniteDimensional ℚ l := adjoin.finiteDimensional (integral e)
  have hp : Algebra.norm ℚ (p:l) = (p:ℚ)^3 := by
    have d := Algebra.norm_algebraMap (S := ↥l) (p:ℚ)
    simpa [l, rank hj e] using d
  have hn := norm_gen hj e
  rw [hv, map_mul, map_pow, map_pow, hp] at hn
  let r := Algebra.norm ℚ v
  have heq : ((p:ℚ)^3*r^2)^2 = (2^6:ℚ)^2 := by
    rw [mul_pow, show (r^2)^2 = r^4 by ring, show (2^6:ℚ)^2 = 2^12 by norm_num]; exact hn
  have hx : (p:ℚ)^3*r^2 = 2^6 :=
    (sq_eq_sq_iff_eq_or_eq_neg.mp heq).resolve_right (by
      have hh : 0 ≤ (p:ℚ)^3*r^2 := by positivity
      linarith)
  have hp0 : (p:ℚ) ≠ 0 := by exact_mod_cast h.ne_zero
  have hr : r ≠ 0 := by intro hh; norm_num [hh] at hx
  apply no_prime_square h (8/((p:ℚ)*r))
  field_simp
  linarith
end
end Arche.Lessons.Astra.NtClassOneTheLastOne1.Cubic

