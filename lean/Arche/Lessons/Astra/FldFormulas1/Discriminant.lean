import Arche.Lessons.Astra.FldFormulas1.Newton
import Arche.Lessons.Astra.FldFormulas1.Critical
import Arche.Lessons.Astra.FldFormulas1.Runs

/-! The critical-value discriminant in the coefficient variables. -/

noncomputable section
namespace Arche.Lessons.Astra.FldFormulas1.Discriminant
open Set Filter Metric
open scoped Topology unitInterval
open Arche.Lessons.Astra.FldFormulas1.Shared

open Polynomial
open Critical (crit)
open Runs (proj)

variable {n : ℕ}

abbrev R (n : ℕ) := MvPolynomial (Fin n) ℂ

def universal (n : ℕ) : (R n)[X] :=
  X^n + ∑ j : Fin n, C (MvPolynomial.X j) * X^(n-1-j.val)

def normalized (n : ℕ) : (R n)[X] :=
  C (MvPolynomial.C ((n : ℂ)⁻¹)) * (universal n).derivative

lemma main_term {T : Type} [CommRing T] [Nontrivial T] (hn : 0 < n) (a : Fin n → T) :
    let p : T[X] := X^n + ∑ j : Fin n, C (a j) * X^(n-1-j.val)
    p.Monic ∧ p.natDegree = n := by
  let q : T[X] := ∑ j : Fin n, C (a j) * X^(n-1-j.val)
  have less : q.natDegree < (X^n : T[X]).natDegree := by
    rw [natDegree_X_pow]
    exact lt_of_le_of_lt (natDegree_sum_le_of_forall_le _ _
      (fun j _ => (natDegree_C_mul_X_pow_le (a j) (n-1-j.val)).trans (Nat.sub_le _ _)))
        (Nat.sub_lt hn one_pos)
  exact ⟨(monic_X_pow n).add_of_left (degree_lt_degree less),
    (natDegree_add_eq_left_of_natDegree_lt less).trans (natDegree_X_pow _)⟩

lemma degree (hn : 0 < n) (a : Coeff n) : (equation a).natDegree = n :=
  (main_term hn a).2

lemma universal_monic (hn : 0 < n) : (universal n).Monic ∧ (universal n).natDegree = n :=
  main_term hn MvPolynomial.X

lemma monic (hn : 0 < n) : (normalized n).Monic := by
  obtain ⟨hm, d⟩ := universal_monic hn
  apply monic_of_natDegree_le_of_coeff_eq_one (n-1)
  · exact (natDegree_C_mul_le _ _).trans ((natDegree_derivative_le _).trans (by rw [d]))
  have h : (n : ℂ) ≠ 0 := by exact_mod_cast hn.ne'
  have cp : (universal n).coeff n = 1 := by simpa only [d] using hm.coeff_natDegree
  rw [normalized, coeff_C_mul, coeff_derivative, ← Nat.cast_add_one, Nat.sub_add_cancel hn, cp,
    one_mul, ← map_natCast (MvPolynomial.C : ℂ →+* R n), ← map_mul, inv_mul_cancel₀ h,
    map_one]

lemma specialize (a : Coeff n) : (universal n).map (MvPolynomial.eval a) = equation a := by
  simp [universal, equation, Polynomial.map_sum]

lemma norm_map (a : Coeff n) : (normalized n).map (MvPolynomial.eval a) =
    C ((n : ℂ)⁻¹) * (equation a).derivative := by
  rw [normalized, Polynomial.map_mul, map_C, MvPolynomial.eval_C, ← derivative_map, specialize]

def χ (n : ℕ) := (Newton.mat (n-1) (normalized n) (universal n)).charpoly

/-- Resultant of the monic characteristic polynomial and its derivative,
the discriminant up to a sign. -/
def delta (n : ℕ) := resultant (χ n) (χ n).derivative (n-1) (n-1-1)

lemma values (hn : 0 < n) (a : Coeff n) :
    {z : ℂ | ((χ n).map (MvPolynomial.eval a)).eval z = 0} = crit (equation a) := by
  let φ := MvPolynomial.eval a
  let p := (normalized n).map φ
  have hp := (monic hn).map φ
  have nz : (n : ℂ)⁻¹ ≠ 0 := inv_ne_zero (by exact_mod_cast hn.ne')
  have d : p.natDegree = n-1 := by
    rw [show p = _ from norm_map a, natDegree_C_mul nz, natDegree_derivative, degree hn]
  have zeros : {z : ℂ | p.eval z = 0} = {z | (equation a).derivative.eval z = 0} := by
    ext z
    simp [p, φ, norm_map, nz]
  have e := Newton.values hp (equation a)
  change {z : ℂ | (Newton.mat p.natDegree p (equation a)).charpoly.eval z = 0} =
    (equation a).eval '' {z | p.eval z = 0} at e
  rw [d, zeros] at e
  unfold χ
  rw [← Matrix.charpoly_map, ← Newton.specialize (monic hn), specialize]
  exact e

lemma test (hn : 0 < n) (a : Coeff n) :
    MvPolynomial.eval a (delta n) ≠ 0 ↔ (crit (equation a)).ncard = n-1 := by
  let q := (χ n).map (MvPolynomial.eval a)
  have hm : q.Monic := (Matrix.charpoly_monic _).map _
  have d : q.natDegree = n-1 := by
    unfold q χ
    rw [(Matrix.charpoly_monic _).natDegree_map,
      Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin]
  have de : MvPolynomial.eval a (delta n) = resultant q q.derivative := by
    rw [delta, ← resultant_map_map, ← derivative_map]
    change resultant q q.derivative (n-1) (n-1-1) = resultant q q.derivative
    rw [natDegree_derivative, d]
  have num := (Critical.zeros_card hm.ne_zero).2
  rw [show {z | q.eval z = 0} = _ from values hn a, d] at num
  rw [de, ← isUnit_iff_ne_zero, isUnit_resultant_iff_isCoprime hm, ← separable_def, num]

lemma negative (f : ℂ[X]) : (crit (-f)).ncard = (crit f).ncard := by
  have eq : crit (-f) = Neg.neg '' crit f := by
    unfold crit
    rw [Set.image_image]
    simp only [map_neg, eval_neg, neg_eq_zero]
  rw [eq, ncard_image_of_injective _ neg_injective]

lemma example_point (hn : 2 ≤ n) : ∃ a : Coeff n, equation a = -Critical.star n := by
  let k : Fin n := ⟨n-2, by omega⟩
  let a : Coeff n := fun j => if j = k then -(n : ℂ) else 0
  refine ⟨a, ?_⟩
  rw [equation, Finset.sum_eq_single k]
  · have exp : n - 1 - k.val = 1 := by dsimp [k]; omega
    simp [a, exp, Critical.star]
    ring
  · intro j _ hj
    simp [a, hj]
  · simp

lemma witness (hn : 2 ≤ n) : ∃ a : Coeff n, MvPolynomial.eval a (delta n) ≠ 0 := by
  obtain ⟨a, e⟩ := example_point hn
  exact ⟨a, (test (by omega) a).mpr (by rw [e, negative, Critical.star_critical hn])⟩

lemma analytic (p : R n) (z : Coeff n) :
    AnalyticAt ℂ (fun a : Coeff n => MvPolynomial.eval a p) z := by
  induction p using MvPolynomial.induction_on with
  | C a => simp only [MvPolynomial.eval_C]; exact analyticAt_const
  | add p q hp hq => simp only [map_add]; exact hp.add hq
  | mul_X p j hp => simp only [map_mul, MvPolynomial.eval_X]; exact hp.mul (proj j z)

/-- The discriminant cannot vanish on a ball, since it is nonzero at x^n - nx. -/
theorem inside (hn : 2 ≤ n) (B : Runs.Region n) :
    ∃ b ∈ B.set, (crit (equation b)).ncard = n-1 := by
  obtain ⟨v, h⟩ := witness hn
  by_contra! no
  have loc : (fun a => MvPolynomial.eval a (delta n)) =ᶠ[𝓝 B.center] (0 : MapN n) := by
    filter_upwards [ball_mem_nhds B.center B.pos] with a ha
    exact not_not.mp fun nz => no a ha ((test (by omega) a).mp nz)
  have glob : AnalyticOnNhd ℂ (fun a => MvPolynomial.eval a (delta n)) univ :=
    fun z _ => analytic _ z
  exact h (glob.eqOn_of_preconnected_of_eventuallyEq (fun _ _ => analyticAt_const)
    isPreconnected_univ (mem_univ _) loc (mem_univ v))

end Arche.Lessons.Astra.FldFormulas1.Discriminant
