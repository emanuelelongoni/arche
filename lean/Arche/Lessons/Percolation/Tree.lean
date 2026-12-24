import Mathlib
import Arche.Lessons.FiniteChance.GaltonWatson
import Arche.Lessons.Percolation.Critical
import Arche.Lessons.Percolation.Population

/-! Percolation on the tree with a root in which each vertex has `d` children. The cluster of the
root is the family tree of a random population, see `Population`. -/

noncomputable section
open MeasureTheory unitInterval Set Filter Topology
open scoped Classical
namespace Arche.Lessons.Percolation.Tree
open Arche.Lessons.Percolation.Shared Arche.Lessons.Percolation.Population
open Arche.Lessons.FiniteChance

variable {d : ℕ} {p : I}

/-! ### Step 1: the family dies out if and only if `d p ≤ 1` -/

/-- The number of children has a binomial distribution. -/
def children (d : ℕ) (p : I) : Space.Law (Fin (d + 1)) where
  w k := d.choose k * (p : ℝ) ^ (k : ℕ) * (1 - p) ^ (d - k)
  pos k := by have := p.2.1; have := sub_nonneg.mpr p.2.2; positivity
  total := by
    rw [Fin.sum_univ_eq_sum_range fun k => (d.choose k * (p : ℝ) ^ k * (1 - p) ^ (d - k) : ℝ)]
    have := add_pow (p : ℝ) (1 - p) d
    rw [add_sub_cancel, one_pow] at this
    exact (Finset.sum_congr rfl fun k _ => by ring).trans this.symm

lemma children_f (s : ℝ) : GaltonWatson.f (children d p) (fun k => k) s = (p * s + (1 - p)) ^ d := by
  rw [add_pow, GaltonWatson.f]
  simp only [children]
  rw [Fin.sum_univ_eq_sum_range
    fun k => (d.choose k * (p : ℝ) ^ k * (1 - p) ^ (d - k) * s ^ k : ℝ)]
  exact Finset.sum_congr rfl fun k _ => by rw [mul_pow]; ring

lemma children_mean : GaltonWatson.mean (children d p) (fun k => k) = d * p := by
  have h := congrArg (Polynomial.eval (p : ℝ)) (bernsteinPolynomial.sum_smul ℝ d)
  simp only [bernsteinPolynomial, Polynomial.eval_finsetSum, nsmul_eq_mul, Polynomial.eval_mul,
    Polynomial.eval_natCast, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_sub,
    Polynomial.eval_one] at h
  rw [← h, GaltonWatson.mean]
  simp only [children]
  rw [Fin.sum_univ_eq_sum_range fun k => (d.choose k * (p : ℝ) ^ k * (1 - p) ^ (d - k) * k : ℝ)]
  exact Finset.sum_congr rfl fun k _ => by ring

/-- The probability that nobody is in generation `t` is the one of the random population. -/
lemma living_eq (t : ℕ) :
    1 - living d p t = GaltonWatson.q (children d p) (fun k => k) t := by
  induction t with
  | zero => rw [GaltonWatson.zero, living, sub_self]
  | succ t ih =>
    rw [GaltonWatson.recursion, ← ih, children_f, living]
    ring

/-- Step 1. The root has an infinite cluster with positive probability if and only if `d p > 1`.
This needs `0 < p < 1`, and then it is true for `d ≤ 1` too. -/
theorem root_iff (h0 : 0 < p) (h1 : p < 1) : 0 < θ (tree d) [] p ↔ 1 < (d * p : ℝ) := by
  have h0 : (0 : ℝ) < p := h0
  have h1 : (0 : ℝ) < 1 - p := sub_pos.mpr h1
  -- the probability of exactly one child is not `1`
  have one : (∑ k : Fin (d + 1), if (k : ℕ) = 1 then (children d p).w k else 0) ≠ 1 := by
    refine ne_of_lt ?_
    rw [← (children d p).total]
    refine Finset.sum_lt_sum (fun k _ => ?_) ⟨0, Finset.mem_univ _, ?_⟩
    · split_ifs
      exacts [le_rfl, (children d p).pos k]
    · simp [children, pow_pos h1 d]
  obtain ⟨r, l, hr⟩ := GaltonWatson.threshold (children d p) (fun k => k) one
  rw [children_mean] at hr
  have lim := (living_tendsto (p := p) ([] : List (Fin d))).const_sub 1
  rw [← θ_root] at lim
  have e : r = 1 - θ (tree d) [] p := tendsto_nhds_unique l (lim.congr living_eq)
  have nn : 0 ≤ θ (tree d) [] p := measureReal_nonneg
  rw [← not_le (a := (d * p : ℝ)), ← hr, e]
  constructor
  · intro a b; linarith
  · intro a; exact nn.lt_of_ne fun b => a (by rw [← b, sub_zero])

/-! ### Step 2: the half line -/

/-- For `d = 1` and `p < 1` the first `t` edges are open with the probability `p ^ t`. -/
lemma root_line (h1 : p < 1) : θ (tree 1) [] p = 0 := by
  have h1 : (p : ℝ) < 1 := h1
  have a : ∀ t, living 1 p t = (p : ℝ) ^ t := fun t => by
    induction t with
    | zero => rfl
    | succ t ih => rw [living, ih]; ring
  have l := living_tendsto (p := p) ([] : List (Fin 1))
  rw [← θ_root, funext a] at l
  exact tendsto_nhds_unique l (tendsto_pow_atTop_nhds_zero_of_lt_one p.2.1 h1)

/-! ### The critical value -/

/-- If the cluster of the root is almost surely finite, there is no infinite cluster. -/
lemma none_of_root (h0 : 0 < p) (h : θ (tree d) [] p = 0) :
    ∀ᵐ ω ∂law (tree d).edgeSet p, ¬ Percolates ω := by
  refine (Critical.percolates_iff p).2 fun v => ?_
  rcases (Critical.critical (connected d)).2.1 p h0 with a | a
  · exact absurd h (a []).ne'
  · exact a v

lemma le_pc (h : ∀ᵐ ω ∂law (tree d).edgeSet p, ¬ Percolates ω) : p ≤ pc (tree d) :=
  le_sSup (by simpa [ae_iff] using h)

/-- prob.percolation.tree.proof. -/
theorem critical_tree (hd : 1 ≤ d) :
    (pc (tree d) : ℝ) = 1 / d ∧
      (2 ≤ d → ∀ p : I, (p : ℝ) = 1 / d → ∀ᵐ ω ∂law (tree d).edgeSet p, ¬ Percolates ω) := by
  have dpos : (0 : ℝ) < d := by exact_mod_cast hd
  have at_one : 2 ≤ d → ∀ p : I, (p : ℝ) = 1 / d → ∀ᵐ ω ∂law (tree d).edgeSet p,
      ¬ Percolates ω := by
    intro h2 p hp
    have d2 : (2 : ℝ) ≤ d := by exact_mod_cast h2
    have h0 : (0 : ℝ) < p := by rw [hp]; positivity
    have h1 : (p : ℝ) < 1 := by rw [hp, div_lt_one dpos]; linarith
    refine none_of_root h0 (le_antisymm (not_lt.mp fun a => ?_) measureReal_nonneg)
    have := (root_iff h0 h1).mp a
    rw [hp, mul_one_div_cancel dpos.ne'] at this
    exact lt_irrefl _ this
  refine ⟨?_, at_one⟩
  rcases hd.eq_or_lt with rfl | h2
  · -- the half line
    rw [Nat.cast_one, div_one]
    refine le_antisymm (pc (tree 1)).2.2 (le_of_forall_lt fun c hc => ?_)
    have hc : max c 0 < 1 := max_lt hc one_pos
    obtain ⟨q, q0, q1⟩ := exists_between hc
    have h0 : 0 < q := (le_max_right _ _).trans_lt q0
    have := le_pc (none_of_root (p := ⟨q, h0.le, q1.le⟩) h0 (root_line q1))
    exact ((le_max_left _ _).trans_lt q0).trans_le this
  · have d2 : (2 : ℝ) ≤ d := by exact_mod_cast h2
    have i1 : 1 / (d : ℝ) < 1 := by rw [div_lt_one dpos]; linarith
    have i0 : 0 < 1 / (d : ℝ) := by positivity
    refine le_antisymm ?_ (le_pc (at_one h2 ⟨1 / d, i0.le, i1.le⟩ rfl))
    have : pc (tree d) ≤ ⟨1 / d, i0.le, i1.le⟩ := by
      refine sSup_le fun q hq => not_lt.mp fun a => ?_
      have a : 1 / (d : ℝ) < q := a
      obtain ⟨r, r0, r1⟩ := exists_between a
      have h1 : r < 1 := r1.trans_le q.2.2
      let r' : I := ⟨r, (i0.trans r0).le, h1.le⟩
      have pos : 0 < θ (tree d) [] r' := (root_iff (i0.trans r0) h1).mpr
        ((div_lt_iff₀' dpos).mp r0)
      have pos := pos.trans_le (Critical.θ_mono [] (show r' ≤ q from r1.le))
      have := (Critical.percolates_iff q).1 ⟨_, pos⟩
      have none : ∀ᵐ ω ∂law (tree d).edgeSet q, ¬ Percolates ω := by simpa [ae_iff] using hq
      obtain ⟨ω, b, c⟩ := (this.and none).exists
      exact c b
    exact this

end Arche.Lessons.Percolation.Tree
