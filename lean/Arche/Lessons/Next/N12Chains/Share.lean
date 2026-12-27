import Arche.Lessons.Next.N12Chains.Forgets
import Arche.Lessons.MarkovChains.Kac

/-!
# The share of time spent in a state

A row with the sum `0` has the form `v (I - P)`. So its images under `I, P, …, P ^ (n - 1)` have the
sum `v (I - P ^ n)`, which stays bounded.
-/

set_option autoImplicit false

open Matrix Finset Module
open Arche.Lessons.Positive.Stationary Arche.Lessons.Positive.Convergence
open Arche.Lessons.MarkovChains.HittingFinite (Reach)
open Arche.Lessons.MarkovChains.Steps (paths endpoint cut scale)
open Arche.Lessons.Mixing.MixingTime (point point_mem point_vecMul)
open Arche.Lessons.Next.N12Chains.Forgets (paths_sum)
noncomputable section
namespace Arche.Lessons.Next.N12Chains.Share
variable {S : Type} [Fintype S] [DecidableEq S] (C : MarkovChains.HittingFinite.Chain S)

/-- The mean of the share of the times `0, …, n - 1` at which the walker who starts at `x` is in `y`:
an average over the sequences of `n` steps from `x`. -/
def meanShare (P : Matrix S S ℝ) (n : ℕ) (x y : S) : ℝ :=
  paths P n x fun l => (#{k ∈ range n | l[k]? = some y} : ℝ) / n

/-- The chance to be in `y` at an earlier time `k` does not depend on the later steps. -/
lemma early {P : Matrix S S ℝ} (h : Chain P) {k n : ℕ} (hk : k ≤ n) (x y : S) :
    paths P n x (fun l => if l[k]? = some y then 1 else 0) = (P ^ k) x y := by
  have one (m : ℕ) (z : S) : paths P m z (fun _ => 1) = 1 := by
    induction m generalizing z with
    | zero => rfl
    | succ m ih => simp only [paths, ih, mul_one, h.2]
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hk
  have := cut P k m x (fun _ => 1) (fun _ => 1) y
  simpa only [mul_one, one, endpoint] using this

/-- The sum divided by `n` is the mean share. -/
lemma meanShare_eq {P : Matrix S S ℝ} (h : Chain P) (n : ℕ) (x y : S) :
    meanShare P n x y = 1 / n * ∑ k ∈ range n, (P ^ k) x y := by
  have e : meanShare P n x y =
      paths P n x fun l => 1 / (n : ℝ) * ∑ k ∈ range n, if l[k]? = some y then 1 else 0 := by
    refine congrArg _ (funext fun l => ?_)
    rw [sum_boole, div_eq_mul_one_div, mul_comm]
  rw [e, scale, paths_sum]
  exact congrArg _ (sum_congr rfl fun k hk => early h (mem_range.1 hk).le x y)

/-- Step 1: a function that a step does not change is constant. It and a constant function agree at one
state, and each is the mean of its values one step later elsewhere. -/
lemma constant [Nonempty S] (irr : ∀ u v, Reach C u v) (f : S → ℝ) (hf : C.p *ᵥ f = f) (a x : S) :
    f x = f a := by
  have reach (u : S) : ∃ b ∈ ({a} : Finset S), Reach C u b := ⟨a, by simp, irr u a⟩
  have := MarkovChains.Harmonic.unique C {a} reach (fun _ => f a) f (fun _ => f a)
    ⟨fun b => congrArg f (mem_singleton.1 b.2), fun u _ => (congrFun hf u).symm⟩
    ⟨fun _ => rfl, fun u _ => (MarkovChains.HittingFinite.avg C u (f a)).symm⟩
  exact congrFun this x

/-- The sum of the entries of a row. -/
def total (S : Type) [Fintype S] : (S → ℝ) →ₗ[ℝ] ℝ := ∑ x, LinearMap.proj x

omit [DecidableEq S] in
@[simp] lemma total_apply (w : S → ℝ) : total S w = ∑ x, w x := by simp [total]

/-- Step 2: every row with the sum `0` has the form `v (I - P)`. -/
lemma exists_row [Nonempty S] (irr : ∀ u v, Reach C u v) (w : S → ℝ) (hw : ∑ x, w x = 0) :
    ∃ v : S → ℝ, w = v ᵥ* (1 - C.p) := by
  have a := Classical.arbitrary S
  have h : Chain C.p := ⟨C.pos, C.row⟩
  -- the columns `f` with `(I - P) f = 0` form a space of dimension `1`
  have ker : (1 - C.p).mulVecLin.ker = ℝ ∙ (fun _ : S => (1 : ℝ)) := by
    ext f
    rw [LinearMap.mem_ker, mulVecLin_apply, sub_mulVec, one_mulVec, sub_eq_zero,
      Submodule.mem_span_singleton]
    constructor
    · intro hf
      exact ⟨f a, funext fun x => by simp [constant C irr f hf.symm a x]⟩
    · rintro ⟨c, rfl⟩
      funext x
      simp [mulVec, dotProduct, ← sum_mul, C.row]
  have one : (fun _ : S => (1 : ℝ)) ≠ 0 := fun e => one_ne_zero (congrFun e a)
  -- so the rank of `I - P` is `|S| - 1`, and this is the dimension of the space of the rows
  have rank := (1 - C.p).mulVecLin.finrank_range_add_finrank_ker
  rw [ker, finrank_span_singleton one, finrank_range_mulVecLin] at rank
  have rows : finrank ℝ (1 - C.p)ᵀ.mulVecLin.range = (1 - C.p).rank := by
    rw [finrank_range_mulVecLin, rank_transpose]
  -- the rows with the sum `0` form a space of the same dimension
  have onto : (total S).range = ⊤ := LinearMap.range_eq_top.2 fun c =>
    ⟨Pi.single a c, by simp⟩
  have zero := (total S).finrank_range_add_finrank_ker
  rw [onto, finrank_top, finrank_self] at zero
  have sub : (1 - C.p)ᵀ.mulVecLin.range ≤ (total S).ker := by
    rintro _ ⟨v, rfl⟩
    rw [LinearMap.mem_ker, total_apply, mulVecLin_apply, mulVec_transpose, vecMul_sub, vecMul_one]
    simp only [Pi.sub_apply, sum_sub_distrib]
    rw [Positive.Stationary.total h, sub_self]
  have eq := Submodule.eq_of_le_of_finrank_eq sub (by omega)
  have : w ∈ (total S).ker := by simpa using hw
  rw [← eq] at this
  obtain ⟨v, hv⟩ := this
  exact ⟨v, by rw [← hv, mulVecLin_apply, mulVec_transpose]⟩

/-- Step 3: the sum collapses. -/
lemma collapse {P : Matrix S S ℝ} {π v : S → ℝ} (st : π ᵥ* P = π) (x : S)
    (hv : point x - π = v ᵥ* (1 - P)) (n : ℕ) :
    ∑ k ∈ range n, ((P ^ k) x - π) = v - v ᵥ* P ^ n := by
  have term (k : ℕ) : (P ^ k) x - π = (point x - π) ᵥ* P ^ k := by
    rw [sub_vecMul, invariant st, point_vecMul]
  simp only [term]
  rw [← vecMul_sum, hv, vecMul_vecMul, mul_neg_geom_sum, vecMul_sub, vecMul_one]

/-- prob.chains.share.proof. An irreducible chain has exactly one stationary distribution, and the
mean share of the time spent in `y` differs from `π_y` by at most `C / n`. -/
theorem share [Nonempty S] (irr : ∀ u v, Reach C u v) :
    ∃ π ∈ simplex S, π ᵥ* C.p = π ∧ (∀ μ ∈ simplex S, μ ᵥ* C.p = μ → μ = π) ∧
      (∃ K : ℝ, ∀ x y : S, ∀ n : ℕ, 1 ≤ n →
        |1 / (n : ℝ) * ∑ k ∈ range n, (C.p ^ k) x y - π y| ≤ K / n) ∧
      ∀ x y : S, ∀ n : ℕ, 1 / (n : ℝ) * ∑ k ∈ range n, (C.p ^ k) x y = meanShare C.p n x y := by
  have h : Chain C.p := ⟨C.pos, C.row⟩
  obtain ⟨π, ⟨h0, h1, h2⟩, uni, -⟩ := MarkovChains.Kac.kac C irr
  have hπ : π ∈ simplex S := ⟨h0, h1⟩
  have st : π ᵥ* C.p = π := funext h2
  refine ⟨π, hπ, st, fun μ hμ sμ => uni μ ⟨hμ.1, hμ.2, congrFun sμ⟩, ?_,
    fun x y n => (meanShare_eq h n x y).symm⟩
  have row (x : S) : ∃ v : S → ℝ, point x - π = v ᵥ* (1 - C.p) :=
    exists_row C irr _ (by simp [(point_mem x).2, h1])
  choose v hv using row
  refine ⟨univ.sup' univ_nonempty fun x => 2 * mass (v x), fun x y n hn => ?_⟩
  have pos : (0 : ℝ) < n := by exact_mod_cast hn
  -- the row on the right side has at most the length `2 ‖v‖`
  have entry : |∑ k ∈ range n, (C.p ^ k) x y - n * π y| ≤ 2 * mass (v x) := by
    have e := congrFun (collapse st x (hv x) n) y
    simp only [Finset.sum_apply, Pi.sub_apply, sum_sub_distrib, sum_const, card_range,
      nsmul_eq_mul] at e
    rw [e]
    have q := powers h n
    have b := (component (v x ᵥ* C.p ^ n) y).trans (estimate q.1 q.2 (v x))
    have b' := component (v x) y
    exact (abs_sub _ _).trans (by linarith)
  have e : 1 / (n : ℝ) * ∑ k ∈ range n, (C.p ^ k) x y - π y =
      (∑ k ∈ range n, (C.p ^ k) x y - n * π y) / n := by field_simp
  rw [e, abs_div, abs_of_pos pos]
  exact div_le_div_of_nonneg_right
    (entry.trans (le_sup' (fun x => 2 * mass (v x)) (mem_univ x))) pos.le

end Arche.Lessons.Next.N12Chains.Share
