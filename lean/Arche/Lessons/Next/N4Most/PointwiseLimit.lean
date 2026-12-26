import Arche.Lessons.Next.N4Most.Baire
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Tactic

/-!
A limit of continuous functions on a complete metric space is continuous at most points.
The sequence `f₁, f₂, …` is `f 0, f 1, …` here.
-/

open Set Filter Topology

namespace Arche.Lessons.Next.N4Most.PointwiseLimit

open Baire

section

variable {X : Type*} [MetricSpace X] {f : ℕ → X → ℝ} {g : X → ℝ}

/-- The set `F_{k,N}`: from `N` on the values at `x` differ by at most `1/k`. -/
def settled (f : ℕ → X → ℝ) (k N : ℕ) : Set X :=
  {x | ∀ m ≥ N, ∀ n ≥ N, |f m x - f n x| ≤ 1 / (k : ℝ)}

/-- The set `G_k`, the union of the interiors of the sets `F_{k,N}`. -/
def good (f : ℕ → X → ℝ) (k : ℕ) : Set X := ⋃ N, interior (settled f k N)

/-- Step 1: `F_{k,N}` is closed, as an intersection of closed sets. -/
lemma isClosed_settled (hf : ∀ n, Continuous (f n)) (k N : ℕ) : IsClosed (settled f k N) := by
  simp only [settled, ofPred_forall]
  exact isClosed_iInter fun m => isClosed_iInter fun _ => isClosed_iInter fun n =>
    isClosed_iInter fun _ => isClosed_le ((hf m).sub (hf n)).abs continuous_const

omit [MetricSpace X] in
/-- Step 1: for fixed `k` the sets `F_{k,N}` cover the space, because the sequences converge. -/
lemma exists_settled (hg : ∀ x, Tendsto (fun n => f n x) atTop (𝓝 (g x))) {k : ℕ} (hk : 1 ≤ k)
    (x : X) : ∃ N, x ∈ settled f k N := by
  have hk0 : (0 : ℝ) < 1 / k := by positivity
  obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.1 (hg x).cauchySeq (1 / k) hk0
  exact ⟨N, fun m hm n hn => by rw [← Real.dist_eq]; exact (hN m hm n hn).le⟩

lemma isOpen_good (f : ℕ → X → ℝ) (k : ℕ) : IsOpen (good f k) := isOpen_iUnion fun _ => isOpen_interior

/-- Step 1: `G_k` is dense, by Baire's theorem (b). -/
lemma dense_good [CompleteSpace X] (hf : ∀ n, Continuous (f n))
    (hg : ∀ x, Tendsto (fun n => f n x) atTop (𝓝 (g x))) {k : ℕ} (hk : 1 ≤ k) :
    Dense (good f k) := by
  refine dense_iff_inter_open.2 fun U hU hne => ?_
  obtain ⟨N, V, hV, ⟨x, hx⟩, hVU, hVF⟩ := part_b hU hne (isClosed_settled hf k)
    fun x _ => mem_iUnion.2 (exists_settled hg hk x)
  exact ⟨x, hVU hx, mem_iUnion.2 ⟨N, interior_maximal hVF hV hx⟩⟩

/-- Step 2: at a point of all `G_k` the limit is continuous. -/
lemma continuousAt_of_good (hf : ∀ n, Continuous (f n))
    (hg : ∀ x, Tendsto (fun n => f n x) atTop (𝓝 (g x))) {x : X} (hx : ∀ k ≥ 1, x ∈ good f k) :
    ContinuousAt g x := by
  refine Metric.continuousAt_iff'.2 fun ε hε => ?_
  obtain ⟨j, hj⟩ := exists_nat_one_div_lt (show 0 < ε / 3 by linarith)
  rw [← Nat.cast_add_one] at hj
  have hk0 : (0 : ℝ) < 1 / (j + 1 : ℕ) := by positivity
  obtain ⟨N, hN⟩ := mem_iUnion.1 (hx (j + 1) (by omega))
  -- let `m → ∞`
  have near : ∀ y ∈ interior (settled f (j + 1) N), |g y - f N y| ≤ 1 / (j + 1 : ℕ) := fun y hy =>
    le_of_tendsto ((hg y).sub_const (f N y)).abs
      (eventually_atTop.2 ⟨N, fun m hm => interior_subset hy m hm N le_rfl⟩)
  filter_upwards [isOpen_interior.mem_nhds hN,
    Metric.continuousAt_iff'.1 (hf N).continuousAt _ hk0] with y hy hc
  rw [Real.dist_eq] at hc ⊢
  have a := abs_le.1 (near y hy)
  have b := abs_le.1 (near x hN)
  have c := abs_lt.1 hc
  rw [abs_lt]
  constructor <;> linarith [a.1, a.2, b.1, b.2, c.1, c.2]

/-- Step 3 for a sequence of continuous functions on a complete metric space. -/
theorem of_sequence [CompleteSpace X] (hf : ∀ n, Continuous (f n))
    (hg : ∀ x, Tendsto (fun n => f n x) atTop (𝓝 (g x))) :
    (MostPoints fun x => ContinuousAt g x) ∧
      ∀ U : Set X, IsOpen U → U.Nonempty → ∃ x ∈ U, ContinuousAt g x := by
  constructor
  · refine Meagre.mono (B := ⋃ k, (good f (k + 1))ᶜ) ⟨_, fun k => ?_, rfl⟩ fun x hx => ?_
    · refine (nowhereDense_closed_iff (isOpen_good f _).isClosed_compl).2 ?_
      rw [compl_compl]
      exact dense_good hf hg (by omega)
    · by_contra hno
      simp only [mem_iUnion, mem_compl_iff, not_exists, not_not] at hno
      refine hx (continuousAt_of_good hf hg fun k hk => ?_)
      simpa only [Nat.sub_add_cancel hk] using hno (k - 1)
  · intro U hU hne
    obtain ⟨x, hxU, hx⟩ := part_a hU hne (fun k => isOpen_good f (k + 1))
      fun k => dense_good hf hg (by omega)
    exact ⟨x, hxU, continuousAt_of_good hf hg fun k hk => by
      simpa only [Nat.sub_add_cancel hk] using hx (k - 1)⟩

end

/-- The derivative is the limit of the functions `n (g(x + 1/n) - g(x))`, here with `n + 1` for `n`. -/
lemma tendsto_quotients {g : ℝ → ℝ} (hg : Differentiable ℝ g) (x : ℝ) :
    Tendsto (fun n : ℕ => ((n : ℝ) + 1) * (g (x + 1 / ((n : ℝ) + 1)) - g x)) atTop (𝓝 (deriv g x)) := by
  have h := (hasDerivAt_iff_tendsto_slope_zero.1 (hg x).hasDerivAt).comp
    (tendsto_nhdsWithin_iff.2 ⟨tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ),
      Eventually.of_forall fun n : ℕ => (by positivity : (1 : ℝ) / ((n : ℝ) + 1) ≠ 0)⟩)
  refine h.congr fun n => ?_
  simp

/-- Certifies `top.most.pointwise-limit.proof`. The first part: if continuous real functions on a complete
metric space converge at each point, the limit is continuous at most points, and at some point of each
nonempty open set. The second part: the same for the derivative of a differentiable function on the line. -/
theorem pointwise_limit :
    (∀ (X : Type*) [MetricSpace X] [CompleteSpace X] (f : ℕ → X → ℝ) (g : X → ℝ),
      (∀ n, Continuous (f n)) → (∀ x, Tendsto (fun n => f n x) atTop (𝓝 (g x))) →
        (MostPoints fun x => ContinuousAt g x) ∧
          ∀ U : Set X, IsOpen U → U.Nonempty → ∃ x ∈ U, ContinuousAt g x) ∧
      ∀ g : ℝ → ℝ, Differentiable ℝ g → (MostPoints fun x => ContinuousAt (deriv g) x) ∧
        ∀ a b : ℝ, a < b → ∃ x ∈ Ioo a b, ContinuousAt (deriv g) x := by
  refine ⟨fun X _ _ f g hf hg => of_sequence hf hg, fun g hg => ?_⟩
  have h := of_sequence (f := fun (n : ℕ) (x : ℝ) => ((n : ℝ) + 1) * (g (x + 1 / ((n : ℝ) + 1)) - g x))
    (fun n => continuous_const.mul
      ((hg.continuous.comp (continuous_id.add continuous_const)).sub hg.continuous)) (tendsto_quotients hg)
  exact ⟨h.1, fun a b hab => h.2 _ isOpen_Ioo (nonempty_Ioo.2 hab)⟩

end Arche.Lessons.Next.N4Most.PointwiseLimit
