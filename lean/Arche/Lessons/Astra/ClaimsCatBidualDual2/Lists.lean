import Mathlib
open scoped symmDiff

namespace Arche.Lessons.Astra.ClaimsCatBidualDual2.Lists
noncomputable section

private theorem realCase {X : Type*} [Fintype X] (f : (X → ℝ) →ₗ[ℝ] ℝ) :
    ∃! a : X → ℝ, ∀ u, f u = ∑ i, a i * u i := by
  classical
  refine ⟨fun i => f (Pi.single i 1), fun u => ?_, fun a h => ?_⟩
  · have he : (∑ i, u i • (Pi.single i 1 : X → ℝ)) = u := by
      ext j
      simp [Finset.sum_apply, Pi.single_apply]
    simpa [map_sum, mul_comm] using (congrArg f he).symm
  · ext i
    simpa [Pi.single_apply] using (h (Pi.single i 1)).symm

private theorem sets {X : Type*} [Fintype X] [DecidableEq X] (f : Finset X → ZMod 2)
    (h : ∀ a b, f (a ∆ b) = f a + f b) :
    ∃! b : Finset X, ∀ a, f a = ((a ∩ b).card : ZMod 2) := by
  let b := Finset.univ.filter fun i => f {i} = 1
  have he (i : X) : f {i} = if i ∈ b then 1 else 0 := by
    simp only [b, Finset.mem_filter, Finset.mem_univ, true_and]
    generalize f {i} = z
    revert z
    decide
  have hn (s : Finset X) (i : X) : (({i} ∩ s : Finset X).card : ZMod 2) =
      if i ∈ s then 1 else 0 := by
    rw [← Finset.filter_mem_eq_inter, ← Finset.sum_boole]
    rw [Finset.sum_singleton]
  refine ⟨b, fun a => ?_, fun c hc => ?_⟩
  · rw [← Finset.filter_mem_eq_inter, ← Finset.sum_boole]
    induction a using Finset.induction_on with
    | empty => simpa using (h ∅ ∅).symm
    | @insert i a hi ih =>
      rw [Finset.sum_insert hi, ← ih, ← he, ← h,
        Finset.symmDiff_eq_union (Finset.disjoint_singleton_left.mpr hi), Finset.singleton_union]
  · ext i
    have hi := hc {i}
    rw [he, hn] at hi
    by_cases h1 : i ∈ c <;> by_cases h2 : i ∈ b <;> simp_all

variable {K : Type*} [Field K]
abbrev V (K : Type*) [Field K] := ℕ →₀ K

private theorem eval (a : ℕ → K) (x : V K) :
    Finsupp.linearCombination K a x = x.sum (fun i v => a i * v) := by
  simp [Finsupp.linearCombination_apply, mul_comm]

private theorem listCase (f : V K →ₗ[K] K) :
    ∃! a : ℕ → K, ∀ x : V K, f x = x.sum (fun i v => a i * v) := by
  let a := fun i => f (Finsupp.single i 1)
  have he : f = Finsupp.linearCombination K a := by
    ext i
    simp [a]
  refine ⟨a, fun x => (congrArg (fun g : V K →ₗ[K] K => g x) he).trans (eval a x),
    fun b hb => ?_⟩
  ext i
  simpa [a] using (hb (Finsupp.single i 1)).symm

theorem table :
    (∀ {X : Type*} [Fintype X] (f : (X → ℝ) →ₗ[ℝ] ℝ),
      ∃! a : X → ℝ, ∀ u, f u = ∑ i, a i * u i) ∧
    (∀ {X : Type*} [Fintype X] [DecidableEq X] (f : Finset X → ZMod 2),
      (∀ a b, f (a ∆ b) = f a + f b) →
      ∃! b : Finset X, ∀ a, f a = ((a ∩ b).card : ZMod 2)) ∧
    (∀ f : V K →ₗ[K] K, ∃! a : ℕ → K, ∀ x : V K, f x = x.sum (fun i v => a i * v)) ∧
    (∀ a : ℕ → K, ∃ f : V K →ₗ[K] K, ∀ x : V K, f x = x.sum (fun i v => a i * v)) :=
  ⟨fun f => realCase f, fun f => sets f, listCase, fun a => ⟨_, eval a⟩⟩

def pair : V K →ₗ[K] V K →ₗ[K] K :=
  (Finsupp.linearCombination K (fun i : ℕ => (FunLike.evalLinearMap K (V K) i : V K →ₗ[K] K))).flip

theorem pairingInfinite :
    (∀ w v : V K, pair w v = v.sum (fun i x => w i * x)) ∧
    (∀ w : V K, (∀ v, pair w v = 0) → w = 0) ∧
    (∀ v : V K, (∀ w, pair w v = 0) → v = 0) ∧
    ∃ f : V K →ₗ[K] K, (∀ v, f v = v.sum (fun _ x => x)) ∧
      ¬ ∃ w : V K, ∀ v, pair w v = f v := by
  have h (w v : V K) : pair w v = v.sum (fun i x => w i * x) := by
    simp [pair, Finsupp.linearCombination_apply, Finsupp.sum, LinearMap.sum_apply, mul_comm]
  refine ⟨h, ?_, ?_, Finsupp.linearCombination K (fun _ => 1), ?_, ?_⟩
  · intro w hw
    ext i
    simpa [h] using hw (Finsupp.single i 1)
  · intro v hv
    ext i
    have hi := hv (Finsupp.single i 1)
    rw [h] at hi
    simpa [Finsupp.single_apply, ite_mul, Finsupp.sum_ite_eq] using hi
  · intro v
    simp [eval]
  · rintro ⟨w, hw⟩
    obtain ⟨i, hi⟩ := Infinite.exists_notMem_finset w.support
    simp [h] at hw
    simpa [Finsupp.notMem_support_iff.mp hi] using hw (Finsupp.single i 1)

end
end Arche.Lessons.Astra.ClaimsCatBidualDual2.Lists
