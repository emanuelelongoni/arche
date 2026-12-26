import Arche.Lessons.Astra.ClaimsDevRingFactoringOneEdgeATiltedLine1.Shared

open Filter Topology Set
namespace Arche.Lessons.Astra.ClaimsDevRingFactoringOneEdgeATiltedLine1.Edge

open Polynomial Arche.Lessons.Next.N1Factoring Arche.Lessons.Next.N1Factoring.Weights

noncomputable def w (p : ℕ) (s : ℝ) (f : ℚ[X]) (hf : f ≠ 0) : ℝ :=
  f.support.inf' (support_nonempty.mpr hf) fun i => (padicValRat p (f.coeff i) : ℝ) + s*i

lemma weight (p : ℕ) [Fact p.Prime] (s : ℝ) (f : ℚ[X]) (hf : f ≠ 0) :
    w p s f hf = (padic p).weight s f hf := by
  apply Finset.inf'_congr
  · rfl
  intro i hi
  rw [padic_ord p (mem_support_iff.mp hi)]

theorem m3 (p : ℕ) [Fact p.Prime] (s : ℝ) (g h : ℚ[X]) (hg : g ≠ 0) (hh : h ≠ 0) :
    w p s (g*h) (mul_ne_zero hg hh) = w p s g hg + w p s h hh := by
  simp only [weight]
  exact (padic p).weight_mul s hg hh

theorem m4 (p : ℕ) [Fact p.Prime] (f : ℚ[X]) (hn : 1 ≤ f.natDegree) (h0 : f.coeff 0 ≠ 0) :
    let n := f.natDegree
    let m := padicValRat p (f.coeff 0) - padicValRat p (f.coeff n)
    (∀ i ≤ n, f.coeff i ≠ 0 → (padicValRat p (f.coeff n) : ℝ) +
      (m : ℝ) * ((n:ℝ) - i) / n ≤ padicValRat p (f.coeff i)) →
    (∀ g h : ℚ[X], f = g*h → (n : ℤ) ∣ m * g.natDegree) ∧
    (Int.gcd m n = 1 → Irreducible f) := by
  intro n m h
  have ht : f.coeff f.natDegree ≠ 0 := leadingCoeff_ne_zero.mpr
    (fun e => h0 (by simp [e]))
  unfold m n at *
  rw [← padic_ord p h0, ← padic_ord p ht] at h ⊢
  have bound := fun i hi hi' => (h i hi hi').trans_eq
    (congrArg (Int.cast : ℤ → ℝ) (padic_ord p hi').symm)
  exact ⟨Shared.divides (padic p) f hn h0 bound,
    fun hc => OneEdge.criterion (padic p) f hn h0 hc bound⟩

end Arche.Lessons.Astra.ClaimsDevRingFactoringOneEdgeATiltedLine1.Edge
