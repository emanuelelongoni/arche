import Arche.Lessons.Next.N1Factoring.OneEdge

open Filter Topology Set
namespace Arche.Lessons.Astra.ClaimsDevRingFactoringOneEdgeATiltedLine1.Shared

open Polynomial Arche.Lessons.Next.N1Factoring Arche.Lessons.Next.N1Factoring.Weights

theorem divides {K : Type*} [Field K] (V : Val K) (f : K[X])
    (hn : 1 ≤ f.natDegree) (h0 : f.coeff 0 ≠ 0)
    (h : ∀ i ≤ f.natDegree, f.coeff i ≠ 0 → (V.ord (f.coeff f.natDegree) : ℝ) +
      (V.ord (f.coeff 0) - V.ord (f.coeff f.natDegree) : ℤ) * (f.natDegree - i) / f.natDegree ≤
        V.ord (f.coeff i)) (g q : K[X]) (he : f = g * q) :
    (f.natDegree : ℤ) ∣ (V.ord (f.coeff 0) - V.ord (f.coeff f.natDegree)) * g.natDegree := by
  subst f
  have hf : g * q ≠ 0 := fun e => h0 (by rw [e]; simp)
  have hn' : ((g * q).natDegree : ℝ) ≠ 0 := by exact_mod_cast (by omega : (g*q).natDegree ≠ 0)
  set m := V.ord ((g*q).coeff 0) - V.ord ((g*q).coeff (g*q).natDegree) with hm
  obtain ⟨a,b⟩ := OneEdge.step1 V hf hn h0 ((m:ℝ)/(g*q).natDegree)
    (by rw [div_mul_cancel₀ _ hn',hm]; push_cast; ring) h
  obtain ⟨_,r,s⟩ := OneEdge.step2 V (left_ne_zero_of_mul hf) (right_ne_zero_of_mul hf) _ h0 a b
  refine ⟨V.ord (g.coeff 0) - V.ord (g.coeff g.natDegree), ?_⟩
  have e : (m:ℝ) / (g*q).natDegree * g.natDegree =
      V.ord (g.coeff 0) - (V.ord (g.coeff g.natDegree) : ℝ) := by linarith
  have e' : (m:ℝ) * g.natDegree =
      (g*q).natDegree * (V.ord (g.coeff 0) - (V.ord (g.coeff g.natDegree) : ℝ)) := by
    rw [← e]; field_simp
  exact_mod_cast e'

end Arche.Lessons.Astra.ClaimsDevRingFactoringOneEdgeATiltedLine1.Shared
