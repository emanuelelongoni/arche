import Arche.Lessons.Astra.AnaEndsTwoEnds2.BasisOp
import Arche.Lessons.Astra.AnaEndsTwoEnds2.BasisPoint
open Filter Topology
namespace Arche.Lessons.Astra.AnaEndsTwoEnds2.Basis
open Set MeasureTheory Shared OneEnd Sturm BasisData
open scoped ComplexConjugate InnerProductSpace
noncomputable section
variable {P : Coeff} {q w : ℝ → ℝ} {l r : BC} {Λ : ℕ → ℝ} {U V : ℕ → ℝ → ℝ}
open BasisShift BasisParseval

lemma below (d : Data P q w l r Λ U V) :
    ∃ t G, Inverse P (pot q w t) l r G := by
  let t := Λ 0 - 1
  have s := shift d t
  exact ⟨t,inverse s.cq (regular s (fun n => by
    dsimp [t]
    linarith [d.mono.monotone (Nat.zero_le n)]))⟩

lemma complete (d : Data P q w l r Λ U V) :
    ∃ B : HilbertBasis ℕ ℂ (H P),
      ∀ n, B n =ᵐ[volume.restrict P.I] fun x => ((Real.sqrt (w x) * U n x : ℝ) : ℂ) := by
  obtain ⟨t,G,h⟩ := below d
  exact BasisOp.basis (shift d t) h

lemma adjust {f g v : F} (h : Adm P (cx q) l r f g v) (t : ℝ) :
    Adm P (cx (pot q w t)) l r (fun x => f x - t * cx w x * g x) g v := by
  refine ⟨?_,h.2⟩
  intro x hx
  refine ⟨(h.1 x hx).1,?_⟩
  convert (h.1 x hx).2 using 1
  simp only [cx,pot,Complex.ofReal_sub,Complex.ofReal_mul]
  ring

theorem certificate (d : Data P q w l r Λ U V) :
    (∃ B : HilbertBasis ℕ ℂ (H P),
      ∀ n, B n =ᵐ[volume.restrict P.I] fun x => ((Real.sqrt (w x) * U n x : ℝ) : ℂ)) ∧
    (∀ f : F, AEStronglyMeasurable f (volume.restrict P.I) →
      IntegrableOn (fun x => w x * ‖f x‖^2) P.I →
      (∃ u : H P, u =ᵐ[volume.restrict P.I] wt w f) ∧
      Tendsto (fun N => ∫ x in P.a..P.b, w x * ‖f x -
        ∑ n ∈ Finset.range N, coeff P w U f n * U n x‖^2) atTop (𝓝 0) ∧
      HasSum (fun n => ‖coeff P w U f n‖ ^ 2) (∫ x in P.a..P.b, w x * ‖f x‖^2)) ∧
    (∀ (f g : F) (u v : H P), u =ᵐ[volume.restrict P.I] wt w f →
      v =ᵐ[volume.restrict P.I] wt w g →
      ⟪v,u⟫_ℂ = ∫ x in P.a..P.b, (w x:ℂ) * f x * conj (g x)) ∧
    (∀ f g v, ContinuousOn f P.I → Adm P (cx q) l r f g v →
      (∀ x ∈ P.I, Summable (fun n => ‖coeff P w U g n * U n x‖)) ∧
      TendstoUniformlyOn (fun N x => ∑ n ∈ Finset.range N, coeff P w U g n * U n x) g atTop P.I) := by
  obtain ⟨B,hb⟩ := complete d
  refine ⟨⟨B,hb⟩,fun _ mf hf => ⟨lift d.cw d.pw mf hf,expansion d.cw d.pw d.cu B hb mf hf⟩,
    fun _ _ _ _ hu hv => BasisParseval.inner d.pw hv hu,?_⟩
  intro f g v cf h
  obtain ⟨t,G,a⟩ := below d
  exact BasisPoint.point a (shift d t) B hb
    (cf.sub ((continuousOn_const.mul (cc d.cw)).mul h.1.cu)) (adjust h t)
end
end Arche.Lessons.Astra.AnaEndsTwoEnds2.Basis
