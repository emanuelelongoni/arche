import Arche.Lessons.Astra.ClaimsDevAnaContractImplicitFunctionLinesThatCross1.Slope

open Topology Filter
namespace Arche.Lessons.Astra.ClaimsDevAnaContractImplicitFunctionLinesThatCross1.Fractions

lemma test {a b c : ℝ} (ha : a ≠ 0) (hb : b ≠ 0) (hc : a*b = c) :
    HasDerivAt (fun y => c/y) (-c/b^2) b ∧
    HasDerivAt (fun z => z/a) (1/a) c ∧
    HasDerivAt (fun x => x*b) b a ∧
    (-c/b^2) * (1/a) * b = -1 := by
  refine ⟨?_, (hasDerivAt_id' c).div_const a, ?_, ?_⟩
  · simpa using! (hasDerivAt_const b c).div (hasDerivAt_id' b) hb
  · simpa using (hasDerivAt_id' a).mul_const b
  · rw [← hc]
    field_simp

theorem certificate {F : ℝ × ℝ × ℝ → ℝ} {D : ℝ × ℝ × ℝ →L[ℝ] ℝ}
    {a b c : ℝ} {X Y Z : ℝ × ℝ → ℝ}
    (d : HasFDerivAt F D (a,b,c))
    (hx : D (1,0,0) ≠ 0) (hy : D (0,1,0) ≠ 0) (hz : D (0,0,1) ≠ 0)
    (cx : ContinuousAt X (b,c)) (cy : ContinuousAt Y (a,c)) (cz : ContinuousAt Z (a,b))
    (x0 : X (b,c) = a) (y0 : Y (a,c) = b) (z0 : Z (a,b) = c)
    (ex : ∀ᶠ u in 𝓝 (b,c), F (X u,u.1,u.2) = 0)
    (ey : ∀ᶠ u in 𝓝 (a,c), F (u.1,Y u,u.2) = 0)
    (ez : ∀ᶠ u in 𝓝 (a,b), F (u.1,u.2,Z u) = 0) :
    HasDerivAt (fun y => X (y,c)) (-D (0,1,0) / D (1,0,0)) b ∧
    HasDerivAt (fun z => Y (a,z)) (-D (0,0,1) / D (0,1,0)) c ∧
    HasDerivAt (fun x => Z (x,b)) (-D (1,0,0) / D (0,0,1)) a ∧
    deriv (fun y => X (y,c)) b * deriv (fun z => Y (a,z)) c *
      deriv (fun x => Z (x,b)) a = -1 ∧ (type_of% @test) := by
  have tx : Tendsto (fun y => (y,c)) (𝓝 b) (𝓝 (b,c)) := tendsto_id.prodMk_nhds tendsto_const_nhds
  have ty : Tendsto (fun z => (a,z)) (𝓝 c) (𝓝 (a,c)) := tendsto_const_nhds.prodMk_nhds tendsto_id
  have tz : Tendsto (fun x => (x,b)) (𝓝 a) (𝓝 (a,b)) := tendsto_id.prodMk_nhds tendsto_const_nhds
  have dx := Slope.along (γ := fun y => (X (y,c),y,c)) (g := fun y => X (y,c)) (a := b)
    (F := F) (D := D) (by rw [x0]; exact d)
    ((cx.comp (f := fun y => (y,c)) tx).prodMk_nhds tx)
    (tx.eventually ex) (0,1,0) (1,0,0)
    (by simp [Prod.norm_def]) (by simp [Prod.norm_def]) hx (by intro x; ext <;> simp)
  have dy := Slope.along (γ := fun z => (a,Y (a,z),z)) (g := fun z => Y (a,z)) (a := c)
    (F := F) (D := D) (by rw [y0]; exact d)
    (continuousAt_const.prodMk_nhds ((cy.comp (f := fun z => (a,z)) ty).prodMk_nhds continuousAt_id))
    (ty.eventually ey) (0,0,1) (0,1,0)
    (by simp [Prod.norm_def]) (by simp [Prod.norm_def]) hy (by intro x; ext <;> simp)
  have dz := Slope.along (γ := fun x => (x,b,Z (x,b))) (g := fun x => Z (x,b)) (a := a)
    (F := F) (D := D) (by rw [z0]; exact d)
    (continuousAt_id.prodMk_nhds (continuousAt_const.prodMk_nhds (cz.comp (f := fun x => (x,b)) tz)))
    (tz.eventually ez) (1,0,0) (0,0,1)
    (by simp [Prod.norm_def]) (by simp [Prod.norm_def]) hz (by intro x; ext <;> simp)
  refine ⟨dx,dy,dz,?_,@test⟩
  rw [dx.deriv,dy.deriv,dz.deriv]
  field_simp

end Arche.Lessons.Astra.ClaimsDevAnaContractImplicitFunctionLinesThatCross1.Fractions
