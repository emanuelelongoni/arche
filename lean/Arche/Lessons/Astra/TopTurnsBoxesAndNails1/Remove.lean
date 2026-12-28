import Arche.Lessons.Astra.TopTurnsBoxesAndNails1.Move

set_option autoImplicit false
namespace Arche.Lessons.Astra.TopTurnsBoxesAndNails1.Remove

open Set Metric Shared Arche.Lessons.SurfaceWords.VanKampen

variable {E : Set ℂ} {N M : Finset ℝ} {r : ℝ}

/-- The old radius still works for the nails left in place. -/
theorem smaller (D : Setup E N r) (sub : M ⊆ N) : Setup E M r :=
  ⟨D.toStrip, D.pos, fun p hp => D.disc p (sub hp),
    fun p hp q hq => D.gap p (sub hp) q (sub hq)⟩

lemma subset (E : Set ℂ) (sub : M ⊆ N) : space E N ⊆ space E M := by
  intro z hz
  obtain ⟨he, h⟩ := mem_space.mp hz
  exact mem_space.mpr ⟨he, fun q hq => h q (sub hq)⟩

lemma keep (D : Setup E N r) (sub : M ⊆ N) (b : space E N) (hb : b.val.im < 0)
    (p : N) (hp : p.val ∈ M) :
    FundamentalGroup.map (Glue.incl (subset E sub)) b (gen D b hb p) =
      gen (smaller D sub) (Glue.incl (subset E sub) b) hb ⟨p.val,hp⟩ :=
  Move.map_gen D (smaller D sub) (subset E sub) b hb p ⟨p.val,hp⟩ rfl

/-- After removing the nail the entire disc is available. Contract the
lap there relative to its endpoint and cancel the two opposite legs. -/
lemma kill (D : Setup E N r) (sub : M ⊆ N) (b : space E N) (hb : b.val.im < 0)
    (p : N) (hp : p.val ∉ M) :
    FundamentalGroup.map (Glue.incl (subset E sub)) b (gen D b hb p) = 1 := by
  let f := Glue.incl (subset E sub)
  have disc : closedBall (p.val : ℂ) r ⊆ space E M := by
    intro z hz
    refine mem_space.mpr ⟨D.disc _ p.property hz, fun x hx eq => ?_⟩
    subst z
    exact (apart D p x (sub hx) (fun e => hp (e ▸ hx))).not_ge hz
  have circ (z : Circle) : (f (rim D p z)).val ∈ closedBall (p.val : ℂ) r := by
    change (p.val : ℂ) - Complex.I * r * (z : ℂ) ∈ closedBall (p.val : ℂ) r
    simp [mem_closedBall, abs_of_pos D.pos]
  have contract : ((lap D p).map f.continuous).Homotopic (Path.refl _) :=
    Move.lower_ways _ (convex_closedBall _ _) disc _ _ (fun _ => circ _) (fun _ => circ 1)
  let l := (leg D hb (bottom D p)).map f.continuous
  unfold gen gamma
  dsimp only
  rw [map_cls, Path.map_trans, Path.map_trans]
  change cls (l.trans (((lap D p).map f.continuous).trans l.symm)) = 1
  rw [← cls_refl, cls_eq]
  exact ((Path.Homotopic.refl l).hcomp ((contract.hcomp (.refl l.symm)).trans
    (Path.Homotopic.refl_trans l.symm))).trans (Path.Homotopic.trans_symm l)

end Arche.Lessons.Astra.TopTurnsBoxesAndNails1.Remove
