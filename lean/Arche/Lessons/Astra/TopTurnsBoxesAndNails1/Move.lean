import Arche.Lessons.Astra.TopTurnsBoxesAndNails1.Shared
import Arche.Lessons.Astra.TopTurnsBoxesAndNails1.Glue

set_option autoImplicit false
namespace Arche.Lessons.Astra.TopTurnsBoxesAndNails1.Move
noncomputable section

open Set Metric
open scoped unitInterval
open Arche.Lessons.SurfaceWords.VanKampen
open Arche.Lessons.Loops.BasePoint
open Shared
variable {E F : Set ℂ} {N M : Finset ℝ} {r : ℝ}

def Universal (D : Setup E N r) (b : space E N) (hb : b.val.im < 0) : Prop :=
  ∀ (G : Type) [Group G] (g : ℝ → G), ∃! h : FundamentalGroup (space E N) b →* G,
    ∀ p : N, h (gen D b hb p) = g p

lemma lower_ways {X : Set ℂ} {a b : X} (S : Set ℂ) (cv : Convex ℝ S) (sub : S ⊆ X)
    (p q : Path a b) (hp : ∀ t, (p t).val ∈ S) (hq : ∀ t, (q t).val ∈ S) :
    p.Homotopic q := by
  have ha : a.val ∈ S := p.source ▸ hp 0
  have hb : b.val ∈ S := p.target ▸ hp 1
  let lift (u : Path a b) (h : ∀ t, (u t).val ∈ S) : Path (⟨a.val,ha⟩ : S) ⟨b.val,hb⟩ :=
    ⟨⟨fun t => ⟨_,h t⟩,by fun_prop⟩,Subtype.ext (congrArg (fun z : X => z.val) u.source),
     Subtype.ext (congrArg (fun z : X => z.val) u.target)⟩
  let := cv.contractibleSpace ⟨_,ha⟩
  exact (SimplyConnectedSpace.paths_homotopic (lift p hp) (lift q hq)).map (Glue.incl sub)

open Path.Homotopic.Quotient in
lemma move_gen (D : Setup E N r) (a b : space E N) (ha : a.val.im < 0) (hb : b.val.im < 0)
    (p : N) : transport (leg D ha hb) (gen D a ha p) = gen D b hb p := by
  let u := leg D ha hb
  let v := leg D ha (bottom D p)
  let w := leg D hb (bottom D p)
  have e : (u.symm.trans v).Homotopic w := by
    refine lower_ways (lower E) (convex_lower D.toStrip) (lower_sub E N) _ _ ?_
      (leg_lower D hb (bottom D p))
    intro t
    rw [Path.trans_apply]
    split
    · exact leg_lower D ha hb _
    · exact leg_lower D ha (bottom D p) _
  have eq := Path.Homotopic.Quotient.eq.mpr e
  change FundamentalGroup.fromPath ((mk u).symm.trans
    ((mk (v.trans ((lap D p).trans v.symm))).trans (mk u))) =
    FundamentalGroup.fromPath (mk (w.trans ((lap D p).trans w.symm)))
  simp only [mk_trans,mk_symm] at eq ⊢
  have rev : (mk w).symm = (mk v).symm.trans (mk u) := by
    rw [← eq,← mk_symm,← mk_trans,← mk_symm]
    simp
  rw [rev,← eq]
  simp

lemma move_univ (D : Setup E N r) (a b : space E N) (ha : a.val.im < 0) (hb : b.val.im < 0)
    (h : Universal D a ha) : Universal D b hb := by
  intro G _ g
  let e := transport (leg D ha hb)
  obtain ⟨f,hf,uniq⟩ := h G g
  refine ⟨f.comp e.symm.toMonoidHom,fun p => ?_,fun k hk => ?_⟩
  · rw [← move_gen D a b ha hb]
    exact (congrArg f (e.symm_apply_apply _)).trans (hf p)
  · have eq : k.comp e.toMonoidHom = f := uniq _ fun p => by
      change k (transport (leg D ha hb) _) = _
      rw [move_gen]
      exact hk p
    ext x
    exact (congrArg k (e.apply_symm_apply x)).symm.trans (DFunLike.congr_fun eq _)

lemma map_gen (D : Setup E N r) (D' : Setup F M r) (sub : space E N ⊆ space F M)
    (b : space E N) (hb : b.val.im < 0) (p : N) (q : M) (eq : p.val = q.val) :
    FundamentalGroup.map (Glue.incl sub) b (gen D b hb p) =
      gen D' (Glue.incl sub b) hb q := by
  unfold gen gamma
  dsimp only
  rw [map_cls, Path.map_trans, Path.map_trans]
  obtain ⟨p,hp⟩ := p
  obtain ⟨q,hq⟩ := q
  change p = q at eq
  subst q
  rfl


end
end Arche.Lessons.Astra.TopTurnsBoxesAndNails1.Move
