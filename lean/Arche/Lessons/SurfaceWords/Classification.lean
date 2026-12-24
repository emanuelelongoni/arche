import Arche.Lessons.SurfaceWords.WordGroup
import Mathlib.GroupTheory.PresentedGroup

/-! top.surfaces.classification.proof, Step 1: the group of `|W|` is the quotient of the group of the graph
(`group`), and part (a) for words with one class of corners (`presentation`). -/

open Set Topology unitInterval MulOpposite
open Arche.Lessons.SurfaceWords.PathValues Arche.Lessons.SurfaceWords.VanKampen
open Arche.Lessons.SurfaceWords.DiscLoop Arche.Lessons.SurfaceWords.DiscAttached
open Arche.Lessons.SurfaceWords.Points Arche.Lessons.SurfaceWords.SideGraph
open Arche.Lessons.SurfaceWords.GraphGroup Arche.Lessons.SurfaceWords.AttachedGroup
open Arche.Lessons.SurfaceWords.Discs Arche.Lessons.SurfaceWords.Words
open Arche.Lessons.SurfaceWords.Words.Gluing Arche.Lessons.SurfaceWords.WordGroup
namespace Arche.Lessons.SurfaceWords.Classification
noncomputable section

variable {α : Type*} (W : Word α)

/-- The points of `|W|` that are corners. -/
def corners : Set (Surface W) := range fun i : Fin W.length => (poly W).pt (circ W.length i)
/-- The number `V` of classes of corners. -/
def V : ℕ := (corners W).ncard
/-- The number `E` of letters. -/
def E : ℕ := Nat.card (Letters W)
/-- The Euler characteristic `V - E + 1`. -/
def chi : ℤ := V W - E W + 1
/-- Each letter occurs with both exponents. -/
def Both : Prop := ∀ a ∈ names W, (a, true) ∈ W ∧ (a, false) ∈ W
/-- The word `W` as an element of the free group on its letters. -/
def word : FreeGroup (Letters W) := FreeGroup.mk (List.ofFn fun i => (letter W i, W[i].2))

variable {W}

/-! ### Step 1 -/

/-- The group of `|W|` is the quotient of the group of the graph by the conjugates of `W`. -/
lemma group (hW : W ≠ []) :
    ∃ p : FundamentalGroup (Border W) (bp W 0) →* FundamentalGroup (Surface W) (corner' W 0),
      Function.Surjective p ∧ p.ker = Subgroup.normalClosure {cls (loop hW)} ∧
      ∀ l : Path (bp W 0) (bp W 0), p (cls l) = cls (l.map continuous_subtypeVal) := by
  obtain ⟨e, he⟩ := attached_group (attached hW)
  refine ⟨push ⟨Subtype.val, (attached hW).ci⟩ rfl, fun b => ?_, ?_, fun l => push_cls _ _ _⟩
  · obtain ⟨a, ha⟩ := QuotientGroup.mk_surjective (e b)
    exact ⟨a, e.injective ((he a).trans ha)⟩
  · ext a
    rw [MonoidHom.mem_ker, ← QuotientGroup.eq_one_iff, ← he, map_eq_one_iff e e.injective]; rfl

/-- The vertices of the graph are the corners. -/
lemma mem_verts (y : Border W) : y ∈ verts (sides W) ↔ y.1 ∈ corners W := by
  have side_end (i : Fin W.length) : ((i : ℕ) : ℝ) + 1 = ((i + 1 : ℕ) : ℝ) := by push_cast; rfl
  have next (i : Fin W.length) : (poly W).pt (circ W.length (((i : ℕ) : ℝ) + 1)) ∈ corners W := by
    rw [side_end, ← circ_nat i.pos]
    exact ⟨⟨_, Nat.mod_lt _ i.pos⟩, rfl⟩
  constructor
  · rintro ⟨⟨a, b⟩, rfl⟩
    change (poly W).pt ((poly W).path (side W a) (tip b)) ∈ _
    rcases poly_ends W (side W a) with ⟨h, k⟩ | ⟨h, k⟩ <;> cases b
    · exact (congrArg (· ∈ corners W) (congrArg _ h)).mpr ⟨_, rfl⟩
    · exact (congrArg (· ∈ corners W) (congrArg _ k)).mpr (next _)
    · exact (congrArg (· ∈ corners W) (congrArg _ k)).mpr (next _)
    · exact (congrArg (· ∈ corners W) (congrArg _ h)).mpr ⟨_, rfl⟩
  · rintro ⟨i, h⟩
    rcases poly_ends W i with ⟨k, -⟩ | ⟨k, -⟩
    · refine ⟨(letter W i, false), Subtype.ext (Eq.trans ?_ h)⟩
      exact (congrArg Subtype.val (sides_eq W i 0)).trans (congrArg _ k)
    · refine ⟨(letter W i, true), Subtype.ext (Eq.trans ?_ h)⟩
      exact (congrArg Subtype.val (sides_eq W i 1)).trans (congrArg _ k)

lemma base_mem (hW : W ≠ []) : bp W 0 ∈ verts (sides W) :=
  (mem_verts _).mpr ⟨⟨0, pos hW⟩, by simp [bp, corner']⟩

lemma card_verts [Fintype (verts (sides W))] : Fintype.card (verts (sides W)) = V W := by
  rw [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq, V, ← ncard_image_of_injective _ Subtype.val_injective]
  congr 1
  ext y
  constructor
  · rintro ⟨y, h, rfl⟩; exact (mem_verts y).mp h
  · intro h
    have : y ∈ range (corner' W) := by obtain ⟨i, rfl⟩ := h; exact ⟨_, rfl⟩
    exact ⟨⟨y, this⟩, (mem_verts _).mpr h, rfl⟩

/-- The quotient by a relation, for the opposite groups. -/
lemma op_quotient {G π F : Type*} [Group G] [Group π] [Group F] (p : G →* π) (w : G)
    (hp : Function.Surjective p) (kp : p.ker = Subgroup.normalClosure {w}) (f : Gᵐᵒᵖ ≃* F) :
    ∃ e : πᵐᵒᵖ ≃* F ⧸ Subgroup.normalClosure {f (op w)}, ∀ g, e (op (p g)) = QuotientGroup.mk (f (op g)) := by
  let N := Subgroup.normalClosure {f (op w)}
  let h : F →* πᵐᵒᵖ := (MonoidHom.op p).comp f.symm.toMonoidHom
  have hh (g) : h (f (op g)) = op (p g) := by
    change MonoidHom.op p (f.symm (f (op g))) = _
    rw [f.symm_apply_apply]; rfl
  have hs : Function.Surjective h := fun b => by
    obtain ⟨a, ha⟩ := hp b.unop
    exact ⟨f (op a), by rw [hh, ha]; rfl⟩
  have k : h.ker = N := by
    apply le_antisymm
    · intro x hx
      obtain ⟨⟨g⟩, rfl⟩ := f.surjective x
      have hg : g ∈ p.ker := op_injective ((hh g).symm.trans hx)
      let i : G →* F := f.toMonoidHom.comp (MulEquiv.inv' G).toMonoidHom
      have hi (g) : i g = (f (op g))⁻¹ := (congrArg f (op_inv g)).trans (map_inv f _)
      have : Subgroup.normalClosure {w} ≤ N.comap i := by
        refine Subgroup.normalClosure_le_normal ?_
        intro x hx
        rw [show x = w from hx]
        change i w ∈ N
        rw [hi]; exact N.inv_mem (Subgroup.subset_normalClosure rfl)
      have m : i g ∈ N := this (kp ▸ hg)
      rw [hi] at m
      exact inv_mem_iff.mp m
    · refine Subgroup.normalClosure_le_normal ?_
      rintro _ rfl
      have : w ∈ p.ker := kp ▸ Subgroup.subset_normalClosure rfl
      exact (hh w).trans (congrArg op this)
  let e := (QuotientGroup.quotientMulEquivOfEq k.symm).trans (QuotientGroup.quotientKerEquivOfSurjective h hs)
  refine ⟨e.symm, fun g => e.symm_apply_eq.mpr ?_⟩
  exact (hh g).symm

lemma mk_prod {L : Type*} (U : List (L × Bool)) :
    FreeGroup.mk U = (U.map fun x => if x.2 then FreeGroup.of x.1 else (FreeGroup.of x.1)⁻¹).prod := by
  have h : FreeGroup.lift FreeGroup.of (FreeGroup.mk U) = FreeGroup.mk U :=
    DFunLike.congr_fun (FreeGroup.lift_of_eq_id L) _
  rw [← h, FreeGroup.lift_mk]
  congr 2
  funext ⟨a, b⟩
  cases b <;> rfl

/-- top.surfaces.classification (a), the first claim. If all corners of `W` are glued to one point, then
the group of `|W|` is generated by the letters, with the only relation `W = 1`. The letter `a` is the class
of the closed path given by the sides with this letter. (Mathlib writes the product of loops in the
opposite order, therefore the opposite group.) -/
theorem presentation (hW : W ≠ []) (h1 : (poly W).OneCorner) :
    ∃ l : Letters W → Path (corner' W 0) (corner' W 0),
      (∀ i t, l (letter W i) t = (poly W).pt ((poly W).path i t)) ∧
      ∃ e : (FundamentalGroup (Surface W) (corner' W 0))ᵐᵒᵖ ≃* PresentedGroup {word W},
        ∀ a, e (op (cls (l a))) = PresentedGroup.of a := by
  have one (y) (hy : y ∈ verts (sides W)) : y = bp W 0 := by
    obtain ⟨q, hq⟩ := (oneCorner_poly W).mp h1
    have k {y : Border W} (hy : y ∈ verts (sides W)) : y.1 = q := by
      obtain ⟨i, h⟩ := (mem_verts y).mp hy
      exact h.symm.trans (hq i i.2)
    exact Subtype.ext ((k hy).trans (k (base_mem hW)).symm)
  have h0 (a) : sides W (a, 0) = bp W 0 := one _ ⟨(a, false), rfl⟩
  have h1 (a) : sides W (a, 1) = bp W 0 := one _ ⟨(a, true), rfl⟩
  have vs : verts (sides W) = {bp W 0} := by
    ext y; exact ⟨one y, by rintro rfl; exact base_mem hW⟩
  obtain ⟨f, hf⟩ := free_edges (edges hW) vs h0 h1
  let l (a) : Path (bp W 0) (bp W 0) :=
    (edge (edges hW).quot.continuous a).cast (h0 a).symm (h1 a).symm
  obtain ⟨p, hp, kp, pl⟩ := group hW
  obtain ⟨e, he⟩ := op_quotient p _ hp kp f
  -- the path `W` is the word `W`
  have rel : f (op (cls (loop hW))) = word W := by
    obtain ⟨c, hc⟩ := exists_ways (bp W 0)
    have val (l : Path (bp W 0) (bp W 0)) : (mapVal f.toMonoidHom (loops c)).val l = f (op (cls l)) :=
      congrArg f (loops_loop c hc l)
    rw [← val, val_loop hW, word, mk_prod, List.map_ofFn]
    congr 2
    funext i
    have e : (mapVal f.toMonoidHom (loops c)).val (edge (continuous_sides W) (letter W i)) =
        FreeGroup.of (letter W i) := by
      rw [← hf, ← val]; exact Val.congr _ fun t => rfl
    simp only [e, Function.comp_apply]
  refine ⟨fun a => (l a).map continuous_subtypeVal, fun i t => congrArg Subtype.val (sides_eq W i t),
    e.trans (QuotientGroup.quotientMulEquivOfEq (by rw [rel])), fun a => ?_⟩
  have := he (cls (l a))
  rw [pl, hf] at this
  exact congrArg _ this

end
end Arche.Lessons.SurfaceWords.Classification
