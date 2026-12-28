import Arche.Lessons.Astra.TopDrawingsPSurfacesOnTrust1.EdgeTree

set_option autoImplicit false
namespace Arche.Lessons.Astra.TopDrawingsPSurfacesOnTrust1.EdgeAttach
noncomputable section

open Edge EdgeGeometry EdgeTree
open Quiver (HasInvolutiveReverse reverse)
open Arche.Lessons.SurfaceWords.VanKampen Arche.Lessons.SurfaceWords.DiscAttached
open Arche.Lessons.SurfaceWords.Discs Arche.Lessons.SurfaceWords.DiscLoop
open Arche.Lessons.SurfaceWords.AttachedGroup

variable {V : Type} [Quiver.{1} V] [HasInvolutiveReverse V]
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
variable {v : V} {S : Type} {F F' : List (Face V)}

lemma killed (g : Drawing V Y) (h : g.Complete F) : g.Kills F := by
  rintro ⟨a,p⟩ mem
  exact cls_eq.mpr ((h.2 a a p .nil).mpr (Steps.erase p mem))

lemma bij (g : Drawing V Y) (h : g.Complete F) (a : V) :
    Function.Bijective (g.send (killed g h) a) := by
  constructor
  · rintro ⟨p⟩ ⟨q⟩ eq
    exact word_eq.mpr ((h.2 a a p q).mp (cls_eq.mp eq))
  · intro x
    obtain ⟨p,rfl⟩ := cls_surj x
    obtain ⟨w, hw⟩ := h.1 a a p
    exact ⟨word F w, cls_eq.mpr hw⟩

def forget (inc : F ⊆ F') (a : V) : Loops F a →* Loops F' a where
  toFun := Quotient.lift (fun p => word F' p) fun _ _ h => word_eq.mpr (Steps.more h inc)
  map_one' := rfl
  map_mul' := by rintro ⟨p⟩ ⟨q⟩; rfl

/-- Step 4, one more disc. Work at its starting point. The map back to
edge words descends through the entire normal closure, since the boundary
can be erased by one B. The forward map is onto by van Kampen. -/
theorem add_disc [PathConnectedSpace Y] (g : Drawing V Y) (h : g.Complete F)
    (a : V) (w : Walk a a) {i : Y → X} {Φ : Disc → X}
    {p : Path (g.pt a) (g.pt a)} (same : p.Homotopic (g.run w))
    (attach : Attached p i Φ) (t : ∀ b, Walk a b) :
    (g.map ⟨i,attach.ci⟩).Complete (⟨a,w⟩::F) := by
  let f : C(Y,X) := ⟨i,attach.ci⟩
  let L : List (Face V) := ⟨a,w⟩::F
  let K := Subgroup.normalClosure ({g.loop w} : Set (FundamentalGroup Y (g.pt a)))
  have assoc := attached_group attach
  rw [cls_eq.mpr same] at assoc
  obtain ⟨e, he⟩ := assoc
  have eq (z : FundamentalGroup Y (g.pt a)) :
      e (FundamentalGroup.map f (g.pt a) z) = QuotientGroup.mk z := by
    refine (congrArg e ?_).trans (he z)
    obtain ⟨p,rfl⟩ := cls_surj z
    exact (push_eq rfl fun _ => rfl).symm
  have kills : (g.map f).Kills L := by
    intro w' mem
    rcases List.mem_cons.mp mem with rfl | mem
    · change (g.map f).loop w = 1
      apply e.injective
      rw [g.loop_map, eq]
      refine Eq.trans ?_ (map_one e).symm
      exact (QuotientGroup.eq_one_iff _).mpr (Subgroup.subset_normalClosure (Set.mem_singleton _))
    · rw [g.loop_map, killed g h _ mem, map_one]; rfl
  apply fromBase _ kills a t
  let base := MulEquiv.ofBijective (g.send (killed g h) a) (bij g h a)
  let down := forget (show F ⊆ L from List.subset_cons_of_subset _ (List.Subset.refl _)) a
  let π := down.comp base.symm.toMonoidHom
  have back (p : Walk a a) : π (g.loop p) = word L p :=
    congrArg down (base.symm_apply_apply (word F p))
  have ker : K ≤ π.ker := by
    apply Subgroup.normalClosure_le_normal
    rw [Set.singleton_subset_iff]
    change π (g.loop w) = 1
    rw [back]
    exact (word_eq (q := .nil)).mpr (Steps.erase w (by simp [L]))
  have left (p : Walk a a) : QuotientGroup.lift K π ker (e ((g.map f).loop p)) = word L p := by
    rw [g.loop_map, eq]
    exact back p
  constructor
  · rintro ⟨p⟩ ⟨q⟩ heq
    change (g.map f).loop p = (g.map f).loop q at heq
    change word L p = word L q
    rw [← left p, ← left q, heq]
  · intro z
    obtain ⟨x, hx⟩ := QuotientGroup.mk_surjective (e z)
    obtain ⟨⟨p⟩, rfl⟩ := (bij g h a).2 x
    refine ⟨word L p, e.injective ?_⟩
    change e ((g.map f).loop p) = _
    rw [g.loop_map, eq]
    exact hx

/-- A graph with specified spanning tree and free basis, followed by any
finite sequence of topological disc gluings. -/
inductive Built (T : Tree v S) :
    ∀ {X : Type} [TopologicalSpace X], Drawing V X → List (Face V) → Prop
  | graph {X : Type} [TopologicalSpace X] (g : Drawing V X) : T.GraphFree g → Built T g []
  | attach {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] [PathConnectedSpace Y]
      {g : Drawing V Y} {F : List (Face V)} {a : V} (w : Walk a a)
      {i : Y → X} {Φ : Disc → X} {p : Path (g.pt a) (g.pt a)}
      (same : p.Homotopic (g.run w)) (h : Attached p i Φ) :
      Built T g F → Built T (g.map ⟨i,h.ci⟩) (⟨a,w⟩::F)

/-- Parts (a) and (b), including constant paths and arbitrary endpoints. -/
theorem edge_paths {T : Tree v S} {g : Drawing V X} (b : Built T g F) :
    g.Complete F := by
  induction b with
  | graph g h => exact T.graph g h
  | attach w same h _ ih => exact add_disc _ ih _ w same h fun b => (T.t _).reverse.comp (T.t b)

end
end Arche.Lessons.Astra.TopDrawingsPSurfacesOnTrust1.EdgeAttach
