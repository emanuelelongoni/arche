import Arche.Lessons.Astra.TopDrawingsPSurfacesOnTrust1.EdgeGeometry

set_option autoImplicit false
namespace Arche.Lessons.Astra.TopDrawingsPSurfacesOnTrust1.EdgeTree
noncomputable section

open Edge EdgeGeometry
open Quiver (HasInvolutiveReverse reverse)

variable {V : Type} [Quiver.{1} V] [HasInvolutiveReverse V]
variable {X : Type} [TopologicalSpace X] {v a b c : V} {S : Type}

abbrev Dart (V : Type) [Quiver.{1} V] := Σ a b : V, a ⟶ b
def around (t : ∀ x, Walk v x) (e : Dart V) := wrap (t e.1) e.2.2.toPath (t e.2.1)

/-- Rooted spanning-tree data. An edge either extends a tree path
(in one of its two orientations) or is a chord in one of its orientations. -/
structure Tree (v : V) (S : Type) where
  t : ∀ x, Walk v x
  root : t v = .nil
  chord : S → Dart V
  covers : ∀ {a b : V} (e : a ⟶ b),
    (t a).cons e = t b ∨ (t b).cons (reverse e) = t a ∨
    ∃ i, (⟨a,b,e⟩ : Dart V) = chord i ∨ (⟨b,a,reverse e⟩ : Dart V) = chord i

namespace Tree
variable (T : Tree v S)

def basic (i : S) := around T.t (T.chord i)

/-- The input from top.coverings.graph-free, stated directly on the
geometric tree loops. A free basis is given by an isomorphism carrying
these loops to the free generators. -/
def GraphFree (g : Drawing V X) :=
  ∃ e : FundamentalGroup X (g.pt v) ≃* FreeGroup S, ∀ i, e (g.loop (T.basic i)) = FreeGroup.of i

lemma flip (e : a ⟶ b) :
    around T.t ⟨b,a,reverse e⟩ = (around T.t ⟨a,b,e⟩).reverse := by
  simp [around, wrap]
  rw [← Quiver.Path.comp_assoc]; rfl

lemma branch (e : a ⟶ b) (h : (T.t a).cons e = T.t b) :
    word [] (around T.t ⟨a,b,e⟩) = 1 := by
  apply (word_eq (q := .nil)).mpr
  unfold around wrap
  dsimp only
  rw [← Quiver.Path.comp_assoc]
  change Steps [] (((T.t a).cons e).comp _) _
  rw [h]
  exact Steps.cancel _

/-- Step 3, generation. Inserting a trip to the root and back between
successive edges makes a product of the elementary loops. -/
theorem fix_all (f : Loops [] v →* Loops [] v)
    (fix : ∀ i, f (word [] (T.basic i)) = word [] (T.basic i)) :
    ∀ x, f x = x := by
  have one {a b : V} (e : a ⟶ b) :
      f (word [] (around T.t ⟨a,b,e⟩)) = word [] (around T.t ⟨a,b,e⟩) := by
    have backwards (k : f (word [] (around T.t ⟨b,a,reverse e⟩)) =
        word [] (around T.t ⟨b,a,reverse e⟩)) :
        f (word [] (around T.t ⟨a,b,e⟩)) = word [] (around T.t ⟨a,b,e⟩) := by
      rwa [T.flip, word_inv, map_inv, inv_inj] at k
    rcases T.covers e with h | h | ⟨i, h | h⟩
    · rw [T.branch _ h, map_one]
    · apply backwards
      rw [T.branch _ h, map_one]
    · rw [h]; exact fix i
    · apply backwards
      rw [h]; exact fix i
  have each {a b : V} (p : Walk a b) :
      f (word [] (wrap (T.t a) p (T.t b))) = word [] (wrap (T.t a) p (T.t b)) := by
    induction p with
    | nil =>
      have k : word [] (wrap (T.t a) .nil (T.t a)) = 1 := by
        apply (word_eq (q := .nil)).mpr
        simpa [wrap] using Steps.cancel (F := []) (T.t a)
      rw [k, map_one]
    | @cons b c p e ih =>
      have eq : word [] (wrap (T.t a) (p.cons e) (T.t c)) =
          word [] (around T.t ⟨b,c,e⟩) * word [] (wrap (T.t a) p (T.t b)) := by
        rw [← word_mul]
        apply word_eq.mpr
        have h := (Steps.refl (T.t a)).comp ((Steps.refl p).comp
          ((Steps.cancel' (F := []) (T.t b)).comp (Steps.refl (e.toPath.comp (T.t c).reverse))))
        change Steps [] (wrap (T.t a) (p.comp e.toPath) (T.t c)) _
        simpa only [around, wrap, Quiver.Path.comp_assoc, Quiver.Path.nil_comp] using h.symm
      rw [eq, map_mul, one, ih]
  rintro ⟨p⟩
  change f (word [] p) = word [] p
  simpa only [wrap, T.root, Quiver.Path.reverse, Quiver.Path.comp_nil,
    Quiver.Path.nil_comp] using each p

theorem graph_iso (g : Drawing V X) (basis : T.GraphFree g) :
    Function.Bijective (g.send (F := []) (by simp [Drawing.Kills]) v) := by
  obtain ⟨e, he⟩ := basis
  let f := g.send (F := []) (by simp [Drawing.Kills]) v
  let l := FreeGroup.lift (fun i => word [] (T.basic i))
  have forward : (e.toMonoidHom.comp (f.comp l)) = MonoidHom.id _ := by
    ext i
    simp [l]; exact he i
  have backward := T.fix_all (l.comp (e.toMonoidHom.comp f)) (fun i => by
    change l (e (g.loop (T.basic i))) = _
    rw [he]; exact FreeGroup.lift_apply_of)
  constructor
  · intro x y h
    exact (backward x).symm.trans ((congrArg (fun z => l (e z)) h).trans (backward y))
  · intro y
    refine ⟨l (e y), e.injective ?_⟩
    exact DFunLike.congr_fun forward (e y)

theorem graph (g : Drawing V X) (basis : T.GraphFree g) : g.Complete [] :=
  fromBase g (by simp [Drawing.Kills]) v T.t (T.graph_iso g basis)

end Tree
end
end Arche.Lessons.Astra.TopDrawingsPSurfacesOnTrust1.EdgeTree
