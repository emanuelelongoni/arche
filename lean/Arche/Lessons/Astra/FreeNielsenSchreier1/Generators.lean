import Arche.Lessons.Astra.FreeNielsenSchreier1.Tiles
import Arche.Lessons.Astra.FreeNielsenSchreier1.Transversal


namespace Arche.Lessons.Astra.FreeNielsenSchreier1.Generators

open FreeGroup hiding map_one map_mul map_inv
open Arche.Lessons.GroupProofs.FreeUniversal2.CoreGraphs
open Arche.Lessons.GroupProofs.FreeWords1.Shared
open Arche.Lessons.GroupProofs.FreeGraphs1.SchreierBasis

variable {X : Type*} {H : Subgroup (FreeGroup X)} {r : Cosets H → FreeGroup X}
open _root_.Arche.Lessons.Astra.FreeNielsenSchreier1.Action Shared Tiles

def positive (r : Cosets H → FreeGroup X) : Set H :=
  {g | g ≠ 1 ∧ ∃ c x, gamma r c (x,true) = g.val}

variable (h : IsSchreier H r)
include h

theorem data : Data (tree X) H (Set.range r) :=
  ⟨isTree,act,fixed,fun g => noSwap g.val,(Transversal.tile h).1,(Transversal.tile h).2⟩

theorem lands (c : Cosets H) (y : X × Bool) (g : H) :
    r c * mk [y] ∈ tile (Set.range r) g ↔ gamma r c y = g.val := by
  let k : H := ⟨_,gamma_mem h c y⟩
  have a : r c * mk [y] ∈ tile (Set.range r) k := by
    refine ⟨_,⟨move H (mk [y]) c,rfl⟩,?_⟩
    exact inv_mul_cancel_right _ _
  exact ⟨fun b => congrArg Subtype.val (((data h).cover _).unique a b),
    fun e => (show k = g from Subtype.ext e) ▸ a⟩

theorem neighbours (g : H) :
    g ∈ S (tree X) (Set.range r) ↔ g ≠ 1 ∧ ∃ c y, gamma r c y = g.val := by
  constructor
  · rintro ⟨ne,_,⟨c,rfl⟩,v,hv,e⟩
    obtain ⟨y,rfl⟩ := adj.mp e
    exact ⟨ne,c,y,(lands h c y g).mp hv⟩
  · rintro ⟨ne,c,y,e⟩
    exact ⟨ne,_,⟨c,rfl⟩,_,(lands h c y g).mpr e,adj.mpr ⟨y,rfl⟩⟩

theorem unique {g : H} (ne : g ≠ 1) {c d : Cosets H} {y z : X × Bool}
    (a : gamma r c y = g.val) (b : gamma r d z = g.val) : c = d ∧ y = z := by
  obtain ⟨e,f⟩ := (data h).edge ne ⟨c,rfl⟩ ((lands h _ _ g).mpr a)
    ⟨d,rfl⟩ ((lands h _ _ g).mpr b) (adj.mpr ⟨y,rfl⟩) (adj.mpr ⟨z,rfl⟩)
  rw [e] at f
  exact ⟨(h.mem c).symm.trans ((congrArg (coset H) e).trans (h.mem d)),distinct (r d) f⟩

theorem pick : Picks (positive r) (S (tree X) (Set.range r)) := by
  constructor
  · rintro g ⟨ne,c,x,e⟩
    exact (neighbours h g).mpr ⟨ne,c,(x,true),e⟩
  intro g hg
  have rev {c y} (e : gamma r c y = g.val) :
      gamma r (move H (mk [y]) c) (bar y) = (g⁻¹ : H).val := by
    rw [gamma_bar,e]; rfl
  constructor
  · rintro ⟨ne,c,x,e⟩ ⟨ni,d,z,f⟩
    have q := (unique h ni (rev e) f).2
    simp [bar] at q
  · intro hn
    obtain ⟨ne,c,⟨x,_|_⟩,e⟩ := (neighbours h g).mp hg
    · exact (hn ⟨inv_ne_one.mpr ne,_,x,rev e⟩).elim
    · exact ⟨ne,c,x,e⟩

theorem certificate :
    (∀ c y, gamma r c y ∈ H ∧ (gamma r c y = 1 ↔ r c * mk [y] ∈ Set.range r) ∧
      gamma r (move H (mk [y]) c) (bar y) = (gamma r c y)⁻¹) ∧
    (∀ c y d z, r c * mk [y] ∉ Set.range r → gamma r c y = gamma r d z → c = d ∧ y = z) ∧
    ∃ b : FreeGroupBasis (positive r) H, ∀ a, b a = a.val := by
  refine ⟨fun c y => ⟨gamma_mem h c y,gamma_one h c y,gamma_bar r c y⟩,
    fun c y d z ne e => ?_,(data h).basis (pick h)⟩
  apply unique h (g := ⟨_,gamma_mem h c y⟩) _ rfl e.symm
  exact fun eq => ne ((gamma_one h c y).mp (congrArg Subtype.val eq))

end Arche.Lessons.Astra.FreeNielsenSchreier1.Generators
