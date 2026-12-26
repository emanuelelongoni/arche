import Arche.Lessons.Astra.FreeNielsenSchreier1.Walks
import Arche.Lessons.Astra.FreeNielsenSchreier1.Shared


namespace Arche.Lessons.Astra.FreeNielsenSchreier1.Tiles

open SimpleGraph FreeGroup hiding map_one map_mul map_inv
open Arche.Lessons.GroupProofs.FreeWords1.Shared

variable {V G : Type*} [Group G] [MulAction G V] {Γ : SimpleGraph V} {D : Set V}

def tile (D : Set V) (g : G) : Set V := (g • ·) '' D
def S (Γ : SimpleGraph V) (D : Set V) : Set G :=
  {g | g ≠ 1 ∧ ∃ p ∈ D, ∃ q ∈ tile D g, Γ.Adj p q}

structure Data (Γ : SimpleGraph V) (G : Type*) [Group G] [MulAction G V] (D : Set V) : Prop where
  tree : Γ.IsTree
  act : ∀ (g : G) {u v}, Γ.Adj u v → Γ.Adj (g • u) (g • v)
  fixed : ∀ (g : G) (v : V), g • v = v → g = 1
  swap : ∀ (g : G) {u v}, Γ.Adj u v → g • u = v → g • v = u → False
  con : (Γ.induce D).Connected
  rep : ∀ v, ∃! d : V, d ∈ D ∧ v ∈ MulAction.orbit G d

theorem shift (g : G) {h : G} {v : V} (hv : v ∈ tile D h) : g • v ∈ tile D (g*h) := by
  obtain ⟨d,hd,rfl⟩ := hv
  exact ⟨d,hd,mul_smul _ _ _⟩

@[simp] theorem unit : tile D (1 : G) = D := by simp [tile]

namespace Data
variable (t : Data Γ G D)
include t

theorem cover (v : V) : ∃! g : G, v ∈ tile D g := by
  obtain ⟨d,⟨hd,g,rfl⟩,uniq⟩ := t.rep v
  refine ⟨g,⟨d,hd,rfl⟩,?_⟩
  rintro h ⟨a,ha,e⟩
  obtain rfl := uniq a ⟨ha,h,e⟩
  apply inv_mul_eq_one.mp
  apply t.fixed _ a
  rw [mul_smul,e,inv_smul_smul]

theorem dis {g h : G} (ne : g ≠ h) : Disjoint (tile D g) (tile D h) :=
  Set.disjoint_left.mpr fun v p q => ne ((t.cover v).unique p q)

theorem inj : Function.Injective (tile D (G := G)) := by
  intro g h e
  obtain ⟨d,hd⟩ := t.con.nonempty
  have p : g • d ∈ tile D g := ⟨d,hd,rfl⟩
  exact (t.cover _).unique p (e ▸ p)

theorem conn (g : G) : (Γ.induce (tile D g)).Connected := by
  let f : Hom (Γ.induce D) (Γ.induce (tile D g)) :=
    ⟨fun d => ⟨g • d.val,d.val,d.property,rfl⟩, fun {_ _} e => t.act g e⟩
  apply t.con.map f
  rintro ⟨v,d,hd,rfl⟩
  exact ⟨⟨d,hd⟩,rfl⟩

theorem edge {g : G} (ne : g ≠ 1) {p q a b : V} (hp : p ∈ D) (hq : q ∈ tile D g)
    (ha : a ∈ D) (hb : b ∈ tile D g) (e : Γ.Adj p q) (e' : Γ.Adj a b) :
    p = a ∧ q = b :=
  Walks.unique_edge t.tree t.con (t.conn g) (by simpa using t.dis ne.symm) hp hq ha hb e e'

theorem invS {g : G} (h : g ∈ S Γ D) : g⁻¹ ∈ S Γ D ∧ g⁻¹ ≠ g := by
  obtain ⟨ne,p,hp,q,hq,e⟩ := h
  have a : g⁻¹ • q ∈ D := by simpa using shift g⁻¹ hq
  have b : g⁻¹ • p ∈ tile D g⁻¹ := ⟨_,hp,rfl⟩
  have c := t.act g⁻¹ e.symm
  refine ⟨⟨inv_ne_one.mpr ne,_,a,_,b,c⟩,fun eq => ?_⟩
  rw [eq] at a b c
  obtain ⟨s,r⟩ := t.edge ne hp hq a b e c
  exact t.swap g e r.symm s.symm

theorem bridge (g s : G) (h : s ∈ S Γ D) :
    ∃ p ∈ tile D g, ∃ q ∈ tile D (g*s), Γ.Adj p q := by
  obtain ⟨_,p,hp,q,hq,e⟩ := h
  exact ⟨_,⟨p,hp,rfl⟩,_,shift g hq,t.act g e⟩

theorem step {g h : G} {u v : V} (a : u ∈ tile D g) (b : v ∈ tile D h)
    (e : Γ.Adj u v) (ne : g ≠ h) : g⁻¹*h ∈ S Γ D :=
  ⟨mt inv_mul_eq_one.mp ne,_,by simpa using shift g⁻¹ a,_,shift g⁻¹ b,t.act g⁻¹ e⟩

end Data

end Arche.Lessons.Astra.FreeNielsenSchreier1.Tiles
