import Arche.Lessons.Astra.FreeNielsenSchreier1.Route
import Arche.Lessons.Astra.FreeNielsenSchreier1.Shared


namespace Arche.Lessons.Astra.FreeNielsenSchreier1.Tiles

open SimpleGraph
open FreeGroup hiding map_one map_mul map_inv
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
  change h • a = g • a at e
  rw [mul_smul,← e,inv_smul_smul]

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
def Picks (A B : Set G) := A ⊆ B ∧ ∀ g ∈ B, (g ∈ A ↔ g⁻¹ ∉ A)

namespace Data
variable (t : Data Γ G D) {A : Set G} (ha : Picks A (S Γ D))
include t ha

theorem onto : Function.Surjective (lift (fun a : A => a.val)) := by
  let f := lift (fun a : A => a.val)
  have gen : ∀ s ∈ S Γ D, s ∈ f.range := by
    intro s hs
    by_cases h : s ∈ A
    · exact ⟨of ⟨_,h⟩,lift_apply_of⟩
    · have h' := not_not.mp (mt (ha.2 s hs).mpr h)
      exact inv_mem_iff.mp (show s⁻¹ ∈ f.range from ⟨of ⟨_,h'⟩,lift_apply_of⟩)
  have along {u v : V} (p : Γ.Walk u v) : ∀ (g h : G), u ∈ tile D g → v ∈ tile D h →
      g⁻¹*h ∈ f.range := by
    induction p with
    | nil =>
      intro g h a b
      rw [(t.cover _).unique a b,inv_mul_cancel]
      exact f.range.one_mem
    | @cons u w v e p ih =>
      intro g h a b
      obtain ⟨k,c⟩ := (t.cover w).exists
      by_cases eq : g = k
      · exact eq.symm ▸ ih k h c b
      simpa [mul_assoc] using f.range.mul_mem (gen _ (t.step a c e eq)) (ih k h c b)
  intro g
  obtain ⟨d,hd⟩ := t.con.nonempty.some
  obtain ⟨p⟩ := t.tree.connected d (g • d)
  have res := along p 1 g (by simpa) ⟨d,hd,rfl⟩
  rw [inv_one,one_mul] at res
  exact res

theorem basis : ∃ b : FreeGroupBasis A G, ∀ a, b a = a.val := by
  classical
  let val : A × Bool → G := fun a => cond a.2 a.1.val a.1.val⁻¹
  have inv (p : A × Bool) : val (bar p) = (val p)⁻¹ := by
    rcases p with ⟨a,_|_⟩ <;> simp [val,bar]
  have inj : Function.Injective val := by
    rintro ⟨a,i⟩ ⟨b,j⟩ eq
    have ban (a b : A) (e : a.val = b.val⁻¹) : False :=
      (ha.2 _ (ha.1 b.property)).mp b.property (e ▸ a.property)
    cases i <;> cases j <;> simp only [val,Bool.cond_false,Bool.cond_true,inv_inj] at eq
    · exact Prod.ext (Subtype.ext eq) rfl
    · exact (ban b a eq.symm).elim
    · exact (ban a b eq).elim
    · exact Prod.ext (Subtype.ext eq) rfl
  let f := lift (fun a : A => a.val)
  have faithful : Function.Injective f := by
    apply (injective_iff_map_eq_one f).mpr
    intro w hw
    by_contra hn
    have chain : (w.toWord.map val).IsChain (fun a b => b ≠ a⁻¹) := by
      rw [List.isChain_map]
      exact List.IsChain.imp (fun a b h e =>
        (compatible_iff a b).mp h (inj (e.trans (inv a).symm))) isReduced_toWord
    have mem : ∀ s ∈ w.toWord.map val, s ∈ S Γ D := by
      intro s hs
      obtain ⟨⟨a,_|_⟩,_,rfl⟩ := List.mem_map.mp hs
      · exact (t.invS (ha.1 a.property)).1
      · exact ha.1 a.property
    apply Route.no_relation t.tree (tile D) t.conn (fun ne => t.dis ne) (S Γ D)
      (fun _ h => h.1) t.bridge _ mem chain (by simpa using hn)
    change f (FreeGroup.mk w.toWord) = 1
    rwa [mk_toWord]
  let e := MulEquiv.ofBijective f ⟨faithful,t.onto ha⟩
  exact ⟨⟨e.symm⟩, fun _ => lift_apply_of⟩
end Data


theorem certificate (t : Data Γ G D) :
    (∀ g : G, (Γ.induce (tile D g)).Connected) ∧
    (∀ v, ∃! g : G, v ∈ tile D g) ∧ Function.Injective (tile D (G := G)) ∧
    (∀ g : G, g ∈ S Γ D →
      (∃! e : V × V, e.1 ∈ D ∧ e.2 ∈ tile D g ∧ Γ.Adj e.1 e.2) ∧
      g⁻¹ ∈ S Γ D ∧ g⁻¹ ≠ g) ∧
    (∀ A : Set G, Picks A (S Γ D) → ∃ b : FreeGroupBasis A G, ∀ a, b a = a.val) ∧
    ∃ A : Set G, Picks A (S Γ D) ∧ ∃ b : FreeGroupBasis A G, ∀ a, b a = a.val := by
  classical
  refine ⟨t.conn,t.cover,t.inj,fun g h => ⟨?_,t.invS h⟩,fun _ ha => t.basis ha,?_⟩
  · obtain ⟨ne,p,hp,q,hq,e⟩ := h
    refine ⟨(p,q),⟨hp,hq,e⟩,?_⟩
    rintro ⟨a,b⟩ ⟨ha,hb,e'⟩
    obtain ⟨r,s⟩ := t.edge ne ha hb hp hq e' e
    exact Prod.ext r s
  · let : LinearOrder G := linearOrderOfSTO WellOrderingRel
    let A : Set G := {g | g ∈ S Γ D ∧ g < g⁻¹}
    have pick : Picks A (S Γ D) := by
      refine ⟨fun _ h => h.1,fun g h => ?_⟩
      simp only [A,Set.mem_ofPred_eq,h,(t.invS h).1,true_and,inv_inv,not_lt]
      exact ⟨le_of_lt,fun le => lt_of_le_of_ne le (t.invS h).2.symm⟩
    exact ⟨A,pick,t.basis pick⟩

end Arche.Lessons.Astra.FreeNielsenSchreier1.Tiles
