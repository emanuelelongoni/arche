import Arche.Lessons.Astra.LogicSymmetricChoice1.Indices

noncomputable section
namespace Arche.Lessons.Astra.LogicSymmetricChoice1.Bijections
open ZFSet FirstOrder Language Structure
open Arche.Lessons.ModelsOfSetTheory ForcingTheorem Counting Extension CohenOrder
open Arche.Lessons.ModelsOfSetTheory.Cardinals hiding nm
open Arche.Lessons.Astra.LogicSymmetricChoice1.Shared
open Indices Collection

universe u v w
variable {M : ZFSet.{u}} [Fact M.IsTransitive] [M ⊨ Theory.zf] {α β : Type*}
variable {r : ℕ} [NeZero r] {a b c p q : M} {G : ZFSet.{u}}


def Vars (r : ℕ) [NeZero r] (x : M) := x ∈ Set.range (ix (M := M) (r := r))

lemma dfVars (r : ℕ) [NeZero r] {f : (α → M) → M} (h : DfbF Set.univ f) :
    Dfb Set.univ fun v => Vars r (f v) := dfb_mem (indices M r) h

def Bij (r : ℕ) [NeZero r] (t : M) :=
  (∀ w : M, w.1 ∈ t.1 → ∃ x y : M, w = pr x y ∧ Vars r x ∧ Vars r y) ∧
  (∀ x : M, Vars r x → ∃ y : M, (pr x y).1 ∈ t.1) ∧
  (∀ y : M, Vars r y → ∃ x : M, (pr x y).1 ∈ t.1) ∧
  (∀ x y z : M, (pr x y).1 ∈ t.1 → (pr x z).1 ∈ t.1 → y = z) ∧
  (∀ x y z : M, (pr y x).1 ∈ t.1 → (pr z x).1 ∈ t.1 → y = z)

lemma dfBij (r : ℕ) [NeZero r] {f : (α → M) → M} (h : DfbF Set.univ f) :
    Dfb Set.univ fun v => Bij r (f v) := by
  refine Dfb.comp₁ (p := Bij r) ?_ h
  unfold Bij
  dfb [dfVars r ?_]

lemma bij_of_graph {π : Perm r} (t : M) (e : ∀ x : M, x.1 ∈ t.1 ↔ x ∈ edges M π) :
    Bij r t := by
  have E {a b : M} (h : (pr a b).1 ∈ t.1) : ∃ i, ix i = a ∧ ix (π i) = b := by
    obtain ⟨i,u⟩ := (e _).mp h
    exact ⟨i,pr_inj.mp u⟩
  refine ⟨?_,?_,?_,?_,?_⟩
  · intro w h
    obtain ⟨i,rfl⟩ := (e _).mp h
    exact ⟨_,_,rfl,⟨_,rfl⟩,⟨_,rfl⟩⟩
  · rintro _ ⟨i,rfl⟩; exact ⟨ix (π i),(e _).mpr ⟨i,rfl⟩⟩
  · rintro _ ⟨j,rfl⟩
    obtain ⟨i,rfl⟩ := π.surjective j
    exact ⟨ix i,(e _).mpr ⟨i,rfl⟩⟩
  · intro x y z v w
    obtain ⟨i,rfl,rfl⟩ := E v
    obtain ⟨j,u,rfl⟩ := E w
    rw [ix_inj u]
  · intro x y z v w
    obtain ⟨i,rfl,rfl⟩ := E v
    obtain ⟨j,rfl,u⟩ := E w
    rw [π.injective (ix_inj u)]

lemma graph_of_bij {t : M} (h : Bij r t) : ∃ π : Perm r, ∀ x : M, x.1 ∈ t.1 ↔ x ∈ edges M π := by
  have E {a b : M} (w : (pr a b).1 ∈ t.1) : Vars r a ∧ Vars r b := by
    obtain ⟨_,_,e,m,n⟩ := h.1 _ w
    obtain ⟨rfl,rfl⟩ := pr_inj.mp e; exact ⟨m,n⟩
  have H (i : Ball r) : ∃ j : Ball r, (pr (ix i : M) (ix j)).1 ∈ t.1 := by
    obtain ⟨b,w⟩ := h.2.1 (ix i) ⟨_,rfl⟩
    obtain ⟨j,rfl⟩ := (E w).2; exact ⟨j,w⟩
  choose f hf using H
  have u : Function.Injective f := by
    intro i j e
    have m := hf i; rw [e] at m
    exact ix_inj (h.2.2.2.2 _ _ _ m (hf j))
  have v : Function.Surjective f := by
    intro j
    obtain ⟨a,w⟩ := h.2.2.1 (ix j) ⟨_,rfl⟩
    obtain ⟨i,rfl⟩ := (E w).1
    exact ⟨i,ix_inj (h.2.2.2.1 _ _ _ (hf i) w)⟩
  refine ⟨Equiv.ofBijective f ⟨u,v⟩,fun x => ?_⟩
  constructor
  · intro m
    obtain ⟨_,_,rfl,⟨i,rfl⟩,⟨j,rfl⟩⟩ := h.1 _ m
    exact edge.mpr (ix_inj (h.2.2.2.1 _ _ _ (hf i) m))
  · rintro ⟨i,rfl⟩; exact hf i

lemma small_bij (M : ZFSet.{u}) [Fact M.IsTransitive] [M ⊨ Theory.zf] (r : ℕ) [NeZero r] :
    SmallIn {t : M | Bij r t} := by
  refine cut (subsets (Shared.prod (indices M r) (indices M r))) (dfBij r (.proj _)) ?_
  intro t h w m
  obtain ⟨x,y,e,i,j⟩ := h.1 w m
  exact ⟨x,i,y,j,e⟩

end Arche.Lessons.Astra.LogicSymmetricChoice1.Bijections
