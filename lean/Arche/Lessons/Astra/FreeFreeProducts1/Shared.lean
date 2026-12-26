import Mathlib
namespace Arche.Lessons.Astra.FreeFreeProducts1.Shared
universe u v
variable {I : Type v} {G : I → Type u} [∀ i, Group (G i)] {P Q : Type u} [Group P] [Group Q]
def UP (j : ∀ i, G i →* P) : Prop :=
  ∀ (K : Type u) [Group K] (f : ∀ i, G i →* K), ∃! h : P →* K, ∀ i, h.comp (j i) = f i

variable {j : ∀ i, G i →* P} {k : ∀ i, G i →* Q}

lemma fixed (a : UP j) (h : P →* P) (hh : ∀ i, h.comp (j i) = j i) :
    h = MonoidHom.id P := (a P j).unique hh (fun _ => rfl)

theorem certificate (a : UP j) (b : UP k) :
    (∃! h : P →* Q, ∀ i, h.comp (j i) = k i) ∧
    (∃ e : P ≃* Q, ∀ i, e.toMonoidHom.comp (j i) = k i) ∧
    Subgroup.closure (⋃ i, (j i).range : Set P) = ⊤ := by
  refine ⟨a Q k,?_,?_⟩
  · obtain ⟨h,hh,_⟩ := a Q k
    obtain ⟨g,hg,_⟩ := b P j
    have gh := fixed a (g.comp h) (fun i => by rw [MonoidHom.comp_assoc,hh,hg])
    have hg' := fixed b (h.comp g) (fun i => by rw [MonoidHom.comp_assoc,hg,hh])
    exact ⟨{ h with invFun := g
                    left_inv := fun x => DFunLike.congr_fun gh x
                    right_inv := fun x => DFunLike.congr_fun hg' x },hh⟩
  · let S := Subgroup.closure (⋃ i, (j i).range : Set P)
    let l : ∀ i, G i →* S := fun i => (j i).codRestrict S fun x =>
      Subgroup.subset_closure (Set.mem_iUnion.mpr ⟨i,x,rfl⟩)
    obtain ⟨h,hh,_⟩ := a S l
    have e := fixed a (S.subtype.comp h) (fun i => by rw [MonoidHom.comp_assoc,hh]; rfl)
    apply top_unique
    intro x _
    exact (show (h x : P) = x from DFunLike.congr_fun e x) ▸ (h x).property

end Arche.Lessons.Astra.FreeFreeProducts1.Shared
