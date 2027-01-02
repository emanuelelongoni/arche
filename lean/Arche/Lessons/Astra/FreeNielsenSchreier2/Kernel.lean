import Arche.Lessons.Astra.FreeNielsenSchreier1.Cosets
import Arche.Lessons.Astra.FreeNielsenSchreier1.Orbits
import Arche.Lessons.Astra.FreeNielsenSchreier1.Tiles

namespace Arche.Lessons.Astra.FreeNielsenSchreier2.Kernel
open Arche.Lessons.Astra.FreeNielsenSchreier1
open Monoid.CoprodI Cosets Subgroup

variable (M : Bool → Type*) [∀ i, Group (M i)]

def intoProduct : ∀ i, M i →* M false × M true
  | false => MonoidHom.inl _ _
  | true => MonoidHom.inr _ _

def projection : P M →* M false × M true := lift (intoProduct M)

lemma factor (i : Bool) (x : M i) : projection M (of x) = intoProduct M i x :=
  lift_of _ x

lemma inj (i : Bool) : Function.Injective (intoProduct M i) := by
  cases i
  · exact fun _ _ h => congrArg Prod.fst h
  exact fun _ _ h => congrArg Prod.snd h

lemma onto : Function.Surjective (projection M) := by
  rintro ⟨x,y⟩
  refine ⟨of x * of y,?_⟩
  rw [map_mul,factor,factor]
  change (x,1) * (1,y) = _
  simp

lemma conjugate (p : P M) (i : Bool) (g : (projection M).ker)
    (h : g.val ∈ (F M i).map (MulAut.conj p).toMonoidHom) : g = 1 := by
  obtain ⟨_,⟨x,rfl⟩,e⟩ := h
  change p * of x * p⁻¹ = g.val at e
  have z : projection M g.val = 1 := g.property
  rw [← e,map_mul,map_mul,map_inv,factor,mul_inv_eq_one,mul_eq_left] at z
  have hx : x = 1 := inj M i (z.trans (map_one _).symm)
  exact Subtype.ext (e.symm.trans (by rw [hx,map_one,mul_one,mul_inv_cancel]; rfl))

lemma freeVertices (g : (projection M).ker) (z : V M) (h : g • z = z) : g = 1 := by
  obtain ⟨i,q⟩ := z
  obtain ⟨p,rfl⟩ := QuotientGroup.mk_surjective q
  apply conjugate M p i g
  rw [← stab,MulAction.mem_stabilizer_iff]
  exact h

lemma basis :
    ∃ A : Set (projection M).ker, ∃ b : FreeGroupBasis A (projection M).ker,
      ∀ a, b a = a.val := by
  have ht := (Cosets.certificate M).1
  have act : ∀ (g : (projection M).ker) {u v : V M}, (tree M).Adj u v →
      (tree M).Adj (g • u) (g • v) := fun g u v => (acts g.val u v).mpr
  obtain ⟨D,_,con,rep⟩ := Orbits.orbit_subtree ht (projection M).ker act (v false 1)
  have data : Tiles.Data (tree M) (projection M).ker D := by
    refine ⟨ht,act,freeVertices M,?_,con,rep⟩
    rintro g _ _ ⟨i,p,rfl,rfl⟩ e _
    exact swap_ne i (g.val * p) p e
  obtain ⟨A,_,b,h⟩ := (Tiles.certificate data).2.2.2.2.2
  exact ⟨A,b,h⟩

theorem certificate :
    (∀ i (x : M i), projection M (of x) = intoProduct M i x) ∧
    Function.Surjective (projection M) ∧
    (∃ A : Set (projection M).ker, ∃ b : FreeGroupBasis A (projection M).ker,
      ∀ a, b a = a.val) ∧
    (projection M).ker.index = Nat.card (M false) * Nat.card (M true) := by
  refine ⟨factor M,onto M,basis M,?_⟩
  rw [index_ker,MonoidHom.range_eq_top_of_surjective _ (onto M),card_top,Nat.card_prod]

end Arche.Lessons.Astra.FreeNielsenSchreier2.Kernel
