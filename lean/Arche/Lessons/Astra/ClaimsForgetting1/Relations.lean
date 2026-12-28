import Mathlib
namespace Arche.Lessons.Astra.ClaimsForgetting1.Relations
open CategoryTheory CategoryTheory.Limits Opposite
open scoped SetRel
universe u

variable {X Y Z : RelCat.{u}}

def union (X Y : RelCat.{u}) : RelCat.{u} := Sum X Y

def left (X Y : RelCat.{u}) : X ⟶ union X Y :=
  .ofRel {p | Sum.inl p.1 = p.2}

def right (X Y : RelCat.{u}) : Y ⟶ union X Y :=
  .ofRel {p | Sum.inr p.1 = p.2}

def first (X Y : RelCat.{u}) : union X Y ⟶ X :=
  .ofRel (left X Y).rel.inv

def second (X Y : RelCat.{u}) : union X Y ⟶ Y :=
  .ofRel (right X Y).rel.inv

def pair (f : Z ⟶ X) (g : Z ⟶ Y) : Z ⟶ union X Y :=
  .ofRel {p | Sum.elim (fun x => p.1 ~[f.rel] x) (fun y => p.1 ~[g.rel] y) p.2}

def copair (f : X ⟶ Z) (g : Y ⟶ Z) : union X Y ⟶ Z :=
  .ofRel {p | Sum.elim (fun x => x ~[f.rel] p.2) (fun y => y ~[g.rel] p.2) p.1}

lemma comp_first (m : Z ⟶ union X Y) (z : Z) (x : X) :
    z ~[(m ≫ first X Y).rel] x ↔ z ~[m.rel] Sum.inl x := by
  change (∃ t : Sum X Y, z ~[m.rel] t ∧ Sum.inl x = t) ↔ _
  simp

lemma comp_second (m : Z ⟶ union X Y) (z : Z) (y : Y) :
    z ~[(m ≫ second X Y).rel] y ↔ z ~[m.rel] Sum.inr y := by
  change (∃ t : Sum X Y, z ~[m.rel] t ∧ Sum.inr y = t) ↔ _
  simp

lemma left_comp (m : union X Y ⟶ Z) (x : X) (z : Z) :
    x ~[(left X Y ≫ m).rel] z ↔ Sum.inl x ~[m.rel] z := by
  change (∃ t : Sum X Y, Sum.inl x = t ∧ t ~[m.rel] z) ↔ _
  simp

lemma right_comp (m : union X Y ⟶ Z) (y : Y) (z : Z) :
    y ~[(right X Y ≫ m).rel] z ↔ Sum.inr y ~[m.rel] z := by
  change (∃ t : Sum X Y, Sum.inr y = t ∧ t ~[m.rel] z) ↔ _
  simp

def product (X Y : RelCat.{u}) : IsLimit (BinaryFan.mk (first X Y) (second X Y)) := by
  refine BinaryFan.isLimitMk (fun s => pair s.fst s.snd) ?_ ?_ ?_
  · intro s
    ext ⟨z,x⟩
    exact comp_first _ _ _
  · intro s
    ext ⟨z,y⟩
    exact comp_second _ _ _
  intro s m hx hy
  ext ⟨z,x|y⟩
  · exact (comp_first m z x).symm.trans (by rw [hx]; rfl)
  · exact (comp_second m z y).symm.trans (by rw [hy]; rfl)

def coproduct (X Y : RelCat.{u}) : IsColimit (BinaryCofan.mk (left X Y) (right X Y)) := by
  refine BinaryCofan.isColimitMk (fun s => copair s.inl s.inr) ?_ ?_ ?_
  · intro s
    ext ⟨x,z⟩
    exact left_comp _ _ _
  · intro s
    ext ⟨y,z⟩
    exact right_comp _ _ _
  intro s m hx hy
  ext ⟨x|y,z⟩
  · exact (left_comp m x z).symm.trans (by rw [hx]; rfl)
  · exact (right_comp m y z).symm.trans (by rw [hy]; rfl)

theorem certificate :
    (∃ (F : RelCat.{u} ⥤ RelCat.{u}ᵒᵖ) (G : RelCat.{u}ᵒᵖ ⥤ RelCat.{u}),
      F ⋙ G = 𝟭 _ ∧ G ⋙ F = 𝟭 _ ∧ ∀ X, F.obj X = op X) ∧
    ∀ X Y : RelCat.{u}, Nonempty (IsLimit (BinaryFan.mk (first X Y) (second X Y))) ∧
      Nonempty (IsColimit (BinaryCofan.mk (left X Y) (right X Y))) :=
  ⟨⟨RelCat.opFunctor,RelCat.unopFunctor,rfl,rfl,fun _ => rfl⟩,
    fun X Y => ⟨⟨product X Y⟩,⟨coproduct X Y⟩⟩⟩

end Arche.Lessons.Astra.ClaimsForgetting1.Relations
