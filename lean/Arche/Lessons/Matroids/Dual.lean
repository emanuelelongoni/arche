import Mathlib
import Arche.Lessons.Matroids.Bases

namespace Arche.Lessons.Matroids.Dual
open Finset
open Bases (Rules Largest extend Base Exchange topSize toBase contained Subsets)
variable {E : Type} [DecidableEq E] {I : Finset E → Prop}

variable [Fintype E]

variable {F : Finset E → Prop}

omit [Fintype E] in
lemma reverseExchange (h : Rules I) {B C} (b : Base I B) (c : Base I C)
    {x} (hx : x ∈ C \ B) : ∃ y ∈ B \ C, Base I ((insert x B).erase y) := by
  obtain ⟨xc,xb⟩ := mem_sdiff.mp hx
  have i := h.down (show insert x (B ∩ C) ⊆ C by grind) c.1
  obtain ⟨D,s,db,d,m⟩ := extend h i (show insert x (B ∩ C) ⊆ insert x B by grind)
  have size := le_antisymm (topSize h b D d) (m B (subset_insert _ _) b.1)
  have lt : D.card < (insert x B).card := by simp [size,xb]
  obtain ⟨y,hy,yd⟩ := not_subset.mp (mt card_le_card lt.not_ge)
  have eq : D = (insert x B).erase y := eq_of_subset_of_card_le (by grind)
    (by rw [card_erase_of_mem hy,card_insert_of_notMem xb,size]; simp)
  exact ⟨y,by grind,eq ▸ toBase h b d size⟩

def flipped (F : Finset E → Prop) (A : Finset E) := F Aᶜ
def dual (I : Finset E → Prop) := Subsets (flipped (Base I))

lemma complements (h : Rules I) : Rules (dual I) ∧ Base (dual I) = flipped (Base I) := by
  obtain ⟨B,b,_⟩ := contained h h.empty
  have ne : ∃ D, flipped (Base I) D := ⟨Bᶜ,by simpa [flipped]⟩
  have ex : Exchange (flipped (Base I)) := by
    intro P Q p q x hx
    obtain ⟨y,hy,k⟩ := reverseExchange h (B := Pᶜ) (C := Qᶜ) p q
      (x := x) (by simp at hx ⊢; tauto)
    refine ⟨y, by simp at hy ⊢; tauto, ?_⟩
    unfold flipped
    rw [show (insert y (P.erase x))ᶜ = (insert x Pᶜ).erase y by
      ext z; simp]
    exact k
  have t := Bases.bases.2 _ ne ex
  exact ⟨t.1,t.2.1⟩

omit [Fintype E] in
lemma count (X B : Finset E) :
    (X \ B).card + B.card = X.card + (B \ X).card := by
  have k := card_sdiff_add_card_inter B X
  rw [inter_comm] at k
  have := card_sdiff_add_card_inter X B
  omega

/-- comb.matroids.dual.proof -/
theorem duality (h : Rules I) :
    Rules (dual I) ∧ Base (dual I) = flipped (Base I) ∧ dual (dual I) = I ∧
    ∀ X A B C, Largest (dual I) X A → Largest I univ B → Largest I Xᶜ C →
      (A.card : ℤ) = X.card - (B.card : ℤ) + C.card := by
  obtain ⟨hd,bd⟩ := complements h
  refine ⟨hd,bd,?_,?_⟩
  · unfold dual at *
    rw [bd,show flipped (flipped (Base I)) = Base I by funext S; simp [flipped]]
    exact (show I = Subsets (Base I) from funext fun A =>
      propext ⟨contained h, fun ⟨_,b,ab⟩ => h.down ab b.1⟩).symm
  · rintro X A B C ⟨ax,⟨D,d,ad⟩,ma⟩ ⟨_,b,mb⟩ ⟨cx,c,mc⟩
    have size : ∀ P, Base I P → P.card = B.card :=
      fun P p => le_antisymm (mb P (subset_univ _) p.1) (topSize h p B b)
    have upper : ∀ P, Base I P → (P \ X).card ≤ C.card :=
      fun P p => mc _ (by intro x; simp) (h.down sdiff_subset p.1)
    have lower : ∀ P, Base I P → (X \ P).card ≤ A.card := by
      intro P p
      exact ma _ sdiff_subset ⟨Pᶜ,by simpa [flipped],by intro x; simp⟩
    have dp : Base I Dᶜ := d
    have := card_le_card (show A ⊆ X \ Dᶜ by intro x hx; simp [ax hx,ad hx])
    have := size _ dp
    have := count X Dᶜ
    have := upper _ dp
    obtain ⟨P,p,cp⟩ := contained h c
    have := card_le_card (show C ⊆ P \ X by
      intro x hx
      exact mem_sdiff.mpr ⟨cp hx,mem_compl.mp (cx hx)⟩)
    have := lower _ p
    have := size _ p
    have := count X P
    omega

end Arche.Lessons.Matroids.Dual
