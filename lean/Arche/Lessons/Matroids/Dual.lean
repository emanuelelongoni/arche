import Mathlib

namespace Arche.Lessons.Matroids.Dual
open Finset
variable {E : Type} [DecidableEq E] {I : Finset E → Prop}

structure Rules (I : Finset E → Prop) : Prop where
  empty : I ∅
  down : ∀ {A B}, A ⊆ B → I B → I A
  aug : ∀ {A B}, I A → I B → A.card < B.card → ∃ x ∈ B \ A, I (insert x A)

def Largest (I : Finset E → Prop) (X A : Finset E) :=
  A ⊆ X ∧ I A ∧ ∀ B, B ⊆ X → I B → B.card ≤ A.card

lemma extend (h : Rules I) {S X : Finset E} (s : I S) (sx : S ⊆ X) :
    ∃ A, S ⊆ A ∧ Largest I X A := by
  classical
  let F := X.powerset.filter fun A => S ⊆ A ∧ I A
  obtain ⟨A, ha, m⟩ := exists_max_image F card ⟨S, by simp [F, sx, s]⟩
  obtain ⟨ax, sa, ia⟩ := (show A ⊆ X ∧ S ⊆ A ∧ I A by simpa [F] using ha)
  refine ⟨A, sa, ax, ia, fun B bx ib => le_of_not_gt fun lt => ?_⟩
  obtain ⟨x, hx, hi⟩ := h.aug ia ib lt
  obtain ⟨xb, xa⟩ := mem_sdiff.mp hx
  have := m (insert x A) (mem_filter.mpr ⟨mem_powerset.mpr (insert_subset (bx xb) ax),
    sa.trans (subset_insert _ _), hi⟩)
  simp [xa] at this

def Base (I : Finset E → Prop) (B : Finset E) :=
  I B ∧ ∀ C, B ⊆ C → I C → C ⊆ B

def Exchange (F : Finset E → Prop) :=
  ∀ B C, F B → F C → ∀ x ∈ B \ C, ∃ y ∈ C \ B, F (insert y (B.erase x))

lemma topSize (h : Rules I) {B} (b : Base I B) : ∀ C, I C → C.card ≤ B.card := by
  intro C c
  by_contra! lt
  obtain ⟨x, hx, i⟩ := h.aug b.1 c lt
  exact (mem_sdiff.mp hx).2 (b.2 _ (subset_insert _ _) i (mem_insert_self _ _))

lemma toBase (h : Rules I) {B A} (b : Base I B) (a : I A) (eq : A.card = B.card) :
    Base I A := by
  refine ⟨a, fun C ac c => ?_⟩
  exact (eq_of_subset_of_card_le ac ((topSize h b C c).trans_eq eq.symm)).symm.subset

variable [Fintype E]
lemma contained (h : Rules I) {A} (a : I A) : ∃ B, Base I B ∧ A ⊆ B := by
  obtain ⟨B, ab, _, ib, m⟩ := extend h a (subset_univ A)
  exact ⟨B, ⟨ib, fun C bc c =>
    (eq_of_subset_of_card_le bc (m C (subset_univ _) c)).symm.subset⟩, ab⟩

omit [Fintype E] in
lemma forward (h : Rules I) :
    (∀ B C, Base I B → Base I C → B.card = C.card) ∧ Exchange (Base I) := by
  have same : ∀ B C, Base I B → Base I C → B.card = C.card :=
    fun B C b c => le_antisymm (topSize h c B b.1) (topSize h b C c.1)
  refine ⟨same, ?_⟩
  intro B C b c x hx
  obtain ⟨xb, xc⟩ := mem_sdiff.mp hx
  obtain ⟨y, hy, i⟩ := h.aug (h.down (erase_subset x B) b.1) c.1
    ((card_erase_lt_of_mem xb).trans_eq (same B C b c))
  obtain ⟨yc, ye⟩ := mem_sdiff.mp hy
  exact ⟨y, by grind, toBase h b i (by rw [card_insert_of_notMem ye,
    card_erase_add_one xb])⟩

variable {F : Finset E → Prop}

omit [Fintype E] in
lemma shrink {B C : Finset E} {x y : E} (hx : x ∈ B \ C) (hy : y ∈ C) :
    (insert y (B.erase x) \ C).card < (B \ C).card := by
  apply card_lt_card
  obtain ⟨_, _⟩ := mem_sdiff.mp hx
  exact ⟨by grind, fun sub => by have := sub hx; simp_all⟩

lemma equalSizes (ex : Exchange F) {A D} (a : F A) (d : F D) : A.card = D.card := by
  suffices le : ∀ P Q, F P → F Q → P.card ≤ Q.card from le_antisymm (le _ _ a d) (le _ _ d a)
  intro P Q p q
  by_contra! lt
  let T := {b : Finset E × Finset E // F b.1 ∧ F b.2 ∧ b.2.card < b.1.card}
  let : Nonempty T := ⟨⟨(P,Q),p,q,lt⟩⟩
  obtain ⟨⟨⟨B,C⟩,b,c,l⟩,m⟩ := Finite.exists_min (fun z : T => (z.val.1 \ z.val.2).card)
  change C.card < B.card at l
  obtain ⟨x,hx⟩ := card_pos.mp (Nat.zero_le _ |>.trans_lt (card_sdiff_lt_card_sdiff_iff.mpr l))
  obtain ⟨y,hy,i⟩ := ex B C b c x hx
  have eq : (insert y (B.erase x)).card = B.card := by
    rw [card_insert_of_notMem (by grind), card_erase_add_one (mem_sdiff.mp hx).1]
  exact (shrink hx (mem_sdiff.mp hy).1).not_ge
    (m ⟨(_,C),i,c,show C.card < (insert y (B.erase x)).card by omega⟩)

def Subsets (F : Finset E → Prop) (A : Finset E) := ∃ B, F B ∧ A ⊆ B

lemma augment (ex : Exchange F) {A C} (a : Subsets F A) (c : Subsets F C)
    (lt : A.card < C.card) : ∃ x ∈ C \ A, Subsets F (insert x A) := by
  by_contra! no
  obtain ⟨P,p,ap⟩ := a
  obtain ⟨Q,q,cq⟩ := c
  let T := {z : Finset E × Finset E // F z.1 ∧ F z.2 ∧ A ⊆ z.1 ∧ C ⊆ z.2}
  let : Nonempty T := ⟨⟨(P,Q),p,q,ap,cq⟩⟩
  obtain ⟨⟨⟨B,D⟩,b,d,ab,cd⟩,m⟩ :=
    Finite.exists_min (fun z : T => (z.val.2 \ (C ∪ z.val.1)).card)
  change A ⊆ B at ab
  change C ⊆ D at cd
  have first : C \ B = C \ A := by
    have forced : ∀ x ∈ C, x ∈ B → x ∈ A := by
      intro x xc xb
      by_contra xa
      exact no x (by grind) ⟨B,b,insert_subset xb ab⟩
    ext; grind
  have second : D \ B = C \ A := by
    have small : D ⊆ C ∪ B := by
      intro x xd
      by_contra out
      obtain ⟨y,hy,i⟩ := ex D B d b x (by grind)
      exact (shrink (mem_sdiff.mpr ⟨xd,out⟩) (show y ∈ C ∪ B by grind)).not_ge
        (m ⟨(B,insert y (D.erase x)),b,i,ab,by change C ⊆ insert y (D.erase x); grind⟩)
    rw [← first]; ext; grind
  have third : B \ D ⊆ A \ C := by
    intro x hx
    by_contra out
    obtain ⟨y,hy,i⟩ := ex B D b d x hx
    exact no y (second ▸ hy) ⟨_,i,by grind⟩
  have k := card_sdiff_comm (equalSizes ex (A := B) (D := D) b d)
  rw [second] at k
  exact (card_sdiff_lt_card_sdiff_iff.mpr lt).not_ge (k ▸ card_le_card third)

-- Local proof of the cited basis criterion.
theorem bases :
    (∀ I : Finset E → Prop, Rules I →
      (∀ B C, Base I B → Base I C → B.card = C.card) ∧ Exchange (Base I)) ∧
    (∀ F : Finset E → Prop, (∃ B, F B) → Exchange F →
      Rules (Subsets F) ∧ Base (Subsets F) = F ∧
      ∀ I, Rules I → Base I = F → I = Subsets F) := by
  refine ⟨fun _ => forward, ?_⟩
  rintro F ⟨B,b⟩ ex
  refine ⟨⟨⟨B,b,empty_subset _⟩, ?_, augment ex⟩, ?_, ?_⟩
  · rintro A C ac ⟨D,d,cd⟩
    exact ⟨D,d,ac.trans cd⟩
  · funext A
    apply propext
    constructor
    · rintro ⟨⟨C,c,ac⟩,m⟩
      rwa [Subset.antisymm ac (m C ac ⟨C,c,Subset.rfl⟩)]
    · intro a
      refine ⟨⟨A,a,Subset.rfl⟩, ?_⟩
      rintro C ac ⟨D,d,cd⟩
      exact cd.trans (eq_of_subset_of_card_le (ac.trans cd) (equalSizes ex d a).le).symm.subset
  · rintro I h rfl
    funext A
    exact propext ⟨contained h, fun ⟨_,b,ab⟩ => h.down ab b.1⟩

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
  have t := bases.2 _ ne ex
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
