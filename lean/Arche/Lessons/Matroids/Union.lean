import Mathlib

namespace Arche.Lessons.Matroids.Union
open Finset

variable {E : Type} [DecidableEq E]

structure Rank (E : Type) [DecidableEq E] where
  r : Finset E → ℕ
  bound : ∀ S, r S ≤ S.card
  mono : ∀ {S T}, S ⊆ T → r S ≤ r T
  sub : ∀ S T, r (S ∪ T) + r (S ∩ T) ≤ r S + r T

variable {I : Type} [Fintype I] [DecidableEq I] (M : Rank E)

def Good (A : I → Finset E) := ∀ J : Finset I, J.card ≤ M.r (J.biUnion A)

def cut (A : I → Finset E) (i : I) (x : E) (j : I) :=
  if j = i then (A j).erase x else A j

omit [Fintype I] in
lemma violation {A : I → Finset E} (h : Good M A) (i : I) (x : E)
    (bad : ¬ Good M (cut A i x)) :
    ∃ J : Finset I, i ∈ J ∧ M.r (J.biUnion (cut A i x)) < J.card := by
  unfold Good at bad
  push Not at bad
  obtain ⟨J,hJ⟩ := bad
  refine ⟨J, ?_, hJ⟩
  by_contra hi
  have eq : J.biUnion (cut A i x) = J.biUnion A := by
    apply biUnion_congr rfl
    intro j hj
    simp [cut, show j ≠ i by aesop]
  rw [eq] at hJ
  exact hJ.not_ge (h J)

omit [Fintype I] in
lemma prune {A : I → Finset E} (h : Good M A) (i : I) {x y : E} (ne : x ≠ y) :
    Good M (cut A i x) ∨ Good M (cut A i y) := by
  by_contra! bad
  obtain ⟨J,hj,p⟩ := violation M h i x bad.1
  obtain ⟨K,hk,q⟩ := violation M h i y bad.2
  let S := J.biUnion (cut A i x)
  let T := K.biUnion (cut A i y)
  have u : (J ∪ K).biUnion A ⊆ S ∪ T := by
    intro a ha
    obtain ⟨j,hj',ha'⟩ := mem_biUnion.mp ha
    simp only [S,T,mem_union,mem_biUnion]
    by_cases e : j = i
    · subst j
      by_cases ax : a = x
      · exact Or.inr ⟨i,hk,by simp [cut,show a ≠ y from ax ▸ ne,ha']⟩
      exact Or.inl ⟨i,hj,by simp [cut,ax,ha']⟩
    rcases mem_union.mp hj' with l|l
    · exact Or.inl ⟨j,l,by simp [cut,e,ha']⟩
    exact Or.inr ⟨j,l,by simp [cut,e,ha']⟩
  have v : ((J ∩ K).erase i).biUnion A ⊆ S ∩ T := by
    intro a ha
    obtain ⟨j,hj',ha'⟩ := mem_biUnion.mp ha
    simp only [mem_erase,mem_inter] at hj'
    exact mem_inter.mpr ⟨mem_biUnion.mpr ⟨j,hj'.2.1,by simp [cut,hj'.1,ha']⟩,
      mem_biUnion.mpr ⟨j,hj'.2.2,by simp [cut,hj'.1,ha']⟩⟩
  have l := (h _).trans (M.mono u)
  have m := (h _).trans (M.mono v)
  have := M.sub S T
  have c := card_union_add_card_inter J K
  have d := card_erase_add_one (mem_inter.mpr ⟨hj,hk⟩)
  change M.r S < _ at p
  change M.r T < _ at q
  omega

/-- comb.matroids.rado.proof -/
theorem rado (A : I → Finset E) :
    (∃ f : I → E, (∀ i, f i ∈ A i) ∧ Function.Injective f ∧
      M.r (univ.image f) = (univ.image f).card) ↔ Good M A := by
  constructor
  · rintro ⟨f,hf,inj,ind⟩ J
    have s : J.image f ⊆ univ.image f := image_mono f (subset_univ _)
    have t : J.image f ⊆ J.biUnion A := by
      intro a ha
      obtain ⟨i,hi,rfl⟩ := mem_image.mp ha
      exact mem_biUnion.mpr ⟨i,hi,hf i⟩
    let D := univ.image f \ J.image f
    have b := M.sub (J.image f) D
    rw [show J.image f ∪ D = univ.image f from union_sdiff_of_subset s,ind] at b
    have size := card_le_card s
    have d : D.card = _ := card_sdiff_of_subset s
    have := M.bound D
    have := M.mono t
    have := card_image_of_injective J inj
    omega
  · intro h
    suffices ∀ B : I → Finset E, Good M B → (∀ i, B i ⊆ A i) →
        ∃ f : I → E, (∀ i, f i ∈ A i) ∧ Function.Injective f ∧
          M.r (univ.image f) = (univ.image f).card from this A h (fun _ => Subset.rfl)
    intro B
    induction B using WellFounded.induction (measure (fun B : I → Finset E => ∑ i, (B i).card)).wf with
    | h B ih =>
      intro hb sub
      by_cases big : ∃ i, 1 < (B i).card
      · obtain ⟨i,hi⟩ := big
        obtain ⟨x,hx,y,hy,ne⟩ := one_lt_card.mp hi
        have aux : ∃ z ∈ B i, Good M (cut B i z) := by
          rcases prune M hb i ne with p|p
          · exact ⟨x,hx,p⟩
          exact ⟨y,hy,p⟩
        obtain ⟨z,hz,g⟩ := aux
        have le (j) : cut B i z j ⊆ B j := by unfold cut; split; exact erase_subset _ _; exact Subset.rfl
        refine ih (cut B i z) ?_ g (fun j => (le j).trans (sub j))
        exact sum_lt_sum (fun j _ => card_le_card (le j))
          ⟨i,mem_univ _,by simpa [cut] using card_erase_lt_of_mem hz⟩
      push Not at big
      have single (i) : ∃ x, B i = {x} := by
        have l := (hb {i}).trans (M.bound _)
        simp at l
        exact card_eq_one.mp (le_antisymm (big i) (card_pos.mpr l))
      choose f hf using single
      have l := hb univ
      rw [show univ.biUnion B = univ.image f by ext; simp [hf,eq_comm]] at l
      have eq := le_antisymm card_image_le (l.trans (M.bound _))
      exact ⟨f,fun i => sub i (by simp [hf]),fun _ _ he => (card_image_iff.mp eq) (mem_coe.mpr (mem_univ _)) (mem_coe.mpr (mem_univ _)) he,
        le_antisymm (M.bound _) (eq.le.trans l)⟩

variable (R : I → Rank E) [Fintype E]

def fibre (S : Finset (E × I)) (i : I) := univ.filter fun e => (e,i) ∈ S

omit [Fintype I] in
@[simp] lemma memF (S : Finset (E × I)) (i : I) (e : E) :
    e ∈ fibre S i ↔ (e,i) ∈ S := by simp [fibre]

lemma countF (S : Finset (E × I)) : S.card = ∑ i, (fibre S i).card := by
  rw [card_eq_sum_card_fiberwise (f := Prod.snd) (t := univ) (s := S) (by intro a _; simp)]
  apply sum_congr rfl
  intro i _
  exact card_bij (fun p _ => p.1) (by rintro ⟨e,j⟩ h; simp at *; aesop)
    (by rintro ⟨e,j⟩ h ⟨a,k⟩ l he; simp at *; aesop)
    (by intro e h; exact ⟨(e,i),by simpa using h,rfl⟩)

def direct : Rank (E × I) where
  r S := ∑ i, (R i).r (fibre S i)
  bound S := by rw [countF S]; exact sum_le_sum fun i _ => (R i).bound _
  mono h := sum_le_sum fun i _ => (R i).mono (by
    intro e he; exact (memF ..).mpr (h ((memF ..).mp he)))
  sub S T := by
    rw [← sum_add_distrib, ← sum_add_distrib]
    apply sum_le_sum
    intro i _
    rw [show fibre (S ∪ T) i = fibre S i ∪ fibre T i by ext; simp,
        show fibre (S ∩ T) i = fibre S i ∩ fibre T i by ext; simp]
    exact (R i).sub _ _

def total (Y : Finset E) := ∑ i, (R i).r Y
def cover (A : Finset E) := ∃ B : I → Finset E, univ.biUnion B = A ∧
  ∀ i, (R i).r (B i) = (B i).card

lemma criterion (A : Finset E) : cover R A ↔ ∀ Y ⊆ A, Y.card ≤ total R Y := by
  let L := fun a : ↥A => ({a.val} : Finset E) ×ˢ (univ : Finset I)
  have eq (J : Finset ↥A) (i : I) : fibre (J.biUnion L) i = J.image Subtype.val := by
    ext; simp [L,eq_comm]
  constructor
  · rintro ⟨B,hb,ind⟩ Y hy
    have choices (a : ↥A) : ∃ i, a.val ∈ B i := by
      have ha := a.property
      have l : a.val ∈ univ.biUnion B := by rw [hb]; exact ha
      simpa using l
    choose j hj using choices
    let f := fun a : ↥A => (a.val,j a)
    let S := univ.image f
    have free (i) : (R i).r (fibre S i) = (fibre S i).card := by
      let U := fibre S i
      have s : U ⊆ B i := by
        intro e he
        obtain ⟨a,_,ha⟩ := mem_image.mp ((memF ..).mp he)
        simp [f] at ha
        rw [← ha.1,← ha.2]
        exact hj a
      have a := (R i).sub U (B i \ U)
      rw [union_sdiff_of_subset s,ind] at a
      have := (R i).bound (B i \ U)
      have := card_sdiff_of_subset s
      have := card_le_card s
      have := (R i).bound U
      change (R i).r U = U.card
      omega
    have g := (rado (direct R) L).mp ⟨f,fun a => mem_product.mpr ⟨mem_singleton_self _,mem_univ _⟩,
      fun a b he => Subtype.ext (congrArg Prod.fst he),by
        change (∑ i, (R i).r (fibre S i)) = S.card
        rw [countF S]; exact sum_congr rfl fun i _ => free i⟩
    let J := univ.filter (fun a : ↥A => a.val ∈ Y)
    have im : J.image Subtype.val = Y := by
      ext e
      constructor
      · intro he
        obtain ⟨a,ha,rfl⟩ := mem_image.mp he
        exact (mem_filter.mp ha).2
      intro he
      exact mem_image.mpr ⟨⟨e,hy he⟩,by simp [J,he],rfl⟩
    have c := card_image_of_injective J (Subtype.val_injective : Function.Injective (@Subtype.val E (· ∈ A)))
    rw [im] at c
    simpa only [direct,eq,im,← c,total] using g J
  intro h
  have g : Good (direct R) L := by
    intro J
    let Y := J.image (fun a => a.val)
    have l := h Y (by intro e he; obtain ⟨a,_,rfl⟩ := mem_image.mp he; exact a.property)
    have eq' (i : I) : fibre (J.biUnion L) i = Y := eq J i
    simpa only [direct,eq', total, show Y.card = J.card from
      card_image_of_injective J Subtype.val_injective] using l
  obtain ⟨f,hf,_,ind⟩ := (rado (direct R) L).mpr g
  let S := univ.image f
  change (∑ i, (R i).r (fibre S i)) = S.card at ind
  rw [countF S] at ind
  refine ⟨fibre S,?_,?_⟩
  · ext e
    simp only [mem_biUnion,mem_univ,true_and,memF,S,mem_image]
    have fst (a) : (f a).1 = a.val := mem_singleton.mp (mem_product.mp (hf a)).1
    constructor
    · rintro ⟨i,a,ha⟩
      have := fst a
      rw [ha] at this
      exact (show e = a.val from this) ▸ a.property
    intro he
    exact ⟨_,⟨e,he⟩,Prod.ext (fst _) rfl⟩
  intro i
  by_contra ne
  exact (sum_lt_sum (s := univ) (fun j _ => (R j).bound (fibre S j))
    ⟨i,mem_univ _,lt_of_le_of_ne ((R i).bound _) ne⟩).ne ind

def cost (X Y : Finset E) := (X \ Y).card + total R Y
noncomputable def value (X : Finset E) := (X.powerset.image (cost R X)).min'
  (by exact ⟨_,mem_image_of_mem _ (mem_powerset.mpr (empty_subset _))⟩)

omit [DecidableEq I] [Fintype E] in
lemma opt (X : Finset E) : ∃ Y ⊆ X, cost R X Y = value R X := by
  obtain ⟨Y,h,e⟩ := mem_image.mp (min'_mem (X.powerset.image (cost R X))
    (by exact ⟨_,mem_image_of_mem _ (mem_powerset.mpr (empty_subset _))⟩))
  exact ⟨Y,mem_powerset.mp h,e⟩

omit [DecidableEq I] [Fintype E] in
lemma lower {X Y : Finset E} (s : Y ⊆ X) : value R X ≤ cost R X Y :=
  min'_le _ _ (mem_image_of_mem _ (mem_powerset.mpr s))

/-- comb.matroids.union.proof -/
theorem certificate : ∃ N : Rank E, N.r = value R ∧
    ∀ A, N.r A = A.card ↔ cover R A := by
  have b (X) : value R X ≤ X.card := by
    have z (i) : (R i).r ∅ = 0 := by simpa using (R i).bound ∅
    simpa [cost,total,z] using lower R (empty_subset X)
  have m {X Z : Finset E} (s : X ⊆ Z) : value R X ≤ value R Z := by
    obtain ⟨Y,_,e⟩ := opt R Z
    rw [← e]
    apply (lower R (show X ∩ Y ⊆ X from inter_subset_left)).trans
    exact Nat.add_le_add (card_le_card (by intro a ha; simp at *; aesop))
      (sum_le_sum fun i _ => (R i).mono inter_subset_right)
  have sub (X Z : Finset E) : value R (X ∪ Z) + value R (X ∩ Z) ≤ value R X + value R Z := by
    obtain ⟨Y,s,e⟩ := opt R X
    obtain ⟨W,t,d⟩ := opt R Z
    rw [← e,← d]
    have u := union_subset_union s t
    have v := inter_subset_inter s t
    apply (Nat.add_le_add (lower R u) (lower R v)).trans
    have f : total R (Y ∪ W) + total R (Y ∩ W) ≤ total R Y + total R W := by
      unfold total
      rw [← sum_add_distrib,← sum_add_distrib]
      exact sum_le_sum fun i _ => (R i).sub _ _
    unfold cost
    rw [card_sdiff_of_subset u,card_sdiff_of_subset v,card_sdiff_of_subset s,card_sdiff_of_subset t]
    have := card_le_card u
    have := card_le_card v
    have := card_union_add_card_inter X Z
    have := card_union_add_card_inter Y W
    omega
  refine ⟨⟨value R,b,m,sub⟩,rfl,fun A => ?_⟩
  rw [criterion]
  change value R A = A.card ↔ _
  constructor
  · intro e Y s
    have := lower R s
    unfold cost at this
    rw [card_sdiff_of_subset s] at this
    have := card_le_card s
    omega
  intro h
  obtain ⟨Y,s,e⟩ := opt R A
  unfold cost at e
  rw [card_sdiff_of_subset s] at e
  have := h Y s
  exact le_antisymm (b A) (by omega)


end Arche.Lessons.Matroids.Union
