import Mathlib

namespace Arche.Lessons.Matroids.TreePacking
open Finset

variable {E : Type} [DecidableEq E]

structure Rank (E : Type) [DecidableEq E] where
  r : Finset E → ℕ
  bound : ∀ S, r S ≤ S.card
  mono : ∀ {S T}, S ⊆ T → r S ≤ r T
  sub : ∀ S T, r (S ∪ T) + r (S ∩ T) ≤ r S + r T

section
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
theorem matroidUnion : ∃ N : Rank E, N.r = value R ∧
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


end
variable (M : Rank E)
lemma increment (S : Finset E) (x : E) : M.r (insert x S) ≤ M.r S + 1 := by
  have h := M.sub {x} S
  rw [singleton_union] at h
  have l := M.bound {x}
  rw [card_singleton] at l
  omega

lemma flat (S D : Finset E) (h : ∀ y ∈ D, M.r (insert y S) = M.r S) :
    M.r (S ∪ D) = M.r S := by
  induction D using Finset.induction_on with
  | empty => simp
  | @insert y D _ ih =>
    rw [union_insert]
    have a := ih (fun z hz => h z (mem_insert_of_mem hz))
    have b := h y (mem_insert_self _ _)
    have c := M.sub (insert y S) (S ∪ D)
    rw [show insert y S ∪ (S ∪ D) = insert y (S ∪ D) by ext; simp] at c
    have := M.mono (show S ⊆ insert y S ∩ (S ∪ D) by intro z hz; simp [hz])
    have := M.mono (show S ⊆ insert y (S ∪ D) by intro z hz; simp [hz])
    omega


lemma grow {S T : Finset E} (s : S ⊆ T) (h : M.r S = S.card) :
    ∃ B, S ⊆ B ∧ B ⊆ T ∧ M.r B = B.card ∧ B.card = M.r T := by
  classical
  let L := T.powerset.filter fun B => S ⊆ B ∧ M.r B = B.card
  obtain ⟨B,hb,m⟩ := L.exists_max_image card ⟨S,by simp [L,s,h]⟩
  simp only [L,mem_filter,mem_powerset] at hb
  refine ⟨B,hb.2.1,hb.1,hb.2.2,?_⟩
  have l (y) (hy : y ∈ T) : M.r (insert y B) = M.r B := by
    by_cases he : y ∈ B
    · rw [insert_eq_of_mem he]
    by_contra ne
    have := increment M B y
    have := M.mono (subset_insert y B)
    have c := card_insert_of_notMem he
    have q := m (insert y B) (mem_filter.mpr ⟨mem_powerset.mpr (insert_subset hy hb.1),
      hb.2.1.trans (subset_insert _ _),by omega⟩)
    omega
  have a := flat M B T l
  rw [union_eq_right.mpr hb.1,hb.2.2] at a
  exact a.symm

lemma restrictFree {S T : Finset E} (s : S ⊆ T) (h : M.r T = T.card) :
    M.r S = S.card := by
  have a := M.sub S (T \ S)
  rw [union_sdiff_of_subset s,h] at a
  have := M.bound (T \ S)
  have := card_sdiff_of_subset s
  have := card_le_card s
  have := M.bound S
  omega

lemma diffBound {S T : Finset E} (s : S ⊆ T) :
    M.r T ≤ M.r S + (T.card - S.card) := by
  have a := M.sub S (T \ S)
  rw [union_sdiff_of_subset s] at a
  have := M.bound (T \ S)
  have := card_sdiff_of_subset s
  omega

variable [Fintype E] {V : Type} [Fintype V] [DecidableEq V] [Nonempty V]
local notation "nV" => Fintype.card V

def parts (p : V → V) := univ.image p
def cross (a b : E → V) (p : V → V) := univ.filter fun e => p (a e) ≠ p (b e)
def inside (a b : E → V) (W : Finset V) := univ.filter fun e => a e ∈ W ∧ b e ∈ W

-- Component count is the largest number of parts with no crossing edge of Y.
structure Graphic (a b : E → V) (c : Finset E → ℕ) : Prop where
  rank : ∀ Y, M.r Y + c Y = nV
  attain : ∀ Y, ∃ p, (parts p).card = c Y ∧ ∀ e ∈ Y, p (a e) = p (b e)
  upper : ∀ Y (p : V → V), (∀ e ∈ Y, p (a e) = p (b e)) → (parts p).card ≤ c Y

variable {a b : E → V} {c : Finset E → ℕ} (g : Graphic M a b c)
omit [Fintype E] in
include g in
lemma positive (Y : Finset E) : 1 ≤ c Y := by
  let v := Classical.arbitrary V
  exact le_trans (card_pos.mpr ⟨v,mem_image_of_mem (fun _ => v) (mem_univ v)⟩)
    (g.upper Y (fun _ => v) (by simp))

variable {k : ℕ}

omit [Fintype E] in
lemma splitCover {S : Finset E} (h : cover (fun _ : Fin k => M) S) :
    ∃ B : Fin k → Finset E, univ.biUnion B = S ∧
      (∀ i, M.r (B i) = (B i).card) ∧ (↑(univ : Finset (Fin k)) : Set _).PairwiseDisjoint B := by
  classical
  obtain ⟨A,ha,fa⟩ := h
  have l (e : ↥S) : ∃ i, e.val ∈ A i := by
    have : e.val ∈ univ.biUnion A := by rw [ha]; exact e.property
    simpa using this
  choose f hf using l
  let B := fun i => (univ.filter fun e : ↥S => f e = i).image Subtype.val
  refine ⟨B,?_,?_,?_⟩
  · ext e
    simp [B]
  · intro i
    apply restrictFree M _ (fa i)
    intro e he
    obtain ⟨z,hz,rfl⟩ := mem_image.mp he
    rw [← (mem_filter.mp hz).2]
    exact hf z
  intro i _ j _ ne
  apply disjoint_left.mpr
  intro e hi hj
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hi
  obtain ⟨y,hy,eq⟩ := mem_image.mp hj
  have := Subtype.ext eq
  subst y
  exact ne ((mem_filter.mp hx).2.symm.trans (mem_filter.mp hy).2)

def Packing (n k : ℕ) := ∃ B : Fin k → Finset E,
  (∀ i, M.r (B i) = (B i).card ∧ (B i).card = n - 1) ∧
  (↑(univ : Finset (Fin k)) : Set _).PairwiseDisjoint B

def Division (k : ℕ) := ∃ B : Fin k → Finset E, univ.biUnion B = univ ∧
  (∀ i, M.r (B i) = (B i).card) ∧ (↑(univ : Finset (Fin k)) : Set _).PairwiseDisjoint B

include g in
lemma packRank (U : Rank E) (free : ∀ A, U.r A = A.card ↔ cover (fun _ : Fin k => M) A) :
    Packing M nV k ↔ k * (nV - 1) ≤ U.r univ := by
  constructor
  · rintro ⟨B,h,d⟩
    have l := U.mono (subset_univ (univ.biUnion B))
    rw [(free _).mpr ⟨B,rfl,fun i => (h i).1⟩,card_biUnion d] at l
    simpa [fun i => (h i).2] using l
  intro l
  obtain ⟨S,_,_,fs,rs⟩ := grow U (empty_subset univ) (by simpa using U.bound ∅)
  obtain ⟨B,h,f,d⟩ := splitCover M ((free _).mp fs)
  have bound (i) (_ : i ∈ (univ : Finset (Fin k))) : (B i).card ≤ nV - 1 := by
    have := g.rank (B i)
    have := positive M g (B i)
    have := f i
    omega
  have eq : ∑ i, (B i).card = ∑ _ : Fin k, (nV - 1) := by
    apply le_antisymm (sum_le_sum bound)
    rw [← card_biUnion d,h,rs]
    simpa
  exact ⟨B,fun i => ⟨f i,(sum_eq_sum_iff_of_le bound).mp eq i (mem_univ _)⟩,d⟩

omit [Nonempty V] in
include g in
lemma internalBound (W : Finset V) (w : W.Nonempty) (Y : Finset E)
    (h : Y ⊆ inside a b W) : M.r Y ≤ W.card - 1 := by
  obtain ⟨v,hv⟩ := w
  let p := fun x => if x ∈ W then v else x
  have l := g.upper Y p (by
    intro e he
    obtain ⟨ha,hb⟩ := (mem_filter.mp (h he)).2
    simp [p,ha,hb])
  have s : insert v (univ \ W) ⊆ parts p := by
    intro x hx
    rcases mem_insert.mp hx with rfl|hx
    · exact mem_image.mpr ⟨x,mem_univ _,by simp [p]⟩
    exact mem_image.mpr ⟨x,mem_univ _,by simp [p,(mem_sdiff.mp hx).2]⟩
  have t := (card_le_card s).trans l
  rw [card_insert_of_notMem (by simp [hv]),card_sdiff_of_subset (subset_univ W),card_univ] at t
  have := g.rank Y
  omega

omit [Nonempty V] in
include g in
lemma components (Y : Finset E) (h : ∀ W : Finset V, W.Nonempty →
    (inside a b W).card ≤ k * (W.card - 1)) : Y.card ≤ k * M.r Y := by
  obtain ⟨p,hp,eq⟩ := g.attain Y
  let W := fun i => univ.filter fun v => p v = i
  have ne (i) (hi : i ∈ parts p) : (W i).Nonempty := by
    obtain ⟨v,hv,rfl⟩ := mem_image.mp hi
    exact ⟨v,by simp [W]⟩
  have sum : ∑ i ∈ parts p, (W i).card = nV := by
    rw [← card_univ]
    exact (card_eq_sum_card_fiberwise (f := p) (by intro v hv; exact mem_image_of_mem _ hv)).symm
  have count : ∑ i ∈ parts p, ((W i).card - 1) = M.r Y := by
    have l : ∑ i ∈ parts p, ((W i).card - 1 + 1) = ∑ i ∈ parts p, (W i).card :=
      sum_congr rfl fun i hi => Nat.sub_add_cancel (card_pos.mpr (ne i hi))
    rw [sum_add_distrib,sum,sum_const,nsmul_eq_mul,mul_one,hp] at l
    exact Nat.add_right_cancel (l.trans (g.rank Y).symm)
  have yy := card_eq_sum_card_fiberwise (s := Y) (f := fun e => p (a e)) (t := parts p)
    (by intro e _; exact mem_image_of_mem _ (mem_univ _))
  rw [yy,← count,mul_sum]
  apply sum_le_sum
  intro i hi
  apply le_trans _ (h _ (ne i hi))
  apply card_le_card
  intro e he
  obtain ⟨hy,ha⟩ := mem_filter.mp he
  simp [inside,W,← eq e hy,ha]

/-- comb.matroids.tree-packing.proof, using the graphic rank presentation. -/
theorem byRank (G : Graphic M a b c) (_hk : 1 ≤ k) :
    (Packing M nV k ↔ ∀ p : V → V, k * ((parts p).card - 1) ≤ (cross a b p).card) ∧
    (Division M k ↔ ∀ W : Finset V, W.Nonempty → (inside a b W).card ≤ k * (W.card - 1)) := by
  let R := fun _ : Fin k => M
  obtain ⟨U,hu,free⟩ := matroidUnion R
  constructor
  · constructor
    · rintro ⟨B,f,d⟩ p
      let F := fun i => B i ∩ cross a b p
      have each (i) : (parts p).card - 1 ≤ (F i).card := by
        let X := B i \ cross a b p
        have l := G.upper X p (by intro e he; simpa [cross] using (mem_sdiff.mp he).2)
        have r := G.rank X
        rw [restrictFree M (show X ⊆ B i from sdiff_subset) (f i).1] at r
        have m : X.card + (F i).card = (B i).card := card_sdiff_add_card_inter _ _
        have := (f i).2
        omega
      have sub : univ.biUnion F ⊆ cross a b p := biUnion_subset.mpr fun _ _ => inter_subset_right
      have l := card_le_card sub
      rw [card_biUnion (fun i hi j hj ne => (d hi hj ne).mono inter_subset_left inter_subset_left)] at l
      simpa using (sum_le_sum (s := univ) (fun i _ => each i)).trans l
    intro h
    rw [packRank M G U free,hu]
    obtain ⟨Y,_,e⟩ := opt R univ
    obtain ⟨p,hp,eq⟩ := G.attain Y
    have sub : cross a b p ⊆ univ \ Y := by
      intro x hx
      exact mem_sdiff.mpr ⟨mem_univ _,fun hy => (mem_filter.mp hx).2 (eq x hy)⟩
    have l := (h p).trans (card_le_card sub)
    rw [hp] at l
    rw [← e]
    have ar : nV - 1 = c Y - 1 + M.r Y := by
      have := G.rank Y
      have := positive M G Y
      omega
    rw [ar,Nat.mul_add]
    simpa [cost,total,R] using Nat.add_le_add_right l (k * M.r Y)
  constructor
  · rintro ⟨B,h,f,_⟩ W w
    have sub : inside a b W ⊆ univ.biUnion (fun i => B i ∩ inside a b W) := by
      intro e he
      have z : e ∈ univ.biUnion B := by rw [h]; simp
      obtain ⟨i,hi,hi'⟩ := mem_biUnion.mp z
      exact mem_biUnion.mpr ⟨i,hi,mem_inter.mpr ⟨hi',he⟩⟩
    apply ((card_le_card sub).trans card_biUnion_le).trans
    have each (i) : (B i ∩ inside a b W).card ≤ W.card - 1 := by
      rw [← restrictFree M inter_subset_left (f i)]
      exact internalBound M G W w _ inter_subset_right
    simpa using sum_le_sum (s := univ) (fun i _ => each i)
  intro h
  apply splitCover M
  rw [criterion]
  intro Y _
  simpa [total] using components M G Y h

namespace Incidence
open Module Submodule
variable {Edge Vertex : Type} [Fintype Vertex] [DecidableEq Vertex]
  (a b : Edge → Vertex) (Y : Finset Edge)

def edgeRel (x y : Vertex) := ∃ e ∈ Y, a e = x ∧ b e = y
abbrev Comp := Quotient (Relation.EqvGen.setoid (edgeRel a b Y))
def label (x : Vertex) : Comp a b Y := Quotient.mk _ x
noncomputable def cc := Nat.card (Comp a b Y)

omit [Fintype Vertex] [DecidableEq Vertex] in
lemma same (e) (he : e ∈ Y) : label a b Y (a e) = label a b Y (b e) :=
  Quotient.sound (Relation.EqvGen.rel _ _ ⟨e,he,rfl,rfl⟩)

omit [Fintype Vertex] [DecidableEq Vertex] in
lemma constant {D : Type} (p : Vertex → D) (h : ∀ e ∈ Y, p (a e) = p (b e))
    {x y} (eq : label a b Y x = label a b Y y) : p x = p y := by
  have r : Relation.EqvGen (edgeRel a b Y) x y := Quotient.exact eq
  clear eq
  induction r with
  | rel x y he => obtain ⟨e,hy,rfl,rfl⟩ := he; exact h e hy
  | refl => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ i j => exact i.trans j

variable (L : Type) [Field L]
def edgeVec (e : Edge) : Vertex → L := Pi.single (a e) 1 - Pi.single (b e) 1
noncomputable def dim := finrank L (span L (edgeVec a b L '' (↑Y : Set Edge)))

lemma rankCount : dim a b Y L + cc a b Y = Fintype.card Vertex := by
  classical
  let : Fintype (Comp a b Y) := Fintype.ofFinite _
  let A : Matrix ↥Y Vertex L := Matrix.of fun e => edgeVec a b L e.val
  have ker (f : Vertex → L) : f ∈ A.mulVecLin.ker ↔ ∀ e ∈ Y, f (a e) = f (b e) := by
    rw [LinearMap.mem_ker,Matrix.mulVecLin_apply,funext_iff]
    change (∀ e : ↥Y, edgeVec a b L e.val ⬝ᵥ f = 0) ↔ _
    simp only [edgeVec,sub_dotProduct,single_dotProduct,one_mul,sub_eq_zero,Subtype.forall]
  let iso : (Comp a b Y → L) ≃ₗ[L] A.mulVecLin.ker :=
    { toFun := fun f => ⟨f ∘ label a b Y,(ker _).mpr fun e he => congrArg f (same a b Y e he)⟩
      invFun := fun f q => f.val q.out
      left_inv := fun f => funext fun q => congrArg f q.out_eq
      right_inv := fun f => Subtype.ext (funext fun x =>
        constant a b Y f.val ((ker _).mp f.property) (label a b Y x).out_eq)
      map_add' := by intros; rfl
      map_smul' := by intros; rfl }
  have h := A.mulVecLin.finrank_range_add_finrank_ker
  rw [Matrix.finrank_range_mulVecLin,← Matrix.finrank_span_range_row,
      ← iso.finrank_eq,finrank_pi,finrank_pi] at h
  unfold dim cc
  rw [Set.image_eq_range,Nat.card_eq_fintype_card]
  exact h

lemma forest : LinearIndepOn L (edgeVec a b L) (↑Y : Set Edge) ↔
    Y.card + cc a b Y = Fintype.card Vertex := by
  rw [← rankCount a b Y L,Nat.add_right_cancel_iff]
  unfold LinearIndepOn dim
  rw [linearIndependent_iff_card_eq_finrank_span,Set.image_eq_range]
  simp [Set.finrank]

end Incidence

namespace Incidence
open Module Submodule
variable {Edge Vertex : Type} [DecidableEq Edge] [Fintype Vertex] [DecidableEq Vertex]
  (a b : Edge → Vertex)

noncomputable def graphicRank : Rank Edge where
  r Y := dim a b Y ℚ
  bound Y := by
    unfold dim
    rw [Set.image_eq_range]
    exact (finrank_range_le_card _).trans_eq (Fintype.card_coe _)
  mono h := Submodule.finrank_mono (span_mono (Set.image_mono (coe_subset.mpr h)))
  sub X Y := by
    unfold dim
    rw [coe_union,Set.image_union,span_union,← Submodule.finrank_sup_add_finrank_inf_eq
      (span ℚ (edgeVec a b ℚ '' (↑X : Set Edge))) (span ℚ (edgeVec a b ℚ '' (↑Y : Set Edge)))]
    apply Nat.add_le_add_left
    exact Submodule.finrank_mono (le_inf
      (span_mono (Set.image_mono (coe_subset.mpr inter_subset_left)))
      (span_mono (Set.image_mono (coe_subset.mpr inter_subset_right))))
end Incidence

open Incidence

omit [Fintype E] [Nonempty V] in
lemma graphData (u v : E → V) : Graphic (graphicRank u v) u v (cc u v) := by
  classical
  refine ⟨fun Y => rankCount u v Y ℚ,?_,?_⟩
  · intro Y
    let : Fintype (Comp u v Y) := Fintype.ofFinite _
    let p : V → V := fun x => (label u v Y x).out
    have e : parts p = univ.image (@Quotient.out V (Relation.EqvGen.setoid (edgeRel u v Y))) := by
      ext x
      constructor
      · intro hx
        obtain ⟨z,_,rfl⟩ := mem_image.mp hx
        exact mem_image_of_mem _ (mem_univ (label u v Y z))
      intro hx
      obtain ⟨q,_,rfl⟩ := mem_image.mp hx
      exact mem_image.mpr ⟨q.out,mem_univ _,congrArg Quotient.out q.out_eq⟩
    refine ⟨p,?_,fun i hi => congrArg Quotient.out (same u v Y i hi)⟩
    rw [e,card_image_of_injective _ Quotient.out_injective,card_univ,cc,Nat.card_eq_fintype_card]
  intro Y p h
  let : Fintype (Comp u v Y) := Fintype.ofFinite _
  let f := fun q : Comp u v Y => p q.out
  have sub : parts p ⊆ univ.image f := by
    intro x hx
    obtain ⟨z,_,rfl⟩ := mem_image.mp hx
    exact mem_image.mpr ⟨label u v Y z,mem_univ _,
      constant u v Y p h (label u v Y z).out_eq⟩
  rw [cc,Nat.card_eq_fintype_card,← card_univ]
  exact (card_le_card sub).trans card_image_le

/-- comb.matroids.tree-packing.proof -/
theorem certificate (u v : E → V) (hk : 1 ≤ k) :
    (Packing (graphicRank u v) nV k ↔
      ∀ p : V → V, k * ((parts p).card - 1) ≤ (cross u v p).card) ∧
    (Division (graphicRank u v) k ↔
      ∀ W : Finset V, W.Nonempty → (inside u v W).card ≤ k * (W.card - 1)) :=
  byRank _ (graphData u v) hk

end Arche.Lessons.Matroids.TreePacking
