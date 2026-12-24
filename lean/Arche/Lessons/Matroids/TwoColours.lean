import Mathlib

namespace Arche.Lessons.Matroids.TwoColours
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

variable [Fintype E]

def dr (S : Finset E) := S.card + M.r (univ \ S) - M.r univ

lemma dualEq (S : Finset E) : dr M S + M.r univ = S.card + M.r (univ \ S) := by
  have h := diffBound M (subset_univ (univ \ S))
  rw [card_sdiff_of_subset (subset_univ S)] at h
  have := card_le_univ S
  unfold dr
  omega

def dual : Rank E where
  r := dr M
  bound S := by
    have := dualEq M S
    have := M.mono (subset_univ (univ \ S))
    omega
  mono {S T} s := by
    have h := diffBound M (show univ \ T ⊆ univ \ S from sdiff_subset_sdiff (Subset.refl _) s)
    rw [card_sdiff_of_subset (subset_univ S),card_sdiff_of_subset (subset_univ T)] at h
    have := card_le_univ T
    have := card_le_card s
    have := dualEq M S
    have := dualEq M T
    omega
  sub S T := by
    have h := M.sub (univ \ S) (univ \ T)
    rw [show univ \ S ∪ (univ \ T) = univ \ (S ∩ T) by ext; simp; tauto,
        show (univ \ S) ∩ (univ \ T) = univ \ (S ∪ T) by ext; simp] at h
    have := dualEq M S
    have := dualEq M T
    have := dualEq M (S ∪ T)
    have := dualEq M (S ∩ T)
    have := card_union_add_card_inter S T
    omega

variable (N : Rank E)
def pair (i : Bool) := if i then dual N else M

/-- comb.matroids.intersection.proof -/
theorem intersectMax : ∃ C Y : Finset E, M.r C = C.card ∧ N.r C = C.card ∧
    C.card = M.r Y + N.r (univ \ Y) ∧
    (∀ A : Finset E, M.r A = A.card → N.r A = A.card → A.card ≤ C.card) ∧
    ∀ Z, C.card ≤ M.r Z + N.r (univ \ Z) := by
  obtain ⟨U,hu,free⟩ := matroidUnion (pair M N)
  have z (P : Rank E) : P.r ∅ = (∅ : Finset E).card := by simpa using P.bound ∅
  obtain ⟨S,_,_,fs,rs⟩ := grow U (empty_subset univ) (z U)
  obtain ⟨D,hd,fd⟩ := (free S).mp fs
  let A := D false
  let T := D true
  have fa : M.r A = A.card := fd false
  have ft : dr N T = T.card := fd true
  have st : A ∪ T = S := by rw [← hd]; ext; simp [A,T]; tauto
  have dt := dualEq N T
  obtain ⟨B,_,sb,fb,rb⟩ := grow N (empty_subset (univ \ T)) (z N)
  have bn : B.card = N.r univ := by omega
  let C := A ∩ B
  have mc : M.r C = C.card := restrictFree M inter_subset_left fa
  have nc : N.r C = C.card := restrictFree N inter_subset_right fb
  have count (X P : Finset E) : (X ∪ (univ \ P)).card + P.card =
      Fintype.card E + (X ∩ P).card := by
    have a := card_union_add_card_inter X (univ \ P)
    rw [card_sdiff_of_subset (subset_univ P),card_univ,
      show X ∩ (univ \ P) = X \ P by ext; simp] at a
    have := card_le_univ P
    have := card_sdiff_add_card_inter X P
    omega
  have up : U.r univ + N.r univ ≤ Fintype.card E + C.card := by
    have s : T ⊆ univ \ B := by
      intro e he
      simp only [mem_sdiff,mem_univ,true_and]
      exact fun l => (mem_sdiff.mp (sb l)).2 he
    have a := card_le_card (union_subset_union (Subset.refl A) s)
    rw [st,rs] at a
    simpa [C,bn] using (Nat.add_le_add_right a B.card).trans_eq (count A B)
  have lo (X : Finset E) (p : M.r X = X.card) (q : N.r X = X.card) :
      Fintype.card E + X.card ≤ U.r univ + N.r univ := by
    obtain ⟨P,xp,_,fp,rp⟩ := grow N (subset_univ X) q
    have d := dualEq N (univ \ P)
    rw [show univ \ (univ \ P) = P by ext; simp] at d
    let H : Bool → Finset E := fun i => if i then univ \ P else X
    have g : cover (pair M N) (X ∪ (univ \ P)) := by
      refine ⟨H,?_,?_⟩
      · ext; simp [H]; tauto
      intro i
      cases i
      · exact p
      change dr N (univ \ P) = _
      simp only [H,ite_true]
      omega
    have l := U.mono (subset_univ (X ∪ (univ \ P)))
    rw [(free _).mpr g] at l
    have c := count X P
    rw [inter_eq_left.mpr xp] at c
    omega
  have eq := le_antisymm up (lo C mc nc)
  have costEq (Z : Finset E) : cost (pair M N) univ Z + N.r univ =
      Fintype.card E + (M.r Z + N.r (univ \ Z)) := by
    simp only [cost,total,Fintype.sum_bool,pair,ite_true,Bool.false_eq_true,ite_false,
      dual,card_sdiff_of_subset (subset_univ Z),card_univ]
    have := dualEq N Z
    have := card_le_univ Z
    omega
  obtain ⟨Y,_,e⟩ := opt (pair M N) univ
  rw [hu] at eq
  have cy := costEq Y
  refine ⟨C,Y,mc,nc,by omega,?_,?_⟩
  · intro X p q
    have := lo X p q
    rw [hu] at this
    omega
  intro Z
  have := lower (pair M N) (subset_univ Z)
  have := costEq Z
  omega

variable {K : Type} [DecidableEq K] (colour : E → K)

def colours : Rank E where
  r S := (S.image colour).card
  bound _ := card_image_le
  mono h := card_le_card (image_mono _ h)
  sub S T := by
    rw [image_union]
    have l := card_le_card (image_inter_subset colour S T)
    have := card_union_add_card_inter (S.image colour) (T.image colour)
    omega

omit [Fintype E] in
lemma exchange {A B : Finset E} (a : Set.InjOn colour A) (b : Set.InjOn colour B)
    (lt : A.card < B.card) : ∃ e ∈ B \ A, Set.InjOn colour (insert e A : Finset E) := by
  have n : ¬ B.image colour ⊆ A.image colour := by
    intro h
    have := card_le_card h
    rw [card_image_iff.mpr a,card_image_iff.mpr b] at this
    omega
  obtain ⟨k,hk,nk⟩ := not_subset.mp n
  obtain ⟨e,he,rfl⟩ := mem_image.mp hk
  refine ⟨e,mem_sdiff.mpr ⟨he,fun h => nk (mem_image_of_mem _ h)⟩,card_image_iff.mp ?_⟩
  rw [image_insert,card_insert_of_notMem nk,card_image_iff.mpr a,
    card_insert_of_notMem (fun h => nk (mem_image_of_mem _ h))]

def remaining (L : Finset K) := univ.filter fun e => colour e ∉ L

/-- x.comb.matroids.two-colours.solution, in the graphic rank presentation. -/
theorem byRank (n : ℕ) (c : Finset E → ℕ)
    (graphic : ∀ Y, M.r Y + c Y = n) (connected : c univ = 1) :
    (∃ T : Finset E, M.r T = T.card ∧ T.card = n - 1 ∧ Set.InjOn colour T) ↔
      ∀ L : Finset K, c (remaining colour L) ≤ L.card + 1 := by
  have full := graphic univ
  obtain ⟨C,Y,mc,fc,eq,maxi,mini⟩ := intersectMax M (colours colour)
  have step : (∃ T : Finset E, M.r T = T.card ∧ T.card = n - 1 ∧ Set.InjOn colour T) ↔
      ∀ Z, c Z ≤ ((univ \ Z).image colour).card + 1 := by
    constructor
    · rintro ⟨T,mt,nt,it⟩ Z
      have l := maxi T mt (card_image_iff.mpr it)
      have u := mini Z
      simp only [colours] at u
      have := graphic Z
      omega
    intro h
    have := h Y
    have := graphic Y
    have := M.mono (subset_univ C)
    simp only [colours] at eq
    exact ⟨C,mc,by omega,card_image_iff.mp fc⟩
  rw [step]
  constructor
  · intro h L
    have sub : (univ \ remaining colour L).image colour ⊆ L := by
      intro k hk
      obtain ⟨e,he,rfl⟩ := mem_image.mp hk
      simpa [remaining] using he
    exact (h _).trans (Nat.add_le_add_right (card_le_card sub) _)
  intro h Z
  let L := (univ \ Z).image colour
  have s : remaining colour L ⊆ Z := by
    intro e he
    by_contra ne
    exact (mem_filter.mp he).2 (mem_image_of_mem _ (mem_sdiff.mpr ⟨mem_univ _,ne⟩))
  have := M.mono s
  have := graphic (remaining colour L)
  have := graphic Z
  exact le_trans (by omega : c Z ≤ c (remaining colour L)) (h L)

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

/-- x.comb.matroids.two-colours.solution -/
theorem certificate {V : Type} [Fintype V] [DecidableEq V] (a b : E → V)
    (connected : cc a b univ = 1) :
    (∃ T : Finset E, T.card + cc a b T = Fintype.card V ∧ T.card = Fintype.card V - 1 ∧
      Set.InjOn colour T) ↔ ∀ L : Finset K, cc a b (remaining colour L) ≤ L.card + 1 := by
  have eq (T : Finset E) : T.card + cc a b T = Fintype.card V ↔ (graphicRank a b).r T = T.card := by
    change _ ↔ dim a b T ℚ = _
    have := rankCount a b T ℚ
    omega
  simp only [eq]
  exact byRank (graphicRank a b) colour _ _ (fun Y => rankCount a b Y ℚ) connected

end Arche.Lessons.Matroids.TwoColours
