import Mathlib
import Arche.Lessons.Matchings.Konig

namespace Arche.Lessons.Matchings.Dilworth
open Finset Relation
open scoped Classical
variable {α : Type} [PartialOrder α]

def Anti (P T : Finset α) :=
  T ⊆ P ∧ ∀ x ∈ T, ∀ y ∈ T, x ≤ y → x = y

-- The nonempty fibres of f are the disjoint chains.
def Chains (P : Finset α) (f : α → α) :=
  (∀ x ∈ P, f x ∈ P) ∧ ∀ x ∈ P, ∀ y ∈ P, f x = f y → x ≤ y ∨ y ≤ x

def Optimal (P : Finset α) :=
  ∃ (f : α → α) (T : Finset α), Chains P f ∧ Anti P T ∧ (P.image f).card = T.card

variable {P T : Finset α} {f : α → α}

lemma weak (c : Chains P f) (t : Anti P T) : T.card ≤ (P.image f).card := by
  have inj : Set.InjOn f ↑T := by
    intro x hx y hy e
    exact (c.2 x (t.1 hx) y (t.1 hy) e).elim (t.2 x hx y hy)
      (fun l => (t.2 y hy x hx l).symm)
  exact (card_image_of_injOn inj).symm.le.trans (card_le_card (image_mono f t.1))

lemma finish (c : Chains P f) (t : Anti P T) (l : (P.image f).card ≤ T.card) :
    Optimal P := ⟨f,T,c,t,le_antisymm l (weak c t)⟩

-- Arbitrary overlapping covers satisfy the same lower bound.
def MinMax (P : Finset α) : Prop :=
    ∃ (C : Finset (Finset α)) (T : Finset α), Anti P T ∧ C.card = T.card ∧
      (C.biUnion id = P ∧ ∀ s ∈ C, ∀ x ∈ s, ∀ y ∈ s, x ≤ y ∨ y ≤ x) ∧
      (∀ U, Anti P U → U.card ≤ T.card) ∧
      ∀ D : Finset (Finset α), D.biUnion id = P →
        (∀ s ∈ D, ∀ x ∈ s, ∀ y ∈ s, x ≤ y ∨ y ≤ x) → C.card ≤ D.card

lemma covers (h : Optimal P) : MinMax P := by
  obtain ⟨f,T,c,t,num⟩ := h
  have low (D : Finset (Finset α)) (cov : D.biUnion id = P)
      (ch : ∀ s ∈ D, ∀ x ∈ s, ∀ y ∈ s, x ≤ y ∨ y ≤ x) : T.card ≤ D.card := by
    have sub : T ⊆ D.biUnion (fun s => s ∩ T) := by
      intro x hx
      obtain ⟨s,i,j⟩ := mem_biUnion.mp (show x ∈ D.biUnion id by rw [cov]; exact t.1 hx)
      exact mem_biUnion.mpr ⟨s,i,mem_inter.mpr ⟨j,hx⟩⟩
    refine (card_le_card sub).trans (card_biUnion_le.trans ?_)
    refine le_trans (sum_le_sum (g := fun _ => 1) ?_) (by simp)
    intro s i
    apply card_le_one.mpr
    intro x hx y hy
    obtain ⟨a,b⟩ := mem_inter.mp hx
    obtain ⟨d,e⟩ := mem_inter.mp hy
    exact (ch s i x a y d).elim (t.2 x b y e) (fun l => (t.2 y e x b l).symm)
  let C := (P.image f).image fun a => P.filter fun x => f x = a
  have cov : C.biUnion id = P := by
    ext x
    simp [C]
    grind
  have ch : ∀ s ∈ C, ∀ x ∈ s, ∀ y ∈ s, x ≤ y ∨ y ≤ x := by
    intro s i x hx y hy
    obtain ⟨a,_,rfl⟩ := mem_image.mp i
    obtain ⟨u,v⟩ := mem_filter.mp hx
    obtain ⟨w,z⟩ := mem_filter.mp hy
    exact c.2 x u y w (v.trans z.symm)
  have eq := le_antisymm (show C.card ≤ T.card from card_image_le.trans_eq num) (low C cov ch)
  exact ⟨C,T,t,eq,⟨cov,ch⟩,fun U u => (weak c u).trans_eq num,
    fun D i j => eq.le.trans (low D i j)⟩

lemma addChain {K : Finset α} {a : α} (ha : a ∈ K) (sub : K ⊆ P)
    (line : ∀ x ∈ K, ∀ y ∈ K, x ≤ y ∨ y ≤ x) (c : Chains (P \ K) f) :
    ∃ g, Chains P g ∧ (P.image g).card ≤ ((P \ K).image f).card + 1 := by
  let g := fun x => if x ∈ K then a else f x
  have out (x) (i : x ∈ P) (j : x ∉ K) := mem_sdiff.mp (c.1 x (mem_sdiff.mpr ⟨i,j⟩))
  refine ⟨g,⟨?_,?_⟩,?_⟩
  · intro x i
    unfold g
    split
    · exact sub ha
    exact (out x i ‹_›).1
  · intro x i y j e
    unfold g at e
    split_ifs at e with u v v
    · exact line x u y v
    · exact ((out y j v).2 (e ▸ ha)).elim
    · exact ((out x i u).2 (e.symm ▸ ha)).elim
    exact c.2 x (mem_sdiff.mpr ⟨i,u⟩) y (mem_sdiff.mpr ⟨j,v⟩) e
  · refine le_trans (card_le_card ?_) (card_insert_le a ((P \ K).image f))
    intro x i
    obtain ⟨y,j,rfl⟩ := mem_image.mp i
    unfold g
    split
    · exact mem_insert_self _ _
    exact mem_insert_of_mem (mem_image_of_mem _ (mem_sdiff.mpr ⟨j,‹_›⟩))

def Eligible (P : Finset α) (k : ℕ) (x : α) :=
  ∃ U, Anti P U ∧ U.card = k ∧ x ∈ U

lemma hits (c : Chains P f) (u : Anti P T) (size : T.card = (P.image f).card) :
    T.image f = P.image f :=
  eq_of_subset_of_card_le (image_mono f u.1) (by
    rw [← size]
    apply le_of_eq
    symm
    apply card_image_iff.mpr
    intro x hx y hy eq
    exact (c.2 x (u.1 hx) y (u.1 hy) eq).elim (u.2 x hx y hy)
      (fun l => (u.2 y hy x hx l).symm))

lemma marks (c : Chains P f) (t : Anti P T) (size : (P.image f).card = T.card) :
    ∃ X, Anti P X ∧ X.card = T.card ∧
      ∀ x ∈ X, ∀ U, Anti P U → U.card = T.card → ∃ y ∈ U, f y = f x ∧ y ≤ x := by
  let I := P.image f
  let D := fun i => P.filter fun x => f x = i ∧ Eligible P T.card x
  have pick (i : α) : ∃ x, i ∈ I → Maximal (· ∈ D i) x := by
    by_cases h : i ∈ I
    · obtain ⟨y,j,e⟩ := mem_image.mp (show i ∈ T.image f by rw [hits c t size.symm]; exact h)
      obtain ⟨x,r⟩ := exists_maximal (s := D i)
        ⟨y,mem_filter.mpr ⟨t.1 j,e,T,t,rfl,j⟩⟩
      exact ⟨x,fun _ => r⟩
    exact ⟨i,fun i => (h i).elim⟩
  choose g hg using pick
  have info (i) (hi : i ∈ I) := mem_filter.mp (hg i hi).1
  have meet (i) (hi : i ∈ I) (U) (u : Anti P U) (num : U.card = T.card) :
      ∃ y ∈ U, f y = f (g i) ∧ y ≤ g i := by
    obtain ⟨y,j,e⟩ := mem_image.mp (show i ∈ U.image f by
      rw [hits c u (num.trans size.symm)]; exact hi)
    refine ⟨y,j,e.trans (info i hi).2.1.symm,?_⟩
    rcases c.2 y (u.1 j) _ (info i hi).1 (e.trans (info i hi).2.1.symm) with l|l
    · exact l
    exact (hg i hi).2 (mem_filter.mpr ⟨u.1 j,e,U,u,num,j⟩) l
  refine ⟨I.image g,⟨?_,?_⟩,?_,?_⟩
  · intro x hx
    obtain ⟨i,j,rfl⟩ := mem_image.mp hx
    exact (info i j).1
  · intro x hx y hy l
    obtain ⟨i,r,rfl⟩ := mem_image.mp hx
    obtain ⟨j,s,rfl⟩ := mem_image.mp hy
    obtain ⟨U,u,num,v⟩ := (info j s).2.2
    obtain ⟨z,w,_,d⟩ := meet i r U u num
    exact le_antisymm l ((u.2 z w _ v (d.trans l)) ▸ d)
  · refine Eq.trans (card_image_iff.mpr ?_) size
    intro i r j s eq
    exact (info i r).2.1.symm.trans ((congrArg f eq).trans (info j s).2.1)
  · intro x hx
    obtain ⟨i,j,rfl⟩ := mem_image.mp hx
    exact meet i j


/-- comb.order.dilworth.proof-by-induction -/
lemma inductionPartition (P : Finset α) : Optimal P := by
  induction P using Finset.strongInductionOn with
  | _ P ih =>
    by_cases hn : P.Nonempty
    swap
    · rw [not_nonempty_iff_eq_empty.mp hn]
      exact ⟨id,∅,by simp [Chains,Anti]⟩
    obtain ⟨a,ma⟩ := exists_maximal hn
    obtain ⟨f,T,c,t,size⟩ := ih _ (erase_ssubset ma.1)
    obtain ⟨X,r,num,meet⟩ := marks c t size
    by_cases h : ∃ x ∈ X, x ≤ a
    · obtain ⟨x,i,l⟩ := h
      let K := insert a ((P.erase a).filter fun z => f z = f x ∧ z ≤ x)
      have ha : a ∈ K := mem_insert_self _ _
      have sub : K ⊆ P := insert_subset ma.1 ((filter_subset _ _).trans (erase_subset _ _))
      have line : ∀ u ∈ K, ∀ v ∈ K, u ≤ v ∨ v ≤ u := by
        intro u j v k
        rcases mem_insert.mp j with rfl|j <;> rcases mem_insert.mp k with rfl|k
        · exact Or.inl le_rfl
        · exact Or.inr ((mem_filter.mp k).2.2.trans l)
        · exact Or.inl ((mem_filter.mp j).2.2.trans l)
        obtain ⟨b,d,_⟩ := mem_filter.mp j
        obtain ⟨e,g,_⟩ := mem_filter.mp k
        exact c.2 _ b _ e (d.trans g.symm)
      obtain ⟨g,U,d,u,z⟩ := ih _ (sdiff_ssubset sub ⟨a,ha⟩)
      have small : Anti (P.erase a) U := by
        refine ⟨fun y j => ?_,u.2⟩
        obtain ⟨b,e⟩ := mem_sdiff.mp (u.1 j)
        exact mem_erase.mpr ⟨fun eq => e (eq.symm ▸ ha),b⟩
      have lt : U.card < T.card := by
        apply lt_of_le_of_ne ((weak c small).trans_eq size)
        intro eq
        obtain ⟨y,j,b,e⟩ := meet x i U small eq
        exact (mem_sdiff.mp (u.1 j)).2 (mem_insert_of_mem
          (mem_filter.mpr ⟨small.1 j,b,e⟩))
      obtain ⟨w,v,b⟩ := addChain ha sub line d
      exact finish v ⟨t.1.trans (erase_subset _ _),t.2⟩ (by omega)
    · have new : Anti P (insert a X) := by
        refine ⟨insert_subset ma.1 (r.1.trans (erase_subset _ _)),?_⟩
        intro u i v j l
        rcases mem_insert.mp i with rfl|ii <;> rcases mem_insert.mp j with rfl|j
        · rfl
        · exact le_antisymm l (ma.2 (mem_of_mem_erase (r.1 j)) l)
        · exact (h ⟨_,ii,l⟩).elim
        exact r.2 _ ii _ j l
      have cp : Chains (P \ {a}) f := by simpa [sdiff_singleton_eq_erase] using c
      obtain ⟨g,d,b⟩ := addChain (mem_singleton_self a) (singleton_subset_iff.mpr ma.1)
        (by simp) cp
      refine finish d new ?_
      rw [card_insert_of_notMem (fun i => (mem_erase.mp (r.1 i)).1 rfl),num,← size]
      simpa [sdiff_singleton_eq_erase] using b



/-- comb.order.dilworth.proof-by-matchings -/
lemma matchingPartition [Fintype α] : Optimal (univ : Finset α) := by
  obtain ⟨M,L,R,m,c,num,_⟩ := Konig.byHall (fun x y : α => x < y)
  let link := fun x y => (x,y) ∈ M
  let roots := (M.image Prod.snd)ᶜ
  have increasing {x y} (p : ReflTransGen link x y) : x ≤ y := by
    induction p with
    | refl => exact le_rfl
    | tail _ e ih => exact ih.trans (m.1 _ e).le
  have unique : Relator.RightUnique link := fun _ _ _ i j => congrArg Prod.snd (m.2.1 i j rfl)
  have start (x : α) : ∃ a ∈ roots, ReflTransGen link a x := by
    obtain ⟨a,h⟩ := exists_minimal (s := univ.filter fun a => ReflTransGen link a x)
      ⟨x,mem_filter.mpr ⟨mem_univ _,.refl⟩⟩
    have p := (mem_filter.mp h.1).2
    refine ⟨a,mem_compl.mpr ?_,p⟩
    intro i
    obtain ⟨⟨b,d⟩,j,rfl⟩ := mem_image.mp i
    exact (m.1 _ j).not_ge (h.2 (mem_filter.mpr ⟨mem_univ _,p.head j⟩) (m.1 _ j).le)
  choose f root path using start
  have partition : Chains univ f := by
    refine ⟨fun _ _ => mem_univ _,fun x _ y _ eq => ?_⟩
    have p := path x
    rw [eq] at p
    exact (ReflTransGen.total_of_right_unique unique p (path y)).imp increasing increasing
  have rangeEq : univ.image f = roots := by
    apply Subset.antisymm
    · exact image_subset_iff.mpr fun x _ => root x
    intro x hx
    refine mem_image.mpr ⟨x,mem_univ _,?_⟩
    rcases (path x).cases_tail with eq|⟨y,_,j⟩
    · exact eq.symm
    exact (mem_compl.mp hx (mem_image_of_mem Prod.snd (show (y,x) ∈ M from j))).elim
  have count : (univ.image f).card = Fintype.card α - M.card := by
    rw [rangeEq,show roots = (M.image Prod.snd)ᶜ from rfl,card_compl,card_image_of_injOn m.2.2]
  have ant : Anti univ (L ∪ R)ᶜ := by
    refine ⟨subset_univ _,?_⟩
    intro x i y j l
    by_contra ne
    rcases c x y (lt_of_le_of_ne l ne) with a|b
    · exact mem_compl.mp i (mem_union_left _ a)
    exact mem_compl.mp j (mem_union_right _ b)
  refine finish partition ant ?_
  rw [count,card_compl,num]
  exact Nat.sub_le_sub_left (card_union_le L R) _

/-- comb.order.dilworth.proof-by-induction -/
theorem byInduction (P : Finset α) : MinMax P := covers (inductionPartition P)

/-- comb.order.dilworth.proof-by-matchings -/
theorem byMatching [Fintype α] : MinMax (univ : Finset α) := covers matchingPartition


/-- x.comb.order.monotone.solution. Subsequences are their sets of indices in natural order. -/
theorem monotone (a b : ℕ) (x : Fin (a*b+1) → ℝ) (inj : Function.Injective x) :
    (∃ S : Finset (Fin (a*b+1)), S.card = a+1 ∧ StrictMonoOn x ↑S) ∨
    (∃ S : Finset (Fin (a*b+1)), S.card = b+1 ∧ StrictAntiOn x ↑S) := by
  let p := fun i => (i,x i)
  let : DecidableEq (Fin (a*b+1) × ℝ) := fun u v => Classical.propDecidable (u = v)
  let P := univ.image p
  have pi : Function.Injective p := fun _ _ e => congrArg Prod.fst e
  have graph : ∀ z ∈ P, p z.1 = z := by
    intro z hz
    obtain ⟨i,_,rfl⟩ := mem_image.mp hz
    rfl
  obtain ⟨C,T,t,num,⟨cov,ch⟩,_⟩ := byInduction P
  have size (U) (h : U ⊆ P) : (U.image Prod.fst).card = U.card :=
    card_image_iff.mpr fun u i v j e =>
      (graph u (h i)).symm.trans ((congrArg p e).trans (graph v (h j)))
  have lift (U) (h : U ⊆ P) (i) (hi : i ∈ U.image Prod.fst) : p i ∈ U := by
    obtain ⟨z,j,rfl⟩ := mem_image.mp hi
    rw [graph z (h j)]
    exact j
  by_cases long : b+1 ≤ T.card
  · rw [← size T t.1] at long
    obtain ⟨S,sub,r⟩ := exists_subset_card_eq long
    refine Or.inr ⟨S,r,?_⟩
    intro i hi j hj l
    exact lt_of_not_ge fun e => l.ne (pi (t.2 _ (lift T t.1 i (sub hi)) _
      (lift T t.1 j (sub hj)) (show p i ≤ p j from ⟨l.le,e⟩)))
  have big : ∃ U ∈ C, a+1 ≤ U.card := by
    by_contra! h
    have bd : P.card ≤ C.card * a := by
      rw [← cov]
      refine card_biUnion_le.trans ((sum_le_sum (g := fun _ => a)
        (fun U i => Nat.le_of_lt_succ (h U i))).trans_eq (by simp))
    unfold P at bd
    rw [card_image_of_injective _ pi,card_univ,Fintype.card_fin,num,mul_comm T.card] at bd
    exact (Nat.not_succ_le_self _) (bd.trans (Nat.mul_le_mul_left _ (by omega)))
  obtain ⟨U,i,l⟩ := big
  have u : U ⊆ P := fun z j => cov ▸ mem_biUnion.mpr ⟨U,i,j⟩
  rw [← size U u] at l
  obtain ⟨S,sub,r⟩ := exists_subset_card_eq l
  refine Or.inl ⟨S,r,?_⟩
  intro v hv w hw lt
  rcases ch U i _ (lift U u v (sub hv)) _ (lift U u w (sub hw)) with e|e
  · exact lt_of_le_of_ne e.2 (fun eq => lt.ne (inj eq))
  exact (lt.not_ge e.1).elim

end Arche.Lessons.Matchings.Dilworth
