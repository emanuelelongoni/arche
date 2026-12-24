import Mathlib

namespace Arche.Lessons.InfiniteSets.TwoPoints

open Cardinal Set
abbrev Point := ℝ × ℝ
abbrev Line := ℝ ⊕ (ℝ × ℝ)

def pts : Line → Set Point
  | .inl a => {p | p.1 = a}
  | .inr m => {p | p.2 = m.1 * p.1 + m.2}

lemma uniqueLine {l k : Line} {p q : Point} (ne : p ≠ q)
    (a : p ∈ pts l) (b : q ∈ pts l) (c : p ∈ pts k) (d : q ∈ pts k) : l = k := by
  rcases l with x | ⟨m,u⟩ <;> rcases k with y | ⟨n,v⟩ <;>
    simp only [pts, mem_ofPred_eq] at *
  · rw [← a,← c]
  · exact (ne (Prod.ext (a.trans b.symm) (by rw [c,d,a,b]))).elim
  · exact (ne (Prod.ext (c.trans d.symm) (by rw [a,b,c,d]))).elim
  · have diff : p.1 ≠ q.1 := fun h => ne (Prod.ext h (by rw [a,b,h]))
    have eq : (m-n)*(p.1-q.1) = 0 := by linarith
    have mn := sub_eq_zero.mp ((mul_eq_zero.mp eq).resolve_right (sub_ne_zero.mpr diff))
    subst n
    have uv : u = v := by linarith
    rw [uv]

lemma many (l : Line) : 𝔠 ≤ #(pts l) := by
  rw [← mk_real]
  cases l with
  | inl a =>
    exact mk_le_of_injective (f := fun t : ℝ => (⟨(a,t),rfl⟩ : pts (.inl a)))
      (fun _ _ h => congrArg (fun p => p.val.2) h)
  | inr m =>
    exact mk_le_of_injective (f := fun t : ℝ => (⟨(t,m.1*t+m.2),rfl⟩ : pts (.inr m)))
      (fun _ _ h => congrArg (fun p => p.val.1) h)

-- Step 1. Cut at the first full-sized predecessor set, if it exists.
lemma shortOrder : ∃ r : Line → Line → Prop, IsWellOrder Line r ∧
    ∀ l, #{k | r k l} < 𝔠 := by
  have card : #Line = 𝔠 := by
    simp [Line,mk_real,mul_eq_self aleph0_lt_continuum.le,add_eq_self aleph0_lt_continuum.le]
  let r : Line → Line → Prop := WellOrderingRel
  have wf : WellFounded r := IsWellOrder.wf
  let B := {l | 𝔠 ≤ #{k | r k l}}
  by_cases big : B.Nonempty
  · let a := wf.min B big
    have full : #Line = #{k | r k a} :=
      le_antisymm (card.le.trans (wf.min_mem B big)) (mk_set_le _)
    obtain ⟨e⟩ := Cardinal.eq.mp full
    let f : Line → Line := fun l => (e l).val
    have inj : Function.Injective f := Subtype.val_injective.comp e.injective
    refine ⟨_,inj.isWellOrder r,fun l => ?_⟩
    have few : #{k | r k (f l)} < 𝔠 :=
      lt_of_not_ge (fun h => wf.not_lt_min B h (e l).property)
    let g : {k | r (f k) (f l)} → {k | r k (f l)} := fun k => ⟨f k,k.property⟩
    exact lt_of_le_of_lt (mk_le_of_injective (f := g)
      (fun _ _ h => Subtype.ext (inj (congrArg (fun z : {k | r k (f l)} => z.val) h)))) few
  · exact ⟨r,inferInstance,fun l => lt_of_not_ge (fun h => big ⟨l,h⟩)⟩

def Safe (P : Set Point) := ∀ l : Line, ∀ a ∈ P ∩ pts l, ∀ b ∈ P ∩ pts l,
  ∀ c ∈ P ∩ pts l, a = b ∨ a = c ∨ b = c

-- One forbidden intersection per ordered pair of distinct old points.
def blocked (l : Line) (a b x : Point) := a ≠ b ∧ x ∈ pts l ∧
  ∃ k ≠ l, a ∈ pts k ∧ b ∈ pts k ∧ x ∈ pts k

lemma fresh (l : Line) (P : Set Point) (size : #P < 𝔠)
    (s : Safe P) (thin : (P ∩ pts l).Subsingleton) :
    ∃ x ∈ pts l, x ∉ P ∧ Safe (insert x P) := by
  have pick (p : P × P) : ∃ y, ∀ x, blocked l p.1 p.2 x → x = y := by
    by_cases h : ∃ y, blocked l p.1 p.2 y
    · obtain ⟨y,ne,yl,k,hk,a,b,c⟩ := h
      refine ⟨y,?_⟩
      rintro x ⟨_,xl,j,_,d,e,f⟩
      have := uniqueLine ne d e a b
      subst j
      exact Classical.byContradiction fun xy => hk (uniqueLine xy f c xl yl)
    · exact ⟨0,fun x hx => (h ⟨x,hx⟩).elim⟩
  choose bad hb using pick
  have sq : #(P × P) < 𝔠 := by
    simpa [mk_prod] using mul_lt_of_lt aleph0_lt_continuum.le size size
  have few := lt_of_le_of_lt (mk_union_le P (range bad))
    (add_lt_of_lt aleph0_lt_continuum.le size (lt_of_le_of_lt mk_range_le sq))
  obtain ⟨x,xl,hx⟩ := nonempty_of_not_subset (show ¬ pts l ⊆ P ∪ range bad from
    fun h => few.not_ge ((many l).trans (mk_le_mk_of_subset h)))
  refine ⟨x,xl,fun h => hx (.inl h),?_⟩
  intro k
  have avoid (a b : Point) (ha : a ∈ P ∩ pts k) (hb' : b ∈ P ∩ pts k)
      (xk : x ∈ pts k) : a = b := by
    by_cases eq : k = l
    · subst k
      exact thin ha hb'
    by_contra ne
    let p : P × P := (⟨a,ha.1⟩,⟨b,hb'.1⟩)
    exact hx (.inr ⟨p,(hb p x ⟨ne,xl,k,eq,ha.2,hb'.2,xk⟩).symm⟩)
  rintro a ⟨ha,al⟩ b ⟨hb₁,bl⟩ c ⟨hc,cl⟩
  rcases ha with rfl | ha <;> rcases hb₁ with rfl | hb₁ <;> rcases hc with rfl | hc
  all_goals first
    | exact Or.inl rfl | exact Or.inr (.inl rfl) | exact Or.inr (.inr rfl)
    | exact Or.inr (.inr (avoid _ _ ⟨hb₁,bl⟩ ⟨hc,cl⟩ al))
    | exact Or.inr (.inl (avoid _ _ ⟨ha,al⟩ ⟨hc,cl⟩ bl))
    | exact Or.inl (avoid _ _ ⟨ha,al⟩ ⟨hb₁,bl⟩ cl)
    | exact s k _ ⟨ha,al⟩ _ ⟨hb₁,bl⟩ _ ⟨hc,cl⟩


def Done (l : Line) (P T : Set Point) :=
  T ⊆ pts l ∧ #T ≤ 2 ∧ Safe (P ∪ T) ∧ ((P ∪ T) ∩ pts l).Nontrivial

lemma fill (l : Line) (P : Set Point) (size : #P < 𝔠) (s : Safe P) :
    ∃ T, Done l P T := by
  by_cases h : (P ∩ pts l).Subsingleton
  · obtain ⟨x,xl,hx,sx⟩ := fresh l P size s h
    by_cases h' : (insert x P ∩ pts l).Subsingleton
    · have small : #(insert x P : Set Point) < 𝔠 :=
        lt_of_le_of_lt mk_insert_le (add_lt_of_lt aleph0_lt_continuum.le size
          (one_lt_aleph0.trans aleph0_lt_continuum))
      obtain ⟨y,yl,hy,sy⟩ := fresh l _ small sx h'
      refine ⟨{y,x},insert_subset yl (singleton_subset_iff.mpr xl),?_,?_⟩
      · apply mk_insert_le.trans
        rw [mk_singleton,one_add_one_eq_two]
      · rw [union_insert,union_singleton]
        exact ⟨sy, y, ⟨mem_insert _ _,yl⟩, x, ⟨by simp,xl⟩,
          fun e => hy (by simp [e])⟩
    · refine ⟨{x},singleton_subset_iff.mpr xl,?_,?_⟩
      · rw [mk_singleton]
        exact one_le_two
      · rw [union_singleton]
        exact ⟨sx,not_subsingleton_iff.mp h'⟩
  · exact ⟨∅,by simp [Done,s,not_subsingleton_iff.mp h]⟩

variable (r : Line → Line → Prop) [IsWellOrder Line r]

def prior (S : Line → Set Point) (l : Line) :=
  ⋃ k : {k | r k l}, S k

def stage (S : Line → Set Point) (l : Line) := prior r S l ∪ S l

-- Three points in a union already occur together by the latest of their indices.
lemma safeUnion (S : Line → Set Point) (I : Set Line)
    (ok : ∀ l ∈ I, Safe (stage r S l)) :
    Safe (⋃ k : I, S k) := by
  have up (i j : I) : ∃ k : I, stage r S i ⊆ stage r S k ∧ stage r S j ⊆ stage r S k := by
    have mono (a b : I) (h : r a b) : stage r S a ⊆ stage r S b := by
      apply Subset.trans _ subset_union_left
      apply union_subset
      · apply iUnion_subset
        intro c
        exact subset_iUnion (fun k : {k | r k b} => S k) ⟨c,Trans.trans (r := r) (s := r) c.property h⟩
      · exact subset_iUnion (fun k : {k | r k b} => S k) ⟨a,h⟩
    rcases trichotomous (r := r) i.val j.val with h | h | h
    · exact ⟨j,mono i j h,Subset.rfl⟩
    · rw [Subtype.ext h]
      exact ⟨j,Subset.rfl,Subset.rfl⟩
    · exact ⟨i,Subset.rfl,mono j i h⟩
  rintro l a ⟨ha,al⟩ b ⟨hb,bl⟩ c ⟨hc,cl⟩
  obtain ⟨i,hi⟩ := mem_iUnion.mp ha
  obtain ⟨j,hj⟩ := mem_iUnion.mp hb
  obtain ⟨k,hk⟩ := mem_iUnion.mp hc
  obtain ⟨m,im,jm⟩ := up i j
  obtain ⟨n,mn,kn⟩ := up m k
  exact ok n n.property l a ⟨mn (im (.inr hi)),al⟩ b ⟨mn (jm (.inr hj)),bl⟩
    c ⟨kn (.inr hk),cl⟩


-- Step 2. A total choice function allows recursion before the invariant is proved.
lemma construct (short : ∀ l, #{k | r k l} < 𝔠) :
    ∃ S : Line → Set Point, ∀ l, Done l (prior r S l) (S l) := by
  classical
  have chooseStep (l : Line) (P : Set Point) : ∃ T, #P < 𝔠 → Safe P → Done l P T := by
    by_cases h : #P < 𝔠 ∧ Safe P
    · obtain ⟨T,ht⟩ := fill l P h.1 h.2
      exact ⟨T,fun _ _ => ht⟩
    · exact ⟨∅,fun a b => (h ⟨a,b⟩).elim⟩
  choose nextSet spec using chooseStep
  let wf : WellFounded r := IsWellOrder.wf
  let step (l : Line) (prev : ∀ k, r k l → Set Point) :=
    nextSet l (⋃ k : {k | r k l}, prev k k.property)
  let S : Line → Set Point := wf.fix step
  have eq (l : Line) : S l = nextSet l (prior r S l) := wf.fix_eq step l
  refine ⟨S,fun l => ?_⟩
  induction l using wf.induction with
  | h l ih =>
    have good : Safe (prior r S l) :=
      safeUnion r S {k | r k l} fun k hk => (ih k hk).2.2.1
    have small : #(prior r S l) < 𝔠 := by
      apply lt_of_le_of_lt (mk_iUnion_le (fun k : {k | r k l} => S k))
      apply mul_lt_of_lt aleph0_lt_continuum.le (short l)
      have two : (2 : Cardinal) < 𝔠 :=
        lt_trans (by simp) aleph0_lt_continuum
      exact lt_of_le_of_lt (ciSup_le' fun k => (ih k k.property).2.1) two
    rw [eq l]
    exact spec l _ small good

/-- set.size.two-points.proof. Every vertical or slope-intercept line meets S in exactly two points. -/
theorem twoPoints : ∃ S : Set Point, ∀ l : Line,
    ∃ a b : Point, a ≠ b ∧ S ∩ pts l = {a,b} := by
  obtain ⟨ord,wo,short⟩ := shortOrder
  obtain ⟨T,ht⟩ := construct ord short
  let S := ⋃ k : (univ : Set Line), T k
  have safe : Safe S := safeUnion ord T univ fun k _ => (ht k).2.2.1
  refine ⟨S,fun l => ?_⟩
  have sub (k : Line) : T k ⊆ S :=
    subset_iUnion (fun j : (univ : Set Line) => T j) ⟨k,mem_univ _⟩
  have incl : prior ord T l ∪ T l ⊆ S :=
    union_subset (iUnion_subset fun k => sub k) (sub l)
  obtain ⟨a,ha,b,hb,ne⟩ := (ht l).2.2.2
  have aa : a ∈ S ∩ pts l := ⟨incl ha.1,ha.2⟩
  have bb : b ∈ S ∩ pts l := ⟨incl hb.1,hb.2⟩
  refine ⟨a,b,ne,Subset.antisymm ?_ (insert_subset aa (singleton_subset_iff.mpr bb))⟩
  intro c hc
  rcases safe l a aa b bb c hc with h | h | h
  · exact (ne h).elim
  · exact Or.inl h.symm
  · exact Or.inr h.symm

end Arche.Lessons.InfiniteSets.TwoPoints
