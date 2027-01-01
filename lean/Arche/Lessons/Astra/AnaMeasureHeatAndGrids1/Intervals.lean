import Arche.Lessons.Astra.AnaMeasureHeatAndGrids1.Masses

/-! Step 3. Consecutive half-open intervals of prescribed lengths, refined one parent at a time. -/

namespace Arche.Lessons.Astra.AnaMeasureHeatAndGrids1.Intervals

open Set MeasureTheory Filter Topology Shared Masses
open scoped Classical
noncomputable section

open scoped ENNReal

variable {X : Type*} [MetricSpace X] [MeasurableSpace X]

omit [MetricSpace X] [MeasurableSpace X] in
/-- Append a piece at the right endpoint. A zero length gives the empty set and
never takes the endpoint from a neighbouring piece. -/
lemma cut (s : Finset (Set X)) (p : Set X → ℝ) (hp : ∀ A ∈ s, 0 ≤ p A) (a : ℝ) :
    ∃ b : Set X → ℝ, Split s (Ico a (a + ∑ A ∈ s, p A)) (slab p b) := by
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨fun _ => a, ?_⟩
    constructor <;> simp
  | @insert A s ha ih =>
    have hn (B) (hb : B ∈ s) := hp B (Finset.mem_insert_of_mem hb)
    obtain ⟨b,hb⟩ := ih hn
    let r := a + ∑ B ∈ s, p B
    let c := Function.update b A r
    have old (B) (h : B ∈ s) : slab p c B = slab p b B := by
      have ne : B ≠ A := by rintro rfl; exact ha h
      simp [slab,c,ne]
    have new : slab p c A = Ico r (r + p A) := by simp [slab,c]
    have left : a ≤ r := le_add_of_nonneg_right (Finset.sum_nonneg hn)
    have right : r ≤ r + p A := le_add_of_nonneg_right (hp _ (Finset.mem_insert_self _ _))
    have endpt : a + ∑ B ∈ insert A s, p B = r + p A := by
      rw [Finset.sum_insert ha]
      unfold r
      ring
    have edge (B) (h : B ∈ s) {t} (ht : t ∈ slab p c B) : t ∈ Ico a r :=
      hb.inside B h ((old B h) ▸ ht)
    rw [endpt]
    refine ⟨c,fun _ _ => measurableSet_Ico,?_,?_,?_⟩
    · intro B h t ht
      rcases Finset.mem_insert.mp h with rfl|hs
      · rw [new] at ht
        exact ⟨left.trans ht.1,ht.2⟩
      · have ht' := edge B hs ht
        exact ⟨ht'.1,ht'.2.trans_le right⟩
    · intro t ht
      rcases lt_or_ge t r with lt|ge
      · obtain ⟨B,h,mem⟩ := hb.cover t ⟨ht.1,lt⟩
        exact ⟨B,Finset.mem_insert_of_mem h,(old B h).symm ▸ mem⟩
      · exact ⟨A,Finset.mem_insert_self _ _,by rw [new]; exact ⟨ge,ht.2⟩⟩
    · intro B h C k t ht kt
      rcases Finset.mem_insert.mp h with rfl|hs <;> rcases Finset.mem_insert.mp k with rfl|ks
      · rfl
      · rw [new] at ht
        exact ((edge _ ks kt).2.not_ge ht.1).elim
      · rw [new] at kt
        exact ((edge _ hs ht).2.not_ge kt.1).elim
      · exact hb.unique _ hs _ ks t ((old _ hs) ▸ ht) ((old _ ks) ▸ kt)

variable {P : Grid X} {p : Set X → ℝ}

/-- The whole interval of a parent is filled in the next partition by its children. -/
lemma next (w : Weights P p) (n : ℕ) {b : Set X → ℝ}
    (h : Split (P.cells n) segment (slab p b)) :
    ∃ c : Set X → ℝ, Split (P.cells (n+1)) segment (slab p c) ∧
      ∀ A ∈ P.cells n, Split (children P n A) (slab p b A) (slab p c) := by
  have within (A) (a : A ∈ P.cells n) :
      ∃ d : Set X → ℝ, Split (children P n A) (slab p b A) (slab p d) := by
    unfold slab
    rw [← w.childSum n A a]
    exact cut _ p (fun B m => w.nonneg _ B (Finset.mem_filter.mp m).1) _
  choose! d hd using within
  choose! parent par sub using P.refines n
  let c := fun B => d (parent B) B
  have parts (A) (a : A ∈ P.cells n) :
      Split (children P n A) (slab p b A) (slab p c) := by
    have same (B) (m : B ∈ children P n A) : slab p c B = slab p (d A) B := by
      obtain ⟨mb,ba⟩ := Finset.mem_filter.mp m
      have e := uniqueParent P n mb (par B mb) a (sub B mb) ba
      simp only [slab,c,e]
    refine ⟨fun _ _ => measurableSet_Ico,fun B m => (same B m).symm ▸ (hd A a).inside B m,
      fun t ht => ?_,fun B m C l t ht kt =>
        (hd A a).unique _ m _ l t ((same B m) ▸ ht) ((same C l) ▸ kt)⟩
    obtain ⟨B,m,u⟩ := (hd A a).cover t ht
    exact ⟨B,m,(same B m).symm ▸ u⟩
  have child (B) (m : B ∈ P.cells (n+1)) : B ∈ children P n (parent B) :=
    Finset.mem_filter.mpr ⟨m,sub B m⟩
  have up (B) (m : B ∈ P.cells (n+1)) :=
    (parts (parent B) (par B m)).inside B (child B m)
  refine ⟨c,⟨fun _ _ => measurableSet_Ico,fun B m => (up B m).trans (h.inside _ (par B m)),
    ?_,?_⟩,parts⟩
  · intro t ht
    obtain ⟨A,a,u⟩ := h.cover t ht
    obtain ⟨B,m,v⟩ := (parts A a).cover t u
    exact ⟨B,(Finset.mem_filter.mp m).1,v⟩
  · intro B m C l t ht kt
    have e := h.unique _ (par B m) _ (par C l) t (up B m ht) (up C l kt)
    exact (parts _ (par C l)).unique _ (e ▸ child B m) _ (child C l) t ht kt

theorem nested (w : Weights P p) :
    ∃ b : ℕ → Set X → ℝ, (∀ n, Split (P.cells n) segment (slab p (b n))) ∧
      ∀ n, ∀ A ∈ P.cells n, Split (children P n A) (slab p (b n) A) (slab p (b (n+1))) := by
  obtain ⟨u,hu⟩ := cut (P.cells 0) p (w.nonneg 0) 0
  rw [w.total,zero_add] at hu
  let Level (n : ℕ) := {b : Set X → ℝ // Split (P.cells n) segment (slab p b)}
  have step (n : ℕ) (b : Level n) :
      ∃ c : Level (n+1), ∀ A ∈ P.cells n,
        Split (children P n A) (slab p b.val A) (slab p c.val) := by
    obtain ⟨c,hc,part⟩ := next w n b.property
    exact ⟨⟨c,hc⟩,part⟩
  choose f hf using step
  let L : ∀ n, Level n := Nat.rec (motive := Level) ⟨u,hu⟩ f
  exact ⟨fun n => (L n).val,fun n => (L n).property,fun n => hf n (L n)⟩

end

end Arche.Lessons.Astra.AnaMeasureHeatAndGrids1.Intervals
