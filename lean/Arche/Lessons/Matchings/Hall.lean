import Mathlib

namespace Arche.Lessons.Matchings.Hall
open Finset
open scoped Classical
variable {A B : Type*} [DecidableEq B]

def Enough (N : A → Finset B) := ∀ s : Finset A, s.card ≤ (s.biUnion N).card
def Full (N : A → Finset B) := ∃ f : A → B, Function.Injective f ∧ ∀ a, f a ∈ N a
def Good (N : A → Finset B) (s : Finset A) (f : A → B) :=
  Set.InjOn f ↑s ∧ ∀ a ∈ s, f a ∈ N a

variable {N : A → Finset B}
lemma easy : Full N → Enough N := by
  rintro ⟨f, hf, h⟩ s
  exact card_le_card_of_injOn f (fun a ha => mem_biUnion.mpr ⟨a, ha, h a⟩) hf.injOn

lemma inhabitedAt (h : Enough N) (a : A) : (N a).Nonempty := by
  simpa [Finset.card_pos, Nat.succ_le_iff] using h {a}

omit [DecidableEq B] in
lemma glue {s t : Finset A} {f g : A → B} (hf : Good N s f)
    (hg : Good N t g) (sep : ∀ a ∈ s, ∀ b ∈ t, f a ≠ g b) :
    ∃ u, Good N (s ∪ t) u := by
  refine ⟨fun a => if a ∈ s then f a else g a, ?_, ?_⟩
  · intro a ha b hb
    simp only [mem_coe, mem_union] at ha hb
    dsimp only
    split_ifs with i j j
    · exact hf.1 i j
    · exact fun e => (sep _ i _ (hb.resolve_left j) e).elim
    · exact fun e => (sep _ j _ (ha.resolve_left i) e.symm).elim
    · exact hg.1 (ha.resolve_left i) (hb.resolve_left j)
  · intro a ha
    dsimp only
    split
    · exact hf.2 _ ‹_›
    · exact hg.2 _ ((mem_union.mp ha).resolve_left ‹_›)

omit [DecidableEq B] in
lemma finish [Fintype A] {f : A → B} (h : Good N univ f) : Full N :=
  ⟨f, fun _ _ e => h.1 (mem_univ _) (mem_univ _) e, fun a => h.2 a (mem_univ _)⟩

lemma criticalAux [Nonempty B] (s : Finset A) (N : A → Finset B)
    (h : ∀ t ⊆ s, t.card ≤ (t.biUnion N).card) : ∃ f, Good N s f := by
  induction s using Finset.strongInductionOn generalizing N with
  | _ s ih =>
    obtain rfl | ⟨a, ha⟩ := s.eq_empty_or_nonempty
    · exact ⟨Classical.arbitrary _, by simp [Good]⟩
    have splitGroup (u : Finset A) (hu : u.Nonempty) (us : u ⊆ s)
        (f : A → B) (hf : Good N u f) (D : Finset B) (fd : ∀ i ∈ u, f i ∈ D)
        (room : ∀ t ⊆ s \ u, t.card ≤ (t.biUnion N \ D).card) :
        ∃ g, Good N s g := by
      have sub : s \ u ⊂ s := by
        obtain ⟨i, hi⟩ := hu
        exact ⟨sdiff_subset, fun e => (mem_sdiff.mp (e (us hi))).2 hi⟩
      obtain ⟨g, gi, gm⟩ := ih _ sub (fun i => N i \ D) (by
        intro t ht
        apply (room t ht).trans
        apply card_le_card
        intro b hb
        obtain ⟨hb, bd⟩ := mem_sdiff.mp hb
        obtain ⟨i, hi, bi⟩ := mem_biUnion.mp hb
        exact mem_biUnion.mpr ⟨i, hi, mem_sdiff.mpr ⟨bi, bd⟩⟩)
      have gg : Good N (s \ u) g := ⟨gi, fun i hi => (mem_sdiff.mp (gm i hi)).1⟩
      have e := glue hf gg (fun i hi j hj eq =>
        (mem_sdiff.mp (gm j hj)).2 (eq ▸ fd i hi))
      rwa [union_sdiff_of_subset us] at e
    by_cases tight : ∃ u, u.Nonempty ∧ u ⊂ s ∧ (u.biUnion N).card = u.card
    case neg =>
      obtain ⟨b, hb⟩ : (N a).Nonempty := by
        simpa [Finset.card_pos, Nat.succ_le_iff] using h {a} (singleton_subset_iff.mpr ha)
      apply splitGroup {a} (singleton_nonempty _) (singleton_subset_iff.mpr ha)
        (fun _ => b) (by simp [Good, hb]) {b} (by simp)
      intro t ht
      obtain rfl | ne := t.eq_empty_or_nonempty
      · simp
      have ts := ht.trans sdiff_subset
      have lt : t ⊂ s := ⟨ts, fun e => (mem_sdiff.mp (ht (e ha))).2 (mem_singleton_self _)⟩
      have spare := (h t ts).lt_of_ne (fun e => tight ⟨t, ne, lt, e.symm⟩)
      have := le_card_sdiff (t := t.biUnion N) (s := {b})
      simp only [card_singleton] at this
      omega
    obtain ⟨u, ne, us, eq⟩ := tight
    obtain ⟨f, hf⟩ := ih u us N (fun t ht => h t (ht.trans us.1))
    have cover : u.image f = u.biUnion N := eq_of_subset_of_card_le
      (image_subset_iff.mpr fun i hi => mem_biUnion.mpr ⟨i, hi, hf.2 i hi⟩)
      (by rw [card_image_of_injOn hf.1, eq])
    apply splitGroup u ne us.1 f hf (u.biUnion N)
      (fun i hi => cover ▸ mem_image_of_mem f hi)
    intro t ht
    have dis : Disjoint u t := disjoint_left.mpr fun i hi it => (mem_sdiff.mp (ht it)).2 hi
    have bound := h (u ∪ t) (union_subset us.1 (ht.trans sdiff_subset))
    rw [card_union_of_disjoint dis, union_biUnion] at bound
    have id := card_union_add_card_inter (t.biUnion N) (u.biUnion N)
    rw [union_comm] at id
    have := card_sdiff_add_card_inter (t.biUnion N) (u.biUnion N)
    omega

/-- comb.order.hall.proof-by-critical-groups -/
theorem critical [Fintype A] (N : A → Finset B) : Full N ↔ Enough N := by
  refine ⟨easy, fun h => ?_⟩
  cases isEmpty_or_nonempty A with
  | inl he => exact ⟨isEmptyElim, Function.injective_of_subsingleton _, isEmptyElim⟩
  | inr he =>
    have : Nonempty B := (inhabitedAt h he.some).to_subtype.map Subtype.val
    obtain ⟨_, hf⟩ := criticalAux univ N (fun t _ => h t)
    exact finish hf

noncomputable def cut (N : A → Finset B) (a : A) (x : B) :=
  fun i => if i = a then (N i).erase x else N i

lemma badCut (h : Enough N) (a : A) (x : B) (bad : ¬ Enough (cut N a x)) :
    ∃ s : Finset A, a ∈ s ∧ (s.biUnion (cut N a x)).card < s.card := by
  unfold Enough at bad
  push Not at bad
  obtain ⟨s, hs⟩ := bad
  refine ⟨s, ?_, hs⟩
  by_contra ha
  exact hs.not_ge ((h s).trans (card_le_card (biUnion_mono fun i hi => by
    have ne : i ≠ a := fun e => ha (e ▸ hi)
    simp [cut, ne])))

lemma removable (h : Enough N) (a : A) {x y : B} (ne : x ≠ y) :
    Enough (cut N a x) ∨ Enough (cut N a y) := by
  by_contra! bad
  obtain ⟨s, sa, hs⟩ := badCut h a x bad.1
  obtain ⟨t, ta, ht⟩ := badCut h a y bad.2
  let P := s.biUnion (cut N a x)
  let Q := t.biUnion (cut N a y)
  have unionBound : (s ∪ t).card ≤ (P ∪ Q).card := by
    apply (h _).trans
    apply card_le_card
    intro b hb
    obtain ⟨i, hi, bi⟩ := mem_biUnion.mp hb
    rw [mem_union]
    by_cases ia : i = a
    · subst i
      by_cases bx : b = x
      · exact Or.inr (mem_biUnion.mpr ⟨a, ta, by simp [cut, bi, show b ≠ y from bx ▸ ne]⟩)
      exact Or.inl (mem_biUnion.mpr ⟨a, sa, by simp [cut, bx, bi]⟩)
    rcases mem_union.mp hi with hi | hi
    · exact Or.inl (mem_biUnion.mpr ⟨i, hi, by simp [cut, ia, bi]⟩)
    · exact Or.inr (mem_biUnion.mpr ⟨i, hi, by simp [cut, ia, bi]⟩)
  have interBound : ((s ∩ t).erase a).card ≤ (P ∩ Q).card := by
    apply (h _).trans
    apply card_le_card
    intro b hb
    obtain ⟨i, hi, bi⟩ := mem_biUnion.mp hb
    obtain ⟨ia, hi⟩ := mem_erase.mp hi
    obtain ⟨is', it⟩ := mem_inter.mp hi
    exact mem_inter.mpr ⟨mem_biUnion.mpr ⟨i, is', by simp [cut, ia, bi]⟩,
      mem_biUnion.mpr ⟨i, it, by simp [cut, ia, bi]⟩⟩
  have one := card_erase_add_one (mem_inter.mpr ⟨sa, ta⟩)
  have left := card_union_add_card_inter s t
  have right := card_union_add_card_inter P Q
  change P.card < _ at hs
  change Q.card < _ at ht
  omega

variable [Fintype A]
/-- comb.order.hall.proof-by-removing-candidates -/
theorem removal (N : A → Finset B) : Full N ↔ Enough N := by
  refine ⟨easy, fun h => ?_⟩
  induction hn : ∑ i, (N i).card using Nat.strong_induction_on generalizing N with
  | ind n ih =>
    have reduce (a : A) (x : B) (hx : x ∈ N a) (ok : Enough (cut N a x)) : Full N := by
      have sub (i : A) : cut N a x i ⊆ N i := by
        unfold cut
        split <;> first | exact erase_subset _ _ | exact Subset.rfl
      have lt : ∑ i, (cut N a x i).card < n := by
        rw [← ‹∑ i, (N i).card = n›]
        exact sum_lt_sum (fun i _ => card_le_card (sub i))
          ⟨a, mem_univ _, by simpa [cut] using card_erase_lt_of_mem hx⟩
      obtain ⟨f, fi, fm⟩ := ih _ lt _ ok rfl
      exact ⟨f, fi, fun i => sub i (fm i)⟩
    choose f hf using fun i => inhabitedAt h i
    by_cases more : ∃ i, ∃ x ∈ N i, x ≠ f i
    · obtain ⟨i, x, hx, ne⟩ := more
      exact (removable h i ne).elim (reduce i x hx) (reduce i _ (hf i))
    have single (i : A) : N i = {f i} :=
      eq_singleton_iff_unique_mem.mpr ⟨hf i, fun x hx => by
        by_contra ne
        exact more ⟨i, x, hx, ne⟩⟩
    refine ⟨f, ?_, hf⟩
    intro i j e
    by_contra ne
    have := h {i,j}
    simp [ne, single, e] at this

-- Record the vertices already visited so an extension stays simple.
inductive Path (N : A → Finset B) (M : Finset A) (f : A → B) (r : A) :
    Finset A → A → Prop
  | start : Path N M f r {r} r
  | step {v i j} : Path N M f r v i → j ∈ M → j ∉ v → f j ∈ N i →
      Path N M f r (insert j v) j

variable {M v : Finset A} {f : A → B} {r i : A}
omit [Fintype A] [DecidableEq B] in
lemma visited (p : Path N M f r v i) :
    r ∈ v ∧ v ⊆ insert r M ∧ ∀ j ∈ v, ∃ w, Path N M f r w j := by
  induction p with
  | start => exact ⟨by simp, by simp, by simpa using
      (show ∃ w, Path N M f r w r from ⟨_, .start⟩)⟩
  | @step v i j q jm jv e ih =>
    refine ⟨mem_insert_of_mem ih.1, insert_subset (mem_insert_of_mem jm) ih.2.1, ?_⟩
    intro k hk
    rcases mem_insert.mp hk with rfl | hk
    · exact ⟨_, .step q jm jv e⟩
    exact ih.2.2 k hk

omit [Fintype A] [DecidableEq B] in
lemma shift (p : Path N M f r v i) (hf : Good N M f)
    (b : B) (bi : b ∈ N i) (free : ∀ j ∈ v, j ∈ M → b ≠ f j) :
    ∃ g, Good N v g ∧ ∀ j ∈ v, g j = b ∨ ∃ k ∈ v, k ∈ M ∧ g j = f k := by
  induction p generalizing b with
  | start => exact ⟨fun _ => b, by simp [Good, bi], by simp⟩
  | @step v i j p jm jv e ih =>
    obtain ⟨g, hg, rangeG⟩ := ih (f j) e (fun k kv km eq => jv (hf.1 jm km eq ▸ kv))
    have old (k) (kv : k ∈ v) : ∃ l ∈ insert j v, l ∈ M ∧ g k = f l := by
      rcases rangeG k kv with eq | ⟨l, lv, lm, eq⟩
      · exact ⟨j, by simp, jm, eq⟩
      exact ⟨l, mem_insert_of_mem lv, lm, eq⟩
    have sep (k) (kv : k ∈ v) : b ≠ g k := by
      obtain ⟨l, lv, lm, eq⟩ := old k kv
      rw [eq]
      exact free l lv lm
    refine ⟨fun k => if k = j then b else g k, ?_, ?_⟩
    · constructor
      · intro x hx y hy
        simp only [mem_coe, mem_insert] at hx hy
        dsimp only
        split_ifs with a c c
        · exact fun _ => a.trans c.symm
        · exact fun eq => (sep _ (hy.resolve_left c) eq).elim
        · exact fun eq => (sep _ (hx.resolve_left a) eq.symm).elim
        exact hg.1 (hx.resolve_left a) (hy.resolve_left c)
      intro k hk
      by_cases kj : k = j
      · simpa [kj] using bi
      simpa [kj] using hg.2 k ((mem_insert.mp hk).resolve_left kj)
    intro k hk
    by_cases kj : k = j
    · simp [kj]
    simp only [ite_eq_right kj]
    exact .inr (old k ((mem_insert.mp hk).resolve_left kj))

/-- comb.order.hall.proof-by-alternating-paths -/
theorem alternating (N : A → Finset B) : Full N ↔ Enough N := by
  refine ⟨easy, fun h => ?_⟩
  choose init hi using fun a => inhabitedAt h a
  let family := univ.filter (fun m => ∃ g, Good N m g)
  obtain ⟨m, hm, largest⟩ := exists_max_image family card
    ⟨∅, mem_filter.mpr ⟨mem_univ _, init, by simp [Good]⟩⟩
  obtain ⟨g, hg⟩ := (mem_filter.mp hm).2
  suffices m = univ by subst m; exact finish hg
  by_contra small
  obtain ⟨a, ha⟩ : ∃ a, a ∉ m := by simpa [eq_univ_iff_forall] using small
  let S := univ.filter (fun j => ∃ w, Path N m g a w j)
  have root : a ∈ S := mem_filter.mpr ⟨mem_univ _, _, .start⟩
  have bound : S.biUnion N ⊆ (S.erase a).image g := by
    intro b hb
    obtain ⟨j, js, bj⟩ := mem_biUnion.mp hb
    obtain ⟨w, p⟩ := (mem_filter.mp js).2
    obtain ⟨wa, sub, seen⟩ := visited p
    by_cases used : ∃ k ∈ m, g k = b
    · obtain ⟨k, km, rfl⟩ := used
      refine mem_image.mpr ⟨k, mem_erase.mpr ⟨fun eq => ha (eq ▸ km),
        mem_filter.mpr ⟨mem_univ _, ?_⟩⟩, rfl⟩
      by_cases kw : k ∈ w
      · exact seen k kw
      exact ⟨_, .step p km kw bj⟩
    obtain ⟨u, hu, vals⟩ := shift p hg b bj (fun k _ km eq => used ⟨k, km, eq.symm⟩)
    have rest : Good N (m \ w) g :=
      ⟨hg.1.mono (by simp), fun k hk => hg.2 _ (mem_sdiff.mp hk).1⟩
    obtain ⟨z, hz⟩ := glue hu rest (by
      intro x xw y hy eq
      obtain ⟨ym, yw⟩ := mem_sdiff.mp hy
      rcases vals x xw with e | ⟨k, kw, km, e⟩
      · exact used ⟨y, ym, eq.symm.trans e⟩
      exact yw (hg.1 km ym (e.symm.trans eq) ▸ kw))
    have whole : w ∪ (m \ w) = insert a m := by grind
    rw [whole] at hz
    have := largest _ (mem_filter.mpr ⟨mem_univ _, z, hz⟩)
    simp [ha] at this
  exact (card_erase_lt_of_mem root).not_ge ((h S).trans ((card_le_card bound).trans card_image_le))
end Arche.Lessons.Matchings.Hall
