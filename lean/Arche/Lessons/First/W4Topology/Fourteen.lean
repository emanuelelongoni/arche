import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.Instances.Irrational
import Mathlib.Data.Set.Card
import Mathlib.Tactic

/-! Closure, interior and complement: at most fourteen sets from one, and a set of real
numbers that gives all fourteen. -/

namespace Arche.Lessons.First.W4Topology.Fourteen

open Set

section General
variable {X : Type*} [TopologicalSpace X]

/-- The sets that arise from `A` by repeated use of closure and interior. -/
inductive ByKI (A : Set X) : Set X → Prop
  | start : ByKI A A
  | k {B : Set X} : ByKI A B → ByKI A (closure B)
  | i {B : Set X} : ByKI A B → ByKI A (interior B)

/-- The sets that arise from `A` by repeated use of closure and complement. -/
inductive ByKC (A : Set X) : Set X → Prop
  | start : ByKC A A
  | k {B : Set X} : ByKC A B → ByKC A (closure B)
  | c {B : Set X} : ByKC A B → ByKC A Bᶜ

/-- The list `A, kA, iA, ikA, kiA, kikA, ikiA`. -/
def seven (A : Set X) : List (Set X) :=
  [A, closure A, interior A, interior (closure A), closure (interior A),
    closure (interior (closure A)), interior (closure (interior A))]

/-- The seven sets and their complements. -/
def fourteen (A : Set X) : List (Set X) := seven A ++ (seven A).map compl

/-- Step 1, first identity. -/
theorem kiki (A : Set X) :
    closure (interior (closure (interior A))) = closure (interior A) := by
  apply Subset.antisymm
  · exact closure_minimal interior_subset isClosed_closure
  · exact closure_mono (interior_maximal subset_closure isOpen_interior)

/-- Step 1, second identity. -/
theorem ikik (A : Set X) :
    interior (closure (interior (closure A))) = interior (closure A) := by
  apply Subset.antisymm
  · exact interior_mono (closure_minimal interior_subset isClosed_closure)
  · exact interior_maximal subset_closure isOpen_interior

/-- Step 2: the list of seven is stable under closure and interior. -/
theorem seven_stable (A : Set X) {B : Set X} (hB : B ∈ seven A) :
    closure B ∈ seven A ∧ interior B ∈ seven A := by
  simp only [seven, List.mem_cons, List.not_mem_nil, or_false] at hB
  rcases hB with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp only [seven, closure_closure, interior_interior, kiki, ikik, List.mem_cons, true_or,
      or_true, and_self]

theorem byKI_iff (A B : Set X) : ByKI A B ↔ B ∈ seven A := by
  constructor
  · intro h
    induction h with
    | start => simp [seven]
    | k _ ih => exact (seven_stable A ih).1
    | i _ ih => exact (seven_stable A ih).2
  · intro h
    simp only [seven, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    exacts [.start, .k .start, .i .start, .i (.k .start), .k (.i .start),
      .k (.i (.k .start)), .i (.k (.i .start))]

/-- Step 3: the list of fourteen is stable under closure and complement. -/
theorem fourteen_stable (A : Set X) {B : Set X} (hB : B ∈ fourteen A) :
    closure B ∈ fourteen A ∧ Bᶜ ∈ fourteen A := by
  simp only [fourteen, List.mem_append, List.mem_map] at hB ⊢
  rcases hB with hB | ⟨C, hC, rfl⟩
  · exact ⟨.inl (seven_stable A hB).1, .inr ⟨B, hB, rfl⟩⟩
  · exact ⟨.inr ⟨interior C, (seven_stable A hC).2, closure_compl.symm⟩,
      .inl (by rwa [compl_compl])⟩

theorem ByKI.byKC {A B : Set X} (h : ByKI A B) : ByKC A B := by
  induction h with
  | start => exact .start
  | k _ ih => exact .k ih
  | @i B _ ih =>
    have : interior B = (closure Bᶜ)ᶜ := by rw [closure_compl, compl_compl]
    rw [this]
    exact .c (.k (.c ih))

theorem byKC_iff (A B : Set X) : ByKC A B ↔ B ∈ fourteen A := by
  constructor
  · intro h
    induction h with
    | start => simp [fourteen, seven]
    | k _ ih => exact (fourteen_stable A ih).1
    | c _ ih => exact (fourteen_stable A ih).2
  · intro h
    simp only [fourteen, List.mem_append, List.mem_map] at h
    rcases h with h | ⟨C, hC, rfl⟩
    · exact ((byKI_iff A B).2 h).byKC
    · exact .c ((byKI_iff A C).2 hC).byKC

theorem setOf_mem_list {α : Type*} (l : List α) :
    {b | b ∈ l}.Finite ∧ {b | b ∈ l}.ncard ≤ l.length := by
  classical
  have h : {b | b ∈ l} = (l.toFinset : Set α) := by ext; simp
  rw [h, ncard_coe_finset]
  exact ⟨l.toFinset.finite_toSet, l.toFinset_card_le⟩

/-- Certifies `top.nearness.fourteen.proof`: (a) the two identities; (b) closure and interior
give exactly the sets on the list of seven, so at most seven; (c) closure and complement give
exactly these and their complements, so at most fourteen. -/
theorem at_most_fourteen (A : Set X) :
    (closure (interior (closure (interior A))) = closure (interior A) ∧
      interior (closure (interior (closure A))) = interior (closure A)) ∧
    ((∀ B, ByKI A B ↔ B ∈ seven A) ∧ {B | ByKI A B}.Finite ∧ {B | ByKI A B}.ncard ≤ 7) ∧
    ((∀ B, ByKC A B ↔ B ∈ seven A ∨ ∃ C ∈ seven A, B = Cᶜ) ∧
      {B | ByKC A B}.Finite ∧ {B | ByKC A B}.ncard ≤ 14) := by
  refine ⟨⟨kiki A, ikik A⟩, ⟨byKI_iff A, ?_⟩, ⟨fun B => ?_, ?_⟩⟩
  · simp only [byKI_iff]
    exact setOf_mem_list (seven A)
  · rw [byKC_iff]
    simp only [fourteen, List.mem_append, List.mem_map, eq_comm]
  · simp only [byKC_iff]
    exact setOf_mem_list (fourteen A)

end General

/-! ### The example -/

/-- `(0,1) ∪ (1,2) ∪ {3} ∪ (ℚ ∩ [4,5])`. -/
def E : Set ℝ := Ioo 0 1 ∪ Ioo 1 2 ∪ {3} ∪ (range ((↑) : ℚ → ℝ) ∩ Icc 4 5)

/-- An interior point of `S` has points of `S` close to it on both sides. -/
theorem near {S : Set ℝ} {x : ℝ} (hx : x ∈ interior S) :
    (∃ y ∈ S, x < y ∧ y < x + 1) ∧ ∃ y ∈ S, x - 1 < y ∧ y < x := by
  obtain ⟨e, he, h⟩ := Metric.isOpen_iff.1 isOpen_interior x hx
  have h1 : 0 < min e 1 := lt_min he one_pos
  have h2 := min_le_left e 1
  have h3 := min_le_right e 1
  refine ⟨⟨x + min e 1 / 2, interior_subset (h ?_), by linarith, by linarith⟩,
    ⟨x - min e 1 / 2, interior_subset (h ?_), by linarith, by linarith⟩⟩ <;>
  · rw [Metric.mem_ball, Real.dist_eq, abs_lt]
    constructor <;> linarith

/-- The rational numbers in `[4,5]` are dense in this interval. -/
theorem closure_rat : closure (range ((↑) : ℚ → ℝ) ∩ Icc 4 5) = Icc (4 : ℝ) 5 := by
  apply Subset.antisymm (closure_minimal inter_subset_right isClosed_Icc)
  refine (closure_Ioo (by norm_num : (4 : ℝ) ≠ 5)).symm.subset.trans
    (closure_minimal ?_ isClosed_closure)
  intro x hx
  have h := (Rat.denseRange_cast (𝕜 := ℝ)).open_subset_closure_inter isOpen_Ioo hx
  have hsub : Ioo (4 : ℝ) 5 ∩ range ((↑) : ℚ → ℝ) ⊆ range ((↑) : ℚ → ℝ) ∩ Icc 4 5 :=
    fun y hy => ⟨hy.2, Ioo_subset_Icc_self hy.1⟩
  exact closure_mono hsub h

theorem kE : closure E = Icc 0 2 ∪ {3} ∪ Icc 4 5 := by
  rw [E, closure_union, closure_union, closure_union, closure_rat, closure_singleton,
    closure_Ioo (by norm_num), closure_Ioo (by norm_num),
    Icc_union_Icc_eq_Icc (by norm_num) (by norm_num)]

/-- No interval consists of rational numbers only. -/
theorem iE : interior E = Ioo 0 1 ∪ Ioo 1 2 := by
  apply Subset.antisymm
  · intro x hx
    have hlt : x ≤ 5 / 2 := by
      by_contra hgt
      obtain ⟨y, ⟨hy, hy2⟩, hirr⟩ := dense_irrational.inter_open_nonempty _
        (isOpen_interior.inter (isOpen_Ioi (a := (5 : ℝ) / 2))) ⟨x, hx, not_le.1 hgt⟩
      have hy2 : (5 : ℝ) / 2 < y := hy2
      rcases interior_subset hy with ((h | h) | h) | h
      · linarith [h.2]
      · linarith [h.2]
      · exact hirr ⟨3, by rw [mem_singleton_iff.1 h]; norm_num⟩
      · exact hirr h.1
    rcases interior_subset hx with (h | h) | h
    · exact h
    · rw [mem_singleton_iff.1 h] at hlt; norm_num at hlt
    · linarith [h.2.1]
  · exact interior_maximal (fun x hx => .inl (.inl hx)) (isOpen_Ioo.union isOpen_Ioo)

theorem ikE : interior (closure E) = Ioo 0 2 ∪ Ioo 4 5 := by
  rw [kE]
  apply Subset.antisymm
  · intro x hx
    obtain ⟨⟨y, hy, hy1, hy2⟩, z, hz, hz1, hz2⟩ := near hx
    have hx := interior_subset hx
    simp only [mem_union, mem_Icc, mem_singleton_iff, mem_Ioo] at *
    rcases hx with (h | h) | h
    · left
      constructor
      · by_contra h0
        rcases hz with (h' | h') | h' <;> linarith [h.1]
      · by_contra h0
        rcases hy with (h' | h') | h' <;> linarith [h.2]
    · rcases hy with (h' | h') | h' <;> linarith
    · right
      constructor
      · by_contra h0
        rcases hz with (h' | h') | h' <;> linarith [h.1]
      · by_contra h0
        rcases hy with (h' | h') | h' <;> linarith [h.2]
  · refine interior_maximal ?_ (isOpen_Ioo.union isOpen_Ioo)
    rintro x (h | h)
    · exact .inl (.inl (Ioo_subset_Icc_self h))
    · exact .inr (Ioo_subset_Icc_self h)

theorem kiE : closure (interior E) = Icc 0 2 := by
  rw [iE, closure_union, closure_Ioo (by norm_num), closure_Ioo (by norm_num),
    Icc_union_Icc_eq_Icc (by norm_num) (by norm_num)]

theorem kikE : closure (interior (closure E)) = Icc 0 2 ∪ Icc 4 5 := by
  rw [ikE, closure_union, closure_Ioo (by norm_num), closure_Ioo (by norm_num)]

theorem ikiE : interior (closure (interior E)) = Ioo 0 2 := by
  rw [kiE, interior_Icc]

theorem seven_nodup : (seven E).Nodup := by
  have a1 : (1 : ℝ) ∉ E := by norm_num [E]
  have a3 : (3 : ℝ) ∈ E := by norm_num [E]
  -- the six computed sets are told apart by the points 0, 1, 3 and 9/2
  have key : ∀ {S T : Set ℝ} (x : ℝ), ¬ (x ∈ S ↔ x ∈ T) → S ≠ T :=
    fun x h e => h (by rw [e])
  have hs : seven E = [E, Icc 0 2 ∪ {3} ∪ Icc 4 5, Ioo 0 1 ∪ Ioo 1 2, Ioo 0 2 ∪ Ioo 4 5,
      Icc 0 2, Icc 0 2 ∪ Icc 4 5, Ioo 0 2] := by
    rw [seven, kikE, ikiE, ikE, kiE, kE, iE]
  simp only [hs, List.nodup_cons, List.mem_cons,
    List.not_mem_nil, or_false, not_or, not_false_eq_true, List.nodup_nil, and_true]
  refine ⟨⟨key 1 ?_, key 3 ?_, key 3 ?_, key 3 ?_, key 3 ?_, key 3 ?_⟩,
    ⟨key 3 ?_, key 3 ?_, key 3 ?_, key 3 ?_, key 3 ?_⟩,
    ⟨key 1 ?_, key 1 ?_, key 1 ?_, key 1 ?_⟩,
    ⟨key 0 ?_, key 0 ?_, key (9 / 2) ?_⟩,
    ⟨key (9 / 2) ?_, key 0 ?_⟩, key 0 ?_⟩ <;>
  first
  | (simp only [a1, a3]; norm_num)
  | norm_num

theorem seven_bounded {B : Set ℝ} (hB : B ∈ seven E) : BddAbove B := by
  have h : closure E ⊆ Iic 5 := by
    rw [kE]
    rintro x ((h | h) | h)
    · exact h.2.trans (by norm_num)
    · rw [mem_singleton_iff.1 h]; norm_num
    · exact h.2
  have hk : ∀ {S : Set ℝ}, S ⊆ Iic 5 → closure S ⊆ Iic 5 :=
    fun h => closure_minimal h isClosed_Iic
  have hi : ∀ {S : Set ℝ}, S ⊆ Iic 5 → interior S ⊆ Iic 5 :=
    fun h => interior_subset.trans h
  have hE := subset_closure.trans h
  refine bddAbove_Iic.mono (?_ : B ⊆ Iic 5)
  simp only [seven, List.mem_cons, List.not_mem_nil, or_false] at hB
  rcases hB with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [hE, h, hi hE, hi h, hk (hi hE), hk (hi h), hi (hk (hi hE))]

/-- Certifies `top.nearness.eg-fourteen`: the six closures and interiors, the seven sets are
pairwise different, bounded above with complements that are not, and all fourteen sets are
pairwise different; so closure and complement give exactly fourteen sets. -/
theorem example_fourteen :
    (closure E = Icc 0 2 ∪ {3} ∪ Icc 4 5 ∧
      interior E = Ioo 0 1 ∪ Ioo 1 2 ∧
      interior (closure E) = Ioo 0 2 ∪ Ioo 4 5 ∧
      closure (interior E) = Icc 0 2 ∧
      closure (interior (closure E)) = Icc 0 2 ∪ Icc 4 5 ∧
      interior (closure (interior E)) = Ioo 0 2) ∧
    (seven E).Nodup ∧ (∀ B ∈ seven E, BddAbove B ∧ ¬ BddAbove Bᶜ) ∧
    (fourteen E).Nodup ∧ {B | ByKC E B}.ncard = 14 := by
  have hc : ∀ B ∈ seven E, BddAbove B ∧ ¬ BddAbove Bᶜ := fun B hB =>
    ⟨seven_bounded hB, fun h => not_bddAbove_univ (α := ℝ)
      (by rw [← union_compl_self B]; exact (seven_bounded hB).union h)⟩
  have hn : (fourteen E).Nodup := by
    refine List.nodup_append.2 ⟨seven_nodup, seven_nodup.map compl_injective, ?_⟩
    rintro B hB C hC rfl
    obtain ⟨D, hD, rfl⟩ := List.mem_map.1 hC
    exact (hc D hD).2 (hc _ hB).1
  refine ⟨⟨kE, iE, ikE, kiE, kikE, ikiE⟩, seven_nodup, hc, hn, ?_⟩
  classical
  have h : {B | ByKC E B} = ((fourteen E).toFinset : Set (Set ℝ)) := by
    ext B; simp [byKC_iff]
  rw [h, ncard_coe_finset, List.toFinset_card_of_nodup hn]
  rfl

end Arche.Lessons.First.W4Topology.Fourteen
