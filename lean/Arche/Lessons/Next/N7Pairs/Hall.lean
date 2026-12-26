import Arche.Lessons.Matchings.Hall
import Arche.Lessons.Matchings.Regular

/-! Choices of different elements: examples and consequences of Hall's marriage theorem. -/

namespace Arche.Lessons.Next.N7Pairs.Hall
open Finset

/-! ## Three persons with the same two candidates -/

/-- The candidates of the four persons. The elements `x, y, z, w` are `0, 1, 2, 3`. -/
def known : Fin 4 → Finset (Fin 4) := ![{0, 1}, {0, 1}, {0, 1}, {0, 1, 2, 3}]

/-- The first three persons would need three different elements of a set with two elements. -/
lemma known_stuck : ¬ ∃ f : Fin 4 → Fin 4, Function.Injective f ∧ ∀ a, f a ∈ known a := by
  rintro ⟨f, inj, mem⟩
  have into : Set.MapsTo f (({0, 1, 2} : Finset (Fin 4)) : Set (Fin 4))
      (({0, 1} : Finset (Fin 4)) : Set (Fin 4)) := by
    intro a ha
    have h := mem a
    fin_cases a <;> simp [known] at ha h ⊢ <;> exact h
  have := card_le_card_of_injOn f into inj.injOn
  simp at this

/-- comb.pairs.false-each-and-all.witness. The claim, its refutation by the example, and the reason
why serving one person after the other fails: once the first two are served, the third has no
candidate left. -/
theorem eachAndAll :
    (¬ ∀ (A B : Type) [Fintype A] [DecidableEq B] (N : A → Finset B),
      (∀ a, 2 ≤ (N a).card) → Fintype.card A ≤ (univ.biUnion N).card →
      ∃ f : A → B, Function.Injective f ∧ ∀ a, f a ∈ N a) ∧
    (∀ a, 2 ≤ (known a).card) ∧ (univ.biUnion known).card = 4 ∧
    (¬ ∃ f : Fin 4 → Fin 4, Function.Injective f ∧ ∀ a, f a ∈ known a) ∧
    (({0, 1, 2} : Finset (Fin 4)).biUnion known).card = 2 ∧
    (∀ x ∈ known 0, ∀ y ∈ known 1, x ≠ y → known 2 \ {x, y} = ∅) := by
  have two : ∀ a, 2 ≤ (known a).card := by decide
  have four : (univ.biUnion known).card = 4 := by decide
  exact ⟨fun h => known_stuck (h _ _ known two (by simp [four])), two, four, known_stuck,
    by decide, by decide⟩

/-! ## The damaged chessboard -/

abbrev Square := ℕ × ℕ

/-- Two squares have a common side. -/
def Adj (p q : Square) : Prop :=
  (p.1 = q.1 ∧ (p.2 + 1 = q.2 ∨ q.2 + 1 = p.2)) ∨ (p.2 = q.2 ∧ (p.1 + 1 = q.1 ∨ q.1 + 1 = p.1))

instance : DecidableRel Adj := fun _ _ => by unfold Adj; infer_instance

/-- The squares that are left. -/
def board : Finset Square :=
  (range 8 ×ˢ range 8) \ {(0, 3), (1, 2), (2, 1), (5, 5), (6, 6), (7, 7)}

/-- The set `D` of dominoes covers each square of `X` exactly once, and nothing else. -/
def Covering (X : Finset Square) (D : Finset (Finset Square)) : Prop :=
  (∀ d ∈ D, ∃ p q, Adj p q ∧ d = {p, q}) ∧ (D : Set (Finset Square)).PairwiseDisjoint id ∧
    D.biUnion id = X

def four : Finset Square := {(0, 0), (1, 1), (0, 2), (2, 0)}

lemma Adj.symm {p q : Square} (h : Adj p q) : Adj q p := by unfold Adj at *; omega

/-- The other square of the domino that covers `p`. -/
lemma partner {X : Finset Square} {D : Finset (Finset Square)} (h : Covering X D) {p : Square}
    (hp : p ∈ X) : ∃ q, Adj p q ∧ q ∈ X ∧ {p, q} ∈ D := by
  rw [← h.2.2] at hp
  obtain ⟨d, hd, pd⟩ := mem_biUnion.mp hp
  obtain ⟨u, v, adj, rfl⟩ := h.1 d hd
  have sub : ∀ z ∈ ({u, v} : Finset Square), z ∈ X := fun z hz => by
    rw [← h.2.2]; exact mem_biUnion.mpr ⟨_, hd, hz⟩
  rcases mem_insert.mp pd with rfl | e
  · exact ⟨v, adj, sub _ (by simp), hd⟩
  · rw [mem_singleton.mp e]
    exact ⟨u, adj.symm, sub _ (by simp), by rwa [pair_comm]⟩

/-- Four squares have only three neighbours together. -/
lemma three : ∀ p ∈ four, ∀ q ∈ board, Adj p q → q ∈ ({(0, 1), (1, 0), (3, 0)} : Finset Square) := by
  decide

lemma no_covering : ¬ ∃ D, Covering board D := by
  rintro ⟨D, h⟩
  have sub : four ⊆ board := by decide
  choose! q adj mem dom using fun p (hp : p ∈ four) => partner h (sub hp)
  have := card_le_card_of_injOn (s := four) (t := {(0, 1), (1, 0), (3, 0)}) q
    (fun p hp => three p hp _ (mem p hp) (adj p hp)) (by
      intro p hp r hr e
      have same : ({p, q p} : Finset Square) = {r, q r} := by
        by_contra ne
        exact disjoint_left.mp (h.2.1 (dom p hp) (dom r hr) ne) (show q p ∈ _ by simp)
          (show q p ∈ _ by simp [e])
      have hrp : r ∈ ({p, q p} : Finset Square) := by rw [same]; simp
      rcases mem_insert.mp hrp with rfl | hq
      · rfl
      · have loop := adj r hr
        rw [← e, ← mem_singleton.mp hq] at loop
        unfold Adj at loop
        omega)
  exact absurd this (by decide)

/-- comb.pairs.eg-cut-board -/
theorem cutBoard :
    (∀ p q, Adj p q → (Even (p.1 + p.2) ↔ ¬ Even (q.1 + q.2))) ∧
    (board.filter fun p => Even (p.1 + p.2)).card = 29 ∧
    (board.filter fun p => ¬ Even (p.1 + p.2)).card = 29 ∧ board.card = 58 ∧
    (∀ p ∈ board, ∃ q ∈ board, Adj p q) ∧
    (four ⊆ board ∧ four.card = 4 ∧ ∀ p ∈ four, Even (p.1 + p.2)) ∧
    board.filter (Adj (0, 0)) = {(0, 1), (1, 0)} ∧
    board.filter (Adj (1, 1)) = {(0, 1), (1, 0)} ∧
    board.filter (Adj (0, 2)) = {(0, 1)} ∧
    board.filter (Adj (2, 0)) = {(1, 0), (3, 0)} ∧
    ¬ ∃ D, Covering board D := by
  refine ⟨?_, by decide, by decide, by decide, by decide, by decide, by decide, by decide,
    by decide, by decide, no_covering⟩
  intro p q h
  unfold Adj at h
  rw [Nat.even_iff, Nat.even_iff]
  omega

/-! ## One day for each guest -/

/-- The run of `x` in a set of days: all days that can be reached from `x` within the set. -/
def run (T : Finset ℤ) (x : ℤ) : Finset ℤ := T.filter fun y => uIcc x y ⊆ T

lemma run_eq {T : Finset ℤ} {x y : ℤ} (h : y ∈ run T x) : run T y = run T x := by
  obtain ⟨_, hxy⟩ := mem_filter.mp h
  ext z
  refine and_congr_right' ⟨fun hz => ?_, fun hz => ?_⟩ |> fun e => by
    simpa only [run, mem_filter] using e
  · intro u hu
    by_cases k : u ∈ uIcc x y
    · exact hxy k
    · exact hz (by simp only [mem_uIcc] at *; omega)
  · intro u hu
    by_cases k : u ∈ uIcc x y
    · exact hxy k
    · exact hz (by simp only [mem_uIcc] at *; omega)

/-- A run consists of all days from its first day to its last day. -/
lemma run_interval {T : Finset ℤ} {x : ℤ} (hx : x ∈ T) : ∃ c d, c ≤ d ∧ run T x = Icc c d := by
  have ne : (run T x).Nonempty := ⟨x, mem_filter.mpr ⟨hx, by simpa using hx⟩⟩
  have hc := min'_mem _ ne
  have hd := max'_mem _ ne
  have le := min'_le _ _ hd
  refine ⟨_, _, le, Subset.antisymm (fun y hy => mem_Icc.mpr ⟨min'_le _ _ hy, le_max' _ _ hy⟩) ?_⟩
  intro z hz
  have all := (mem_filter.mp ((Finset.ext_iff.mp (run_eq hc) _).mpr hd)).2
  rw [uIcc_of_le le] at all
  have back : z ∈ run T ((run T x).min' ne) := by
    refine mem_filter.mpr ⟨all hz, ?_⟩
    rw [uIcc_of_le (mem_Icc.mp hz).1]
    exact (Icc_subset_Icc_right (mem_Icc.mp hz).2).trans all
  exact (Finset.ext_iff.mp (run_eq hc) z).mp back

/-- x.comb.pairs.days.solution. The guest `i` can come on the days from `a i` to `b i`. -/
theorem days {ι : Type*} [Fintype ι] (a b : ι → ℤ) (hab : ∀ i, a i ≤ b i) :
    (∃ f : ι → ℤ, Function.Injective f ∧ ∀ i, a i ≤ f i ∧ f i ≤ b i) ↔
      ∀ c d : ℤ, c ≤ d → ((univ.filter fun i => c ≤ a i ∧ b i ≤ d).card : ℤ) ≤ d - c + 1 := by
  classical
  have size {c d : ℤ} (h : c ≤ d) : ((Icc c d).card : ℤ) = d - c + 1 := by
    rw [Int.card_Icc]; omega
  constructor
  · -- Step 1
    rintro ⟨f, inj, hf⟩ c d hcd
    rw [← size hcd]
    refine Nat.cast_le.mpr (card_le_card_of_injOn f (fun i hi => ?_) inj.injOn)
    have := (mem_filter.mp hi).2
    have := hf i
    exact mem_coe.mpr (mem_Icc.mpr ⟨by omega, by omega⟩)
  · -- Step 2
    intro h
    let N := fun i => Icc (a i) (b i)
    have enough : Matchings.Hall.Enough N := by
      intro S
      set T := S.biUnion N with hT
      have sub {i} (hi : i ∈ S) : N i ⊆ T := subset_biUnion_of_mem N hi
      have start {i} (hi : i ∈ S) : a i ∈ T := sub hi (left_mem_Icc.mpr (hab i))
      -- the days of one guest lie in one run
      have one {i} (hi : i ∈ S) : N i ⊆ run T (a i) := fun y hy => by
        refine mem_filter.mpr ⟨sub hi hy, ?_⟩
        rw [uIcc_of_le (mem_Icc.mp hy).1]
        exact (Icc_subset_Icc_right (mem_Icc.mp hy).2).trans (sub hi)
      rw [card_eq_sum_card_fiberwise (f := fun i => run T (a i)) (t := T.image (run T))
          (fun i hi => mem_coe.mpr (mem_image_of_mem _ (start hi))),
        card_eq_sum_card_fiberwise (s := T) (f := run T) (t := T.image (run T))
          (fun x hx => mem_coe.mpr (mem_image_of_mem _ hx))]
      refine sum_le_sum fun r hr => ?_
      obtain ⟨x, hx, rfl⟩ := mem_image.mp hr
      have fibre : (T.filter fun y => run T y = run T x) = run T x := by
        ext y
        refine ⟨fun hy => ?_, fun hy => mem_filter.mpr ⟨(mem_filter.mp hy).1, run_eq hy⟩⟩
        obtain ⟨hy, e⟩ := mem_filter.mp hy
        rw [← e]
        exact mem_filter.mpr ⟨hy, by simpa using hy⟩
      rw [fibre]
      obtain ⟨c, d, hcd, e⟩ := run_interval hx
      have bound := h c d hcd
      rw [← size hcd, ← e] at bound
      refine (card_le_card fun i hi => ?_).trans (Nat.cast_le.mp bound)
      obtain ⟨hi, k⟩ := mem_filter.mp hi
      have inside := one hi
      rw [k, e] at inside
      exact mem_filter.mpr ⟨mem_univ _, (mem_Icc.mp (inside (left_mem_Icc.mpr (hab i)))).1,
        (mem_Icc.mp (inside (right_mem_Icc.mpr (hab i)))).2⟩
    obtain ⟨f, inj, mem⟩ := (Matchings.Hall.critical N).mpr enough
    exact ⟨f, inj, fun i => mem_Icc.mp (mem i)⟩

/-! ## Two cuttings, and three -/

/-- The sets `P i` divide the set of all elements of `X`. -/
def Divides {X I : Type*} (P : I → Finset X) : Prop :=
  (∀ i j, i ≠ j → Disjoint (P i) (P j)) ∧ ∀ x, ∃ i, x ∈ P i

/-- comb.pairs.equal-pieces.proof -/
theorem equalPieces {X : Type*} [Fintype X] [DecidableEq X] {n m : ℕ} (_ : 1 ≤ n) (_ : 1 ≤ m)
    (_ : Fintype.card X = n * m) (P Q : Fin n → Finset X) (hP : Divides P) (hQ : Divides Q)
    (cP : ∀ i, (P i).card = m) (cQ : ∀ j, (Q j).card = m) :
    ∃ S : Fin m → Finset X, Divides S ∧
      ∀ k, (∀ i, (S k ∩ P i).card = 1) ∧ ∀ j, (S k ∩ Q j).card = 1 := by
  classical
  -- Step 1. The element `x` is an edge from `p x` to `q x`.
  choose p hp using hP.2
  choose q hq using hQ.2
  have memP (x i) : x ∈ P i ↔ p x = i :=
    ⟨fun h => by_contra fun ne => disjoint_left.mp (hP.1 _ _ ne) (hp x) h, fun h => h ▸ hp x⟩
  have memQ (x j) : x ∈ Q j ↔ q x = j :=
    ⟨fun h => by_contra fun ne => disjoint_left.mp (hQ.1 _ _ ne) (hq x) h, fun h => h ▸ hq x⟩
  let w := fun i j => (univ.filter fun x => p x = i ∧ q x = j).card
  have row (i) : ∑ j, w i j = m := by
    rw [← cP i, card_eq_sum_card_fiberwise (f := q) (t := univ) (fun _ _ => by simp)]
    refine sum_congr rfl fun j _ => congrArg card ?_
    ext x; simp [memP]
  have col (j) : ∑ i, w i j = m := by
    rw [← cQ j, card_eq_sum_card_fiberwise (f := p) (t := univ) (fun _ _ => by simp)]
    refine sum_congr rfl fun i _ => congrArg card ?_
    ext x; simp [memQ, and_comm]
  -- Step 2. The edges are divided into `m` bijections.
  obtain ⟨F, hF⟩ := Matchings.Regular.decompose w row col
  have pairing (i j) : Nonempty ({x // p x = i ∧ q x = j} ≃ {k // F k i = j}) := by
    refine Fintype.card_eq.mp ?_
    rw [Fintype.card_subtype, Fintype.card_subtype, card_filter _ (univ : Finset (Fin m))]
    convert hF i j
  let e := fun i j => (pairing i j).some
  let c : X → Fin m := fun x => (e (p x) (q x) ⟨x, rfl, rfl⟩).1
  have edge (x) : F (c x) (p x) = q x := (e (p x) (q x) ⟨x, rfl, rfl⟩).2
  have cval (i j x) (h : p x = i ∧ q x = j) : c x = (e i j ⟨x, h⟩).1 := by
    obtain ⟨rfl, rfl⟩ := h; rfl
  -- the bijection `F k` contains exactly one element of each pair `i`, `F k i`
  have only (k i) : ∃ x, (c x = k ∧ p x = i ∧ q x = F k i) ∧ ∀ y, c y = k → p y = i → y = x := by
    let x := (e i (F k i)).symm ⟨k, rfl⟩
    refine ⟨x.1, ⟨?_, x.2⟩, fun y hy hi => ?_⟩
    · rw [cval _ _ _ x.2]; simp [x]
    · have hj : q y = F k i := by rw [← edge y, hy, hi]
      have : (⟨y, hi, hj⟩ : {x // p x = i ∧ q x = F k i}) = x := by
        apply (e i (F k i)).injective
        apply Subtype.ext
        rw [← cval _ _ _ ⟨hi, hj⟩, hy]
        simp [x]
      exact congrArg Subtype.val this
  refine ⟨fun k => univ.filter fun x => c x = k, ⟨fun k l ne => ?_, fun x => ⟨c x, by simp⟩⟩,
    fun k => ⟨fun i => ?_, fun j => ?_⟩⟩
  · exact disjoint_left.mpr fun x h h' => ne ((mem_filter.mp h).2.symm.trans (mem_filter.mp h').2)
  · obtain ⟨x, ⟨h1, h2, _⟩, u⟩ := only k i
    refine card_eq_one.mpr ⟨x, ?_⟩
    ext y
    simp only [mem_inter, mem_filter, mem_univ, true_and, memP, mem_singleton]
    exact ⟨fun h => u y h.1 h.2, by rintro rfl; exact ⟨h1, h2⟩⟩
  · obtain ⟨i, rfl⟩ := (F k).surjective j
    obtain ⟨x, ⟨h1, _, h3⟩, u⟩ := only k i
    refine card_eq_one.mpr ⟨x, ?_⟩
    ext y
    simp only [mem_inter, mem_filter, mem_univ, true_and, memQ, mem_singleton]
    refine ⟨fun h => u y h.1 ((F k).injective ?_), by rintro rfl; exact ⟨h1, h3⟩⟩
    rw [← h.1, edge, h.2, h.1]

abbrev Point := Fin 2 × Fin 2

/-- The three divisions of the four points: by `x`, by `y`, and by `x + y` even or odd. -/
def cutting : Fin 3 → Fin 2 → Finset Point :=
  ![fun i => univ.filter fun p => p.1 = i, fun i => univ.filter fun p => p.2 = i,
    fun i => univ.filter fun p => (p.1.val + p.2.val) % 2 = i.val]

/-- Two points that represent the first two divisions. -/
lemma two_choices : ∀ s : Finset Point, s.card = 2 → (∀ i, (s ∩ cutting 0 i).card = 1) →
    (∀ i, (s ∩ cutting 1 i).card = 1) → s = {(0, 0), (1, 1)} ∨ s = {(0, 1), (1, 0)} := by
  decide

lemma no_choice : ¬ ∃ s : Finset Point, s.card = 2 ∧ ∀ t i, (s ∩ cutting t i).card = 1 := by
  rintro ⟨s, two, h⟩
  have third := h 2 0
  rcases two_choices s two (h 0) (h 1) with rfl | rfl <;> exact absurd third (by decide)

/-- comb.pairs.false-three-cuttings.witness. The last part says that every group of pieces of one
division has enough elements. -/
theorem threeCuttings :
    (¬ ∀ (X : Type) [Fintype X] [DecidableEq X] (n m : ℕ), 1 ≤ n → 1 ≤ m →
      ∀ C : Fin 3 → Fin n → Finset X, (∀ t, Divides (C t)) → (∀ t i, (C t i).card = m) →
      ∃ s : Finset X, s.card = n ∧ ∀ t i, (s ∩ C t i).card = 1) ∧
    (∀ t, Divides (cutting t)) ∧ (∀ t i, (cutting t i).card = 2) ∧
    (∀ s : Finset Point, s.card = 2 → (∀ i, (s ∩ cutting 0 i).card = 1) →
      (∀ i, (s ∩ cutting 1 i).card = 1) →
      (s = {(0, 0), (1, 1)} ∧ s ⊆ cutting 2 0) ∨ (s = {(0, 1), (1, 0)} ∧ s ⊆ cutting 2 1)) ∧
    (¬ ∃ s : Finset Point, s.card = 2 ∧ ∀ t i, (s ∩ cutting t i).card = 1) ∧
    ∀ t, ∀ G : Finset (Fin 2), G.card ≤ (G.biUnion (cutting t)).card := by
  have div : ∀ t, Divides (cutting t) := by unfold Divides; decide
  have size : ∀ t i, (cutting t i).card = 2 := by decide
  refine ⟨fun h => no_choice (h _ 2 2 (by omega) (by omega) cutting div size), div, size, ?_,
    no_choice, by decide⟩
  intro s two h0 h1
  rcases two_choices s two h0 h1 with rfl | rfl
  · exact .inl ⟨rfl, by decide⟩
  · exact .inr ⟨rfl, by decide⟩

end Arche.Lessons.Next.N7Pairs.Hall
