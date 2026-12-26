import Arche.Lessons.GroupProofs.Order.ChainsAndFixedPoints
import Mathlib.Order.Extension.Linear
import Mathlib.Tactic

/-!
# When is every ranking a well-order?

A partial order is a well-quasi-order if and only if nothing descends for ever and there is no
infinite antichain, and if and only if each of its rankings is a well-order. Mathlib's theory of
well-quasi-orders is not used.
-/

namespace Arche.Lessons.Next.N8Order.AllRankings

variable {X : Type*}

/-- (a) In every infinite sequence `x` there are `i < j` with `x i ≤ x j`. -/
def WellQuasi (X : Type*) [PartialOrder X] : Prop :=
  ∀ x : ℕ → X, ∃ i j, i < j ∧ x i ≤ x j

/-- There is no infinite sequence `x 0 > x 1 > x 2 > ⋯`. -/
def NoDescent (X : Type*) [PartialOrder X] : Prop :=
  ¬ ∃ x : ℕ → X, ∀ i, x (i + 1) < x i

/-- There is no infinite antichain. -/
def NoInfiniteAntichain (X : Type*) [PartialOrder X] : Prop :=
  ¬ ∃ A : Set X, A.Infinite ∧ ∀ x ∈ A, ∀ y ∈ A, x ≤ y → x = y

/-- A ranking of a partially ordered set: a total order `r` that contains `≤`. Here `r x y` says
that `x` comes before `y` or is equal to it. -/
structure Ranking [PartialOrder X] (r : X → X → Prop) : Prop where
  antisymm : ∀ x y, r x y → r y x → x = y
  trans : ∀ x y z, r x y → r y z → r x z
  total : ∀ x y, r x y ∨ r y x
  contains : ∀ x y, x ≤ y → r x y

/-- The order `r` is a well-order: each non-empty subset has a first element. -/
def WellOrder (r : X → X → Prop) : Prop :=
  ∀ S : Set X, S.Nonempty → ∃ m ∈ S, ∀ y ∈ S, r m y

/-- Every partially ordered set has a ranking. This is `set.order.rankings`, which the proof cites;
here it is Mathlib's theorem. -/
theorem exists_ranking (X : Type*) [PartialOrder X] : ∃ r : X → X → Prop, Ranking r := by
  obtain ⟨r, hr, h⟩ := extend_partialOrder ((· ≤ ·) : X → X → Prop)
  exact ⟨r, fun _ _ => hr.antisymm _ _, fun _ _ _ => hr.trans _ _ _, hr.total, h⟩

/-- A ranking in which each term of a sequence comes strictly before the term in front of it is
no well-order. -/
theorem not_wellOrder [PartialOrder X] {r : X → X → Prop} (hr : Ranking r) {x : ℕ → X}
    (hx : ∀ i, r (x (i + 1)) (x i) ∧ x (i + 1) ≠ x i) : ¬ WellOrder r := by
  intro h
  obtain ⟨_, ⟨k, rfl⟩, hk⟩ := h (Set.range x) ⟨x 0, 0, rfl⟩
  exact (hx k).2 (hr.antisymm _ _ (hx k).1 (hk _ ⟨k + 1, rfl⟩))

variable [PartialOrder X]

/-- Step 1: from (a) follows (b). -/
theorem step1 (h : WellQuasi X) : NoDescent X ∧ NoInfiniteAntichain X := by
  constructor
  · rintro ⟨x, hx⟩
    obtain ⟨i, j, hij, hle⟩ := h x
    exact absurd (strictAnti_nat_of_succ_lt hx hij) hle.not_gt
  · rintro ⟨A, hA, hanti⟩
    -- an infinite antichain contains a sequence of different members
    let e := hA.natEmbedding A
    obtain ⟨i, j, hij, hle⟩ := h fun n => e n
    exact hij.ne (e.injective (Subtype.ext (hanti _ (e i).2 _ (e j).2 hle)))

/-- Step 2: from (b) follows (a). -/
theorem step2 (hd : NoDescent X) (ha : NoInfiniteAntichain X) : WellQuasi X := by
  classical
  intro x
  -- the minimal elements of the set `M` of the terms form an antichain, so they are finitely many
  let M : Set X := Set.range x
  let F : Set X := {m | m ∈ M ∧ ∀ y ∈ M, y ≤ m → y = m}
  have hF : F.Finite := by
    by_contra hinf
    exact ha ⟨F, hinf, fun a hA b hb hab => hb.2 a hA.1 hab⟩
  -- each term has a minimal element of `M` below it or equal to it
  have hmin : GroupProofs.Order.ChainsAndFixedPoints.MinimalCondition X :=
    (GroupProofs.Order.ChainsAndFixedPoints.chain_conditions X).2.mp hd
  have cover : ∀ t ∈ M, ∃ m ∈ F, m ≤ t := by
    intro t ht
    obtain ⟨m, ⟨hmM, hmt⟩, hm⟩ : ∃ m ∈ {y | y ∈ M ∧ y ≤ t}, ¬ ∃ y ∈ {y | y ∈ M ∧ y ≤ t}, y < m :=
      hmin {y | y ∈ M ∧ y ≤ t} ⟨t, ht, le_rfl⟩
    exact ⟨m, ⟨hmM, fun y hy hym => hym.eq_of_not_lt fun h => hm ⟨y, ⟨hy, hym.trans hmt⟩, h⟩⟩, hmt⟩
  -- a place for each minimal element, and `j` larger than all these places
  have hplace : ∀ m : X, ∃ i, m ∈ F → x i = m := fun m => by
    by_cases hm : m ∈ F
    · obtain ⟨i, hi⟩ := hm.1
      exact ⟨i, fun _ => hi⟩
    · exact ⟨0, fun h => absurd h hm⟩
  choose place hplace using hplace
  obtain ⟨b, hb⟩ := (hF.image place).bddAbove
  obtain ⟨m, hm, hle⟩ := cover (x (b + 1)) ⟨_, rfl⟩
  exact ⟨place m, b + 1, Nat.lt_succ_of_le (hb ⟨m, hm, rfl⟩), by rwa [hplace m hm]⟩

/-- Step 3: from (a) follows (c). -/
theorem step3 (h : WellQuasi X) (r : X → X → Prop) (hr : Ranking r) : WellOrder r := by
  by_contra hw
  simp only [WellOrder, not_forall] at hw
  obtain ⟨S, ⟨s, hs⟩, hno⟩ := hw
  -- every element of `S` has another one before it
  have hnext : ∀ t : S, ∃ u : S, r u t ∧ (u : X) ≠ t := by
    intro t
    by_contra hcon
    refine hno ⟨t, t.2, fun y hy => ?_⟩
    rcases hr.total t y with h1 | h1
    · exact h1
    · by_cases hy' : y = t
      · exact hy' ▸ h1
      · exact absurd ⟨⟨y, hy⟩, h1, hy'⟩ hcon
  choose next hnext using hnext
  let x : ℕ → S := fun n => next^[n] ⟨s, hs⟩
  have hx : ∀ n, r (x (n + 1)) (x n) ∧ (x (n + 1) : X) ≠ x n := by
    intro n
    have : x (n + 1) = next (x n) := Function.iterate_succ_apply' _ _ _
    rw [this]
    exact hnext _
  -- so later terms come strictly before earlier ones
  have hlt : ∀ i k, r (x (i + k + 1)) (x i) ∧ (x (i + k + 1) : X) ≠ x i := by
    intro i k
    induction k with
    | zero => exact hx i
    | succ k ih =>
      have h1 := hx (i + k + 1)
      refine ⟨hr.trans _ _ _ h1.1 ih.1, fun he => h1.2 (hr.antisymm _ _ h1.1 ?_)⟩
      have : (x (i + (k + 1) + 1) : X) = x i := he
      rw [show i + k + 1 + 1 = i + (k + 1) + 1 by ring, this]
      exact ih.1
  obtain ⟨i, j, hij, hle⟩ := h fun n => x n
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_lt hij
  exact (hlt i k).2 (hr.antisymm _ _ (hlt i k).1 (hr.contains _ _ hle))

/-- `r` is a ranking of the subset `S`; nothing is said about elements outside `S`. -/
structure RankingOn (S : Set X) (r : X → X → Prop) : Prop where
  antisymm : ∀ x ∈ S, ∀ y ∈ S, r x y → r y x → x = y
  trans : ∀ x ∈ S, ∀ y ∈ S, ∀ z ∈ S, r x y → r y z → r x z
  total : ∀ x ∈ S, ∀ y ∈ S, r x y ∨ r y x
  contains : ∀ x ∈ S, ∀ y ∈ S, x ≤ y → r x y

/-- Every subset has a ranking, by `set.order.rankings`. -/
theorem exists_rankingOn (S : Set X) : ∃ r, RankingOn S r := by
  obtain ⟨r, hr⟩ := exists_ranking S
  refine ⟨fun x y => ∃ (hx : x ∈ S) (hy : y ∈ S), r ⟨x, hx⟩ ⟨y, hy⟩, ?_, ?_, ?_, ?_⟩
  · rintro x _ y _ ⟨_, _, h⟩ ⟨_, _, h'⟩
    exact congrArg Subtype.val (hr.antisymm _ _ h h')
  · rintro x _ y _ z _ ⟨hx, _, h⟩ ⟨_, hz, h'⟩
    exact ⟨hx, hz, hr.trans _ _ _ h h'⟩
  · intro x hx y hy
    exact (hr.total ⟨x, hx⟩ ⟨y, hy⟩).imp (fun h => ⟨hx, hy, h⟩) fun h => ⟨hy, hx, h⟩
  · exact fun x hx y hy h => ⟨hx, hy, hr.contains ⟨x, hx⟩ ⟨y, hy⟩ h⟩

/-- Blocks one after another: `b x` is the number of the block of `x`, and `R k` is the order in the
block number `k`. -/
def InBlocks (b : X → ℕ) (R : ℕ → X → X → Prop) (x y : X) : Prop :=
  b x < b y ∨ b x = b y ∧ R (b x) x y

/-- If each block is ranked, and `x ≤ y` never leads to an earlier block, then the blocks one after
another are a ranking. -/
theorem inBlocks_ranking {b : X → ℕ} {R : ℕ → X → X → Prop}
    (hR : ∀ k, RankingOn {x | b x = k} (R k)) (hb : ∀ x y, x ≤ y → b x ≤ b y) :
    Ranking (InBlocks b R) where
  antisymm := by
    rintro x y (h | ⟨e, h⟩) (h' | ⟨e', h'⟩)
    · omega
    · omega
    · omega
    · exact (hR (b x)).antisymm x rfl y e.symm h (e' ▸ h')
  trans := by
    rintro x y z (h | ⟨e, h⟩) (h' | ⟨e', h'⟩)
    · exact Or.inl (h.trans h')
    · exact Or.inl (e' ▸ h)
    · exact Or.inl (e ▸ h')
    · exact Or.inr ⟨e.trans e', (hR (b x)).trans x rfl y e.symm z (e.trans e').symm h (e ▸ h')⟩
  total := by
    intro x y
    rcases lt_trichotomy (b x) (b y) with h | h | h
    · exact Or.inl (Or.inl h)
    · exact ((hR (b x)).total x rfl y h.symm).imp (fun h' => Or.inr ⟨h, h'⟩)
        fun h' => Or.inr ⟨h.symm, h ▸ h'⟩
    · exact Or.inr (Or.inl h)
  contains := fun x y h => (hb x y h).lt_or_eq.imp_right fun e =>
    ⟨e, (hR (b x)).contains x rfl y e.symm h⟩

open Classical in
/-- The three blocks for the sequence `a`: `0` for the set `L` of all `x` that are smaller than some
`a i`, `1` for the set `A` of all `a i`, and `2` for the set `U` of all other elements. -/
noncomputable def block (a : ℕ → X) (x : X) : ℕ :=
  if ∃ i, x < a i then 0 else if ∃ i, x = a i then 1 else 2

/-- The antichain backwards: `…, a 2, a 1, a 0`. -/
def Backwards (a : ℕ → X) (x y : X) : Prop := ∃ i j, j ≤ i ∧ x = a i ∧ y = a j

section
variable {a : ℕ → X} (ha : ∀ i j, a i ≤ a j → i = j)
include ha

/-- No element of `A` lies in `L`, because `A` is an antichain. -/
theorem block_member (i : ℕ) : block a (a i) = 1 := by
  have h : ¬ ∃ j, a i < a j := fun ⟨j, hj⟩ => hj.ne (congrArg a (ha i j hj.le))
  rw [block, ite_eq_right h, ite_eq_left ⟨i, rfl⟩]

/-- The antichain backwards is a ranking of `A`. -/
theorem backwards_rankingOn : RankingOn {x | block a x = 1} (Backwards a) := by
  have hmem : ∀ x, block a x = 1 → ∃ i, x = a i := by
    intro x hx
    unfold block at hx
    split_ifs at hx with _ h
    · exact h
    · omega
  refine ⟨?_, ?_, ?_, ?_⟩
  · rintro _ - _ - ⟨i, j, hij, rfl, rfl⟩ ⟨k, l, hkl, e, e'⟩
    have := ha _ _ e.le
    have := ha _ _ e'.le
    exact congrArg a (by omega)
  · rintro _ - _ - _ - ⟨i, j, hij, rfl, rfl⟩ ⟨k, l, hkl, e, rfl⟩
    have := ha _ _ e.le
    exact ⟨i, l, by omega, rfl, rfl⟩
  · intro x hx y hy
    obtain ⟨i, rfl⟩ := hmem x hx
    obtain ⟨j, rfl⟩ := hmem y hy
    exact (le_total j i).imp (fun h => ⟨i, j, h, rfl, rfl⟩) fun h => ⟨j, i, h, rfl, rfl⟩
  · intro x hx y hy h
    obtain ⟨i, rfl⟩ := hmem x hx
    obtain ⟨j, rfl⟩ := hmem y hy
    exact ⟨i, j, (ha i j h).ge, rfl, rfl⟩

omit ha in
/-- If `x < y` and `y` lies in `L` or in `A`, then `x` lies in `L`; if `y` lies in `U`, then `x`
lies in an earlier block or in `U`. -/
theorem block_mono (x y : X) (h : x ≤ y) : block a x ≤ block a y := by
  rcases h.eq_or_lt with rfl | h
  · exact le_rfl
  by_cases hy : ∃ i, y ≤ a i
  · obtain ⟨i, hi⟩ := hy
    have hx : block a x = 0 := ite_eq_left ⟨i, h.trans_le hi⟩
    omega
  · have hU : block a y = 2 := by
      rw [block, ite_eq_right fun ⟨i, hi⟩ => hy ⟨i, hi.le⟩, ite_eq_right fun ⟨i, hi⟩ => hy ⟨i, hi.le⟩]
    rw [hU]
    unfold block
    split_ifs <;> omega

/-- `L` first, then the antichain backwards, then `U`: a ranking that is no well-order. -/
theorem three_blocks : ∃ r : X → X → Prop, Ranking r ∧ ¬ WellOrder r := by
  choose r hr using fun k => exists_rankingOn {x | block a x = k}
  let R : ℕ → X → X → Prop := fun k => if k = 1 then Backwards a else r k
  have hR : ∀ k, RankingOn {x | block a x = k} (R k) := by
    intro k
    by_cases hk : k = 1
    · subst hk
      exact backwards_rankingOn ha
    · rw [show R k = r k from ite_eq_right hk]
      exact hr k
  have hrank := inBlocks_ranking hR (block_mono (a := a))
  -- the set `A` has no first element
  refine ⟨_, hrank, not_wellOrder hrank (x := a) fun i => ⟨Or.inr ⟨?_, ?_⟩, fun he => ?_⟩⟩
  · rw [block_member ha, block_member ha]
  · rw [block_member ha]
    exact ⟨i + 1, i, i.le_succ, rfl, rfl⟩
  · exact absurd (ha _ _ he.le) (by omega)

end

/-- Step 4: from (c) follows (b). -/
theorem step4 (h : ∀ r : X → X → Prop, Ranking r → WellOrder r) :
    NoDescent X ∧ NoInfiniteAntichain X := by
  constructor
  · rintro ⟨x, hx⟩
    obtain ⟨r, hr⟩ := exists_ranking X
    exact not_wellOrder hr (fun i => ⟨hr.contains _ _ (hx i).le, (hx i).ne⟩) (h r hr)
  · rintro ⟨A, hA, hanti⟩
    let e := hA.natEmbedding A
    obtain ⟨r, hr, hw⟩ := three_blocks (a := fun n => (e n : X)) fun i j hij =>
      e.injective (Subtype.ext (hanti _ (e i).2 _ (e j).2 hij))
    exact hw (h r hr)

/-- **set.order.wqo-rankings.proof**: for a partial order on `X` the following are equivalent:
(a) it is a well-quasi-order; (b) there is no infinite descending sequence and no infinite
antichain; (c) every ranking of it is a well-order. -/
theorem wqo_rankings (X : Type*) [PartialOrder X] :
    (WellQuasi X ↔ NoDescent X ∧ NoInfiniteAntichain X) ∧
    (WellQuasi X ↔ ∀ r : X → X → Prop, Ranking r → WellOrder r) :=
  ⟨⟨step1, fun h => step2 h.1 h.2⟩, ⟨step3, fun h => step2 (step4 h).1 (step4 h).2⟩⟩

end Arche.Lessons.Next.N8Order.AllRankings
