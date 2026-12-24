import Arche.Lessons.HyperbolicGroups.Boundary
import Mathlib.GroupTheory.FreeGroup.Reduce
import Mathlib.SetTheory.Cardinal.Basic

/-! `grp.hyperbolic.free`: free groups are hyperbolic, and their boundary consists of the
infinite reduced words. -/

namespace Arche.Lessons.HyperbolicGroups.Free

open Arche.Lessons.HyperbolicGroups Boundary FreeGroup

variable {α : Type*}

/-- The basis of the free group as a generating family. -/
def basis (α : Type*) : Group.Generators (FreeGroup α) α :=
  ⟨FreeGroup.of, by rw [FreeGroup.closure_range_of]⟩

lemma value (w : List (α × Bool)) : (basis α).wordProd w = FreeGroup.mk w := by
  induction w with
  | nil => simp [one_eq_mk]
  | cons a w ih =>
    obtain ⟨a, b⟩ := a
    rw [Group.Generators.wordProd_cons, ih, ← List.singleton_append, ← mul_mk]
    cases b <;> simp [basis, FreeGroup.of, inv_mk, invRev]

variable [DecidableEq α]

/-- `|x|` is the number of the letters of the reduced word. -/
lemma length_eq (x : FreeGroup α) : (basis α).wordLength x = x.toWord.length := by
  apply le_antisymm
  · have := (basis α).wordLength_wordProd_le x.toWord
    rwa [value, mk_toWord] at this
  · obtain ⟨w, hw, rfl⟩ := (basis α).exists_isGeodesic x
    rw [hw.eq, value]
    exact norm_mk_le

/-- The length of the longest common beginning of two words. -/
def common : List (α × Bool) → List (α × Bool) → ℕ
  | a :: x, b :: y => if a = b then common x y + 1 else 0
  | _, _ => 0

/-- Two words have a common beginning of length `m` iff they agree in the first `m` letters. -/
lemma le_common {x y : List (α × Bool)} {m : ℕ} :
    m ≤ common x y ↔ ∀ k < m, ∃ a, x[k]? = some a ∧ y[k]? = some a := by
  induction x generalizing y m with
  | nil =>
    rw [show common [] y = 0 by unfold common; rfl]
    constructor
    · intro h k hk; omega
    · intro h
      by_contra hm
      simpa using h 0 (by omega)
  | cons a x ih =>
    cases y with
    | nil =>
      rw [show common (a :: x) [] = 0 by unfold common; rfl]
      constructor
      · intro h k hk; omega
      · intro h
        by_contra hm
        simpa using h 0 (by omega)
    | cons b y =>
      cases m with
      | zero => simp
      | succ m =>
        rw [common]
        split
        · next e =>
          subst e
          rw [Nat.succ_le_succ_iff, ih]
          constructor
          · rintro h (_ | k) hk
            · exact ⟨a, by simp, by simp⟩
            · simpa using h k (by omega)
          · intro h k hk
            simpa using h (k + 1) (by omega)
        · next ne =>
          constructor
          · intro h; omega
          · intro h
            obtain ⟨c, h1, h2⟩ := h 0 (by omega)
            simp only [List.getElem?_cons_zero, Option.some.injEq] at h1 h2
            exact (ne (h1.trans h2.symm)).elim

lemma common_le_left (x y : List (α × Bool)) : common x y ≤ x.length := by
  by_contra h
  obtain ⟨a, h1, _⟩ := le_common.mp le_rfl _ (not_le.mp h)
  simp at h1

/-- `c(x,y)` is the greatest number of first letters in which both words agree. -/
lemma common_spec (x y : List (α × Bool)) : IsGreatest
    {m | m ≤ x.length ∧ m ≤ y.length ∧ x.take m = y.take m} (common x y) := by
  have key (m : ℕ) : m ≤ common x y ↔ m ≤ x.length ∧ m ≤ y.length ∧ x.take m = y.take m := by
    rw [le_common]
    constructor
    · intro h
      refine ⟨?_, ?_, ?_⟩
      · by_contra c
        obtain ⟨a, h1, _⟩ := h _ (not_le.mp c)
        simp at h1
      · by_contra c
        obtain ⟨a, _, h1⟩ := h _ (not_le.mp c)
        simp at h1
      · apply List.ext_getElem?
        intro k
        rw [List.getElem?_take, List.getElem?_take]
        split
        · next hk => obtain ⟨a, h1, h2⟩ := h k hk; rw [h1, h2]
        · rfl
    · rintro ⟨h1, h2, h3⟩ k hk
      refine ⟨x[k]'(by omega), by simp, ?_⟩
      have := congrArg (·[k]?) h3
      simp only [List.getElem?_take, hk, ite_true] at this
      rw [← this]
      simp
  exact ⟨(key _).mp le_rfl, fun m hm => (key m).mpr hm⟩

/-- If `x` and `z` agree in the first `m` letters, and `z` and `y` too, then so do `x` and
`y`. -/
lemma common_min (x y z : List (α × Bool)) : min (common x z) (common z y) ≤ common x y := by
  rw [le_common]
  intro k hk
  obtain ⟨a, h1, h2⟩ := le_common.mp le_rfl k (lt_of_lt_of_le hk (min_le_left _ _))
  obtain ⟨b, h3, h4⟩ := le_common.mp le_rfl k (lt_of_lt_of_le hk (min_le_right _ _))
  obtain rfl : a = b := Option.some_injective _ (h2.symm.trans h3)
  exact ⟨a, h1, h4⟩

lemma reduced_inv {x : List (α × Bool)} (h : IsReduced x) : IsReduced (invRev x) := by
  have := isReduced_toWord (x := (FreeGroup.mk x)⁻¹)
  rwa [toWord_inv, toWord_mk, h.reduce_eq] at this

/-- Step 1: remove the longest common beginning; what remains of `x⁻¹y` is reduced. -/
lemma quotient_length : ∀ {x y : List (α × Bool)}, IsReduced x → IsReduced y →
    (FreeGroup.mk (invRev x ++ y)).toWord.length + 2 * common x y = x.length + y.length := by
  intro x
  induction x with
  | nil =>
    intro y _ hy
    rw [show common [] y = 0 by unfold common; rfl]
    simp [toWord_mk, hy.reduce_eq]
  | cons a x ih =>
    intro y hx hy
    cases y with
    | nil =>
      rw [show common (a :: x) [] = 0 by unfold common; rfl, List.append_nil, toWord_mk,
        (reduced_inv hx).reduce_eq, invRev_length]
      simp
    | cons b y =>
      rw [common]
      split
      · next e =>
        subst e
        have e : FreeGroup.mk (invRev (a :: x) ++ a :: y) = FreeGroup.mk (invRev x ++ y) := by
          rw [invRev_cons, List.append_assoc, ← mul_mk, ← mul_mk, ← mul_mk,
            show a :: y = [a] ++ y from rfl, ← mul_mk, ← mul_assoc (FreeGroup.mk (invRev [a])),
            ← inv_mk (L := [a]), inv_mul_cancel, one_mul]
        have := ih (hx.infix (List.suffix_cons a x).isInfix)
          (hy.infix (List.suffix_cons a y).isInfix)
        rw [e]
        simp only [List.length_cons]
        omega
      · next ne =>
        have r : IsReduced (invRev (a :: x) ++ b :: y) := by
          rw [FreeGroup.IsReduced, List.isChain_append]
          refine ⟨reduced_inv hx, hy, ?_⟩
          intro c hc d hd
          rw [invRev_cons] at hc
          simp only [invRev, List.map_cons, List.map_nil, List.reverse_cons, List.reverse_nil,
            List.nil_append, List.getLast?_append, List.getLast?_singleton, Option.some_or,
            Option.mem_some_iff] at hc
          simp only [List.head?_cons, Option.mem_some_iff] at hd
          subst hc hd
          intro h
          obtain ⟨a1, a2⟩ := a
          obtain ⟨b1, b2⟩ := b
          simp only at h ⊢
          subst h
          cases a2 <;> cases b2 <;> simp_all
        rw [toWord_mk, r.reduce_eq]
        simp

/-- `c(x,y)` for elements of the free group. -/
def c (x y : FreeGroup α) : ℕ := common x.toWord y.toWord

/-- Step 1: `(x|y)_e = c(x,y)`. -/
theorem product (x y : FreeGroup α) :
    gp (X := WordSpace (basis α)) x y (1 : FreeGroup α) = c x y := by
  have q := quotient_length (isReduced_toWord (x := x)) (isReduced_toWord (x := y))
  rw [← mul_mk, ← inv_mk, mk_toWord, mk_toWord, ← length_eq, ← length_eq, ← length_eq] at q
  have q : ((basis α).wordLength (x⁻¹ * y) : ℝ) + 2 * c x y =
    (basis α).wordLength x + (basis α).wordLength y := by exact_mod_cast q
  have one (x : FreeGroup α) : (basis α).wordLength (x⁻¹ * 1) = (basis α).wordLength x := by
    rw [mul_one, Group.Generators.wordLength_inv]
  change (((basis α).wordLength (x⁻¹ * 1) : ℝ) + (basis α).wordLength (y⁻¹ * 1) -
    (basis α).wordLength (x⁻¹ * y)) / 2 = _
  rw [one, one]
  linarith

/-- Step 1: the free group is `0`-hyperbolic. -/
theorem zero_hyperbolic : Hyp (WordSpace (basis α)) 0 := by
  refine ⟨le_rfl, fun x y z w => ?_⟩
  -- Multiply all points by `w⁻¹` from the left.
  have move (a b : WordSpace (basis α)) : gp a b w = gp (w⁻¹ * a) (w⁻¹ * b) 1 := by
    unfold gp
    rw [← dist_mul (basis α) w⁻¹ a w, ← dist_mul (basis α) w⁻¹ b w,
      ← dist_mul (basis α) w⁻¹ a b, inv_mul_cancel]
  rw [move, move, move, sub_zero]
  have p (a b : WordSpace (basis α)) :
      gp a b (1 : WordSpace (basis α)) = common (toWord a) (toWord b) := product a b
  rw [p, p, p]
  exact_mod_cast common_min _ _ _

/-- The infinite reduced words `s 0, s 1, …`. -/
def Infinite (α : Type*) : Type _ := {s : ℕ → α × Bool // ∀ i, s (i + 1) ≠ ((s i).1, !(s i).2)}

/-- The beginning `x_i` with `i` letters. -/
def start (s : ℕ → α × Bool) (i : ℕ) : FreeGroup α := FreeGroup.mk ((List.range i).map s)

lemma start_word (s : Infinite α) (i : ℕ) : (start s.1 i).toWord = (List.range i).map s.1 := by
  rw [start, toWord_mk]
  apply IsReduced.reduce_eq
  rw [FreeGroup.IsReduced, List.isChain_iff_getElem]
  intro k hk
  simp only [List.getElem_map, List.getElem_range]
  intro e
  by_contra ne
  refine s.2 k (Prod.ext e.symm ?_)
  cases h : (s.1 k).2 <;> cases h' : (s.1 (k + 1)).2 <;> simp_all

lemma start_letter (s : Infinite α) {i k : ℕ} (h : k < i) :
    (start s.1 i).toWord[k]? = some (s.1 k) := by
  rw [start_word]
  simp [h]

/-- Step 2: the beginnings converge to infinity. -/
lemma start_toInfinity (s : Infinite α) :
    ToInfinity (X := WordSpace (basis α)) (1 : FreeGroup α) (start s.1) := by
  intro r
  refine ⟨⌈r⌉₊, fun i hi j hj => ?_⟩
  have : ⌈r⌉₊ ≤ c (start s.1 i) (start s.1 j) := le_common.mpr fun k hk =>
    ⟨_, start_letter s (by omega), start_letter s (by omega)⟩
  exact (Nat.le_ceil r).trans ((Nat.cast_le.mpr this).trans (product _ _).ge)

/-- The class of the beginnings of an infinite reduced word. -/
noncomputable def end_ {δ : ℝ} (h : Hyp (WordSpace (basis α)) δ) (s : Infinite α) :
    Bdry h (1 : FreeGroup α) := point h _ (start s.1) (start_toInfinity s)

/-- Step 2: this is a bijection. -/
theorem end_bijective {δ : ℝ} (h : Hyp (WordSpace (basis α)) δ) :
    Function.Bijective (end_ h) := by
  constructor
  · intro s t e
    have e := (point_eq h _ _ _).mp e
    refine Subtype.ext (funext fun m => ?_)
    obtain ⟨n, hn⟩ := e ((m + 1 : ℕ) : ℝ)
    have a : m + 1 ≤ c (start s.1 (max n (m + 1))) (start t.1 (max n (m + 1))) :=
      Nat.cast_le (α := ℝ).mp ((hn _ (le_max_left _ _)).trans (product _ _).le)
    obtain ⟨b, h1, h2⟩ := le_common.mp a m (by omega)
    rw [start_letter s (by omega)] at h1
    rw [start_letter t (by omega)] at h2
    exact Option.some_injective _ (h1.trans h2.symm)
  · intro p
    obtain ⟨z, hz, rfl⟩ := point_surj h _ p
    -- From `n m` on, all `z i` agree in the first `m` letters.
    have conv (m : ℕ) : ∃ n, ∀ i ≥ n, ∀ j ≥ n, m ≤ c (z i) (z j) := by
      obtain ⟨n, hn⟩ := hz m
      exact ⟨n, fun i hi j hj =>
        Nat.cast_le (α := ℝ).mp ((hn i hi j hj).trans (product _ _).le)⟩
    choose n hn using conv
    have letter (k : ℕ) : ∃ a, ∀ i ≥ n (k + 1), (toWord (z i))[k]? = some a := by
      obtain ⟨a, ha, _⟩ := le_common.mp (hn (k + 1) _ le_rfl _ le_rfl) k (by omega)
      refine ⟨a, fun i hi => ?_⟩
      obtain ⟨b, h1, h2⟩ := le_common.mp (hn (k + 1) _ le_rfl i hi) k (by omega)
      rw [h2, ← h1, ha]
    choose s hs using letter
    have red (k : ℕ) : s (k + 1) ≠ ((s k).1, !(s k).2) := by
      have a := hs k (max (n (k + 1)) (n (k + 1 + 1))) (le_max_left _ _)
      have b := hs (k + 1) (max (n (k + 1)) (n (k + 1 + 1))) (le_max_right _ _)
      obtain ⟨ha, ea⟩ := List.getElem?_eq_some_iff.mp a
      obtain ⟨hb, eb⟩ := List.getElem?_eq_some_iff.mp b
      have r := List.isChain_iff_getElem.mp (isReduced_toWord (x := z _)) k hb
      rw [ea, eb] at r
      intro e
      rw [e] at r
      simpa using r rfl
    refine ⟨⟨s, red⟩, (point_eq h _ _ _).mpr fun r => ?_⟩
    let N := (Finset.range ⌈r⌉₊).sup fun k => n (k + 1)
    refine ⟨max N ⌈r⌉₊, fun i hi => ?_⟩
    have : ⌈r⌉₊ ≤ c (start s i) (z i) := le_common.mpr fun k hk =>
      ⟨s k, start_letter ⟨s, red⟩ (by omega), hs k i
        ((Finset.le_sup (f := fun k => n (k + 1)) (Finset.mem_range.mpr hk)).trans
          ((le_max_left _ _).trans hi))⟩
    exact (Nat.le_ceil r).trans ((Nat.cast_le.mpr this).trans (product _ _).ge)

omit [DecidableEq α] in
/-- Step 3: no letters. -/
lemma words_empty [IsEmpty α] : IsEmpty (Infinite α) := ⟨fun s => isEmptyElim (s.1 0).1⟩

omit [DecidableEq α] in
/-- Step 3: with one letter `s` there are the words `s,s,…` and `s⁻¹,s⁻¹,…`. -/
lemma words_two [Unique α] : Nat.card (Infinite α) = 2 := by
  have b : Function.Bijective fun s : Infinite α => (s.1 0).2 := by
    constructor
    · intro s t e
      have const (s : Infinite α) (i : ℕ) : s.1 i = (default, (s.1 0).2) := by
        induction i with
        | zero => exact Prod.ext (Subsingleton.elim _ _) rfl
        | succ i ih =>
          refine Prod.ext (Subsingleton.elim _ _) ?_
          have := s.2 i
          rw [ih] at this
          by_contra ne
          refine this (Prod.ext (Subsingleton.elim _ _) ?_)
          cases h : (s.1 (i + 1)).2 <;> cases h' : (s.1 0).2 <;> simp_all
      refine Subtype.ext (funext fun i => ?_)
      rw [const s, const t]
      exact congrArg _ e
    · exact fun b => ⟨⟨fun _ => (default, b), fun i h => by simp at h⟩, rfl⟩
  rw [Nat.card_eq_of_bijective _ b]
  simp

omit [DecidableEq α] in
/-- Step 3: all sequences of two letters `s` and `t` are infinite reduced words. -/
lemma words_many [Nontrivial α] : Uncountable (Infinite α) := by
  obtain ⟨s, t, ne⟩ := exists_pair_ne α
  let f : (ℕ → Bool) → Infinite α := fun b =>
    ⟨fun i => (cond (b i) s t, true), fun i h => by simp at h⟩
  have inj : Function.Injective f := by
    intro b d e
    funext i
    have := congrArg Prod.fst (congrFun (congrArg Subtype.val e) i)
    change cond (b i) s t = cond (d i) s t at this
    cases h : b i <;> cases h' : d i <;> simp_all [ne.symm]
  have : Uncountable (ℕ → Bool) := by
    rw [← not_countable_iff]
    intro h
    obtain ⟨g, hg⟩ := exists_surjective_nat (ℕ → Bool)
    obtain ⟨n, hn⟩ := hg fun i => !(g i i)
    have := congrFun hn n
    simp at this
  exact inj.uncountable

/-- A free group with a finite basis is a hyperbolic group. -/
theorem hypGroup (α : Type*) [Finite α] : HypGroup (FreeGroup α) := by
  classical
  exact .of (basis α) zero_hyperbolic

/-- grp.hyperbolic.free.proof -/
theorem free (α : Type*) [Finite α] [DecidableEq α] :
    (∀ x y : FreeGroup α, IsGreatest {m | m ≤ x.toWord.length ∧ m ≤ y.toWord.length ∧
      x.toWord.take m = y.toWord.take m} (c x y)) ∧
    (∀ x y : FreeGroup α, gp (X := WordSpace (basis α)) x y (1 : FreeGroup α) = c x y) ∧
    Hyp (WordSpace (basis α)) 0 ∧
    ∀ {δ : ℝ} (h : Hyp (WordSpace (basis α)) δ),
      (∃ f : Infinite α → Bdry h (1 : FreeGroup α), Function.Bijective f ∧
        ∀ s, ∃ hs, f s = point h (1 : FreeGroup α) (start s.1) hs) ∧
      (IsEmpty α → IsEmpty (Bdry h (1 : FreeGroup α))) ∧
      (Nat.card α = 1 → Nat.card (Bdry h (1 : FreeGroup α)) = 2) ∧
      (2 ≤ Nat.card α → Uncountable (Bdry h (1 : FreeGroup α))) := by
  refine ⟨fun x y => common_spec _ _, product, zero_hyperbolic, fun {δ} h => ?_⟩
  have b := end_bijective h
  refine ⟨⟨end_ h, b, fun s => ⟨_, rfl⟩⟩, fun _ => ?_, fun one => ?_, fun two => ?_⟩
  · have := words_empty (α := α)
    exact (Equiv.ofBijective _ b).symm.isEmpty
  · obtain ⟨_, ⟨a⟩⟩ := Nat.card_eq_one_iff_unique.mp one
    let _ : Unique α := @Unique.mk' α ⟨a⟩ _
    rw [← Nat.card_eq_of_bijective _ b, words_two]
  · have : Nontrivial α := Finite.one_lt_card_iff_nontrivial.mp two
    have := words_many (α := α)
    exact b.1.uncountable

end Arche.Lessons.HyperbolicGroups.Free

