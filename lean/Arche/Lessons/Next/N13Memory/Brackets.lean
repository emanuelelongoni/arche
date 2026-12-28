import Mathlib.Computability.ContextFreeGrammar
import Mathlib.Computability.MyhillNerode
import Mathlib.Tactic

/-! Balanced words of brackets: the grammar `S → aSbS`, `S → ε`, and why the language is not
regular. -/
namespace Arche.Lessons.Next.N13Memory.Brackets

/-- The two brackets, `a` for an opening and `b` for a closing one. -/
inductive Br
  | a | b
  deriving DecidableEq, Fintype

open Br

/-- The number of letters `a` minus the number of letters `b`. -/
def height (w : List Br) : ℤ := (w.count a : ℤ) - w.count b

@[simp] lemma height_nil : height [] = 0 := by simp [height]

@[simp] lemma height_a (w : List Br) : height (a :: w) = height w + 1 := by
  simp [height]; ring

@[simp] lemma height_b (w : List Br) : height (b :: w) = height w - 1 := by
  simp [height]; ring

@[simp] lemma height_append (u v : List Br) : height (u ++ v) = height u + height v := by
  simp [height]; ring

/-- The height is `0` and no beginning has a negative height. -/
def Balanced (w : List Br) : Prop := height w = 0 ∧ ∀ p, p <+: w → 0 ≤ height p

/-- The language `B` of the balanced words. -/
def B : Language Br := {w | Balanced w}

lemma mem_B {w : List Br} : w ∈ B ↔ Balanced w := Iff.rfl

/-- The grammar with the one variable `S = ()` and the rules `S → aSbS` and `S → ε`. -/
def G : ContextFreeGrammar Br where
  NT := Unit
  initial := ()
  rules := {⟨(), [.terminal a, .nonterminal (), .terminal b, .nonterminal ()]⟩, ⟨(), []⟩}

lemma mem_rules (r : ContextFreeRule Br Unit) : r ∈ G.rules ↔
    r = ⟨(), [.terminal a, .nonterminal (), .terminal b, .nonterminal ()]⟩ ∨ r = ⟨(), []⟩ :=
  Finset.mem_insert.trans (or_congr_right Finset.mem_singleton)

lemma balanced_nil : Balanced [] := by
  refine ⟨height_nil, fun p hp => ?_⟩
  rw [List.prefix_nil.mp hp, height_nil]

/-- A beginning of `u ++ v` is a beginning of `u`, or `u` and a beginning of `v`. -/
lemma prefix_append {p u v : List Br} (h : p <+: u ++ v) :
    p <+: u ∨ ∃ s, p = u ++ s ∧ s <+: v := by
  rcases List.prefix_or_prefix_of_prefix h (List.prefix_append u v) with h' | ⟨s, rfl⟩
  · exact .inl h'
  · exact .inr ⟨s, rfl, (List.prefix_append_right_inj u).mp h⟩

/-- If `u` and `v` are balanced, then so is `aubv`. -/
lemma balanced_join {u v : List Br} (hu : Balanced u) (hv : Balanced v) :
    Balanced (a :: (u ++ b :: v)) := by
  refine ⟨by simp [hu.1, hv.1], fun p hp => ?_⟩
  rcases List.prefix_cons_iff.mp hp with rfl | ⟨t, rfl, ht⟩
  · simp
  rcases prefix_append ht with h | ⟨s, rfl, hs⟩
  · have := hu.2 t h
    rw [height_a]; omega
  rcases List.prefix_cons_iff.mp hs with rfl | ⟨r, rfl, hr⟩
  · simp [hu.1]
  · have := hv.2 r hr
    simp [hu.1, this]

/-- The words that a form stands for, if the variable stands for the balanced words. -/
def value (s : List (Symbol Br G.NT)) : Language Br :=
  (s.map fun | .terminal x => ({[x]} : Language Br) | .nonterminal _ => B).prod

lemma value_append (s t : List (Symbol Br G.NT)) : value (s ++ t) = value s * value t := by
  simp [value]

lemma value_variable (x : G.NT) : value [.nonterminal x] = B := mul_one B

lemma value_word (w : List Br) : w ∈ value (w.map Symbol.terminal) := by
  induction w with
  | nil => simp [value]
  | cons x w ih =>
    have : value ((x :: w).map Symbol.terminal) = {[x]} * value (w.map Symbol.terminal) := by
      simp [value]
    rw [this]
    exact Language.mem_mul.mpr ⟨[x], rfl, w, ih, rfl⟩

/-- One step of a derivation: what the new form stands for, the old one stood for already. -/
lemma value_step {s t : List (Symbol Br G.NT)} (h : G.Produces s t) : value t ≤ value s := by
  obtain ⟨r, hr, h⟩ := h
  obtain ⟨p, q, rfl, rfl⟩ := h.exists_parts
  rw [value_append, value_append, value_append, value_append]
  have key : value r.output ≤ value [.nonterminal r.input] := by
    rw [value_variable]
    rcases (mem_rules r).mp hr with rfl | rfl
    · intro w hw
      change w ∈ ({[a]} : Language Br) * (B * ({[b]} * (B * 1))) at hw
      rw [mul_one] at hw
      obtain ⟨_, rfl, _, ⟨u, hu, _, ⟨_, rfl, v, hv, rfl⟩, rfl⟩, rfl⟩ := hw
      exact balanced_join hu hv
    · intro w hw
      have : w = [] := Language.mem_one w |>.mp hw
      subst this
      exact balanced_nil
  gcongr

/-- Every derived word is balanced, by induction on the steps. -/
lemma derived_balanced {w : List Br} (h : w ∈ G.language) : Balanced w := by
  have h : G.Derives [.nonterminal ()] (w.map Symbol.terminal) := h
  have le : value (w.map Symbol.terminal) ≤ value [.nonterminal ()] := by
    generalize w.map Symbol.terminal = s at h
    induction h with
    | refl => exact le_rfl
    | tail _ st ih => exact (value_step st).trans ih
  exact mem_B.mp (value_variable () ▸ le (value_word w))

/-- Cut at the first return to the height `0`. -/
lemma first_return {w : List Br} (h : Balanced w) (ne : w ≠ []) :
    ∃ u v, w = a :: (u ++ b :: v) ∧ Balanced u ∧ Balanced v := by
  obtain ⟨x, t, rfl⟩ := List.exists_cons_of_ne_nil ne
  cases x with
  | b => have := h.2 [b] (by simp); simp at this
  | a =>
  have low (j : ℕ) : -1 ≤ height (t.take j) := by
    have := h.2 (a :: t.take j) (List.cons_prefix_cons.mpr ⟨rfl, List.take_prefix _ _⟩)
    rw [height_a] at this; omega
  have ex : ∃ k, height (t.take k) = -1 := by
    refine ⟨t.length, ?_⟩
    have := h.1
    rw [height_a] at this
    rw [List.take_length]; omega
  classical
  obtain ⟨k, hk, first⟩ : ∃ k, height (t.take k) = -1 ∧ ∀ j < k, height (t.take j) ≠ -1 :=
    ⟨Nat.find ex, Nat.find_spec ex, fun j hj => Nat.find_min ex hj⟩
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := by
    refine Nat.exists_eq_succ_of_ne_zero ?_
    rintro rfl
    simp at hk
  have hm : m < t.length := by
    by_contra! le
    rw [List.take_of_length_le (by omega), ← List.take_of_length_le le] at hk
    exact first m (by omega) hk
  have pos (j : ℕ) (hj : j ≤ m) : 0 ≤ height (t.take j) := by
    have := low j; have := first j (by omega); omega
  -- the letter just read is `b`
  have cut : t.take (m + 1) = t.take m ++ [t[m]] := List.take_succ_eq_append_getElem hm
  have h0 := pos m le_rfl
  have hb : t[m] = b ∧ height (t.take m) = 0 := by
    rw [cut, height_append] at hk
    cases e : t[m] <;> rw [e] at hk <;> simp at hk
    · omega
    · exact ⟨rfl, by omega⟩
  have split : t = t.take m ++ b :: t.drop (m + 1) := by
    conv_lhs => rw [← List.take_append_drop (m + 1) t, cut, hb.1]
    simp
  refine ⟨t.take m, t.drop (m + 1), congrArg _ split, ⟨hb.2, fun p hp => ?_⟩, ?_, fun p hp => ?_⟩
  · have e := List.prefix_iff_eq_take.mp (hp.trans (List.take_prefix _ _))
    have l := hp.length_le
    rw [e]
    exact pos _ (l.trans (List.length_take_le _ _))
  · have := h.1
    rw [split] at this
    simpa [hb.2] using this
  · have := h.2 (a :: (t.take m ++ b :: p)) (by
      conv_rhs => rw [split]
      simpa using hp)
    simpa [hb.2] using this

lemma rule_empty : G.Derives [.nonterminal ()] [] := by
  apply ContextFreeGrammar.Produces.single
  exact ⟨⟨(), []⟩, (mem_rules _).mpr (.inr rfl), ContextFreeRule.Rewrites.input_output⟩

lemma rule_join : G.Derives [.nonterminal ()]
    [.terminal a, .nonterminal (), .terminal b, .nonterminal ()] := by
  apply ContextFreeGrammar.Produces.single
  exact ⟨⟨(), [.terminal a, .nonterminal (), .terminal b, .nonterminal ()]⟩, (mem_rules _).mpr (.inl rfl),
    ContextFreeRule.Rewrites.input_output⟩

/-- Every balanced word can be derived, by induction on the length. -/
lemma balanced_derived (n : ℕ) : ∀ w : List Br, w.length = n → Balanced w →
    G.Derives [.nonterminal ()] (w.map Symbol.terminal) := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  rintro w rfl hw
  by_cases ne : w = []
  · subst ne; exact rule_empty
  obtain ⟨u, v, rfl, hu, hv⟩ := first_return hw ne
  have du := ih u.length (by simp) u rfl hu
  have dv := ih v.length (by simp; omega) v rfl hv
  refine rule_join.trans ?_
  have one := (du.append_left [.terminal a]).append_right [.terminal b, .nonterminal ()]
  have two := dv.append_left (.terminal a :: (u.map Symbol.terminal ++ [.terminal b]))
  simp only [List.map_cons, List.map_append]
  refine ContextFreeGrammar.Derives.trans (v := .terminal a :: (u.map Symbol.terminal ++
    [.terminal b, .nonterminal ()])) ?_ ?_
  · simpa using one
  · simpa using two

/-- Step 1: the grammar gives exactly the balanced words. -/
theorem grammar : G.language = B := by
  ext w
  exact ⟨derived_balanced, fun h => balanced_derived _ w rfl h⟩

lemma height_replicate_a (n : ℕ) : height (List.replicate n a) = n := by
  simp [height, List.count_replicate]

lemma height_replicate_b (n : ℕ) : height (List.replicate n b) = -n := by
  simp [height, List.count_replicate]

/-- The word `b^m` is in the future of `a^n` if and only if `m = n`. -/
lemma future_iff (m n : ℕ) :
    List.replicate m b ∈ B.leftQuotient (List.replicate n a) ↔ m = n := by
  rw [Language.mem_leftQuotient, mem_B]
  constructor
  · intro h
    have := h.1
    rw [height_append, height_replicate_a, height_replicate_b] at this
    omega
  · rintro rfl
    refine ⟨by rw [height_append, height_replicate_a, height_replicate_b]; ring, fun p hp => ?_⟩
    rcases prefix_append hp with h | ⟨s, rfl, h⟩
    · rw [(List.prefix_replicate_iff.mp h).2, height_replicate_a]; positivity
    · obtain ⟨l, e⟩ := List.prefix_replicate_iff.mp h
      rw [height_append, e, height_replicate_a, height_replicate_b]; omega

/-- Step 2: the futures of the words `a^n` are all different, so `B` is not regular. -/
theorem not_regular :
    (Function.Injective fun n : ℕ => B.leftQuotient (List.replicate n a)) ∧ ¬ B.IsRegular := by
  have inj : Function.Injective fun n : ℕ => B.leftQuotient (List.replicate n a) := by
    intro m n h
    have h : B.leftQuotient (List.replicate m a) = B.leftQuotient (List.replicate n a) := h
    exact (future_iff m n).mp (h ▸ (future_iff m m).mpr rfl)
  refine ⟨inj, fun reg => ?_⟩
  exact Set.infinite_range_of_injective inj
    (reg.finite_range_leftQuotient.subset (by rintro _ ⟨n, rfl⟩; exact ⟨_, rfl⟩))

end Arche.Lessons.Next.N13Memory.Brackets
