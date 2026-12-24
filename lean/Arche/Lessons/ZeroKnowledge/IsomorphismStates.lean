import Arche.Lessons.ZeroKnowledge.IsomorphismSimulator

/-!
# Isomorphic graphs: the states of the simulator

`Runs s g f` lists the states `s` of the simulator that occur, with the distribution `g` of the output
from `s` on and a bound `f` for the expected number of actions. In `f` the probability that the present
attempt fails is multiplied by the number `K` of actions that is allowed for each action of `V*`.
-/

namespace Arche.Lessons.ZeroKnowledge.IsomorphismStates

open scoped ENNReal
open Function Polynomial Arche.Lessons.Complexity Arche.Lessons.Complexity.GraphsCode
open Arche.Lessons.SumCheck.IP (Word Action)
open TauCeti.BitString (pair)
open Repetition (prob draws AllAccepted)
open Shared PerfectZK BlindStates IsomorphismLaw IsomorphismSimulator
open BlindVerifier (entryAt vertices)
open GraphIsomorphism (answer)

variable {N : ℕ}

/-! ### Tools -/

lemma expected_mul {α : Type*} (p : PMF α) (f : α → ℝ≥0∞) (c : ℝ≥0∞) :
    expected p (fun a => f a * c) = expected p f * c := by
  simp only [expected, ← mul_assoc, ENNReal.tsum_mul_right]

lemma entryAt_names {l : List (Fin N)} {i : ℕ} (hi : i < l.length) :
    entryAt (names l) (i + 1) = some (ones l[i]) := by
  rw [entryAt_eq _ (by simpa [names] using hi)]; simp [names]

lemma filter_names {l : List (Fin N)} (hl : l.Nodup) (v : Fin N) :
    (names l).filter (fun u => !decide (u = ones v)) = names (l.erase v) := by
  rw [hl.erase_eq_filter, names, names, List.filter_map]
  congr 1
  refine List.filter_congr fun j _ => ?_
  rw [Bool.eq_iff_iff]
  simp [Fin.ext_iff]

lemma length_names (o : List (Fin N)) :
    (listWord (names o)).length ≤ 1 + o.length * (2 * N + 2) := by
  rw [listWord, TauCeti.BitString.length_encodeList, names, List.map_map]
  have : (o.map ((fun w : Word => 1 + (TauCeti.BitString.delim w).length) ∘ fun i : Fin N => ones i)).sum ≤
      o.length * (2 * N + 2) := by
    refine (List.sum_le_length_nsmul _ (2 * N + 2) fun r hr => ?_).trans (by simp)
    obtain ⟨i, -, rfl⟩ := List.mem_map.mp hr
    have := i.2
    simp only [comp_apply, TauCeti.BitString.length_delim, length_ones]; omega
  exact Nat.add_le_add_left this _

section proof
variable (V : Cheater) (T : Polynomial ℕ) (G₀ G₁ : Graph N) (φ : Perm N) (z : Word) (B : ℕ)

/-- The word for the two graphs. -/
noncomputable abbrev word : Word := pair (graphWord G₀) (graphWord G₁)

/-- The conversation from the present state on, if `V*` has at most `n` further actions. -/
noncomputable abbrev real (n : ℕ) (m : Memory N) (cs : List ℕ) (rs : List Word) : PMF View :=
  talk V.act (reply G₀ φ) (word G₀ G₁) z n m cs rs

/-- The conversation after the answer `w`, with `k` rounds to come. -/
noncomputable def cont (k : ℕ) (w : Word) (n : ℕ) (cs : List ℕ) (rs : List Word) : PMF View :=
  real V G₀ G₁ φ z n (k, none) cs (rs ++ [w])

noncomputable def halt (cs : List ℕ) (rs : List Word) : PMF View :=
  PMF.pure (word G₀ G₁, z, cs, rs)

lemma talk_follow (k : ℕ) (σ : Perm N) (n : ℕ) (cs : List ℕ) (rs : List Word) :
    real V G₀ G₁ φ z n (k + 1, some σ) cs rs = follow V.act (word G₀ G₁) z
      (fun q => cont V G₀ G₁ φ z k (listWord (names (ord (answer φ σ q))))) (halt G₀ G₁ z) n cs rs := by
  induction n generalizing cs rs with
  | zero => rfl
  | succ n ih =>
    simp only [real, talk, follow] at ih ⊢
    cases V.act (word G₀ G₁, z, cs, rs) with
    | stop b => rfl
    | choose M => simp only [ih]
    | send w => simp only [reply, PMF.pure_bind]; rfl

/-- The number of actions that is allowed for each action of `V*`. -/
def K (N B : ℕ) : ℕ := 2 * (N + B + 1)

/-- The lists are short, and there are at most `n` further actions. -/
structure Small (n : ℕ) (cs : List ℕ) (rs : List Word) : Prop where
  length : cs.length + rs.length + n = B
  numbers : ∀ c ∈ cs, c.size ≤ B
  words : ∀ a ∈ rs, a.length ≤ 1 + N * (2 * N + 2)
  within : Within V.act B (word G₀ G₁) z n cs rs

/-- There are `k` rounds to come. -/
def Rounds (k : ℕ) (rs : List Word) : Prop :=
  2 * k + rs.length = 2 * T.eval (word G₀ G₁).length ∨
    (k = 0 ∧ 2 * T.eval (word G₀ G₁).length ≤ rs.length)

/-- An attempt has been started: `V*` has sent the first message of a round, and `k` rounds follow after
this one. -/
structure Base (k n : ℕ) (cs : List ℕ) (rs : List Word) (b : ℕ) : Prop where
  small : Small V G₀ G₁ z B (n + 1) cs rs
  rounds : Rounds T G₀ G₁ (k + 1) rs
  guess : b = 1 ∨ b = 2
  sends : ∃ w, V.act (word G₀ G₁, z, cs, rs) = .send w

/-- The attempt with the order `o`: its result, and whether it fails. -/
noncomputable def result (k n : ℕ) (cs : List ℕ) (rs : List Word) (b : ℕ) (o : List (Fin N)) :
    PMF View :=
  test V.act (word G₀ G₁) z G₀ G₁ (cont V G₀ G₁ φ z k) (halt G₀ G₁ z)
    (real V G₀ G₁ φ z (n + 1) (k + 1, none) cs rs) n cs rs b o

noncomputable def fails (n : ℕ) (cs : List ℕ) (rs : List Word) (b : ℕ) (o : List (Fin N)) :
    PMF Bool :=
  test V.act (word G₀ G₁) z G₀ G₁ (fun _ _ _ _ => PMF.pure false) (fun _ _ => PMF.pure false)
    (PMF.pure true) n cs rs b o

/-- The states of the simulator, the distribution of the output, and the bound. -/
inductive Runs : State → PMF View → ℝ≥0∞ → Prop
  | done {n cs rs b} (hs : Small V G₀ G₁ z B n cs rs)
      (ha : V.act (word G₀ G₁, z, cs, rs) = .stop b) :
      Runs (rest (word G₀ G₁, z, cs, rs)) (PMF.pure (word G₀ G₁, z, cs, rs)) 0
  | idle {k n cs rs} (hs : Small V G₀ G₁ z B n cs rs) (hk : Rounds T G₀ G₁ k rs) :
      Runs (rest (word G₀ G₁, z, cs, rs)) (real V G₀ G₁ φ z n (k, none) cs rs) ((n * K N B : ℕ))
  | forming {k n cs rs b m l o} (hb : Base V T G₀ G₁ z B k n cs rs b) (hl : l.length = m + 1)
      (hn : l.Nodup) (ho : l.length + o.length ≤ N) :
      Runs ((word G₀ G₁, z, cs, rs), b, names l, names o, (word G₀ G₁, z, cs, rs))
        ((orders (m + 1) l).bind fun o' => result V G₀ G₁ φ z k n cs rs b (o ++ o'))
        (((m + 1) + (n + n * K N B) : ℕ) +
          (orders (m + 1) l).bind (fun o' => fails V G₀ G₁ z n cs rs b (o ++ o')) true * K N B)
  | testing {k n cs rs b} {o : List (Fin N)} {m cs' rs'} (hb : Base V T G₀ G₁ z B k n cs rs b) (ho : o.length ≤ N)
      (hs : Small V G₀ G₁ z B m cs' rs') (hr : rs'.length = rs.length + 1) (hm : m ≤ n) :
      Runs ((word G₀ G₁, z, cs, rs), b, [], names o, (word G₀ G₁, z, cs', rs'))
        (probe V.act (word G₀ G₁) z (cont V G₀ G₁ φ z k (listWord (names o))) (halt G₀ G₁ z)
          (real V G₀ G₁ φ z (n + 1) (k + 1, none) cs rs) b m cs' rs')
        ((m + n * K N B : ℕ) +
          probe V.act (word G₀ G₁) z (fun _ _ _ => PMF.pure false) (fun _ _ => PMF.pure false)
            (PMF.pure true) b m cs' rs' true * K N B)

variable {V T G₀ G₁ φ z B}

lemma Small.receive {n cs rs w} (h : Small V G₀ G₁ z B (n + 1) cs rs)
    (ha : V.act (word G₀ G₁, z, cs, rs) = .send w) {a : Word} (hl : a.length ≤ 1 + N * (2 * N + 2)) :
    Small V G₀ G₁ z B n cs (rs ++ [a]) where
  length := by have := h.length; simp; omega
  numbers := h.numbers
  words b hb := by
    rcases List.mem_append.mp hb with hb | hb
    · exact h.words b hb
    · rwa [List.mem_singleton.mp hb]
  within := ((within_send ha).mp h.within).2 a

lemma Small.choose {n cs rs M r} (h : Small V G₀ G₁ z B (n + 1) cs rs)
    (ha : V.act (word G₀ G₁, z, cs, rs) = .choose M) (h₁ : 1 ≤ r) (h₂ : r ≤ M) :
    Small V G₀ G₁ z B n (cs ++ [r]) rs where
  length := by have := h.length; simp; omega
  numbers c hc := by
    rcases List.mem_append.mp hc with hc | hc
    · exact h.numbers c hc
    · rw [List.mem_singleton.mp hc]
      exact (Nat.size_le_size h₂).trans ((within_choose ha).mp h.within).2.1
  words := h.words
  within := ((within_choose ha).mp h.within).2.2 r h₁ h₂

lemma Small.pos {n cs rs} (h : Small V G₀ G₁ z B n cs rs) : ∃ m, n = m + 1 := by
  cases n with
  | zero => exact h.within.elim
  | succ m => exact ⟨m, rfl⟩

lemma order_word {o : List (Fin N)} (h : o.length ≤ N) :
    (listWord (names o)).length ≤ 1 + N * (2 * N + 2) :=
  (length_names o).trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ h) _)

/-- After a vertex has been placed, or at the beginning of an attempt. -/
lemma settled {k n cs rs b m l o w} (hb : Base V T G₀ G₁ z B k n cs rs b)
    (ha : V.act (word G₀ G₁, z, cs, rs) = .send w) (hl : l.length = m)
    (hn : l.Nodup) (ho : l.length + o.length ≤ N) :
    Runs V T G₀ G₁ φ z B (settle (word G₀ G₁, z, cs, rs) b (names l) (names o))
        ((orders m l).bind fun o' => result V G₀ G₁ φ z k n cs rs b (o ++ o'))
        ((m + (n + n * K N B) : ℕ) +
          (orders m l).bind (fun o' => fails V G₀ G₁ z n cs rs b (o ++ o')) true * K N B) := by
  cases m with
  | succ m =>
    have : l ≠ [] := by rintro rfl; simp at hl
    simp only [settle, names_ne this]
    exact .forming hb hl hn ho
  | zero =>
    obtain rfl := List.length_eq_zero_iff.mp hl
    have ho' : o.length ≤ N := by simpa using ho
    simp only [orders, PMF.pure_bind, List.append_nil, zero_add]
    have e : settle (word G₀ G₁, z, cs, rs) b (names ([] : List (Fin N))) (names o) =
        ((word G₀ G₁, z, cs, rs), b, [], names o,
          (word G₀ G₁, z, cs, rs ++ [matrixWord (side G₀ G₁ (decide (b = 2))) o])) := by
      simp only [settle, IsomorphismSimulator.receive, word, message_eq]
      rfl
    rw [e]
    refine .testing hb ho' (hb.small.receive ha ?_) (by simp) le_rfl
    rw [length_matrixWord]
    exact Nat.add_le_add_left (Nat.mul_le_mul ho' (by omega)) _

/-- The states are short. -/
lemma Runs.size {s g f} (hs : Runs V T G₀ G₁ φ z B s g f) : sz s ≤
    2 * ((word G₀ G₁).length + z.length + B * (2 * B + 2) +
      B * (2 * (1 + N * (2 * N + 2)) + 2)) + 2 + 2 * (N * (2 * N + 2)) := by
  have view {n cs rs} (h : Small V G₀ G₁ z B n cs rs) := sz_view (x := word G₀ G₁) (z := z)
    (by have := h.length; omega : cs.length + rs.length ≤ B) h.numbers h.words
  have list {l : List (Fin N)} (h : l.length ≤ N) : sz (names l) ≤ N * (2 * N + 2) := by
    have c : Fintype.card (Slot Word) = 1 := rfl
    have := sz_le (l := names l) (K := N) fun a ha => by
      obtain ⟨i, -, rfl⟩ := List.mem_map.mp ha
      rw [sz_word, length_ones]; exact i.2.le
    rw [c] at this
    refine this.trans ?_
    simp only [names, List.length_map]
    exact Nat.mul_le_mul_right _ h
  have guess {k n cs rs b} (h : Base V T G₀ G₁ z B k n cs rs b) : sz b ≤ 2 := by
    rw [sz_nat]; rcases h.guess with rfl | rfl <;> decide
  have s0 : sz (0 : ℕ) = 0 := by simp [sz_nat]
  cases hs with
  | done hs ha =>
    have := view hs
    simp only [rest, sz_prod (α := View), sz_prod (α := ℕ) (β := List Word × List Word × View),
      sz_prod (α := List Word), sz_nil, s0]; omega
  | idle hs hk =>
    have := view hs
    simp only [rest, sz_prod (α := View), sz_prod (α := ℕ) (β := List Word × List Word × View),
      sz_prod (α := List Word), sz_nil, s0]; omega
  | @forming k n cs rs b m l o hb hl hn ho =>
    have h₁ := view hb.small
    have h₂ := list (l := l) (by omega)
    have h₃ := list (l := o) (by omega)
    have h₄ := guess hb
    simp only [sz_prod (α := View), sz_prod (α := ℕ) (β := List Word × List Word × View),
      sz_prod (α := List Word)]; omega
  | testing hb ho hs hr hm =>
    have h₁ := view hb.small
    have h₂ := view hs
    have h₃ := list ho
    have h₄ := guess hb
    simp only [sz_prod (α := View), sz_prod (α := ℕ) (β := List Word × List Word × View),
      sz_prod (α := List Word), sz_nil]; omega

/-- A state in which the algorithm ends. -/
lemma Runs.stops {s g f v} (hs : Runs V T G₀ G₁ φ z B s g f) (h : stop V s = some v) :
    g = PMF.pure v := by
  cases hs with
  | done hs ha =>
    simp only [stop, rest, ha, Action.triple] at h
    simp at h
    rw [← h]
  | @idle k n cs rs hs hk =>
    cases ha : V.act (word G₀ G₁, z, cs, rs) with
    | stop b =>
      simp only [stop, rest, ha, Action.triple] at h
      simp at h
      rw [← h, real, talk_stop ha]
    | choose M => simp [stop, rest, ha, Action.triple] at h
    | send w => simp [stop, rest, ha, Action.triple] at h
  | @forming k n cs rs b _ _ _ hb =>
    have b0 : b ≠ 0 := by have := hb.guess; omega
    simp [stop, b0] at h
  | @testing k n cs rs b _ _ _ _ hb =>
    have b0 : b ≠ 0 := by have := hb.guess; omega
    simp [stop, b0] at h

end proof

end Arche.Lessons.ZeroKnowledge.IsomorphismStates
