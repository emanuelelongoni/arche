import Arche.Lessons.Complexity.Machine

/-!
# Machines with an oracle

The definitions of the atom logic.complexity.oracles. A machine with an oracle has an additional
tape; in an asking state it learns in one step whether the word on this tape belongs to the oracle.
`P A` and `NP A` are the classes of the problems that are decided by a deterministic, and accepted
by a nondeterministic, machine with the oracle `A` in polynomial time.
-/

namespace Arche.Lessons.Complexity.Machine

open Relation

/-- A machine in which one of the work tapes is the oracle tape. The word on it consists of the
letters in the cells `1, 2, …` up to the first cell without a letter. In a state of `ask` the next
state is `yes q` or `no q`, according to the answer, and nothing else is changed. -/
structure OTM extends TM where
  o : ι
  bit : Bool → Γ
  bit_inj : Function.Injective bit
  bit_blank : ∀ b, bit b ≠ blank
  ask : Set Q
  yes : Q → Q
  no : Q → Q

namespace OTM
variable (M : OTM) (A : Set (List Bool))

/-- The word `w` stands on the tape. -/
def Written (T : ℤ → M.Γ) (w : List Bool) : Prop :=
  (∀ i (h : i < w.length), T (i + 1) = M.bit w[i]) ∧ ∀ b, T (w.length + 1) ≠ M.bit b

/-- The word on the oracle tape belongs to the oracle. -/
def Yes (c : M.Conf) : Prop := ∃ w ∈ A, M.Written (c.tape M.o) w

open Classical in
/-- The state after the answer. -/
noncomputable def answer (c : M.Conf) : M.Q := if M.Yes A c then M.yes c.q else M.no c.q

/-- One step of the computation with the oracle `A` on the input `x`. -/
def Step (x : List Bool) (c c' : M.Conf) : Prop :=
  c.q ∉ M.acc ∪ M.rej ∧
    ((c.q ∉ M.ask ∧ M.tr.Step x c c') ∨ (c.q ∈ M.ask ∧ c' = { c with q := M.answer A c }))

def Comp (x : List Bool) (f : ℕ → M.Conf) (N : ℕ) : Prop :=
  f 0 = M.init ∧ ∀ i < N, M.Step A x (f i) (f (i + 1))

def Reach (x : List Bool) (c : M.Conf) : Prop := ReflTransGen (M.Step A x) M.init c

def Accepts (x : List Bool) : Prop := ∃ c, M.Reach A x c ∧ c.q ∈ M.acc

/-- Every possible computation has at most `t |x|` steps. -/
def InTime (t : ℕ → ℕ) : Prop := ∀ x f N, M.Comp A x f N → N ≤ t x.length

def AcceptsSet (L : Set (List Bool)) : Prop := ∀ x, M.Accepts A x ↔ x ∈ L

/-- A deterministic machine that stops for every word and accepts exactly the words of `L`. -/
def Decides (L : Set (List Bool)) : Prop :=
  M.Det ∧ (∀ x, ∃ c, M.Reach A x c ∧ c.q ∈ M.acc ∪ M.rej) ∧ M.AcceptsSet A L

end OTM

/-- The problems that a deterministic machine with the oracle `A` decides in polynomial time. -/
def P (A : Set (List Bool)) : Set (Set (List Bool)) :=
  {L | ∃ (M : OTM) (C k : ℕ), M.Decides A L ∧ M.InTime A fun n => C * (n + 1) ^ k}

/-- The problems that a nondeterministic machine with the oracle `A` accepts in polynomial
time. -/
def NP (A : Set (List Bool)) : Set (Set (List Bool)) :=
  {L | ∃ (M : OTM) (C k : ℕ), M.AcceptsSet A L ∧ M.InTime A fun n => C * (n + 1) ^ k}

lemma P_sub_NP (A : Set (List Bool)) : P A ⊆ NP A :=
  fun _ ⟨M, C, k, h, t⟩ => ⟨M, C, k, h.2.2, t⟩

namespace OTM
variable {M : OTM} {A : Set (List Bool)}

lemma written_unique {T : ℤ → M.Γ} {v w : List Bool} (hv : M.Written T v) (hw : M.Written T w) :
    v = w := by
  have le : ∀ {v w}, M.Written T v → M.Written T w → w.length ≤ v.length := by
    intro v w hv hw
    by_contra! h
    exact hv.2 _ (hw.1 _ h)
  refine List.ext_getElem (le_antisymm (le hw hv) (le hv hw)) fun i h₁ h₂ => ?_
  exact M.bit_inj ((hv.1 i h₁).symm.trans (hw.1 i h₂))

lemma Reach.comp {x c} (h : M.Reach A x c) : ∃ f N, M.Comp A x f N ∧ f N = c := by
  induction h with
  | refl => exact ⟨fun _ => M.init, 0, ⟨rfl, by simp⟩, rfl⟩
  | @tail b c _ s ih =>
    obtain ⟨f, N, ⟨h0, h⟩, e⟩ := ih
    refine ⟨fun i => if i ≤ N then f i else c, N + 1, ⟨by simp [h0], fun i hi => ?_⟩, by simp⟩
    rcases Nat.lt_succ_iff_lt_or_eq.mp hi with l | rfl
    · simpa [l.le, Nat.succ_le_of_lt l] using h i l
    · simpa [e] using s

lemma Comp.reach {x f N} (h : M.Comp A x f N) : ∀ i ≤ N, M.Reach A x (f i) := by
  intro i hi
  induction i with
  | zero => rw [h.1]; exact .refl
  | succ i ih => exact (ih (by omega)).tail (h.2 i (by omega))

/-- A number that becomes smaller in each step bounds the time. -/
lemma time_of_measure {x} (μ : M.Conf → ℕ)
    (h : ∀ c c', M.Reach A x c → M.Step A x c c' → μ c' < μ c) {f N} (hf : M.Comp A x f N) :
    N ≤ μ M.init := by
  have : ∀ i ≤ N, μ (f i) + i ≤ μ M.init := by
    intro i
    induction i with
    | zero => intro _; rw [hf.1]; rfl
    | succ i ih =>
      intro hi
      have := h _ _ (hf.reach i (by omega)) (hf.2 i (by omega))
      have := ih (by omega)
      omega
  have := this N le_rfl
  omega

lemma Det.step (det : M.Det) {x} {a b c : M.Conf} (h₁ : M.Step A x a b) (h₂ : M.Step A x a c) :
    b = c := by
  obtain ⟨h, ⟨n, d, g, μ, t, p, q, r⟩ | ⟨n, rfl⟩⟩ := h₁ <;>
    obtain ⟨-, ⟨n', d', g', μ', t', p', q', r'⟩ | ⟨n', rfl⟩⟩ := h₂
  · obtain ⟨u, rfl, rfl, rfl⟩ := det _ h _ _ _ _ _ _ _ _ _ _ t t'
    exact Cfg.ext u (p.trans p'.symm) (q.trans q'.symm) (r.trans r'.symm)
  · exact absurd n' n
  · exact absurd n n'
  · rfl

/-- A machine that is not in a halting state can go on. -/
lemma exists_step {x} {c : M.Conf} (h : c.q ∉ M.acc ∪ M.rej) : ∃ c', M.Step A x c c' := by
  by_cases a : c.q ∈ M.ask
  · exact ⟨_, h, .inr ⟨a, rfl⟩⟩
  · obtain ⟨q, d, g, μ, t⟩ := M.total c.q h (sign x c.p) fun i => c.tape i (c.head i)
    exact ⟨⟨q, _, _, _⟩, h, .inl ⟨a, d, g, μ, t, rfl, rfl, rfl⟩⟩

/-- A machine with a time bound stops. -/
lemma halts_of_measure {x} (μ : M.Conf → ℕ)
    (h : ∀ c c', M.Reach A x c → M.Step A x c c' → μ c' < μ c) :
    ∃ c, M.Reach A x c ∧ c.q ∈ M.acc ∪ M.rej := by
  have : ∀ n c, μ c = n → M.Reach A x c → ∃ c, M.Reach A x c ∧ c.q ∈ M.acc ∪ M.rej := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro c hc r
      by_cases s : c.q ∈ M.acc ∪ M.rej
      · exact ⟨c, r, s⟩
      · obtain ⟨c', s'⟩ := exists_step (A := A) (x := x) s
        exact ih _ (hc ▸ h _ _ r s') c' rfl (r.tail s')
  exact this _ _ rfl .refl

end OTM

end Arche.Lessons.Complexity.Machine
