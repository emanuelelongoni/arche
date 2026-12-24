import Arche.Lessons.ZeroKnowledge.NoCoins
import Arche.Lessons.ZeroKnowledge.Shared

/-!
# Perfect zero knowledge (logic.interactive.zero-knowledge)

The definition with machines, in the style of `SumCheck/IP.lean`.

* `Cheater`: a verifier `V*`. From his view (the word `x`, the word `z`, his random choices so far
  and the messages received so far) he computes his next action in polynomial time: a uniform choice
  from `{1, …, M}`, a message, or the end. Whatever he receives, there are at most `q(|x| + |z|)`
  actions, his messages have at most that many letters, and the numbers `M` at most that many digits.
* `Prover`: an arbitrary prover with random choices and a private memory.
* `Procedure`: an algorithm with random choices that need not have a bounded running time. In each
  action it either ends with an output, or it chooses a uniform element of `{1, …, M}` and computes its
  next state. All these functions of the state are computed in polynomial time.
* `PerfectZK`: for each `V*` there is a simulator, given as a `Procedure`, such that for all `x` in
  the problem and all `z` its output has the distribution of the view, all states that can occur have
  length at most `p(|x| + |z|)`, and the expected number of actions is at most `p(|x| + |z|)`.

The last two conditions give condition (b) of the atom: one action costs a number of steps that is
bounded by a polynomial in the length of the state, hence by a fixed polynomial `r(|x| + |z|)`, so the
expected number of steps is at most `r(|x| + |z|) p(|x| + |z|)`.
-/

namespace Arche.Lessons.ZeroKnowledge.PerfectZK

open scoped ENNReal
open Function Polynomial Arche.Lessons.Complexity
open Arche.Lessons.SumCheck.IP (Word Action)
open Repetition Shared

/-! ### Uniform choices -/

/-- A uniform element of `{1, …, M}`. (For `M = 0`, which is never used, the value is `1`.) -/
noncomputable def pick : ℕ → PMF ℕ
  | 0 => PMF.pure 1
  | M + 1 => (uniform (Fin (M + 1))).map fun i => i.val + 1

lemma pick_support {M r : ℕ} (hM : 1 ≤ M) (h : r ∈ (pick M).support) : 1 ≤ r ∧ r ≤ M := by
  obtain ⟨M, rfl⟩ := Nat.exists_eq_add_of_le' hM
  obtain ⟨i, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp h
  exact ⟨by omega, by have := i.2; omega⟩

lemma pick_one : pick 1 = PMF.pure 1 := by
  have : (fun i : Fin (0 + 1) => i.val + 1) = Function.const _ 1 := by
    funext i; simp
  rw [pick, this, PMF.map_const]

/-- Only the possible values matter. -/
lemma bind_congr {α β : Type*} (p : PMF α) {f g : α → PMF β} (h : ∀ a ∈ p.support, f a = g a) :
    p.bind f = p.bind g := by
  ext b
  rw [PMF.bind_apply, PMF.bind_apply]
  refine tsum_congr fun a => ?_
  by_cases ha : p a = 0
  · simp [ha]
  · rw [h a ha]

lemma expected_mono {α : Type*} (p : PMF α) {f g : α → ℝ≥0∞} (h : ∀ a ∈ p.support, f a ≤ g a) :
    expected p f ≤ expected p g := by
  refine tsum_le_tsum fun a => ?_
  by_cases ha : p a = 0
  · simp [ha]
  · exact mul_le_mul_right (h a ha) _

/-! ### The conversation -/

/-- What a verifier knows: `x`, `z`, his random choices and the messages received, both in the order
of time. -/
abbrev View := Word × Word × List ℕ × List Word

/-- Whatever is received and chosen, the verifier ends after at most `n` actions, his messages have at
most `B` letters and his numbers `M` at most `B` binary digits. -/
def Within (act : View → Action) (B : ℕ) (x z : Word) : ℕ → List ℕ → List Word → Prop
  | 0, _, _ => False
  | n + 1, cs, rs => match act (x, z, cs, rs) with
    | .stop _ => True
    | .choose M => 1 ≤ M ∧ M.size ≤ B ∧ ∀ r, 1 ≤ r → r ≤ M → Within act B x z n (cs ++ [r]) rs
    | .send w => w.length ≤ B ∧ ∀ a : Word, Within act B x z n cs (rs ++ [a])

/-- A verifier `V*` with polynomially many steps, who need not follow the rules. -/
structure Cheater where
  act : View → Action
  poly : Poly act
  q : Polynomial ℕ
  ends : ∀ x z : Word, Within act (q.eval (x.length + z.length)) x z
    (q.eval (x.length + z.length)) [] []

/-- A prover for one word: his private memory, and for each message that he receives the joint
distribution of his new memory and his answer. No bound is put on his computations. -/
structure Prover where
  Memory : Type
  init : Memory
  reply : Memory → Word → PMF (Memory × Word)

/-- The view of the verifier at the end of the conversation with a prover who answers with `reply`, from
the present state on and with at most `n` further actions. -/
noncomputable def talk {Memory : Type} (act : View → Action)
    (reply : Memory → Word → PMF (Memory × Word)) (x z : Word) :
    ℕ → Memory → List ℕ → List Word → PMF View
  | 0, _, cs, rs => PMF.pure (x, z, cs, rs)
  | n + 1, m, cs, rs => match act (x, z, cs, rs) with
    | .stop _ => PMF.pure (x, z, cs, rs)
    | .choose M => (pick M).bind fun r => talk act reply x z n m (cs ++ [r]) rs
    | .send w => (reply m w).bind fun a => talk act reply x z n a.1 cs (rs ++ [a.2])

/-- The view of `V*` in the conversation with `P` about `x`. -/
noncomputable def Cheater.view (V : Cheater) (P : Prover) (x z : Word) : PMF View :=
  talk V.act P.reply x z (V.q.eval (x.length + z.length)) P.init [] []

/-! ### Algorithms with random choices and without a fixed bound for the running time -/

/-- An algorithm with random choices that writes down a view. If `stop s = some v` it ends in the
state `s` with the output `v`. Otherwise it chooses a uniform `r` from `{1, …, bound s}` and goes on in
the state `next (s, r)`. -/
structure Procedure where
  State : Type
  coded : Coded State
  start : Word × Word → State
  stop : State → Option View
  bound : State → ℕ
  next : State × ℕ → State
  poly_start : Poly start
  poly_stop : Poly stop
  poly_bound : Poly bound
  poly_next : Poly next

attribute [instance] Procedure.coded

namespace Procedure
variable (S : Procedure)

/-- The states that can occur when the algorithm is started in `s`. -/
inductive Reach (s : S.State) : S.State → Prop
  | refl : Reach s s
  | step {t : S.State} {r : ℕ} : Reach s t → S.stop t = none → 1 ≤ r → r ≤ S.bound t →
      Reach s (S.next (t, r))

/-- The state after `n` actions. A state in which the algorithm has ended is not left. -/
noncomputable def after : ℕ → S.State → PMF S.State
  | 0, s => PMF.pure s
  | n + 1, s => if (S.stop s).isSome then PMF.pure s else
      (pick (S.bound s)).bind fun r => after n (S.next (s, r))

/-- The probability that the algorithm has not ended after `n` actions. -/
noncomputable def running (n : ℕ) (s : S.State) : ℝ≥0∞ := prob (S.after n s) fun t => S.stop t = none

/-- The expected number of actions: the sum over all `n` of the probability that there are more than
`n` of them. The final action, which writes the output, is counted by the `1`. -/
noncomputable def expectedActions (s : S.State) : ℝ≥0∞ := 1 + ∑' n, S.running n s

/-- The probability that the algorithm ends at some time with the output `v`. -/
noncomputable def output (s : S.State) (v : View) : ℝ≥0∞ :=
  ⨆ n, prob (S.after n s) fun t => S.stop t = some v

variable {S}

lemma after_stop {s : S.State} {v : View} (h : S.stop s = some v) (n : ℕ) :
    S.after n s = PMF.pure s := by
  cases n <;> simp [after, h]

lemma after_run {s : S.State} (h : S.stop s = none) (n : ℕ) : S.after (n + 1) s =
    (pick (S.bound s)).bind fun r => S.after n (S.next (s, r)) := by simp [after, h]

lemma prob_pure {α : Type*} (a : α) (A : α → Prop) [Decidable (A a)] :
    prob (PMF.pure a) A = if A a then 1 else 0 := by
  rw [prob, PMF.toOuterMeasure_pure_apply]; congr!

/-- Either the algorithm still runs after `n` actions, or it has ended with some output. -/
lemma total (n : ℕ) (s : S.State) :
    (∑' v, prob (S.after n s) fun t => S.stop t = some v) + S.running n s = 1 := by
  classical
  unfold running
  simp only [prob_eq_tsum]
  rw [tsum_comm, ← tsum_add, ← (S.after n s).tsum_coe]
  refine tsum_congr fun t => ?_
  cases h : S.stop t with
  | none => simp
  | some v => simp

/-- How to analyse such an algorithm. `R s g f` says that the state `s` can occur, that `g` is the
claimed distribution of the output from `s` on, and that `f` is a bound for the number of actions. The
distribution satisfies the equation of one action, and the bound goes down by one on average. -/
theorem correct_rel (R : S.State → PMF View → ℝ≥0∞ → Prop)
    (at_stop : ∀ s g f v, R s g f → S.stop s = some v → g = PMF.pure v)
    (at_run : ∀ s g f, R s g f → S.stop s = none → ∃ (g' : ℕ → PMF View) (f' : ℕ → ℝ≥0∞),
      (∀ r ∈ (pick (S.bound s)).support, R (S.next (s, r)) (g' r) (f' r)) ∧
      g = (pick (S.bound s)).bind g' ∧ 1 + expected (pick (S.bound s)) f' ≤ f)
    {s : S.State} {g : PMF View} {f : ℝ≥0∞} (hs : R s g f) (hf : f ≠ ∞) :
    (∀ v, S.output s v = g v) ∧ S.expectedActions s ≤ 1 + f := by
  classical
  -- The number of actions.
  have run0 {s v} (h : S.stop s = some v) (n : ℕ) : S.running n s = 0 := by
    rw [running, after_stop h, prob_pure]; simp [h]
  have run1 {s} (h : S.stop s = none) (n : ℕ) : S.running (n + 1) s =
      expected (pick (S.bound s)) fun r => S.running n (S.next (s, r)) := by
    rw [running, after_run h, prob_bind]; rfl
  have part (k : ℕ) : ∀ s g f, R s g f → ∑ n ∈ Finset.range k, S.running n s ≤ f := by
    induction k with
    | zero => simp
    | succ k ih =>
      intro s g f hs
      cases h : S.stop s with
      | some v => simp [run0 h]
      | none =>
        obtain ⟨g', f', h₁, -, h₂⟩ := at_run s g f hs h
        rw [Finset.sum_range_succ', add_comm]
        refine le_trans (add_le_add (prob_le_one _ _) ?_) h₂
        have swap (j : ℕ) : ∑ n ∈ Finset.range j, S.running (n + 1) s =
            expected (pick (S.bound s)) fun r => ∑ n ∈ Finset.range j, S.running n (S.next (s, r)) := by
          induction j with
          | zero => simp [expected]
          | succ j ih' =>
            rw [Finset.sum_range_succ, ih', run1 h, ← expected_add]
            simp only [Finset.sum_range_succ]
        rw [swap]
        exact expected_mono _ fun r hr => ih _ _ _ (h₁ r hr)
  have bound : ∑' n, S.running n s ≤ f := by
    rw [ENNReal.tsum_eq_iSup_nat]
    exact iSup_le fun k => part k s g f hs
  refine ⟨?_, add_le_add le_rfl bound⟩
  -- The output has at most the claimed probabilities, and the algorithm ends with certainty.
  have le (v : View) (n : ℕ) : ∀ s g f, R s g f →
      prob (S.after n s) (fun t => S.stop t = some v) ≤ g v := by
    induction n with
    | zero =>
      intro s g f hs
      rw [after, prob_pure]
      split_ifs with h
      · rw [at_stop s g f v hs h]; simp
      · simp
    | succ n ih =>
      intro s g f hs
      cases h : S.stop s with
      | some w =>
        rw [after_stop h, prob_pure]
        split_ifs with h'
        · rw [at_stop s g f v hs h']; simp
        · simp
      | none =>
        obtain ⟨g', f', h₁, h₂, -⟩ := at_run s g f hs h
        rw [after_run h, prob_bind, h₂, PMF.bind_apply]
        exact expected_mono _ fun r hr => ih _ _ _ (h₁ r hr)
  have le' (v : View) : S.output s v ≤ g v := iSup_le fun n => le v n s g f hs
  have one : 1 ≤ ∑' v, S.output s v := by
    have small : Filter.Tendsto (fun n => S.running n s) Filter.atTop (nhds 0) :=
      ENNReal.tendsto_atTop_zero_of_tsum_ne_top (ne_top_of_le_ne_top hf bound)
    have h (n : ℕ) : 1 ≤ (∑' v, S.output s v) + S.running n s := by
      rw [← total n s]
      gcongr with v
      exact le_iSup (fun n => prob (S.after n s) fun t => S.stop t = some v) n
    have lim := small.const_add (∑' v, S.output s v)
    rw [add_zero] at lim
    exact ge_of_tendsto' lim h
  intro v
  by_contra hne
  have lt := ENNReal.tsum_lt_tsum (f := S.output s) (g := g)
    (ne_top_of_le_ne_top g.tsum_coe_ne_top (tsum_le_tsum le')) le' (lt_of_le_of_ne (le' v) hne)
  rw [g.tsum_coe] at lt
  exact absurd (lt_of_lt_of_le lt one) (lt_irrefl _)

/-- The same if the distribution and the bound are functions of the state. -/
theorem correct (Inv : S.State → Prop) (g : S.State → PMF View) (f : S.State → ℝ≥0∞)
    (inv : ∀ s, Inv s → S.stop s = none → ∀ r ∈ (pick (S.bound s)).support, Inv (S.next (s, r)))
    (g_stop : ∀ s v, Inv s → S.stop s = some v → g s = PMF.pure v)
    (g_run : ∀ s, Inv s → S.stop s = none →
      g s = (pick (S.bound s)).bind fun r => g (S.next (s, r)))
    (f_run : ∀ s, Inv s → S.stop s = none →
      1 + expected (pick (S.bound s)) (fun r => f (S.next (s, r))) ≤ f s)
    {s : S.State} (hs : Inv s) (hf : f s ≠ ∞) :
    (∀ v, S.output s v = g s v) ∧ S.expectedActions s ≤ 1 + f s :=
  correct_rel (fun s g' f' => Inv s ∧ g' = g s ∧ f' = f s)
    (by rintro s _ _ v ⟨h, rfl, rfl⟩ e; exact g_stop s v h e)
    (by
      rintro s _ _ ⟨h, rfl, rfl⟩ e
      exact ⟨fun r => g (S.next (s, r)), fun r => f (S.next (s, r)),
        fun r hr => ⟨inv s h e r hr, rfl, rfl⟩, g_run s h e, f_run s h e⟩)
    ⟨hs, rfl, rfl⟩ hf

/-- What holds at the beginning and is kept by each action holds in all states that occur. -/
lemma Reach.inv {Inv : S.State → Prop} {s t : S.State} (h : S.Reach s t) (hs : Inv s)
    (step : ∀ t, Inv t → S.stop t = none → ∀ r, 1 ≤ r → r ≤ S.bound t → Inv (S.next (t, r))) :
    Inv t := by
  induction h with
  | refl => exact hs
  | step _ h h₁ h₂ ih => exact step _ ih h _ h₁ h₂

end Procedure

/-! ### The definition -/

set_option linter.dupNamespace false in
/-- **Perfect zero knowledge.** `L` is the problem, and `Honest x` contains the provers for `x` who
follow the rules (one for each secret that such a prover may know). For each verifier `V*` there is a
simulator `S`, which does not depend on the prover, such that for all `x ∈ L` and all `z`

(a) `S` writes down, started with `x` and `z` only, a view with the distribution of the view of `V*` in
the conversation with any prover who follows the rules,

(b) all states of `S` have length at most `p(|x| + |z|)`, its choices are from sets that are not empty,
and the expected number of its actions is at most `p(|x| + |z|)`. -/
def PerfectZK (L : Set Word) (Honest : Word → Set Prover) : Prop :=
  ∀ V : Cheater, ∃ (S : Procedure) (p : Polynomial ℕ), ∀ x ∈ L, ∀ z : Word,
    (∀ P ∈ Honest x, ∀ v, S.output (S.start (x, z)) v = V.view P x z v) ∧
    (∀ s, S.Reach (S.start (x, z)) s → sz s ≤ p.eval (x.length + z.length) ∧
      (S.stop s = none → 1 ≤ S.bound s)) ∧
    S.expectedActions (S.start (x, z)) ≤ p.eval (x.length + z.length)

/-! ### Tools for verifiers -/

section tools
variable {Memory : Type} {act : View → Action} {reply : Memory → Word → PMF (Memory × Word)}
  {B : ℕ} {x z : Word} {n : ℕ} {m : Memory}
  {cs : List ℕ} {rs : List Word}

lemma within_choose {M : ℕ} (h : act (x, z, cs, rs) = .choose M) :
    Within act B x z (n + 1) cs rs ↔
      1 ≤ M ∧ M.size ≤ B ∧ ∀ r, 1 ≤ r → r ≤ M → Within act B x z n (cs ++ [r]) rs := by
  simp [Within, h]

lemma within_send {w : Word} (h : act (x, z, cs, rs) = .send w) :
    Within act B x z (n + 1) cs rs ↔ w.length ≤ B ∧ ∀ a, Within act B x z n cs (rs ++ [a]) := by
  simp [Within, h]

lemma talk_stop {b : Bool} (h : act (x, z, cs, rs) = .stop b) :
    talk act reply x z n m cs rs = PMF.pure (x, z, cs, rs) := by cases n <;> simp [talk, h]

lemma talk_choose {M : ℕ} (h : act (x, z, cs, rs) = .choose M) :
    talk act reply x z (n + 1) m cs rs = (pick M).bind fun r => talk act reply x z n m (cs ++ [r]) rs := by
  simp [talk, h]

lemma talk_send {w : Word} (h : act (x, z, cs, rs) = .send w) : talk act reply x z (n + 1) m cs rs =
    (reply m w).bind fun a => talk act reply x z n a.1 cs (rs ++ [a.2]) := by simp [talk, h]

lemma talk_zero : talk act reply x z 0 m cs rs = PMF.pure (x, z, cs, rs) := rfl

/-- More actions than needed change nothing. -/
lemma talk_fuel (h : Within act B x z n cs rs) {n' : ℕ} (hn : n ≤ n') :
    talk act reply x z n' m cs rs = talk act reply x z n m cs rs := by
  induction n generalizing m cs rs n' with
  | zero => exact h.elim
  | succ n ih =>
    obtain ⟨n', rfl⟩ := Nat.exists_eq_add_of_le' (by omega : 1 ≤ n')
    cases ha : act (x, z, cs, rs) with
    | stop b => rw [talk_stop ha, talk_stop ha]
    | send w =>
      rw [talk_send ha, talk_send ha]
      congr 1; funext a
      exact ih (((within_send ha).mp h).2 _) (by omega)
    | choose M =>
      rw [talk_choose ha, talk_choose ha]
      obtain ⟨h₁, -, h₂⟩ := (within_choose ha).mp h
      refine bind_congr _ fun r hr => ?_
      obtain ⟨h₃, h₄⟩ := pick_support h₁ hr
      exact ih (h₂ r h₃ h₄) (by omega)

end tools

/-! ### Tools for simulators -/

section simulators
variable {α : Type} [Coded α]

/-- The kind of the action, its number and its word, in polynomial time. -/
lemma poly_action {act : View → Action} (h : Poly act) {v : α → View} (hv : Poly v) :
    Poly fun a => (act (v a)).triple := NoCoins.poly_triple.comp (h.comp hv)

/-- Fewer than `2 T(|x|)` messages have been received. -/
def isOpen (T : Polynomial ℕ) (v : View) : Bool := decide (v.2.2.2.length < 2 * T.eval v.1.length)

lemma poly_isOpen (T : Polynomial ℕ) {v : α → View} (hv : Poly v) :
    Poly fun a => isOpen T (v a) := by
  have h₁ : Poly fun a => List.replicate (v a).2.2.2.length true := Poly.ones hv.snd'.snd'.snd'
  have h₂ : Poly fun a => List.replicate ((2 * T).eval (v a).1.length) true :=
    Poly.clock (2 * T) hv.fst'
  have h := Poly.lengthLE h₂ (Poly.cons (.const true) h₁)
  convert h using 2 with a
  rw [isOpen, decide_eq_decide]
  simp only [List.length_cons, List.length_replicate, eval_mul, eval_ofNat]
  omega

lemma sz_le {l : List α} {K : ℕ} (h : ∀ b ∈ l, sz b ≤ K) :
    sz l ≤ l.length * (2 * K + 1 + Fintype.card (Slot α)) := by
  induction l with
  | nil => simp
  | cons b l ih =>
    have h₁ := h b List.mem_cons_self
    have h₂ := ih fun c hc => h c (List.mem_cons_of_mem _ hc)
    rw [sz_cons, List.length_cons, add_mul, one_mul]
    omega

/-- A view is short if its lists are short and their entries are. -/
lemma sz_view {x z : Word} {cs : List ℕ} {rs : List Word} {B K : ℕ} (hl : cs.length + rs.length ≤ B)
    (hc : ∀ c ∈ cs, c.size ≤ B) (hr : ∀ a ∈ rs, a.length ≤ K) :
    sz ((x, z, cs, rs) : View) ≤ x.length + z.length + B * (2 * B + 2) + B * (2 * K + 2) := by
  have h₁ := sz_le (l := cs) (K := B) fun c h => by rw [sz_nat]; exact hc c h
  have h₂ := sz_le (l := rs) (K := K) fun a h => by rw [sz_word]; exact hr a h
  have c₁ : Fintype.card (Slot ℕ) = 1 := rfl
  have c₂ : Fintype.card (Slot Word) = 1 := rfl
  rw [c₁] at h₁
  rw [c₂] at h₂
  have h₃ : cs.length * (2 * B + 1 + 1) ≤ B * (2 * B + 2) := Nat.mul_le_mul_right _ (by omega)
  have h₄ : rs.length * (2 * K + 1 + 1) ≤ B * (2 * K + 2) := Nat.mul_le_mul_right _ (by omega)
  simp only [sz_prod, sz_word]
  omega

lemma uniform_equiv {Ω Ω' : Type*} [Fintype Ω] [Nonempty Ω] [Fintype Ω'] [Nonempty Ω']
    (e : Ω ≃ Ω') : (uniform Ω).map e = uniform Ω' := by
  classical
  ext b
  rw [PMF.map_apply, tsum_eq_single (e.symm b) fun a ha => ite_eq_right fun h => ha (by simp [h])]
  simp [Fintype.card_congr e]

end simulators

end Arche.Lessons.ZeroKnowledge.PerfectZK
