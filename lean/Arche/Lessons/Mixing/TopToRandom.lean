import Arche.Lessons.Mixing.Distance
import Arche.Lessons.MarkovChains.Shuffle

/-! The lower bound for the top-to-random shuffle. A deck is a list whose head is the top card.
The chain is that of the certificate of prob.chains.shuffle: `paths f k d` is the sum of `f` over
the `n ^ k` equally likely results of `k` steps from the deck `d`. -/

open List
open Arche.Lessons.Positive.Stationary
open Arche.Lessons.Mixing.Shared
open Arche.Lessons.MarkovChains.Shuffle (S ins step paths splitSlot)
noncomputable section
namespace Arche.Lessons.Mixing.TopToRandom
variable {α : Type} {n : ℕ}

lemma S_le {β : Type} (l : List β) (f g : β → ℝ) (h : ∀ x ∈ l, f x ≤ g x) : S l f ≤ S l g :=
  List.sum_le_sum h

lemma S_lin {β : Type} (l : List β) (f g : β → ℝ) (a b : ℝ) :
    S l (fun x => a * f x + b * g x) = a * S l f + b * S l g := by
  induction l with
  | nil => simp [S]
  | cons x l ih => simp only [S, map_cons, sum_cons] at *; rw [ih]; ring

lemma S_const {β : Type} (l : List β) (c : ℝ) : S l (fun _ => c) = l.length * c := by
  simp [S]

lemma mem_slot {a : α} {l t : List α} (h : t ∈ permutations'Aux a l) :
    ∃ p q, l = p ++ q ∧ t = p ++ a :: q := by
  induction l generalizing t with
  | nil => exact ⟨[], [], rfl, by simpa [permutations'Aux] using h⟩
  | cons b l ih =>
    rw [permutations'Aux, mem_cons, mem_map] at h
    rcases h with rfl | ⟨s, hs, rfl⟩
    · exact ⟨[], b :: l, rfl, rfl⟩
    · obtain ⟨p, q, rfl, rfl⟩ := ih hs
      exact ⟨b :: p, q, rfl, rfl⟩

/-! ### The number of the cards at or below the marked card

The deck is `u ++ v`, where `v` consists of the marked card `M` and the cards below it, so that
`N = v.length`. After `M` has been on top, `u = []` and `N = n` for ever. -/

/-- One step for functions of the pair `(u, v)`. The top card goes to one of the `|u|` places
above `M`, or to one of the `|v|` places below `M`. -/
def stepN (g : List α → List α → ℝ) : List α → List α → ℝ
  | [], [] => 0
  | [], a :: w => S (permutations'Aux a w) (g [])
  | a :: u, [] => S (permutations'Aux a u) fun u' => g u' []
  | a :: u, b :: w => S (permutations'Aux a u) (fun u' => g u' (b :: w)) +
      S (permutations'Aux a w) (fun w' => g u (b :: w'))

/-- The sum of `g` over the results of `t` steps. -/
def pairs (g : List α → List α → ℝ) : ℕ → List α → List α → ℝ
  | 0 => g
  | t + 1 => stepN (pairs g t)

lemma ins_append (a b : α) (u w : List α) (f : List α → ℝ) :
    ins a f (u ++ b :: w) = S (permutations'Aux a u) (fun u' => f (u' ++ b :: w)) +
      S (permutations'Aux a w) (fun w' => f (u ++ b :: w')) := by
  induction u generalizing f with
  | nil => rw [nil_append, splitSlot]; simp [S, ins, permutations'Aux]
  | cons c u ih =>
    rw [cons_append, splitSlot, ih]
    simp [S, permutations'Aux, Function.comp_def, add_assoc]

/-- The order of the deck in the pair chain is the shuffle. -/
lemma pairs_deck (f : List α → ℝ) (t : ℕ) (u v : List α) :
    pairs (fun u v => f (u ++ v)) t u v = paths f t (u ++ v) := by
  induction t generalizing u v with
  | zero => rfl
  | succ t ih =>
    have e : pairs (fun u v => f (u ++ v)) t = fun u v => paths f t (u ++ v) := by
      funext u v; exact ih u v
    rw [pairs, paths, e]
    rcases u with _ | ⟨a, u⟩ <;> rcases v with _ | ⟨b, w⟩
    · rfl
    · rfl
    · simp [stepN, step, ins]
    · rw [cons_append, step, ins_append]; rfl

lemma pairs_lin (g h : List α → List α → ℝ) (a b : ℝ) (t : ℕ) (u v : List α) :
    pairs (fun u v => a * g u v + b * h u v) t u v = a * pairs g t u v + b * pairs h t u v := by
  induction t generalizing u v with
  | zero => rfl
  | succ t ih =>
    have e : pairs (fun u v => a * g u v + b * h u v) t =
        fun u v => a * pairs g t u v + b * pairs h t u v := by funext u v; exact ih u v
    rw [pairs, pairs, pairs, e]
    rcases u with _ | ⟨c, u⟩ <;> rcases v with _ | ⟨d, w⟩ <;> simp only [stepN, S_lin] <;> ring

variable [DecidableEq α]

/-- The state before `M` has been on top: the `j` marked cards `bot` are all in `v`, in their old
order. Nothing is said about the order when `u = []`. -/
def Inv (n : ℕ) (bot : List α) (u v : List α) : Prop :=
  u.length + v.length = n ∧ v ≠ [] ∧
    (u ≠ [] → (∀ x ∈ u, x ∉ bot) ∧ v.filter (· ∈ bot) = bot)

lemma filter_slot {bot : List α} {a : α} (ha : a ∉ bot) {l t : List α}
    (h : t ∈ permutations'Aux a l) : t.filter (· ∈ bot) = l.filter (· ∈ bot) := by
  obtain ⟨p, q, rfl, rfl⟩ := mem_slot h
  simp [filter_append, ha]

/-- The invariant is preserved, so inequalities between functions of the pair are. -/
lemma stepN_mono {bot : List α} (g h : List α → List α → ℝ)
    (le : ∀ u v, Inv n bot u v → g u v ≤ h u v) (u v : List α) (i : Inv n bot u v) :
    stepN g u v ≤ stepN h u v := by
  obtain ⟨len, nv, keep⟩ := i
  rcases u with _ | ⟨a, u⟩ <;> rcases v with _ | ⟨b, w⟩
  · exact absurd rfl nv
  · refine S_le _ _ _ fun t ht => le _ _ ?_
    obtain ⟨p, q, rfl, rfl⟩ := mem_slot ht
    exact ⟨by simp at len ⊢; omega, by simp, fun h => absurd rfl h⟩
  · exact absurd rfl nv
  · obtain ⟨out, ord⟩ := keep (by simp)
    have ha : a ∉ bot := out a mem_cons_self
    refine add_le_add (S_le _ _ _ fun t ht => le _ _ ?_) (S_le _ _ _ fun t ht => le _ _ ?_)
    · obtain ⟨p, q, rfl, rfl⟩ := mem_slot ht
      refine ⟨by simp at len ⊢; omega, by simp, fun _ => ⟨fun x hx => out x ?_, ord⟩⟩
      simp at hx ⊢; tauto
    · have f := filter_slot ha ht
      obtain ⟨p, q, rfl, rfl⟩ := mem_slot ht
      refine ⟨by simp at len ⊢; omega, by simp, fun _ => ⟨fun x hx => out x (mem_cons_of_mem _ hx), ?_⟩⟩
      rw [filter_cons, f]
      rw [filter_cons] at ord
      exact ord

lemma pairs_mono {bot : List α} (g h : List α → List α → ℝ)
    (le : ∀ u v, Inv n bot u v → g u v ≤ h u v) (t : ℕ) (u v : List α) (i : Inv n bot u v) :
    pairs g t u v ≤ pairs h t u v := by
  induction t generalizing u v with
  | zero => exact le u v i
  | succ t ih => exact stepN_mono _ _ ih u v i

/-- There are `n` equally likely places. -/
lemma pairs_one (bot : List α) (t : ℕ) (u v : List α) (i : Inv n bot u v) :
    pairs (fun _ _ => 1) t u v = (n : ℝ) ^ t := by
  have one (c : ℝ) (u v : List α) (i : Inv n bot u v) : stepN (fun _ _ => c) u v = n * c := by
    obtain ⟨rfl, nv, -⟩ := i
    rcases u with _ | ⟨a, u⟩ <;> rcases v with _ | ⟨b, w⟩
    · exact absurd rfl nv
    · simp [stepN, S_const, length_permutations'Aux]
    · exact absurd rfl nv
    · simp only [stepN, S_const, length_permutations'Aux, length_cons]; push_cast; ring
  induction t generalizing u v with
  | zero => simp [pairs]
  | succ t ih =>
    have e : pairs (fun _ _ => (1 : ℝ)) (t + 1) u v = stepN (fun _ _ => (n : ℝ) ^ t) u v :=
      le_antisymm (stepN_mono _ _ (fun u v i => (ih u v i).le) u v i)
        (stepN_mono _ _ (fun u v i => (ih u v i).ge) u v i)
    rw [e, one _ u v i, pow_succ]; ring

/-- Step 1: if `N < n`, then the marked cards have their old order. -/
lemma order {bot : List α} {u v : List α} (i : Inv n bot u v) (h : v.length < n) :
    (u ++ v).filter (· ∈ bot) = bot := by
  obtain ⟨len, -, keep⟩ := i
  obtain ⟨out, ord⟩ := keep (by rintro rfl; simp at len; omega)
  rw [filter_append, ord, filter_eq_nil_iff.mpr (by simpa using out), nil_append]

/-- Step 2: `E(N_t) ≤ N_0 (1 + 1/n)^t`, multiplied by `n^t`. -/
lemma growth (bot : List α) (t : ℕ) (u v : List α) (i : Inv n bot u v) :
    pairs (fun _ v => (v.length : ℝ)) t u v ≤ ((n : ℝ) + 1) ^ t * v.length := by
  have one (c : ℝ) (hc : 0 ≤ c) (u v : List α) (i : Inv n bot u v) :
      stepN (fun _ v => c * (v.length : ℝ)) u v ≤ (n + 1) * (c * v.length) := by
    obtain ⟨rfl, nv, -⟩ := i
    rcases u with _ | ⟨a, u⟩ <;> rcases v with _ | ⟨b, w⟩
    · exact absurd rfl nv
    · have e : S (permutations'Aux b w) (fun v => c * (v.length : ℝ)) =
          S (permutations'Aux b w) (fun _ => c * ((w.length : ℝ) + 1)) := by
        refine congrArg List.sum (map_congr_left fun t ht => ?_)
        obtain ⟨p, q, rfl, rfl⟩ := mem_slot ht
        simp; left; ring
      rw [stepN, e]
      simp only [S_const, length_permutations'Aux, length_cons, length_nil]
      push_cast
      nlinarith [mul_nonneg hc (show (0 : ℝ) ≤ w.length + 1 by positivity)]
    · exact absurd rfl nv
    · have e : S (permutations'Aux a w) (fun w' => c * ((b :: w').length : ℝ)) =
          S (permutations'Aux a w) (fun _ => c * ((w.length : ℝ) + 1 + 1)) := by
        refine congrArg List.sum (map_congr_left fun t ht => ?_)
        obtain ⟨p, q, rfl, rfl⟩ := mem_slot ht
        simp; left; ring
      rw [stepN, e]
      simp only [S_const, length_permutations'Aux, length_cons]
      push_cast
      exact le_of_eq (by ring)
  induction t generalizing u v with
  | zero => simp [pairs]
  | succ t ih =>
    refine (stepN_mono _ (fun _ v => ((n : ℝ) + 1) ^ t * v.length) ih u v i).trans
      ((one _ (by positivity) u v i).trans (le_of_eq (by ring)))

/-- Step 3: Markov's inequality for the event `N_k = n`. -/
lemma top_reached (hn : 1 ≤ n) (bot : List α) (c : ℝ) (k : ℕ)
    (hk : (k : ℝ) ≤ n * Real.log n - c * n) (u v : List α) (i : Inv n bot u v) :
    pairs (fun _ v => if v.length = n then 1 else 0) k u v / (n : ℝ) ^ k ≤
      v.length * Real.exp (-c) := by
  have n0 : (0 : ℝ) < n := by positivity
  have mk : pairs (fun _ v => if v.length = n then (1 : ℝ) else 0) k u v ≤
      1 / n * pairs (fun _ v => (v.length : ℝ)) k u v := by
    have := pairs_lin (fun _ v => (v.length : ℝ)) (fun _ _ => 0) (1 / n) 0 k u v
    simp only [zero_mul, add_zero] at this
    rw [← this]
    refine pairs_mono (bot := bot) _ _ (fun u v _ => ?_) k u v i
    split_ifs with h
    · rw [h]; field_simp; simp
    · positivity
  have b : (1 + 1 / (n : ℝ)) ^ k ≤ n * Real.exp (-c) := by
    calc _ ≤ Real.exp (1 / n) ^ k := pow_le_pow_left₀ (by positivity)
          (by linarith [Real.add_one_le_exp (1 / (n : ℝ))]) k
      _ = Real.exp (k / n) := by rw [← Real.exp_natCast_mul]; congr 1; ring
      _ ≤ Real.exp (Real.log n + -c) := Real.exp_le_exp.mpr (by rw [div_le_iff₀ n0]; linarith)
      _ = _ := by rw [Real.exp_add, Real.exp_log n0]
  rw [div_le_iff₀ (by positivity)]
  calc _ ≤ 1 / n * (((n : ℝ) + 1) ^ k * v.length) :=
        mk.trans (mul_le_mul_of_nonneg_left (growth bot k u v i) (by positivity))
    _ = 1 / n * ((1 + 1 / (n : ℝ)) ^ k * (n : ℝ) ^ k * v.length) := by
        rw [← mul_pow]; congr 4; field_simp
    _ ≤ 1 / n * (n * Real.exp (-c) * (n : ℝ) ^ k * v.length) := by gcongr
    _ = _ := by field_simp

/-! ### Distributions on the orders of the deck -/

/-- All orders of the deck `d`. -/
abbrev Orders (d : List α) := {l : List α // l ∈ d.permutations.toFinset}

/-- The distribution after `k` steps. -/
def law (d : List α) (k : ℕ) : Orders d → ℝ :=
  fun x => paths (fun l => if l = x.val then 1 else 0) k d / (d.length : ℝ) ^ k

def unif (d : List α) : Orders d → ℝ := fun _ => 1 / (d.length.factorial : ℝ)

/-- `B_j`: the `j` cards that are lowest in `d` have the same order among themselves. -/
def B (d : List α) (j : ℕ) : Finset (Orders d) :=
  Finset.univ.filter fun x => x.val.filter (· ∈ d.drop (d.length - j)) = d.drop (d.length - j)

omit [DecidableEq α] in
lemma paths_perm (f g : List α → ℝ) (d : List α) (h : ∀ l, l.Perm d → f l = g l) (k : ℕ) :
    paths f k d = paths g k d := by
  induction k generalizing d with
  | zero => exact h d (Perm.refl d)
  | succ k ih =>
    rcases d with _ | ⟨a, d⟩
    · rfl
    · refine congrArg List.sum (map_congr_left fun t ht => ih t fun l hl => h l (hl.trans ?_))
      obtain ⟨p, q, rfl, rfl⟩ := mem_slot ht
      exact perm_middle

omit [DecidableEq α] in
lemma paths_sum {ι : Type} (T : Finset ι) (f : ι → List α → ℝ) (k : ℕ) (d : List α) :
    paths (fun l => ∑ i ∈ T, f i l) k d = ∑ i ∈ T, paths (f i) k d := by
  classical
  have lin (f g : List α → ℝ) (a b : ℝ) (d) :
      paths (fun l => a * f l + b * g l) k d = a * paths f k d + b * paths g k d := by
    have := pairs_lin (fun u v => f (u ++ v)) (fun u v => g (u ++ v)) a b k [] d
    rw [pairs_deck f, pairs_deck g, pairs_deck (fun l => a * f l + b * g l)] at this
    exact this
  induction T using Finset.induction_on with
  | empty => simpa using lin (fun _ => 0) (fun _ => 0) 0 0 d
  | insert i T hi ih =>
    simp only [Finset.sum_insert hi]
    rw [← ih]
    simpa using lin (f i) (fun l => ∑ i ∈ T, f i l) 1 1 d

/-- The probability of a set of orders. -/
lemma event_law (d : List α) (k : ℕ) (Q : List α → Prop) [DecidablePred Q] :
    event (law d k) (Finset.univ.filter fun x => Q x.val) =
      paths (fun l => if Q l then 1 else 0) k d / (d.length : ℝ) ^ k := by
  simp only [event, law]
  rw [← Finset.sum_div, ← paths_sum (Finset.univ.filter fun x : Orders d => Q x.val)
    (fun x l => if l = x.val then (1 : ℝ) else 0)]
  congr 1
  refine paths_perm _ _ _ (fun l hl => ?_) k
  have m : l ∈ d.permutations.toFinset := by simpa using hl
  by_cases q : Q l
  · rw [Finset.sum_eq_single (⟨l, m⟩ : Orders d)]
    · simp [q]
    · intro x _ hx
      exact ite_eq_right fun e => hx (Subtype.ext e.symm)
    · simp [q]
  · rw [ite_eq_right q]
    refine Finset.sum_eq_zero fun x hx => ite_eq_right fun e => q ?_
    rw [e]; exact (Finset.mem_filter.mp hx).2

omit [DecidableEq α] in
lemma paths_nonneg (f : List α → ℝ) (h : ∀ l, 0 ≤ f l) (k : ℕ) (d : List α) :
    0 ≤ paths f k d := by
  induction k generalizing d with
  | zero => exact h d
  | succ k ih =>
    rcases d with _ | ⟨a, d⟩
    · exact le_rfl
    · exact List.sum_nonneg fun y hy => by
        obtain ⟨t, _, rfl⟩ := mem_map.mp hy
        exact ih t

/-- `law d k` is a distribution. -/
lemma law_mem (d : List α) (hd : d ≠ []) (k : ℕ) : law d k ∈ simplex (Orders d) := by
  refine ⟨fun x => div_nonneg (paths_nonneg _ (fun l => by split_ifs <;> norm_num) k d)
    (by positivity), ?_⟩
  have e := event_law d k (fun _ => True)
  simp only [event, Finset.filter_true, ite_true] at e
  have p : pairs (fun _ _ => (1 : ℝ)) k [] d = (d.length : ℝ) ^ k :=
    pairs_one [] k [] d ⟨by simp, hd, fun h => absurd rfl h⟩
  rw [pairs_deck (fun _ => 1)] at p
  rw [e, show paths (fun _ => (1 : ℝ)) k d = _ from p]
  have : 0 < d.length := length_pos_iff.mpr hd
  field_simp

/-! ### Step 4: the part `1/j!` of all orders is in `B_j` -/

/-- A permutation of the cards that takes the marked cards from one order into another. -/
lemma relabel {b s : List α} (nb : b.Nodup) (p : s.Perm b) :
    ∃ e : Equiv.Perm α, b.map e = s ∧ (∀ x, e x ∈ b ↔ x ∈ b) ∧ ∀ x, x ∉ b → e x = x := by
  have ns : s.Nodup := p.nodup_iff.mpr nb
  let e0 : Equiv.Perm {x // x ∈ b} := (nb.getEquiv b).symm.trans
    ((finCongr p.length_eq.symm).trans ((ns.getEquiv s).trans
      (Equiv.subtypeEquivRight fun x => p.mem_iff)))
  refine ⟨Equiv.Perm.ofSubtype e0, ?_, fun x => ?_, fun x hx => ?_⟩
  · refine List.ext_getElem (by simp [p.length_eq]) fun i h1 h2 => ?_
    have hi : i < b.length := by simpa using h1
    rw [getElem_map, Equiv.Perm.ofSubtype_apply_of_mem _ (getElem_mem hi)]
    simp [e0, nb.idxOf_getElem]
  · exact Equiv.Perm.ofSubtype_apply_mem_iff_mem e0 x
  · exact Equiv.Perm.ofSubtype_apply_of_not_mem e0 hx

/-- Each order of the marked cards among themselves occurs equally often. -/
lemma equally {d b s : List α} (nd : d.Nodup) (nb : b.Nodup) (sub : ∀ x ∈ b, x ∈ d)
    (p : s.Perm b) :
    (d.permutations.toFinset.filter fun l => l.filter (· ∈ b) = s).card =
      (d.permutations.toFinset.filter fun l => l.filter (· ∈ b) = b).card := by
  obtain ⟨e, he, mem, fix⟩ := relabel nb p
  have keep (l : List α) (hl : l.Perm d) : (l.map e).Perm d := by
    have nl : (l.map e).Nodup := (hl.nodup_iff.mpr nd).map e.injective
    refine (subperm_of_subset nl fun y hy => ?_).perm_of_length_le (by simp [hl.length_eq])
    obtain ⟨x, hx, rfl⟩ := mem_map.mp hy
    by_cases h : x ∈ b
    · exact sub _ ((mem x).mpr h)
    · rw [fix x h]; exact hl.mem_iff.mp hx
  have filt (l : List α) : (l.map e).filter (· ∈ b) = (l.filter (· ∈ b)).map e := by
    rw [filter_map]
    congr 2
    funext x; simp [mem]
  symm
  refine Finset.card_bij (fun l _ => l.map e) (fun l hl => ?_)
    (fun l _ l' _ h => e.injective.list_map h) fun l hl => ?_
  · simp only [Finset.mem_filter, mem_toFinset, mem_permutations] at hl ⊢
    exact ⟨keep l hl.1, by rw [filt, hl.2, he]⟩
  · simp only [Finset.mem_filter, mem_toFinset, mem_permutations] at hl
    have back : (l.map e.symm).map e = l := by simp [map_map]
    refine ⟨l.map e.symm, ?_, back⟩
    simp only [Finset.mem_filter, mem_toFinset, mem_permutations]
    have f : (l.map e.symm).filter (· ∈ b) = b := by
      apply e.injective.list_map
      rw [← filt, back, hl.2, he]
    refine ⟨?_, f⟩
    have nl : (l.map e.symm).Nodup := (hl.1.nodup_iff.mpr nd).map e.symm.injective
    refine (subperm_of_subset nl fun y hy => ?_).perm_of_length_le (by simp [hl.1.length_eq])
    obtain ⟨x, hx, rfl⟩ := mem_map.mp hy
    by_cases h : e.symm x ∈ b
    · exact sub _ h
    · have := fix _ h
      rw [Equiv.apply_symm_apply] at this
      rw [← this]; exact hl.1.mem_iff.mp hx

/-- The part of `B_j` is `1/j!`. -/
lemma part (d : List α) (nd : d.Nodup) (j : ℕ) (hj : j ≤ d.length) :
    ((B d j).card : ℝ) / d.length.factorial = 1 / j.factorial := by
  let b := d.drop (d.length - j)
  have lb : b.length = j := by simp [b]; omega
  have nb : b.Nodup := nd.sublist (drop_sublist _ _)
  have self : d.filter (· ∈ b) = b := by
    have split : d.take (d.length - j) ++ b = d := take_append_drop _ _
    have dis := nd
    rw [← split, nodup_append'] at dis
    conv_lhs => rw [← split]
    rw [filter_append, filter_eq_nil_iff.mpr (by simpa using fun x hx => dis.2.2 hx),
      filter_eq_self.mpr (by simp), nil_append]
  let O := d.permutations.toFinset
  have cO : O.card = d.length.factorial := by
    rw [List.toFinset_card_of_nodup (nodup_permutations_iff.mpr nd), length_permutations]
  have cb : b.permutations.toFinset.card = j.factorial := by
    rw [List.toFinset_card_of_nodup (nodup_permutations_iff.mpr nb), length_permutations, lb]
  have cB : (B d j).card = (O.filter fun l => l.filter (· ∈ b) = b).card := by
    refine Finset.card_bij (fun x _ => x.val) (fun x hx => ?_) (fun x _ y _ h => Subtype.ext h)
      fun l hl => ?_
    · exact Finset.mem_filter.mpr ⟨x.property, (Finset.mem_filter.mp hx).2⟩
    · obtain ⟨h1, h2⟩ := Finset.mem_filter.mp hl
      exact ⟨⟨l, h1⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h2⟩, rfl⟩
  have tot : O.card = j.factorial * (B d j).card := by
    rw [Finset.card_eq_sum_card_fiberwise (f := fun l => l.filter (· ∈ b))
      (t := b.permutations.toFinset), cB, ← cb, ← smul_eq_mul, ← Finset.sum_const]
    · refine Finset.sum_congr rfl fun s hs => ?_
      exact equally nd nb (fun x hx => mem_of_mem_drop hx) (by simpa using hs)
    · intro l hl
      have hl : l.Perm d := by simpa [O] using hl
      have := hl.filter (· ∈ b)
      rw [self] at this
      simpa using this
  rw [← cO, tot]
  have : (B d j).card ≠ 0 := by
    intro h; rw [h, mul_zero, cO] at tot; exact Nat.factorial_ne_zero _ tot
  push_cast
  field_simp

/-- prob.mixing.top-to-random.proof -/
theorem top_to_random (d : List α) (nd : d.Nodup) (len : d.length = n) (hn : 1 ≤ n)
    (j : ℕ) (j1 : 1 ≤ j) (hj : j ≤ n) (c : ℝ) (_c0 : 0 ≤ c) (k : ℕ)
    (hk : (k : ℝ) ≤ n * Real.log n - c * n) :
    law d k ∈ simplex (Orders d) ∧ unif d ∈ simplex (Orders d) ∧
    1 - j * Real.exp (-c) ≤ event (law d k) (B d j) ∧
    ((B d j).card : ℝ) / n.factorial = 1 / j.factorial ∧
    1 - j * Real.exp (-c) - 1 / j.factorial ≤ tv (law d k) (unif d) := by
  have dn : d ≠ [] := by rintro rfl; simp at len; omega
  let bot := d.drop (d.length - j)
  let top := d.take (d.length - j)
  have split : top ++ bot = d := take_append_drop _ _
  have lb : bot.length = j := by simp [bot]; omega
  have i : Inv n bot top bot := by
    refine ⟨by rw [← length_append, split, len], by intro h; rw [h] at lb; simp at lb; omega,
      fun _ => ⟨fun x hx => ?_, filter_eq_self.mpr (by simp)⟩⟩
    have := nd
    rw [← split, nodup_append'] at this
    exact this.2.2 hx
  have n0 : (0 : ℝ) < n := by positivity
  have prob : 1 - j * Real.exp (-c) ≤ event (law d k) (B d j) := by
    rw [B, event_law d k (fun l => l.filter (· ∈ bot) = bot), len]
    have low : (n : ℝ) ^ k - pairs (fun _ v => if v.length = n then (1 : ℝ) else 0) k top bot ≤
        paths (fun l => if l.filter (· ∈ bot) = bot then 1 else 0) k d := by
      rw [← pairs_one bot k top bot i]
      have l := pairs_lin (fun _ _ => 1) (fun _ v => if v.length = n then (1 : ℝ) else 0) 1 (-1)
        k top bot
      have p := pairs_deck (fun l => if l.filter (· ∈ bot) = bot then (1 : ℝ) else 0) k top bot
      rw [split] at p
      rw [← p]
      refine le_trans (le_of_eq (by rw [l]; ring)) (pairs_mono (bot := bot) _ _ (fun u v i => ?_) k top bot i)
      by_cases h : v.length = n
      · simp only [h, ite_true]; split_ifs <;> norm_num
      · have : v.length < n := by have := i.1; omega
        simp [h, order i this]
    have up := top_reached hn bot c k hk top bot i
    rw [lb] at up
    have := div_le_div_of_nonneg_right low (by positivity : (0 : ℝ) ≤ (n : ℝ) ^ k)
    rw [sub_div, div_self (by positivity)] at this
    linarith
  have pt := part d nd j (by omega)
  have cardO : Fintype.card (Orders d) = d.length.factorial := by
    rw [Fintype.card_coe, List.toFinset_card_of_nodup (nodup_permutations_iff.mpr nd),
      length_permutations]
  have ev : event (unif d) (B d j) = 1 / j.factorial := by
    rw [← pt]; simp [event, unif]; ring
  refine ⟨law_mem d dn k, ⟨fun _ => by unfold unif; positivity, ?_⟩, prob, len ▸ pt, ?_⟩
  · simp only [unif, Finset.sum_const, Finset.card_univ, cardO, nsmul_eq_mul]
    field_simp
  · have := (le_abs_self _).trans (event_le_tv (law d k) (unif d) (B d j))
    rw [ev] at this
    linarith

end Arche.Lessons.Mixing.TopToRandom
