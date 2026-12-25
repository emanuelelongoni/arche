import TauCeti.GroupTheory.Perm.SwapFactors
import TauCeti.GroupTheory.Perm.Inversion
import Mathlib.Tactic

/-!
Certificates for the treatise "Every order once", first part: the walk through all orders, even and
odd rows, circles, and the blocks of eight on four bells.

A row of `n` bells is a permutation `r : Perm (Fin n)`: at the place `i` strikes the bell `r i`.
Places and bells are counted from `0`. Mathlib composes from the right, so `r * t` is the row in which
the place `i` has the bell that was at the place `t i`: a change `t` asks only for places.
-/

namespace Arche.Developments.Treatises.Bells

open Equiv Equiv.Perm Nat

/-! ### Rows and changes -/

/-- The exchange of the two neighbouring places `i` and `i + 1`. -/
def nb {n : ℕ} (i : ℕ) (h : i + 1 < n) : Perm (Fin n) := swap ⟨i, by omega⟩ ⟨i + 1, h⟩

/-- The row `s` comes from the row `r` by exchanging two neighbours. -/
def Exchange {n : ℕ} (r s : Perm (Fin n)) : Prop := ∃ (i : ℕ) (h : i + 1 < n), s = r * nb i h

/-- The row `s` comes from the row `r` by exchanging two pairs of neighbours, and the two pairs have no
place in common. -/
def TwoPairs {n : ℕ} (r s : Perm (Fin n)) : Prop :=
  ∃ (i j : ℕ) (hi : i + 1 < n) (hj : j + 1 < n), i + 1 < j ∧ s = r * nb i hi * nb j hj

/-- The same with three pairs. -/
def ThreePairs {n : ℕ} (r s : Perm (Fin n)) : Prop :=
  ∃ (i j k : ℕ) (hi : i + 1 < n) (hj : j + 1 < n) (hk : k + 1 < n), i + 1 < j ∧ j + 1 < k ∧
    s = r * nb i hi * nb j hj * nb k hk

/-- "Five bells have `120` orders. Seven have `5040`", and four have `24`. -/
theorem orders : Fintype.card (Perm (Fin 4)) = 24 ∧ Fintype.card (Perm (Fin 5)) = 120 ∧
    Fintype.card (Perm (Fin 7)) = 5040 := by
  simp [Fintype.card_perm, Nat.factorial]

/-! ### The walk -/

/-- The row `r` of `n` bells with a new largest bell put in at the place `p`. -/
def ins {n : ℕ} (p : Fin (n + 1)) (r : Perm (Fin n)) : Perm (Fin (n + 1)) :=
  (finSuccEquiv' p).trans ((optionCongr r).trans (finSuccEquiv' (Fin.last n)).symm)

lemma ins_self {n : ℕ} (p : Fin (n + 1)) (r : Perm (Fin n)) : ins p r p = Fin.last n := by
  simp [ins]

lemma ins_succAbove {n : ℕ} (p : Fin (n + 1)) (r : Perm (Fin n)) (i : Fin n) :
    ins p r (p.succAbove i) = (r i).castSucc := by
  simp [ins]

lemma ext_at {n : ℕ} (p : Fin (n + 1)) {f g : Perm (Fin (n + 1))} (h : f p = g p)
    (h' : ∀ i, f (p.succAbove i) = g (p.succAbove i)) : f = g := by
  ext1 x
  rcases Fin.eq_self_or_eq_succAbove p x with rfl | ⟨i, rfl⟩
  exacts [h, h' i]

/-- The new bell goes one place on, and the others keep their order. -/
lemma ins_move {n : ℕ} (p : ℕ) (h : p + 1 < n + 1) (r : Perm (Fin n)) :
    ins ⟨p, by omega⟩ r * nb p h = ins ⟨p + 1, h⟩ r := by
  apply ext_at ⟨p + 1, h⟩
  · rw [ins_self, Perm.mul_apply, nb, swap_apply_right, ins_self]
  · intro i
    rw [ins_succAbove, Perm.mul_apply, ← ins_succAbove ⟨p, by omega⟩]
    congr 1
    rw [nb, swap_apply_def]
    simp only [Fin.succAbove, Fin.lt_def, Fin.ext_iff]
    split_ifs <;> simp_all <;> omega

/-- The new bell stays, and two others change places. -/
lemma ins_others {n : ℕ} (p : Fin (n + 1)) (a b : Fin n) (r : Perm (Fin n)) :
    ins p r * swap (p.succAbove a) (p.succAbove b) = ins p (r * swap a b) := by
  apply ext_at p
  · rw [ins_self, Perm.mul_apply, swap_apply_of_ne_of_ne (Fin.ne_succAbove p a)
      (Fin.ne_succAbove p b), ins_self]
  · intro i
    rw [ins_succAbove, Perm.mul_apply, Perm.mul_apply, ← ins_succAbove p r,
      (Fin.succAbove_right_injective (p := p)).map_swap]

lemma exchange_symm {n : ℕ} {r s : Perm (Fin n)} (h : Exchange r s) : Exchange s r := by
  obtain ⟨i, h, rfl⟩ := h
  exact ⟨i, h, by simp [nb, mul_assoc]⟩

lemma ins_first {n : ℕ} {r s : Perm (Fin n)} (h : Exchange r s) : Exchange (ins 0 r) (ins 0 s) := by
  obtain ⟨i, h, rfl⟩ := h
  exact ⟨i + 1, by omega, by rw [nb, nb, ← ins_others]; rfl⟩

lemma ins_last {n : ℕ} {r s : Perm (Fin n)} (h : Exchange r s) :
    Exchange (ins (Fin.last n) r) (ins (Fin.last n) s) := by
  obtain ⟨i, h, rfl⟩ := h
  exact ⟨i, by omega, by rw [nb, nb, ← ins_others]; simp only [Fin.succAbove_last]; rfl⟩

lemma ins_surj {n : ℕ} (s : Perm (Fin (n + 1))) : ∃ p r, ins p r = s := by
  have hne : ∀ i, s ((s.symm (Fin.last n)).succAbove i) ≠ Fin.last n := fun i h => by
    have : (s.symm (Fin.last n)).succAbove i = s.symm (Fin.last n) := by
      exact ((symm_apply_eq s).2 h.symm).symm
    exact Fin.succAbove_ne _ i this
  let f : Fin n → Fin n := fun i => (s ((s.symm (Fin.last n)).succAbove i)).castPred (hne i)
  have hf : Function.Injective f := fun i j h => by
    have := congrArg Fin.castSucc h
    simpa [f] using this
  refine ⟨s.symm (Fin.last n), Equiv.ofBijective f (Finite.injective_iff_bijective.1 hf), ?_⟩
  apply ext_at (s.symm (Fin.last n))
  · rw [ins_self, apply_symm_apply]
  · intro i
    rw [ins_succAbove]
    simp [f]

/-- The place of the new bell: on even rounds it walks on, on odd rounds it walks back. -/
def spot (n k : ℕ) : Fin (n + 1) :=
  if k / (n + 1) % 2 = 0 then ⟨k % (n + 1), Nat.mod_lt _ (by omega)⟩
  else ⟨n - k % (n + 1), by omega⟩

lemma weave {n : ℕ} {w : ℕ → Perm (Fin n)} (hs : ∀ k, Exchange (w k) (w (k + 1))) (k : ℕ) :
    Exchange (ins (spot n k) (w (k / (n + 1)))) (ins (spot n (k + 1)) (w ((k + 1) / (n + 1)))) := by
  have hj : k % (n + 1) < n + 1 := Nat.mod_lt _ (by omega)
  have hk := Nat.div_add_mod k (n + 1)
  generalize hq : k / (n + 1) = q at *
  generalize hr : k % (n + 1) = j at *
  by_cases hjn : j = n
  · have h1 : (k + 1) / (n + 1) = q + 1 := by
      rw [show k + 1 = (n + 1) * (q + 1) by rw [← hk, hjn]; ring]
      exact Nat.mul_div_cancel_left _ (by omega)
    have h2 : (k + 1) % (n + 1) = 0 := by
      rw [show k + 1 = (n + 1) * (q + 1) by rw [← hk, hjn]; ring]
      exact Nat.mul_mod_right _ _
    rcases Nat.mod_two_eq_zero_or_one q with e | e
    · have a : spot n k = Fin.last n := by simp [spot, hq, hr, e, hjn, Fin.last]
      have b : spot n (k + 1) = Fin.last n := by
        simp [spot, h1, h2, show (q + 1) % 2 = 1 by omega, Fin.last]
      rw [a, b, h1]; exact ins_last (hs q)
    · have a : spot n k = 0 := by simp [spot, hq, hr, e, hjn]
      have b : spot n (k + 1) = 0 := by
        simp [spot, h1, h2, show (q + 1) % 2 = 0 by omega]
      rw [a, b, h1]; exact ins_first (hs q)
  · have h1 : (k + 1) / (n + 1) = q := by
      rw [← hk, add_assoc, Nat.mul_add_div (by omega), Nat.div_eq_of_lt (by omega), add_zero]
    have h2 : (k + 1) % (n + 1) = j + 1 := by
      rw [← hk, add_assoc, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
    rcases Nat.mod_two_eq_zero_or_one q with e | e
    · refine ⟨j, by omega, ?_⟩
      rw [h1]; simp only [spot, hq, hr, h1, h2, e, ite_true]
      rw [ins_move]
    · apply exchange_symm
      refine ⟨n - (j + 1), by omega, ?_⟩
      rw [h1]; simp only [spot, hq, hr, h1, h2, e, one_ne_zero, ite_false]
      rw [ins_move]
      congr 2; omega

lemma walk_aux (n : ℕ) (hn : 2 ≤ n) : ∃ w : ℕ → Perm (Fin n), (∀ k, w (k + n !) = w k) ∧
    (∀ k, Exchange (w k) (w (k + 1))) ∧ ∀ r, ∃ k < n !, w k = r := by
  induction n, hn using Nat.le_induction with
  | base =>
    refine ⟨fun k => nb 0 (by omega) ^ k, ?_, ?_, ?_⟩
    · intro k; show nb 0 _ ^ (k + 2 !) = _; rw [pow_add]; simp [nb, Nat.factorial, pow_two]
    · intro k; exact ⟨0, by omega, pow_succ _ _⟩
    · unfold nb; decide
  | succ n hn ih =>
    obtain ⟨w, hp, hs, ha⟩ := ih
    have hfac : (n + 1)! = (n + 1) * n ! := rfl
    have heven : n ! % 2 = 0 := Nat.mod_eq_zero_of_dvd (Nat.dvd_factorial (by omega) hn)
    refine ⟨fun k => ins (spot n k) (w (k / (n + 1))), ?_, weave hs, ?_⟩
    · intro k
      have h1 : (k + (n + 1)!) / (n + 1) = k / (n + 1) + n ! := by
        rw [hfac, Nat.add_mul_div_left _ _ (by omega)]
      have h2 : (k + (n + 1)!) % (n + 1) = k % (n + 1) := by rw [hfac, Nat.add_mul_mod_self_left]
      have h3 : (k / (n + 1) + n !) % 2 = k / (n + 1) % 2 := by omega
      simp only [spot, h1, h2, h3, hp]
    · intro s
      obtain ⟨p, r, rfl⟩ := ins_surj s
      obtain ⟨q, hq, rfl⟩ := ha r
      have key : ∀ j < n + 1, ((n + 1) * q + j) / (n + 1) = q ∧ ((n + 1) * q + j) % (n + 1) = j ∧
          (n + 1) * q + j < (n + 1)! := fun j hj => by
        refine ⟨by rw [Nat.mul_add_div (by omega), Nat.div_eq_of_lt hj, add_zero],
          by rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hj], ?_⟩
        rw [hfac]
        calc (n + 1) * q + j < (n + 1) * (q + 1) := by rw [mul_add]; omega
          _ ≤ _ := Nat.mul_le_mul_left _ hq
      have hp := p.isLt
      rcases Nat.mod_two_eq_zero_or_one q with e | e
      · obtain ⟨a, b, c⟩ := key p hp
        exact ⟨_, c, by simp [spot, a, b, e]⟩
      · obtain ⟨a, b, c⟩ := key (n - p) (by omega)
        refine ⟨_, c, ?_⟩
        simp only [spot, a, b, e, one_ne_zero, ite_false]
        congr 1
        ext; simp; omega

/-- `walk`. "For any number of bells one can go through all orders and return, exchanging two
neighbours at each step." The walk is a sequence of rows `w 0, w 1, ..., w (n !)`. Each step exchanges
two neighbours, the last step comes back to the first row, and every order is met exactly once before
that. For `n = 2` the walk goes over to the other order and back by the same exchange. For `n = 1` there
are no neighbours and no step, so `2 ≤ n` is asked. -/
theorem walk (n : ℕ) (hn : 2 ≤ n) : ∃ w : ℕ → Perm (Fin n),
    (∀ k < n !, Exchange (w k) (w (k + 1))) ∧ w (n !) = w 0 ∧
      ∀ r : Perm (Fin n), ∃! k, k < n ! ∧ w k = r := by
  obtain ⟨w, hp, hs, ha⟩ := walk_aux n hn
  refine ⟨w, fun k _ => hs k, by simpa using hp 0, ?_⟩
  have hsur : Function.Surjective fun k : Fin (n !) => w k := fun r => by
    obtain ⟨k, hk, h⟩ := ha r
    exact ⟨⟨k, hk⟩, h⟩
  have hinj := ((Fintype.bijective_iff_surjective_and_card _).2
    ⟨hsur, by simp [Fintype.card_perm]⟩).injective
  intro r
  obtain ⟨k, hk, rfl⟩ := ha r
  refine ⟨k, ⟨hk, rfl⟩, fun l hl => ?_⟩
  exact congrArg Fin.val (@hinj ⟨l, hl.1⟩ ⟨k, hk⟩ hl.2)

/-! ### Even and odd -/

/-- The number of pairs of places in which the larger bell comes first. -/
def count {n : ℕ} (r : Perm (Fin n)) : ℕ :=
  (Finset.univ.filter fun p : Fin n × Fin n => p.1 < p.2 ∧ r p.2 < r p.1).card

/-- A row is even if this count is even, and odd if not. -/
def EvenRow {n : ℕ} (r : Perm (Fin n)) : Prop := Even (count r)

instance {n : ℕ} (r : Perm (Fin n)) : Decidable (EvenRow r) := inferInstanceAs (Decidable (Even _))

/-- The parity by pairs is the sign in the sense of Mathlib. -/
lemma sign_eq {n : ℕ} (r : Perm (Fin n)) : sign r = (-1) ^ count r := by
  rw [TauCeti.sign_eq_neg_one_pow_card_inversion, Finset.inversions_univ]; rfl

lemma units_even (k : ℕ) : (-1 : ℤˣ) ^ k = 1 ↔ Even k := neg_one_pow_eq_one_iff_even (by decide)

lemma evenRow_iff {n : ℕ} (r : Perm (Fin n)) : EvenRow r ↔ sign r = 1 := by
  rw [sign_eq, units_even]; rfl

lemma sign_nb {n : ℕ} (i : ℕ) (h : i + 1 < n) : sign (nb i h) = -1 :=
  sign_swap (by simp [Fin.ext_iff])

lemma nb_sq {n : ℕ} (i : ℕ) (h : i + 1 < n) : nb i h * nb i h = 1 := swap_mul_self _ _

/-- The pairs with the larger bell first, without the pair of the places `i` and `i + 1`. -/
def others {n : ℕ} (i : ℕ) (r : Perm (Fin n)) : Finset (Fin n × Fin n) :=
  Finset.univ.filter fun p => p.1 < p.2 ∧ r p.2 < r p.1 ∧ ¬(p.1.val = i ∧ p.2.val = i + 1)

lemma mem_others {n : ℕ} {i : ℕ} {r : Perm (Fin n)} {p : Fin n × Fin n} :
    p ∈ others i r ↔ p.1 < p.2 ∧ r p.2 < r p.1 ∧ ¬(p.1.val = i ∧ p.2.val = i + 1) := by
  simp [others]

lemma nb_lt {n : ℕ} {i : ℕ} (h : i + 1 < n) {a b : Fin n} (hab : a < b)
    (hne : ¬(a.val = i ∧ b.val = i + 1)) :
    nb i h a < nb i h b ∧ ¬((nb i h a).val = i ∧ (nb i h b).val = i + 1) := by
  simp only [nb, swap_apply_def, Fin.lt_def, Fin.ext_iff] at *
  split_ifs <;> simp_all <;> omega

/-- The other pairs only change their names. -/
lemma card_others {n : ℕ} {i : ℕ} (h : i + 1 < n) (r : Perm (Fin n)) :
    (others i (r * nb i h)).card = (others i r).card := by
  have inv : ∀ a, nb i h (nb i h a) = a := fun a => by
    rw [← Perm.mul_apply, nb_sq, Perm.one_apply]
  refine Finset.card_bij' (fun p _ => (nb i h p.1, nb i h p.2)) (fun p _ => (nb i h p.1, nb i h p.2))
    ?_ ?_ (fun p _ => by simp [inv]) (fun p _ => by simp [inv])
  · intro p hp
    simp only [mem_others, Perm.mul_apply] at hp ⊢
    exact ⟨(nb_lt h hp.1 hp.2.2).1, hp.2.1, (nb_lt h hp.1 hp.2.2).2⟩
  · intro p hp
    simp only [mem_others, Perm.mul_apply, inv] at hp ⊢
    exact ⟨(nb_lt h hp.1 hp.2.2).1, hp.2.1, (nb_lt h hp.1 hp.2.2).2⟩

lemma count_eq {n : ℕ} {i : ℕ} (h : i + 1 < n) (r : Perm (Fin n)) :
    count r = (others i r).card + if r ⟨i + 1, h⟩ < r ⟨i, by omega⟩ then 1 else 0 := by
  have : others i r = (Finset.univ.filter fun p : Fin n × Fin n => p.1 < p.2 ∧ r p.2 < r p.1).erase
      (⟨i, by omega⟩, ⟨i + 1, h⟩) := by
    ext p
    simp only [others, Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, true_and, ne_eq,
      Prod.ext_iff, Fin.ext_iff]
    tauto
  rw [this, count]
  split_ifs with hr
  · exact (Finset.card_erase_add_one (by simpa using hr)).symm
  · rw [Finset.erase_eq_of_notMem (by simpa using hr), add_zero]

/-- `parity`. "The count goes up by one or down by one", and "each exchange of two neighbours turns even
into odd and odd into even". -/
theorem parity {n : ℕ} {r s : Perm (Fin n)} (h : Exchange r s) :
    (count s = count r + 1 ∨ count r = count s + 1) ∧ (EvenRow s ↔ ¬ EvenRow r) := by
  have key : count s = count r + 1 ∨ count r = count s + 1 := by
    obtain ⟨i, h, rfl⟩ := h
    rw [count_eq h r, count_eq h (r * nb i h), card_others]
    have hne : r ⟨i, by omega⟩ ≠ r ⟨i + 1, h⟩ := r.injective.ne (by simp [Fin.ext_iff])
    simp only [Perm.mul_apply, nb, swap_apply_left, swap_apply_right]
    rcases hne.lt_or_gt with a | a <;> simp [a, a.not_gt]
  refine ⟨key, ?_⟩
  unfold EvenRow
  rcases key with e | e <;> rw [e, Nat.even_add_one]
  exact not_not.symm

/-- For two bells or more there are as many even orders as odd ones. -/
theorem as_many (n : ℕ) (hn : 2 ≤ n) : (Finset.univ.filter fun r : Perm (Fin n) => EvenRow r).card =
    (Finset.univ.filter fun r : Perm (Fin n) => ¬ EvenRow r).card := by
  refine Finset.card_bij' (fun r _ => r * nb 0 (by omega)) (fun r _ => r * nb 0 (by omega))
    ?_ ?_ (fun r _ => by rw [mul_assoc, nb_sq, mul_one])
    (fun r _ => by rw [mul_assoc, nb_sq, mul_one])
  all_goals
    intro r hr
    have := (parity (r := r) ⟨0, by omega, rfl⟩).2
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr ⊢
    tauto

/-- Half of the orders of five bells are even: `60` of `120`. The other `60` are odd. -/
theorem half_even : (Finset.univ.filter fun r : Perm (Fin 5) => EvenRow r).card = 60 ∧
    (Finset.univ.filter fun r : Perm (Fin 5) => ¬ EvenRow r).card = 60 ∧
    Fintype.card (Perm (Fin 5)) = 120 := by
  have h120 : Fintype.card (Perm (Fin 5)) = 120 := orders.2.1
  have heq := as_many 5 (by omega)
  have hsum := Finset.card_filter_add_card_filter_not
    (s := (Finset.univ : Finset (Perm (Fin 5)))) (fun r => EvenRow r)
  rw [Finset.card_univ, h120] at hsum
  omega

/-- Two pairs at once keep the parity, for any number of bells. -/
theorem twoPairs_keep {n : ℕ} {r s : Perm (Fin n)} (h : TwoPairs r s) : EvenRow s ↔ EvenRow r := by
  obtain ⟨i, j, hi, hj, -, rfl⟩ := h
  simp [evenRow_iff, sign_nb]

/-- "With seven bells one can exchange three pairs at each step. Three is odd. So even and odd rows take
turns." The first part says that three such pairs exist on seven bells. -/
theorem threePairs_turn : (∀ r : Perm (Fin 7), ∃ s, ThreePairs r s) ∧
    ∀ {n : ℕ} {r s : Perm (Fin n)}, ThreePairs r s → (EvenRow s ↔ ¬ EvenRow r) := by
  refine ⟨fun r => ⟨_, 0, 2, 4, by omega, by omega, by omega, by omega, by omega, rfl⟩, ?_⟩
  rintro n r s ⟨i, j, k, hi, hj, hk, -, -, rfl⟩
  rw [evenRow_iff, evenRow_iff]
  rcases Int.units_eq_one_or (sign r) with e | e <;> simp [sign_nb, e]

/-- `half`. Five bells ring any sequence of rows, finite or not, and at each step two pairs change
places. "Then every row is even, if the first one is. Half of the orders are even. So such a rule cannot
ring more than `60` of the `120`." The bound holds for an odd first row too. -/
theorem half (w : ℕ → Perm (Fin 5)) (h : ∀ k, TwoPairs (w k) (w (k + 1))) :
    (EvenRow (w 0) → ∀ k, EvenRow (w k)) ∧
    (Finset.univ.filter fun r : Perm (Fin 5) => EvenRow r).card = 60 ∧
    Fintype.card (Perm (Fin 5)) = 120 ∧ (Set.range w).ncard ≤ 60 := by
  have all : ∀ k, (EvenRow (w k) ↔ EvenRow (w 0)) := fun k => by
    induction k with
    | zero => rfl
    | succ k ih => exact (twoPairs_keep (h k)).trans ih
  refine ⟨fun h0 k => (all k).2 h0, half_even.1, half_even.2.2, ?_⟩
  by_cases h0 : EvenRow (w 0)
  · rw [← half_even.1, ← Set.ncard_coe_finset]
    exact Set.ncard_le_ncard (by rintro _ ⟨k, rfl⟩; simpa using (all k).2 h0) (Set.toFinite _)
  · rw [← half_even.2.1, ← Set.ncard_coe_finset]
    exact Set.ncard_le_ncard (by rintro _ ⟨k, rfl⟩; simpa using fun e => h0 ((all k).1 e))
      (Set.toFinite _)

/-! ### Circles -/

/-- The number of circles of a permutation. Two points are on one circle if the arrows lead from one to
the other, and a point that stays is a circle alone. -/
noncomputable def circles {α : Type*} (σ : Perm α) : ℕ := Nat.card (Quotient (SameCycle.setoid σ))

lemma circles_eq {α : Type*} (σ : Perm α) : circles σ = TauCeti.orbitCount σ :=
  (TauCeti.orbitCount_def σ).symm

section
variable {α : Type*} [Fintype α] [DecidableEq α]

/-- The points `a` and `b` exchange their arrows: afterwards `a` is sent where `b` was sent. -/
def exchangeArrows (σ : Perm α) (a b : α) : Perm α := σ * swap a b

omit [Fintype α] in
lemma exchange_back (σ : Perm α) (a b : α) : exchangeArrows (exchangeArrows σ a b) a b = σ := by
  simp [exchangeArrows, mul_assoc]

/-- Two different circles are joined, and nothing else happens. -/
lemma joined (σ : Perm α) {a b : α} (h : ¬ σ.SameCycle a b) :
    (exchangeArrows σ a b).SameCycle a b ∧ ∀ x y, (exchangeArrows σ a b).SameCycle x y ↔
      σ.SameCycle x y ∨ ((σ.SameCycle a x ∨ σ.SameCycle b x) ∧ (σ.SameCycle a y ∨ σ.SameCycle b y)) := by
  have e : exchangeArrows σ a b = swap (σ a) (σ b) * σ := mul_swap_eq_swap_mul _ _ _
  have h' : ¬ σ.SameCycle (σ a) (σ b) := by rwa [sameCycle_apply_left, sameCycle_apply_right]
  have m := TauCeti.sameCycle_swap_mul_of_mem_periodicPts_of_not_sameCycle
    (σ.injective.mem_periodicPts _) h'
  have old : ∀ {x y}, σ.SameCycle x y → (exchangeArrows σ a b).SameCycle x y := fun hxy => by
    rw [e]; exact m.swap_mul_of_sameCycle hxy
  have hab : (exchangeArrows σ a b).SameCycle a b := by
    have a1 : (exchangeArrows σ a b).SameCycle a (σ a) := old ⟨1, by simp⟩
    have b1 : (exchangeArrows σ a b).SameCycle b (σ b) := old ⟨1, by simp⟩
    rw [← e] at m
    exact a1.trans (m.trans b1.symm)
  refine ⟨hab, fun x y => ⟨fun hxy => ?_, ?_⟩⟩
  · rw [e] at hxy
    have := hxy.sameCycle_or_of_swap_mul
    simp only [sameCycle_apply_right] at this
    rwa [sameCycle_comm (x := x) (y := a), sameCycle_comm (x := x) (y := b),
      sameCycle_comm (x := y) (y := a), sameCycle_comm (x := y) (y := b)] at this
  · rintro (hxy | ⟨hx, hy⟩)
    · exact old hxy
    · have ax : (exchangeArrows σ a b).SameCycle a x := hx.elim old fun h => hab.trans (old h)
      have ay : (exchangeArrows σ a b).SameCycle a y := hy.elim old fun h => hab.trans (old h)
      exact ax.symm.trans ay

/-- `cut`. "Now let two points exchange their arrows. If they were on one circle, it is cut in two. If
they were on two circles, these are joined." The first part says what the exchange is. The second: from
one circle come two different ones, which together have the same points, and there is one circle more.
The third: from two circles comes one with the points of both, and there is one circle fewer. The last
says that the other circles stay as they were. -/
theorem cut (σ : Perm α) {a b : α} (hab : a ≠ b) :
    (exchangeArrows σ a b a = σ b ∧ exchangeArrows σ a b b = σ a ∧
      ∀ x, x ≠ a → x ≠ b → exchangeArrows σ a b x = σ x) ∧
    (σ.SameCycle a b → ¬ (exchangeArrows σ a b).SameCycle a b ∧
      (∀ x, σ.SameCycle a x ↔
        (exchangeArrows σ a b).SameCycle a x ∨ (exchangeArrows σ a b).SameCycle b x) ∧
      circles (exchangeArrows σ a b) = circles σ + 1) ∧
    (¬ σ.SameCycle a b → (exchangeArrows σ a b).SameCycle a b ∧
      (∀ x, (exchangeArrows σ a b).SameCycle a x ↔ σ.SameCycle a x ∨ σ.SameCycle b x) ∧
      circles (exchangeArrows σ a b) + 1 = circles σ) ∧
    (∀ x, ¬ σ.SameCycle a x → ¬ σ.SameCycle b x →
      ∀ y, (exchangeArrows σ a b).SameCycle x y ↔ σ.SameCycle x y) := by
  have split : σ.SameCycle a b → ¬ (exchangeArrows σ a b).SameCycle a b := fun h hn => by
    have h1 := TauCeti.orbitCount_mul_swap_of_sameCycle hab h
    have h2 := TauCeti.orbitCount_mul_swap_of_sameCycle hab hn
    have h3 := exchange_back σ a b
    unfold exchangeArrows at h2 h3
    rw [h3] at h2
    omega
  refine ⟨⟨by simp [exchangeArrows], by simp [exchangeArrows], fun x ha hb => by
    simp [exchangeArrows, swap_apply_of_ne_of_ne ha hb]⟩, fun h => ⟨split h, fun x => ?_, ?_⟩,
    fun h => ⟨(joined σ h).1, fun x => ?_, ?_⟩, fun x ha hb y => ?_⟩
  · have := (joined _ (split h)).2 a x
    rw [exchange_back] at this
    rw [this]
    have r := SameCycle.refl (exchangeArrows σ a b) a
    tauto
  · rw [circles_eq, circles_eq]; exact TauCeti.orbitCount_mul_swap_of_sameCycle hab h
  · rw [(joined σ h).2]
    have r := SameCycle.refl σ a
    tauto
  · rw [circles_eq, circles_eq]; exact TauCeti.orbitCount_mul_swap_add_one_of_not_sameCycle h
  · by_cases h : σ.SameCycle a b
    · have := (joined _ (split h)).2 x y
      have hx := (joined _ (split h)).2 a x
      rw [exchange_back] at this hx
      have r := SameCycle.refl (exchangeArrows σ a b) a
      tauto
    · rw [(joined σ h).2]; tauto

/-- `circles`, for any finite set, with the sign of Mathlib. "With no exchange, `n` points are `n`
circles." "A permutation of `n` points with `c` circles is even exactly if `n - c` is even." There are
never more circles than points, so the subtraction is the usual one. -/
theorem circles_sign (σ : Perm α) : circles (1 : Perm α) = Fintype.card α ∧
    circles σ ≤ Fintype.card α ∧ (sign σ = 1 ↔ Even (Fintype.card α - circles σ)) := by
  have h1 : circles (1 : Perm α) = Fintype.card α := by
    rw [circles_eq, TauCeti.orbitCount_one, Nat.card_eq_fintype_card]
  refine ⟨h1, ?_, ?_⟩
  · rw [← Nat.card_eq_fintype_card, circles_eq]; exact σ.orbitCount_le_card
  · rw [σ.sign_eq_neg_one_pow_card_sub_orbitCount, units_even, circles_eq]

end

/-- `circles`. "A permutation of `n` points with `c` circles is even exactly if `n - c` is even." Here
even is meant by counting pairs, as the text defines it. -/
theorem circles_parity {n : ℕ} (r : Perm (Fin n)) :
    circles (1 : Perm (Fin n)) = n ∧ circles r ≤ n ∧ (EvenRow r ↔ Even (n - circles r)) := by
  simpa [evenRow_iff] using circles_sign r

/-- "A single circle of five points is therefore even." -/
theorem five (r : Perm (Fin 5)) (h : circles r = 1) : EvenRow r := by
  rw [(circles_parity r).2.2, h]; decide

/-- "To exchange two bells with `k` others between them takes `2k + 1` exchanges of neighbours." It can
be done with so many, and not with fewer. -/
theorem far {n : ℕ} (i k : ℕ) (h : i + k + 1 < n) :
    (∃ l : List (Perm (Fin n)), l.length = 2 * k + 1 ∧ (∀ t ∈ l, ∃ j hj, t = nb j hj) ∧
      l.prod = swap ⟨i, by omega⟩ ⟨i + k + 1, h⟩) ∧
    ∀ l : List (Perm (Fin n)), (∀ t ∈ l, ∃ j hj, t = nb j hj) →
      l.prod = swap ⟨i, by omega⟩ ⟨i + k + 1, h⟩ → 2 * k + 1 ≤ l.length := by
  constructor
  · induction k with
    | zero => exact ⟨[nb i h], by simp, by simpa using ⟨i, h, rfl⟩, by simp [nb]⟩
    | succ k ih =>
      obtain ⟨l, hl, ht, hp⟩ := ih (by omega)
      refine ⟨nb (i + k + 1) h :: (l ++ [nb (i + k + 1) h]), by simp [hl]; ring, ?_, ?_⟩
      · intro t hm
        simp only [List.mem_cons, List.mem_append, List.not_mem_nil, or_false] at hm
        rcases hm with rfl | hm | rfl
        exacts [⟨_, h, rfl⟩, ht t hm, ⟨_, h, rfl⟩]
      · rw [List.prod_cons, List.prod_append, hp, List.prod_singleton, ← mul_assoc]
        unfold nb
        rw [swap_mul_swap_mul_swap (by simp [Fin.ext_iff]; omega) (by simp [Fin.ext_iff]; omega),
          swap_comm]
        rfl
  · intro l hl hp
    have up : ∀ l : List (Perm (Fin n)), (∀ t ∈ l, ∃ j hj, t = nb j hj) → count l.prod ≤ l.length := by
      intro l
      induction l using List.reverseRecOn with
      | nil =>
        intro _
        have : count (1 : Perm (Fin n)) = 0 :=
          Finset.card_eq_zero.2 (Finset.filter_eq_empty_iff.2 fun p _ hp => lt_asymm hp.1 hp.2)
        simp [this]
      | append_singleton l t ih =>
        intro ht
        obtain ⟨j, hj, e⟩ := ht t (by simp)
        have := (parity (r := l.prod) (s := (l ++ [t]).prod) ⟨j, hj, by simp [e]⟩).1
        have := ih fun u hu => ht u (by simp [hu])
        simp only [List.length_append, List.length_singleton]
        omega
    refine le_trans ?_ (up l hl)
    rw [hp, count, ← Finset.card_range (2 * k + 1)]
    let f : ℕ → Fin n × Fin n := fun t => if t ≤ k then
      (⟨i, by omega⟩, ⟨min (i + 1 + t) (i + k + 1), by omega⟩) else
      (⟨min (i + (t - k)) (i + k), by omega⟩, ⟨i + k + 1, h⟩)
    refine Finset.card_le_card_of_injOn f ?_ ?_
    · intro t ht
      have ht := Finset.mem_range.1 (Finset.mem_coe.1 ht)
      simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq, f]
      split_ifs with c <;> simp only [swap_apply_def, Fin.lt_def, Fin.ext_iff] <;>
        refine ⟨by omega, ?_⟩ <;> split_ifs <;> simp_all <;> omega
    · intro t ht u hu e
      have ht := Finset.mem_range.1 (Finset.mem_coe.1 ht)
      have hu := Finset.mem_range.1 (Finset.mem_coe.1 hu)
      simp only [f] at e
      split_ifs at e <;> simp only [Prod.ext_iff, Fin.ext_iff] at e <;> omega

/-! ### Rooms of one size -/

/-- Exchange both pairs of four bells. -/
def both : Perm (Fin 4) := nb 0 (by omega) * nb 2 (by omega)

/-- Exchange the middle two. -/
def middle : Perm (Fin 4) := nb 1 (by omega)

/-- The rule, started at the row `r`: "exchange both pairs, then the middle two, then both pairs, and so
on". -/
def hunt (r : Perm (Fin 4)) : ℕ → Perm (Fin 4)
  | 0 => r
  | k + 1 => hunt r k * if k % 2 = 0 then both else middle

/-- The eight rows that the rule rings from `r`. -/
def block (r : Perm (Fin 4)) : Finset (Perm (Fin 4)) := (Finset.range 8).image (hunt r)

lemma hunt_eq (r : Perm (Fin 4)) (k : ℕ) : hunt r k = r * hunt 1 k := by
  induction k with
  | zero => simp [hunt]
  | succ k ih => rw [hunt, ih, mul_assoc]; rfl

lemma mem_block {r s : Perm (Fin 4)} : s ∈ block r ↔ r⁻¹ * s ∈ block 1 := by
  simp only [block, Finset.mem_image]
  refine exists_congr fun k => and_congr_right fun _ => ?_
  rw [hunt_eq r, eq_inv_mul_iff_mul_eq]

set_option maxRecDepth 100000 in
lemma block_mul : ∀ a ∈ block 1, ∀ b ∈ block 1, a * b ∈ block 1 := by decide

set_option maxRecDepth 100000 in
lemma block_inv : ∀ a ∈ block 1, a⁻¹ ∈ block 1 := by decide

lemma block_card (r : Perm (Fin 4)) : (block r).card = 8 := by
  have h : block r = (block 1).image (r * ·) := by
    simp only [block, Finset.image_image]
    exact Finset.image_congr fun k _ => hunt_eq r k
  rw [h, Finset.card_image_of_injective _ (mul_right_injective r)]
  decide

/-- The rows of the block that begins with rounds, as a subgroup. -/
def H : Subgroup (Perm (Fin 4)) where
  carrier := block 1
  one_mem' := Finset.mem_image.2 ⟨0, by simp, rfl⟩
  mul_mem' := fun {a b} ha hb => block_mul a ha b hb
  inv_mem' := fun {a} ha => block_inv a ha

lemma mem_H {r s : Perm (Fin 4)} : s ∈ block r ↔ r⁻¹ * s ∈ H := mem_block

lemma self_mem (r : Perm (Fin 4)) : r ∈ block r := Finset.mem_image.2 ⟨0, by simp, rfl⟩

lemma block_eq {r s : Perm (Fin 4)} (h : s ∈ block r) : block s = block r := by
  ext t
  rw [mem_H] at h ⊢
  rw [mem_H, show r⁻¹ * t = r⁻¹ * s * (s⁻¹ * t) by group, H.mul_mem_cancel_left h]

lemma fibre (r : Perm (Fin 4)) : (Finset.univ.filter fun s => block s = block r).card = 8 := by
  have : (Finset.univ.filter fun s => block s = block r) = block r := by
    ext s
    rw [Finset.mem_filter_univ]
    exact ⟨fun e => e ▸ self_mem s, block_eq⟩
  rw [this, block_card]

/-- What one block looks like, wherever it starts. "After `8` rows the bells are at home, and `16` orders
have not been heard." The eight rows are different. "Each bell walks to the back and to the front again":
it stands in each place twice. -/
theorem one_block (r : Perm (Fin 4)) : hunt r 8 = r ∧ (block r).card = 8 ∧
    (Finset.univ \ block r).card = 16 ∧
    ∀ bell place : Fin 4, ((Finset.range 8).filter fun k => hunt r k place = bell).card = 2 := by
  have h8 : hunt 1 8 = 1 := by decide
  have h2 : ∀ bell place : Fin 4,
      ((Finset.range 8).filter fun k => hunt 1 k place = bell).card = 2 := by decide
  refine ⟨by rw [hunt_eq, h8, mul_one], block_card r, ?_, fun bell place => ?_⟩
  · rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), block_card, Finset.card_univ, orders.1]
  · rw [← h2 (r⁻¹ bell) place]
    congr 1
    refine Finset.filter_congr fun k _ => ?_
    rw [hunt_eq r, Perm.mul_apply, Perm.eq_inv_iff_eq]

/-- `rooms`. "Two such blocks are the same or have no row in common, for from any row of a block the rule
leads round the whole block. The `24` orders fall into three rooms of eight. These are cosets." In turn:
the rule started at any row of a block rings that block; two blocks are equal or disjoint; every order is
in a block; there are exactly three blocks, of eight rows each; and the blocks are the left cosets of the
subgroup that the two changes generate. -/
theorem rooms : (∀ r, ∀ s ∈ block r, block s = block r) ∧
    (∀ r s, block r = block s ∨ Disjoint (block r) (block s)) ∧
    (∀ r, r ∈ block r) ∧ (Finset.univ.image block).card = 3 ∧ (∀ r, (block r).card = 8) ∧
    Fintype.card (Perm (Fin 4)) = 24 ∧
    ∀ r s, s ∈ block r ↔ r⁻¹ * s ∈ Subgroup.closure {both, middle} := by
  have hH : Subgroup.closure {both, middle} = H := by
    apply le_antisymm
    · rw [Subgroup.closure_le]
      rintro x (rfl | rfl)
      · exact Finset.mem_image.2 ⟨1, by simp, by simp [hunt]⟩
      · exact Finset.mem_image.2 ⟨7, by simp, by decide⟩
    · intro x hx
      obtain ⟨k, -, rfl⟩ := Finset.mem_image.1 (show x ∈ block 1 from hx)
      clear hx
      induction k with
      | zero => exact one_mem _
      | succ k ih =>
        refine mul_mem ih ?_
        split_ifs
        exacts [Subgroup.subset_closure (by simp), Subgroup.subset_closure (by simp)]
  refine ⟨fun r s h => block_eq h, fun r s => ?_, self_mem, ?_, block_card, orders.1,
    fun r s => by rw [hH, mem_H]⟩
  · by_cases h : Disjoint (block r) (block s)
    · exact Or.inr h
    · obtain ⟨t, h1, h2⟩ := Finset.not_disjoint_iff.1 h
      exact Or.inl ((block_eq h1).symm.trans (block_eq h2))
  · have h := Finset.card_eq_sum_card_image block Finset.univ
    rw [Finset.sum_const_nat fun b hb => by
      obtain ⟨r, -, rfl⟩ := Finset.mem_image.1 hb
      exact fibre r, Finset.card_univ, orders.1] at h
    omega

end Arche.Developments.Treatises.Bells
