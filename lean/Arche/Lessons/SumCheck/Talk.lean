import Arche.Lessons.SumCheck.Verifier

/-!
# The conversation with the verifier for clauses

A prover for the verifier of `Verifier` gives a prover for the protocol of `Counting`. The probability
that the verifier accepts is the probability, for uniform random numbers of the rounds, that the
tests at the end succeed, and these are the tests of the protocol.
-/

namespace Arche.Lessons.SumCheck.Talk

open Arche.Lessons.Complexity Modular Clauses Verifier
open IP hiding Word
open Arche.Lessons.RandomBits.Shared (chance chance_eq chance_equiv chance_mono)
open Computability (encodeNat)

/-! ### Messages -/

section messages
variable (P : Prover) (B : ℕ) (x : Word)

/-- The messages after `k` times sending `w` and reading the answer. -/
def asks (w : Word) : ℕ → List Word → List Word
  | 0, ms => ms
  | k + 1, ms => asks w k (ms ++ [w, (P x (ms ++ [w])).take B])

/-- The messages after rounds with the random numbers `u`: in each round the last random number is
told and `m + 1` answers are read, and then the next random number is chosen. -/
def play (m : ℕ) : List ℕ → List ℕ → List Word → List Word
  | _, [], ms => ms
  | cs, r :: u, ms => play m (cs ++ [r]) u (asks P B x (tell cs) (m + 1) ms)

variable {P B x}

lemma asks_prefix (w : Word) (k : ℕ) (ms : List Word) : ms <+: asks P B x w k ms := by
  induction k generalizing ms with
  | zero => exact List.prefix_rfl
  | succ k ih => exact (List.prefix_append _ _).trans (ih _)

lemma asks_length (w : Word) (k : ℕ) (ms : List Word) :
    (asks P B x w k ms).length = ms.length + 2 * k := by
  induction k generalizing ms with
  | zero => rfl
  | succ k ih => rw [asks, ih]; simp; omega

lemma asks_succ (w : Word) (k : ℕ) (ms : List Word) : asks P B x w (k + 1) ms =
    asks P B x w k ms ++ [w, (P x (asks P B x w k ms ++ [w])).take B] := by
  induction k generalizing ms with
  | zero => rfl
  | succ k ih => rw [asks, ih]; rfl

lemma asks_mono (w : Word) {k l : ℕ} (h : k ≤ l) (ms : List Word) :
    asks P B x w k ms <+: asks P B x w l ms := by
  induction l, h using Nat.le_induction with
  | base => exact List.prefix_rfl
  | succ l _ ih => rw [asks_succ]; exact ih.trans (List.prefix_append _ _)

lemma get_of_prefix {l l' : List Word} (h : l <+: l') {i : ℕ} (hi : i < l.length) :
    l'[i]? = l[i]? := by
  obtain ⟨s, rfl⟩ := h
  exact List.getElem?_append_left hi

/-- The answer number `k`. -/
lemma asks_answer (w : Word) {k l : ℕ} (h : k < l) (ms : List Word) :
    (asks P B x w l ms)[ms.length + 2 * k + 1]? =
      some ((P x (asks P B x w k ms ++ [w])).take B) := by
  rw [get_of_prefix (asks_mono w h ms) (by rw [asks_length]; omega), asks_succ,
    List.getElem?_append_right (by rw [asks_length]; omega), asks_length]
  simp [show ms.length + 2 * k + 1 - (ms.length + 2 * k) = 1 by omega]

/-- The first message is `w`. -/
lemma asks_word (w : Word) {l : ℕ} (h : 0 < l) (ms : List Word) :
    (asks P B x w l ms)[ms.length]? = some w := by
  rw [get_of_prefix (asks_mono w h ms) (by rw [asks_length]; omega)]
  simp [asks]

lemma play_append (m : ℕ) (cs u v : List ℕ) (ms : List Word) :
    play P B x m cs (u ++ v) ms = play P B x m (cs ++ u) v (play P B x m cs u ms) := by
  induction u generalizing cs ms with
  | nil => simp [play]
  | cons r u ih => rw [List.cons_append, play, play, ih]; simp

lemma play_prefix (m : ℕ) (cs u : List ℕ) (ms : List Word) : ms <+: play P B x m cs u ms := by
  induction u generalizing cs ms with
  | nil => exact List.prefix_rfl
  | cons r u ih => exact (asks_prefix _ _ _).trans (ih _ _)

lemma play_length (m : ℕ) (cs u : List ℕ) (ms : List Word) :
    (play P B x m cs u ms).length = ms.length + 2 * (u.length * (m + 1)) := by
  induction u generalizing cs ms with
  | nil => simp [play]
  | cons r u ih => rw [play, ih, asks_length, List.length_cons, Nat.succ_mul u.length]; omega

variable (P B x)

/-- The messages up to the end of the round that follows the random numbers `u`. -/
def upTo (m : ℕ) (cs u : List ℕ) (ms : List Word) : List Word :=
  asks P B x (tell (cs ++ u)) (m + 1) (play P B x m cs u ms)

variable {P B x}

lemma upTo_play (m : ℕ) (cs u : List ℕ) (ms : List Word) {i : ℕ} (hi : i < u.length) :
    upTo P B x m cs (u.take i) ms <+: play P B x m cs u ms := by
  conv_rhs => rw [← List.take_append_drop i u, play_append, List.drop_eq_getElem_cons hi, play]
  exact play_prefix _ _ _ _

lemma upTo_mono (m : ℕ) (cs u : List ℕ) (ms : List Word) {i : ℕ} (hi : i ≤ u.length) :
    upTo P B x m cs (u.take i) ms <+: upTo P B x m cs u ms := by
  rcases hi.eq_or_lt with h | h
  · rw [h, List.take_length]
  · exact (upTo_play m cs u ms h).trans (asks_prefix _ _ _)

lemma upTo_length (m : ℕ) (cs u : List ℕ) (ms : List Word) : (upTo P B x m cs u ms).length =
    ms.length + 2 * (u.length * (m + 1)) + 2 * (m + 1) := by rw [upTo, asks_length, play_length]

end messages

lemma ans_of_prefix {l l' : List Word} (h : l <+: l') {j : ℕ} (hj : 2 * j + 1 < l.length) :
    ans l' j = ans l j := by rw [ans, ans, get_of_prefix h hj]

/-! ### The probability -/

/-- The mean over the first coordinate. -/
lemma chance_cons {Ω : Type} [Fintype Ω] {k : ℕ} (A : (Fin (k + 1) → Ω) → Prop) :
    chance A = (∑ a, chance fun u : Fin k → Ω => A (Fin.cons a u)) / Fintype.card Ω := by
  classical
  have h : (Finset.univ.filter A).card =
      ∑ a, (Finset.univ.filter fun u : Fin k → Ω => A (Fin.cons a u)).card := by
    simp only [Finset.card_filter]
    rw [← Fintype.sum_prod_type']
    exact (Fintype.sum_equiv (Fin.consEquiv fun _ => Ω) _ _ fun _ => rfl).symm
  simp only [chance_eq]
  rw [← Finset.sum_div, h, Fintype.card_fun, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin,
    pow_succ]
  push_cast
  rw [div_div]

/-- The random numbers `1, …, p` as a list. -/
def nums {p k : ℕ} (u : Fin k → Fin p) : List ℕ := List.ofFn fun i => (u i).val + 1

lemma sum_Icc (p : ℕ) (f : ℕ → ℝ) : ∑ r ∈ Finset.Icc 1 p, f r = ∑ a : Fin p, f (a.val + 1) := by
  rw [Fin.sum_univ_eq_sum_range (fun a => f (a + 1))]
  induction p with
  | zero => simp
  | succ p ih => rw [Finset.sum_Icc_succ_top (by omega), Finset.sum_range_succ, ih]

section win
variable {F : Formula} {act : Known → Action} {P : Prover} {B : ℕ} {x : Word}

/-- The verifier asks for the coefficients of a round. -/
lemma win_asks (hF : Proper F) (hact : ∀ cs ms, act (x, cs, ms) = step F cs ms) {i : ℕ}
    {cs : List ℕ} (hc : cs.length = 2 + i) (hi : i < (vars F).length) (t : ℕ) :
    ∀ (k e : ℕ) (ms : List Word), good F (ans ms 0) = true → e + k = F.length + 1 →
      ms.length = 2 * (1 + i * (F.length + 1) + e) →
      win act P B x (t + k) cs ms = win act P B x t cs (asks P B x (tell cs) k ms) := by
  intro k
  induction k with
  | zero => intro e ms _ _ _; rfl
  | succ k ih =>
    intro e ms hp he hm
    rw [show t + (k + 1) = t + k + 1 from rfl,
      win_send ((hact _ _).trans (step_ask hF hp hc hi hm (by omega))), ih (e + 1) _ _ (by omega)]
    · rfl
    · rw [List.length_append, hm]; simp only [List.length_cons, List.length_nil]; omega
    · rwa [ans_append (by omega)]

/-- From the state with `i` random numbers of the protocol on, the probability of acceptance is the
probability that the final tests succeed for uniform further random numbers. -/
theorem win_rounds (hF : Proper F) (hact : ∀ cs ms, act (x, cs, ms) = step F cs ms) :
    ∀ (k i : ℕ) (t : ℕ) (cs : List ℕ) (ms : List Word), good F (ans ms 0) = true →
      cs.length = 2 + i → i + k = (vars F).length → ms.length = 2 * (1 + i * (F.length + 1)) →
      k * (F.length + 2) + 1 ≤ t → win act P B x t cs ms =
        chance fun u : Fin k → Fin (ans ms 0) =>
          final F (cs ++ nums u) (play P B x F.length cs (nums u) ms) = true := by
  intro k
  induction k with
  | zero =>
    intro i t cs ms hp hc hi hm ht
    obtain ⟨t, rfl⟩ : ∃ s, t = s + 1 := ⟨t - 1, by omega⟩
    have h₀ : ms ≠ [] := by rintro rfl; simp at hm
    rw [win_stop ((hact _ _).trans (step_end hF h₀ hp (by omega))), chance_eq]
    simp only [nums, List.ofFn_zero, List.append_nil, play, Fintype.card_fun, Fintype.card_fin,
      pow_zero, Nat.cast_one, div_one]
    cases final F cs ms <;> simp
  | succ k ih =>
    intro i t cs ms hp hc hi hm ht
    rw [Nat.succ_mul k] at ht
    obtain ⟨t, rfl⟩ : ∃ s, t = s + 1 + (F.length + 1) := ⟨t - (F.length + 1) - 1, by omega⟩
    have h₂ : 2 ≤ ms.length := by omega
    rw [win_asks hF hact hc (by omega) (t + 1) (F.length + 1) 0 ms hp (by omega) hm]
    set ms' := asks P B x (tell cs) (F.length + 1) ms with hms
    have ha : ans ms' 0 = ans ms 0 := ans_of_prefix (asks_prefix _ _ _) (by omega)
    have hm' : ms'.length = 2 * (1 + i * (F.length + 1) + (F.length + 1)) := by
      rw [hms, asks_length, hm]; ring
    have hp' : good F (ans ms' 0) = true := by rwa [ha]
    rw [win_choose ((hact _ _).trans (step_choose hF hp' hc (by omega) hm')), ha, sum_Icc,
      chance_cons, Fintype.card_fin]
    congr 1
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [ih (i + 1) t (cs ++ [a.val + 1]) ms' hp' (by simp [hc]; omega) (by omega)
      (by rw [hm', Nat.succ_mul i]; ring) (by omega), ha]
    congr 1
    funext u
    have e : nums (Fin.cons a u : Fin (k + 1) → Fin (ans ms 0)) = (a.val + 1) :: nums u := by
      simp [nums, List.ofFn_succ]
    rw [e, play, List.append_assoc]
    rfl
end win

/-! ### The tests are those of the protocol -/

section tests
variable {p : ℕ} [hp : Fact p.Prime]

/-- The number `a + 1` between 1 and `p` as an element of the field. -/
noncomputable def field : Fin p ≃ ZMod p :=
  Equiv.ofBijective (fun a => ((a.val + 1 : ℕ) : ZMod p)) (by
    rw [Fintype.bijective_iff_injective_and_card]
    refine ⟨fun a b h => ?_, by rw [ZMod.card, Fintype.card_fin]⟩
    have h : ((a.val + 1 : ℕ) : ZMod p) = ((b.val + 1 : ℕ) : ZMod p) := h
    push_cast at h
    have h := (ZMod.natCast_eq_natCast_iff' _ _ _).mp (add_right_cancel h)
    rw [Nat.mod_eq_of_lt a.2, Nat.mod_eq_of_lt b.2] at h
    exact Fin.ext h)

lemma field_apply (a : Fin p) : field a = ((a.val + 1 : ℕ) : ZMod p) := rfl

lemma field_symm (z : ZMod p) : (((field.symm z).val + 1 : ℕ) : ZMod p) = z :=
  field.apply_symm_apply z

lemma same_iff (y z : ℕ) : same p y z = true ↔ (y : ZMod p) = z := by
  have h := hp.out.one_lt
  rw [same, decide_eq_true_eq, mulm_eq h, mulm_eq h, one_mul, one_mul, ZMod.natCast_eq_natCast_iff']

variable (P : Prover) (B : ℕ) (x : Word) (F : Formula) (cs : List ℕ) (ms : List Word)

/-- The prover of the protocol that the prover `P` gives: the coefficients that he sends after the
random numbers `q`. -/
noncomputable def induced : Protocol.Prover (ZMod p) (vars F).length F.length := fun i q k =>
  (co F (upTo P B x F.length cs (nums fun j => field.symm (q j)) ms) i k : ZMod p)

variable {P B x F cs ms}

lemma induced_eq (hm : ms.length = 2) (u : Fin (vars F).length → Fin p) (i : Fin (vars F).length)
    (k : Fin (F.length + 1)) :
    induced P B x F cs ms i (Protocol.before (fun i => field (u i)) i) k =
      (co F (play P B x F.length cs (nums u) ms) i k : ZMod p) := by
  have e : (nums fun j => field.symm (Protocol.before (fun i => field (u i)) i j)) =
      (nums u).take i := by
    refine List.ext_getElem (by simp [nums]) fun j h₁ h₂ => ?_
    simp [nums, Protocol.before]
  rw [induced, e, co, co]
  congr 1
  refine (ans_of_prefix (upTo_play _ _ _ _ (by simp [nums])) ?_).symm
  rw [upTo_length, hm]
  have : ((nums u).take i).length = i := by simp [nums]
  rw [this]; omega

lemma ev_eq (hm : ms.length = 2) (h₀ : ans ms 0 = p) (u : Fin (vars F).length → Fin p)
    (i : Fin (vars F).length) (t : ℕ) :
    (ev F (play P B x F.length cs (nums u) ms) i t : ZMod p) =
      (Protocol.sent (induced P B x F cs ms) (fun i => field (u i)) i).eval (t : ZMod p) := by
  have h := hp.out.one_lt
  have h₁ : ans (play P B x F.length cs (nums u) ms) 0 = p :=
    (ans_of_prefix (play_prefix _ _ _ _) (by omega)).trans h₀
  rw [ev, h₁, sum_list, Protocol.sent, Protocol.eval_toPoly, Finset.sum_range]
  push_cast
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [cast_mulm h, cast_powm h, induced_eq hm]

variable {a b : ℕ}

lemma nums_get (u : Fin (vars F).length → Fin p) (i : Fin (vars F).length) :
    ((([a, b] ++ nums u)[i.val + 2]?.getD 0 : ℕ) : ZMod p) = field (u i) := by
  rw [List.getElem?_append_right (by simp)]
  simp [nums, field_apply]

/-- The tests at the end are the tests of the protocol for the polynomial of the clauses and the
claim 0. -/
theorem rounds_iff (hV : 1 ≤ (vars F).length) (hm : ms.length = 2) (h₀ : ans ms 0 = p)
    (u : Fin (vars F).length → Fin p) :
    rounds F ([a, b] ++ nums u) (play P B x F.length [a, b] (nums u) ms) = true ↔
      Protocol.Accepts (Counting.poly (ZMod p) (label hV F)) 0 (induced P B x F [a, b] ms)
        fun i => field (u i) := by
  have h₁ : ans (play P B x F.length [a, b] (nums u) ms) 0 = p :=
    (ans_of_prefix (play_prefix _ _ _ _) (by omega)).trans h₀
  have hcl (j : Fin ((vars F).length + 1)) :
      (cl F ([a, b] ++ nums u) (play P B x F.length [a, b] (nums u) ms) j : ZMod p) =
        Protocol.claim 0 (induced P B x F [a, b] ms) (fun i => field (u i)) j := by
    refine Fin.cases ?_ (fun i => ?_) j
    · simp [cl, Protocol.claim]
    · have e : cl F ([a, b] ++ nums u) (play P B x F.length [a, b] (nums u) ms) i.succ =
          ev F (play P B x F.length [a, b] (nums u) ms) i
            (([a, b] ++ nums u)[i.val + 2]?.getD 0) := by
        simp only [cl, Fin.val_succ, Nat.add_eq_zero_iff, one_ne_zero, and_false, decide_false,
          Bool.false_eq_true, ite_false, Nat.add_sub_cancel]
      rw [e, ev_eq hm h₀, nums_get]
      rfl
  rw [rounds, Bool.and_eq_true, List.all_eq_true, h₁, same_iff, Protocol.Accepts]
  refine and_congr ⟨fun h i => ?_, fun h i hi => ?_⟩ ?_
  · have h := (same_iff _ _).mp (h i (List.mem_range.mpr i.2))
    have hc := hcl i.castSucc
    rw [Fin.val_castSucc] at hc
    rw [hc] at h
    push_cast at h
    rw [ev_eq hm h₀, ev_eq hm h₀] at h
    simpa using h
  · have hi := List.mem_range.mp hi
    have h := h ⟨i, hi⟩
    have hc := hcl (Fin.castSucc ⟨i, hi⟩)
    rw [Fin.val_castSucc] at hc
    simp only at hc
    rw [same_iff, hc, ← h]
    push_cast
    have e := ev_eq (P := P) (B := B) (x := x) (cs := [a, b]) hm h₀ u ⟨i, hi⟩
    simp only at e
    rw [e, e]
    simp
  · have hc := hcl (Fin.last _)
    rw [Fin.val_last] at hc
    rw [hc, value_eq hV _ _ (nums_get u)]

/-- The probability that all rounds are accepted, for a prime `p`. -/
theorem chance_rounds (hV : 1 ≤ (vars F).length) (hm : ms.length = 2) (h₀ : ans ms 0 = p) :
    (chance fun u : Fin (vars F).length → Fin p =>
      rounds F ([a, b] ++ nums u) (play P B x F.length [a, b] (nums u) ms) = true) =
    chance (Protocol.Accepts (Counting.poly (ZMod p) (label hV F)) 0
      (induced P B x F [a, b] ms)) := by
  rw [← chance_equiv (Equiv.piCongrRight fun _ => field)]
  congr 1
  funext u
  exact propext (rounds_iff hV hm h₀ u)
end tests

end Arche.Lessons.SumCheck.Talk
