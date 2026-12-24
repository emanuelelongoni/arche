import Arche.Lessons.SumCheck.Talk
import Mathlib.NumberTheory.Bertrand

/-!
# Convincing someone that there is no solution

The complement of every problem in NP has an interactive proof in which the verifier accepts the true
claims with probability 1. The verifier is defined in `Verifier`, and the conversation is reduced to
the protocol of `Counting` in `Talk`.
-/

namespace Arche.Lessons.SumCheck.NoSolutions

open TauCeti TauCeti.Computability TauCeti.Propositional
open Arche.Lessons.Complexity Modular Clauses Verifier Talk
open Arche.Lessons.Complexity.ThreeSat (True')
open IP hiding Word
open Arche.Lessons.RandomBits.Shared (chance chance_eq chance_mono)
open Computability (encodeNat)

/-! ### Step 1: the clauses -/

/-- The clauses for the word `w`: at most three literals in each, no variable twice in a clause. A
word that is not the code of such clauses gives the empty clause. -/
def prepare (w : Word) : Formula := (parse w).elim [[]] fun F => if narrow 3 F then tidy F else [[]]

lemma poly_prepare {α : Type} [Coded α] {w : α → Word} (hw : Poly w) :
    Poly fun a => prepare (w a) :=
  Poly.optElim (by fun_prop) (.const _) (s := fun _ F => if narrow 3 F then tidy F else [[]])
    ((Poly.narrow 3 (by fun_prop)).ite (poly_tidy (by fun_prop)) (.const _))

lemma prepare_nodup (w : Word) : ∀ C ∈ prepare w, (C.map Prod.fst).Nodup := by
  intro C hC
  unfold prepare at hC
  cases h : parse w with
  | none => rw [h] at hC; simp at hC; simp [hC]
  | some F =>
    rw [h] at hC
    simp only [Option.elim_some] at hC
    split at hC
    · exact tidy_nodup hC
    · simp at hC; simp [hC]

/-- The clauses can be made true exactly if the word belongs to 3-SAT. -/
lemma prepare_iff (w : Word) :
    w ∈ kSatLang 3 ↔ ∃ σ : ℕ → Bool, ∀ C ∈ prepare w, True' σ C := by
  have none' : ¬ ∃ σ : ℕ → Bool, ∀ C ∈ ([[]] : Formula), True' σ C := by simp
  unfold prepare
  cases h : parse w with
  | none =>
    refine iff_of_false (fun hw => ?_) none'
    obtain ⟨F, rfl, -⟩ := mem_kSatLang_iff.mp hw
    simp at h
  | some F =>
    obtain rfl := parse_eq_some_iff.mp h
    rw [encodeCNF_mem_kSatLang_iff, ← narrow_iff, Option.elim_some]
    by_cases hn : narrow 3 F = true
    · simp only [hn, ite_true, true_and, tidy_true]
      rw [satisfiable_iff]
      simp only [models_cnfOfLists_iff]
      rfl
    · rw [ite_eq_right hn]
      exact iff_of_false (fun h => hn h.1) none'

/-- The verifier for the function `f` that writes the clauses. -/
theorem exists_verifier {f : Word → Word} (hf : Poly f) :
    ∃ V : IP.Verifier, (∀ x cs ms, V.act (x, cs, ms) = step (prepare (f x)) cs ms) ∧
      ∀ x : Word, size (prepare (f x)) + 1 ≤ V.q.eval x.length ∧
        (vars (prepare (f x))).length * ((prepare (f x)).length + 2) + 4 ≤ V.q.eval x.length := by
  have hF : Poly fun x : Word => prepare (f x) := poly_prepare hf
  obtain ⟨a, ha⟩ := hF.size
  obtain ⟨b, hb⟩ := (poly_vars hF).size
  let q : Polynomial ℕ := b * (a + 2) + a + b + 4
  have bound (x : Word) : size (prepare (f x)) + 1 ≤ q.eval x.length ∧
      (vars (prepare (f x))).length * ((prepare (f x)).length + 2) + 4 ≤ q.eval x.length := by
    have h₁ := (length_le_sz _).trans (ha x)
    have h₂ := (length_le_sz _).trans (hb x)
    rw [sz_word] at h₁ h₂
    have h₃ := Nat.mul_le_mul h₂ (Nat.add_le_add_right h₁ 2)
    simp only [q, size, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_ofNat]
    constructor <;> omega
  refine ⟨⟨fun k => step (prepare (f k.1)) k.2.1 k.2.2, ?_, q, fun x => ?_⟩, fun _ _ _ => rfl, bound⟩
  · exact poly_step (hF.comp (f := fun k : Known => k.1) (by fun_prop)) (by fun_prop) (by fun_prop)
  · exact ends_all (act := fun k => step (prepare (f k.1)) k.2.1 k.2.2) (fun _ _ => rfl)
      (bound x).1 (bound x).2

/-! ### The probability of acceptance -/

section
variable {F : Formula} {act : Known → Action} {P : Prover} {B : ℕ} {x : Word}

/-- The first message contains `p`. If it has the right size, the probability is the mean over the
two numbers for the Miller-Rabin test. -/
lemma win_start (hF : Proper F) (hact : ∀ cs ms, act (x, cs, ms) = step F cs ms) {t : ℕ}
    (ht : (vars F).length * (F.length + 2) + 4 ≤ t) {p : ℕ}
    (h₀ : ans [[], (P x [[]]).take B] 0 = p) :
    let ms : List Word := [[], (P x [[]]).take B]
    win act P B x t [] [] = if good F p then
      (∑ a ∈ Finset.Icc 1 (p - 1), (∑ b ∈ Finset.Icc 1 (p - 1),
        chance fun u : Fin (vars F).length → Fin p =>
          final F ([a, b] ++ nums u) (play P B x F.length [a, b] (nums u) ms) = true) /
            (p - 1 : ℕ)) / (p - 1 : ℕ) else 0 := by
  subst h₀
  intro ms
  set p := ans ms 0
  obtain ⟨t, rfl⟩ : ∃ s, t = s + 1 + 1 + 1 := ⟨t - 3, by omega⟩
  rw [win_send ((hact _ _).trans (step_start hF))]
  change win act P B x (t + 1 + 1) [] ms = _
  by_cases hp : good F p = true
  · rw [ite_eq_left hp, win_choose ((hact _ _).trans (step_test hF (by simp [ms]) hp (by simp)))]
    congr 1
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [win_choose ((hact _ _).trans (step_test hF (by simp [ms]) hp (by simp)))]
    congr 1
    refine Finset.sum_congr rfl fun b _ => ?_
    exact win_rounds hF hact (vars F).length 0 t [a, b] ms hp (by simp) (by simp) (by simp [ms])
      (by omega)
  · rw [ite_eq_right hp, win_stop ((hact _ _).trans (step_bad hF (by simp [ms]) (by simpa using hp)))]
    simp

/-! ### Step 3: false claims -/

/-- If the clauses can be made true, the verifier accepts with probability at most `1/8`. -/
theorem false_claim (hact : ∀ cs ms, act (x, cs, ms) = step F cs ms) {t : ℕ}
    (ht : (vars F).length * (F.length + 2) + 4 ≤ t) (nd : ∀ C ∈ F, (C.map Prod.fst).Nodup)
    (sat : ∃ σ : ℕ → Bool, ∀ C ∈ F, True' σ C) (P : Prover) :
    win act P B x t [] [] ≤ 1 / 8 := by
  have full : [] ∉ F := fun h => by
    obtain ⟨σ, hσ⟩ := sat
    simpa using hσ _ h
  by_cases ne : F = []
  · obtain ⟨t, rfl⟩ : ∃ s, t = s + 1 := ⟨t - 1, by omega⟩
    rw [win_stop (b := false) ((hact _ _).trans (by simp [step, ne]))]
    norm_num
  have hF : Proper F := ⟨ne, full⟩
  have hV := vars_pos ne full
  rw [win_start hF hact ht rfl]
  set ms : List Word := [[], (P x [[]]).take B]
  set p := ans ms 0 with hpdef
  by_cases hp : good F p = true
  swap
  · rw [ite_eq_right hp]; norm_num
  rw [ite_eq_left hp]
  have h9 := good_three hp
  obtain ⟨odd, low, -⟩ := good_spec hp
  have pos : (0 : ℝ) < (p - 1 : ℕ) := by exact_mod_cast (by omega : 0 < p - 1)
  by_cases pr : p.Prime
  · -- `p` is a prime, and the claim 0 is false
    have : Fact p.Prime := ⟨pr⟩
    have big : 2 ^ (vars F).length < p := lt_of_le_of_lt
      (Nat.pow_le_pow_right (by omega) (by unfold size; omega)) low
    have wrong : (0 : ℕ) ≠ Counting.number (label hV F) := fun h =>
      (number_label hV).mp h.symm sat
    have hm : 1 ≤ (label hV F).length := by
      rw [label, List.length_map]; exact List.length_pos_iff.mpr ne
    have len : (label hV F).length = F.length := by simp [label]
    have key := (Counting.counting _ p hV big (label hV F) hm (label_nodup nd hV)).2.2.2 0
      (Nat.zero_le _) wrong
    rw [len, Nat.cast_zero] at key
    have small : ((vars F).length : ℝ) * F.length / p ≤ 1 / 8 := by
      have h₁ : (vars F).length * F.length * 8 ≤ p := by
        refine le_trans ?_ low.le
        rw [size, pow_add, pow_add]
        exact Nat.mul_le_mul (Nat.mul_le_mul Nat.lt_two_pow_self.le Nat.lt_two_pow_self.le) le_rfl
      have h₂ : (0 : ℝ) < p := by exact_mod_cast pr.pos
      rw [div_le_div_iff₀ h₂ (by norm_num), one_mul]
      exact_mod_cast h₁
    have each (a b : ℕ) : (chance fun u : Fin (vars F).length → Fin p =>
        final F ([a, b] ++ nums u) (play P B x F.length [a, b] (nums u) ms) = true) ≤ 1 / 8 := by
      refine (chance_mono (B := fun u : Fin (vars F).length → Fin p =>
        rounds F ([a, b] ++ nums u) (play P B x F.length [a, b] (nums u) ms) = true)
        fun u hu => ?_).trans ?_
      · exact (Bool.and_eq_true_iff.mp hu).2
      · rw [chance_rounds hV (by simp [ms]) hpdef.symm]
        exact (key _).trans small
    rw [div_le_iff₀ pos]
    refine (Finset.sum_le_sum (g := fun _ => (1 / 8 : ℝ)) fun a _ => ?_).trans ?_
    · rw [div_le_iff₀ pos]
      refine (Finset.sum_le_sum (g := fun _ => (1 / 8 : ℝ)) fun b _ => each a b).trans ?_
      simp [mul_comm]
    · simp [mul_comm]
  · -- `p` is composite, and each number is a witness with probability at least `3/4`
    have hk := oddPart_spec (k := p - 1) (by omega)
    have test := (MillerRabin.millerRabin p _ _ (by omega) (Nat.odd_iff.mpr odd) hk.2 hk.1).2.2 pr 2
    classical
    let S := (Finset.Icc 1 (p - 1)).filter fun a => passB p a = true
    have cardS : ((S.card : ℝ) / (p - 1 : ℕ)) ^ 2 ≤ 1 / 16 := by
      have e : (Fintype.piFinset fun _ : Fin 2 => Finset.Icc 1 (p - 1)).filter
          (fun t => ∀ i, ¬ MillerRabin.IsWitness p (zeros (p - 1)) (num (oddPart (p - 1))) (t i)) =
          Fintype.piFinset fun _ : Fin 2 => S := by
        ext t
        simp only [Finset.mem_filter, Fintype.mem_piFinset, S, passB_iff (by omega : 3 ≤ p),
          forall_and]
      have test : ((((Fintype.piFinset fun _ : Fin 2 => Finset.Icc 1 (p - 1)).filter
          (fun t => ∀ i, ¬ MillerRabin.IsWitness p (zeros (p - 1)) (num (oddPart (p - 1)))
            (t i))).card : ℝ) /
          (Fintype.piFinset fun _ : Fin 2 => Finset.Icc 1 (p - 1)).card) ≤ ((4 : ℝ) ^ 2)⁻¹ := by
        convert test
      rw [e, Fintype.card_piFinset_const, Fintype.card_piFinset_const, Nat.card_Icc,
        Nat.add_sub_cancel, Nat.cast_pow, Nat.cast_pow, ← div_pow] at test
      exact test.trans (by norm_num)
    have each (a b : ℕ) : (chance fun u : Fin (vars F).length → Fin p =>
        final F ([a, b] ++ nums u) (play P B x F.length [a, b] (nums u) ms) = true) ≤
          (if passB p a = true then 1 else 0) * if passB p b = true then 1 else 0 := by
      have one : (chance fun u : Fin (vars F).length → Fin p =>
          final F ([a, b] ++ nums u) (play P B x F.length [a, b] (nums u) ms) = true) ≤ 1 := by
        rw [chance_eq]
        exact div_le_one_of_le₀ (by exact_mod_cast Finset.card_le_univ _) (Nat.cast_nonneg _)
      by_cases h : passB p a = true ∧ passB p b = true
      · simpa [h.1, h.2] using one
      · have zero : ∀ u : Fin (vars F).length → Fin p, ¬
            final F ([a, b] ++ nums u) (play P B x F.length [a, b] (nums u) ms) = true := by
          intro u hu
          have hu := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp hu).1)
          have e : ans (play P B x F.length [a, b] (nums u) ms) 0 = p :=
            ans_of_prefix (play_prefix _ _ _ _) (by simp [ms])
          rw [e] at hu
          exact h (by simpa using hu)
        have none' : (chance fun _ : Fin (vars F).length → Fin p => False) = 0 := by
          simp [chance_eq]
        refine (chance_mono (B := fun _ => False) fun u hu => zero u hu).trans ?_
        rw [none']
        positivity
    have sumS : ∑ a ∈ Finset.Icc 1 (p - 1), (if passB p a = true then (1 : ℝ) else 0) = S.card := by
      simp [S]
    calc _ ≤ (∑ a ∈ Finset.Icc 1 (p - 1), (∑ b ∈ Finset.Icc 1 (p - 1),
          (if passB p a = true then (1 : ℝ) else 0) * if passB p b = true then 1 else 0) /
            (p - 1 : ℕ)) / (p - 1 : ℕ) := by gcongr with a _ b _; exact each a b
      _ = ((S.card : ℝ) / (p - 1 : ℕ)) ^ 2 := by
          simp only [← Finset.mul_sum, ← Finset.sum_div, ← Finset.sum_mul, sumS]; ring
      _ ≤ 1 / 8 := cardS.trans (by norm_num)

/-! ### Step 2: true claims -/

/-- A prime with `2^K < p < 2^(K+1)`. -/
lemma exists_prime (F : Formula) : ∃ p, p.Prime ∧ good F p = true := by
  have h3 : 3 ≤ size F := by unfold size; omega
  obtain ⟨p, hp, h₁, h₂⟩ := Nat.exists_prime_lt_and_le_two_mul (2 ^ size F) (by positivity)
  have h8 : 2 ^ 3 ≤ 2 ^ size F := Nat.pow_le_pow_right (by omega) h3
  have odd : p % 2 = 1 := hp.eq_two_or_odd.resolve_left (by omega)
  rw [← pow_succ'] at h₂
  have ne : p ≠ 2 ^ (size F + 1) := by
    rintro rfl; rw [pow_succ] at odd; omega
  refine ⟨p, hp, ?_⟩
  simp only [good, odd, h₁, decide_true, Bool.true_and, decide_eq_true_eq]
  omega

variable (p : ℕ) [hp : Fact p.Prime]

/-- The coefficient number `k` of the honest polynomial in round `i`, after the messages `ms`. The
random number of round `l` is told in the first message of round `l + 1`. -/
noncomputable def reply (hV : 1 ≤ (vars F).length) (ms : List Word) (i k : ℕ) : Word :=
  if h : i < (vars F).length ∧ k < F.length + 1 then
    encodeNat (Protocol.honest F.length (Counting.poly (ZMod p) (label hV F)) ⟨i, h.1⟩
      (fun l => ((num (ms[2 * (1 + (l.val + 1) * (F.length + 1))]?.getD []) : ℕ) : ZMod p))
      ⟨k, h.2⟩).val
  else []

/-- The honest prover: first the prime `p`, then the coefficients one after the other. -/
noncomputable def honest (hV : 1 ≤ (vars F).length) : Prover := fun _ ms =>
  if ms.length / 2 = 0 then encodeNat p else
    reply p hV ms ((ms.length / 2 - 1) / (F.length + 1)) ((ms.length / 2 - 1) % (F.length + 1))

variable {p}

omit hp in
lemma take_encode {n : ℕ} (hg : good F p = true) (hB : size F + 1 ≤ B) (hn : n ≤ p) :
    (encodeNat n).take B = encodeNat n := by
  refine List.take_of_length_le ?_
  rw [length_encodeNat]
  exact (Nat.size_le.mpr (lt_of_le_of_lt hn (good_spec hg).2.2)).trans hB

/-- The honest prover gives the honest prover of the protocol. -/
theorem induced_honest (hV : 1 ≤ (vars F).length) (hg : good F p = true) (hB : size F + 1 ≤ B)
    (a b : ℕ) {ms : List Word} (hm : ms.length = 2) :
    induced (honest p hV) B x F [a, b] ms =
      Protocol.honest F.length (Counting.poly (ZMod p) (label hV F)) := by
  funext i q k
  rw [induced]
  set v := nums fun j => field.symm (q j) with hv
  have lv : v.length = i := by simp [v, nums]
  set ps := play (honest p hV) B x F.length [a, b] v ms with hps
  have lp : ps.length = 2 * (1 + i * (F.length + 1)) := by rw [hps, play_length, hm, lv]; ring
  set w := tell ([a, b] ++ v)
  let M := asks (honest p hV) B x w k ps ++ [w]
  have lM : M.length = 2 * (1 + i * (F.length + 1) + k) + 1 := by
    simp only [M, List.length_append, asks_length, lp, List.length_singleton]; ring
  -- all messages before the answer lie in the list `upTo`
  have hM : M <+: upTo (honest p hV) B x F.length [a, b] v ms := by
    refine List.IsPrefix.trans ?_ (asks_mono w k.2 ps)
    rw [asks_succ]
    exact ⟨[(honest p hV x M).take B], by simp [M]⟩
  -- the random numbers told so far
  have told (l : Fin i.val) :
      ((num (M[2 * (1 + (l.val + 1) * (F.length + 1))]?.getD []) : ℕ) : ZMod p) = q l := by
    have hl : l.val + 1 ≤ i := l.2
    have h₁ : (l.val + 1) * (F.length + 1) ≤ i * (F.length + 1) := Nat.mul_le_mul_right _ hl
    rw [← get_of_prefix hM (by rw [lM]; omega)]
    have pre := upTo_mono (P := honest p hV) (B := B) (x := x) F.length [a, b] v ms
      (i := l.val + 1) (by omega)
    have lt : (v.take (l.val + 1)).length = l.val + 1 := by rw [List.length_take]; omega
    rw [get_of_prefix pre (by rw [upTo_length, lt, hm]; omega), upTo]
    have lq : (play (honest p hV) B x F.length [a, b] (v.take (l.val + 1)) ms).length =
        2 * (1 + (l.val + 1) * (F.length + 1)) := by rw [play_length, hm, lt]; ring
    rw [← lq, asks_word _ (by omega)]
    have e : tell ([a, b] ++ v.take (l.val + 1)) = encodeNat ((field.symm (q l)).val + 1) := by
      have h₂ : ([a, b] ++ v.take (l.val + 1)).length = l.val + 3 := by
        rw [List.length_append, lt]; simp; omega
      rw [tell, h₂]
      simp only [show ¬ l.val + 3 ≤ 2 by omega, decide_false, Bool.false_eq_true, ite_false]
      rw [List.getElem?_append_right (by simp), List.getElem?_take_of_lt (by simp)]
      simp [v, nums]
    rw [Option.getD_some, e, num_encodeNat, field_symm]
  have idx : 2 * (1 + i.val * (F.length + 1) + k.val) + 1 = ps.length + 2 * k + 1 := by
    rw [lp]; ring
  have half : M.length / 2 = 1 + i * (F.length + 1) + k := by omega
  have rep : honest p hV x M = encodeNat (Protocol.honest F.length
      (Counting.poly (ZMod p) (label hV F)) i q k).val := by
    have d : (1 + i.val * (F.length + 1) + k.val - 1) / (F.length + 1) = i := by
      rw [show 1 + i.val * (F.length + 1) + k.val - 1 = (F.length + 1) * i + k by
        rw [Nat.mul_comm (F.length + 1)]; omega, Nat.mul_add_div (by omega),
        Nat.div_eq_of_lt k.2, add_zero]
    have r : (1 + i.val * (F.length + 1) + k.val - 1) % (F.length + 1) = k := by
      rw [show 1 + i.val * (F.length + 1) + k.val - 1 = (F.length + 1) * i + k by
        rw [Nat.mul_comm (F.length + 1)]; omega, Nat.mul_add_mod, Nat.mod_eq_of_lt k.2]
    rw [honest, half, d, r, ite_eq_right (by omega), reply, dite_eq_left ⟨i.2, k.2⟩]
    simp only [told]
  rw [co, ans, upTo, idx, asks_answer _ k.2]
  change ((num ((honest p hV x M).take B) : ℕ) : ZMod p) = _
  rw [rep, take_encode hg hB (ZMod.val_lt _).le, num_encodeNat, ZMod.natCast_zmod_val]

/-- If the clauses cannot be made true, some prover convinces the verifier with certainty. -/
theorem true_claim (hact : ∀ cs ms, act (x, cs, ms) = step F cs ms) {t : ℕ}
    (ht : (vars F).length * (F.length + 2) + 4 ≤ t) (hB : size F + 1 ≤ B)
    (nd : ∀ C ∈ F, (C.map Prod.fst).Nodup) (unsat : ¬ ∃ σ : ℕ → Bool, ∀ C ∈ F, True' σ C) :
    ∃ P : Prover, win act P B x t [] [] = 1 := by
  have ne : F ≠ [] := by rintro rfl; simp at unsat
  by_cases full : [] ∈ F
  · obtain ⟨t, rfl⟩ : ∃ s, t = s + 1 := ⟨t - 1, by omega⟩
    refine ⟨fun _ _ => [], ?_⟩
    rw [win_stop (b := true) ((hact _ _).trans (by simp [step, ne, full]))]
    simp
  have hF : Proper F := ⟨ne, full⟩
  have hV := vars_pos ne full
  obtain ⟨p, pr, hg⟩ := exists_prime F
  have : Fact p.Prime := ⟨pr⟩
  refine ⟨honest p hV, ?_⟩
  have first : (honest p hV x [[]]).take B = encodeNat p := by
    have : honest p hV x [[]] = encodeNat p := by simp [honest]
    rw [this, take_encode hg hB le_rfl]
  rw [win_start (p := p) hF hact ht (by rw [first]; simp [ans]), first]
  set ms : List Word := [[], encodeNat p]
  have h₀ : ans ms 0 = p := by simp [ans, ms]
  rw [ite_eq_left hg]
  have h9 := good_three hg
  have pos : ((p - 1 : ℕ) : ℝ) ≠ 0 := by exact_mod_cast (by omega : p - 1 ≠ 0)
  have low := (good_spec hg).2.1
  have big : 2 ^ (vars F).length < p := lt_of_le_of_lt
    (Nat.pow_le_pow_right (by omega) (by unfold size; omega)) low
  have hm : 1 ≤ (label hV F).length := by
    rw [label, List.length_map]; exact List.length_pos_iff.mpr ne
  have len : (label hV F).length = F.length := by simp [label]
  have key := (Counting.counting _ p hV big (label hV F) hm (label_nodup nd hV)).2.2.1
  rw [(number_label hV).mpr unsat, len, Nat.cast_zero] at key
  have hk := oddPart_spec (k := p - 1) (by omega)
  have test := (MillerRabin.millerRabin p _ _ (by omega) (Nat.odd_iff.mpr (good_spec hg).1)
    hk.2 hk.1).1 pr
  have each (a : ℕ) (ha : a ∈ Finset.Icc 1 (p - 1)) (b : ℕ) (hb : b ∈ Finset.Icc 1 (p - 1)) :
      (chance fun u : Fin (vars F).length → Fin p => final F ([a, b] ++ nums u)
        (play (honest p hV) B x F.length [a, b] (nums u) ms) = true) = 1 := by
    have all (u : Fin (vars F).length → Fin p) : final F ([a, b] ++ nums u)
        (play (honest p hV) B x F.length [a, b] (nums u) ms) = true := by
      have e : ans (play (honest p hV) B x F.length [a, b] (nums u) ms) 0 = p :=
        (ans_of_prefix (play_prefix _ _ _ _) (by simp [ms])).trans h₀
      rw [final, e, Bool.and_eq_true, Bool.and_eq_true]
      refine ⟨⟨(passB_iff (by omega) _).mpr (test a ha), (passB_iff (by omega) _).mpr (test b hb)⟩, ?_⟩
      rw [rounds_iff hV (by simp [ms]) h₀, induced_honest hV hg hB a b (by simp [ms])]
      exact key _
    have : Nonempty (Fin p) := ⟨⟨0, by omega⟩⟩
    have c : (Fintype.card (Fin (vars F).length → Fin p) : ℝ) ≠ 0 := by
      exact_mod_cast Fintype.card_ne_zero
    rw [chance_eq]
    simp only [all, Finset.filter_true, Finset.card_univ]
    exact div_self c
  have inner (a : ℕ) (ha : a ∈ Finset.Icc 1 (p - 1)) : (∑ b ∈ Finset.Icc 1 (p - 1),
      chance fun u : Fin (vars F).length → Fin p => final F ([a, b] ++ nums u)
        (play (honest p hV) B x F.length [a, b] (nums u) ms) = true) / ((p - 1 : ℕ) : ℝ) = 1 := by
    rw [Finset.sum_congr rfl (each a ha)]
    simp [div_self pos]
  rw [Finset.sum_congr rfl inner]
  simp [div_self pos]
end

/-- logic.interactive.no-solutions.proof. If `L` is in NP, then the complement of `L` is in `IP`. More
precisely there is one verifier, who works in polynomial time, such that for each word outside `L`
some prover makes him accept with probability 1, and for each word of `L` every prover makes him
accept with probability at most `1/8`. -/
theorem no_solutions {L : Language Bool} (hL : InNP L) :
    (∃ V : IP.Verifier, (∀ x, x ∉ L → ∃ P : Prover, V.accepts P x = 1) ∧
      ∀ x, x ∈ L → ∀ P : Prover, V.accepts P x ≤ 1 / 8) ∧
    ({x | x ∉ L} : Language Bool) ∈ IP.IP := by
  obtain ⟨f, hf, e⟩ := reducible_iff_poly.mp (ThreeSat.threeSat_complete.2 L hL)
  obtain ⟨V, hact, hB⟩ := exists_verifier hf
  have main : (∀ x, x ∉ L → ∃ P : Prover, V.accepts P x = 1) ∧
      ∀ x, x ∈ L → ∀ P : Prover, V.accepts P x ≤ 1 / 8 := by
    refine ⟨fun x hx => ?_, fun x hx P => ?_⟩
    · rw [e, prepare_iff] at hx
      exact true_claim (hact x) (hB x).2 (hB x).1 (prepare_nodup _) hx
    · rw [e, prepare_iff] at hx
      exact false_claim (hact x) (hB x).2 (prepare_nodup _) hx P
  refine ⟨⟨V, main⟩, V, fun x hx => ?_, fun x hx P => ?_⟩
  · obtain ⟨P, hP⟩ := main.1 x hx
    exact ⟨P, by rw [hP]; norm_num⟩
  · exact (main.2 x (not_not.mp hx) P).trans (by norm_num)

end Arche.Lessons.SumCheck.NoSolutions
