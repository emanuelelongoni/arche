import Arche.Lessons.MachinesAndEquations.Shared
import Arche.Lessons.MachinesAndEquations.Digits

/-! The six conditions that describe a run of a register machine by a few large numbers
(steps 2 and 3 of logic.diagonal.mrdp.proof). -/
namespace Arche.Lessons.MachinesAndEquations.Conditions
open Shared Digits Finset

/-- The line `i` has the form `R_j + 1 → a`, or `R_j - 1 → a ∣ b`. -/
def isInc (prog : Prog) (j i : ℕ) : Bool := match prog[i]? with
  | some (.inc j' _) => j' == j
  | _ => false
def isDec (prog : Prog) (j i : ℕ) : Bool := match prog[i]? with
  | some (.dec j' _ _) => j' == j
  | _ => false

/-- The conditions 1 to 6. The registers are `0, …, k - 1`, the lines `0, …, l` with
`l = prog.length`, and in the sixth condition the subtracted sum stands on the other side. -/
structure Conds (k : ℕ) (prog : Prog) (x s c B Q I : ℕ) (R L P T D e : ℕ → ℕ) : Prop where
  one : (B = 2 ^ c ∧ prog.length + 1 < B) ∧ Q = 2 * B ∧ (Q - 1) * I = Q ^ (s + 1) - 1
  two : (∀ j < k, R j ⪯ (B - 1) * I) ∧ (∀ i < prog.length + 1, L i ⪯ I) ∧
    ∑ i ∈ range (prog.length + 1), L i = I ∧ L prog.length = Q ^ s ∧ 1 ⪯ L 0
  three : ∀ j < k, P j ⪯ I ∧ T j ⪯ (B - 1) * I ∧ R j + (B - 1) * I = B * P j + T j
  four : ∀ i < prog.length, ∀ j a, prog[i]? = some (.inc j a) → Q * L i ⪯ L a
  five : ∀ i < prog.length, ∀ j a b, prog[i]? = some (.dec j a b) →
    D i ⪯ L i ∧ D i ⪯ P j ∧ L i + P j - D i ⪯ I ∧ Q * D i ⪯ L a ∧ Q * (L i - D i) ⪯ L b
  six : x < Q ∧ ∀ j < k, e j < Q ∧
    R j + e j * Q ^ (s + 1) + Q * ∑ i ∈ range prog.length, (if isDec prog j i then D i else 0) =
      (if j = 0 then x else 0) +
        Q * (R j + ∑ i ∈ range prog.length, if isInc prog j i then L i else 0)

variable {k : ℕ} {prog : Prog} {x : ℕ}

lemma geometric (Q m : ℕ) (hQ : 0 < Q) : (Q - 1) * num Q (fun _ => 1) m = Q ^ m - 1 := by
  obtain ⟨q, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hQ.ne'
  have : q * num (q + 1) (fun _ => 1) m + 1 = (q + 1) ^ m := by
    induction m with
    | zero => simp [num]
    | succ m ih => rw [num, sum_range_succ, ← num, pow_succ, ← ih]; ring_nf
  simp only [Nat.succ_eq_add_one, Nat.add_sub_cancel]; omega

/-- The digits of `I` are 1 at the places `0, …, s`. -/
lemma digit_I {Q I s : ℕ} (hQ : 1 < Q) (h : (Q - 1) * I = Q ^ (s + 1) - 1) (t : ℕ) :
    dig Q I t = if t ≤ s then 1 else 0 := by
  have : I = num Q (fun _ => 1) (s + 1) := by
    apply Nat.eq_of_mul_eq_mul_left (show 0 < Q - 1 by omega)
    rw [h, geometric _ _ (by omega)]
  rw [this, dig_num _ _ fun _ _ => hQ]
  simp

lemma run_succ (s : ℕ → ℕ) (t : ℕ) : run prog s (t + 1) = next prog (run prog s t) :=
  Function.iterate_succ_apply' _ _ _

lemma run_le (hM : Machine k prog) (s : ℕ → ℕ) (t : ℕ) : (run prog s t).1 ≤ prog.length := by
  induction t with
  | zero => exact Nat.zero_le _
  | succ t ih =>
    rw [run_succ, next]
    split
    · exact ih
    · next j a h => exact (hM _ (List.mem_of_getElem? h)).2
    · next j a b h =>
      have := hM _ (List.mem_of_getElem? h)
      split
      exacts [this.2.2.1, this.2.1]

/-! ### Step 2: a run that stops gives numbers with the six conditions -/

theorem describe (hM : Machine k prog) (hk : 1 ≤ k) (h : Stops prog (init fun _ : Fin 1 => x)) :
    ∃ s c B Q I R L P T D e, Conds k prog x s c B Q I R L P T D e := by
  classical
  set r0 := init fun _ : Fin 1 => x with hr0
  -- the last line is reached for the first time at the time `s`
  let s := Nat.find h
  have hs : (run prog r0 s).1 = prog.length := Nat.find_spec h
  have hs' : ∀ t < s, (run prog r0 t).1 < prog.length := fun t ht =>
    lt_of_le_of_ne (run_le hM _ _) (Nat.find_min h ht)
  let r (j t : ℕ) := (run prog r0 t).2 j
  -- a power of 2 that is large enough
  obtain ⟨c, hcl, hcr⟩ : ∃ c, prog.length + 1 < 2 ^ c ∧ ∀ j < k, ∀ t ≤ s, r j t < 2 ^ c := by
    let N := prog.length + 1 + ∑ j ∈ range k, ∑ t ∈ range (s + 1), r j t
    refine ⟨N, ?_, fun j hj t ht => ?_⟩
    · exact lt_of_le_of_lt (Nat.le_add_right _ _) (Nat.lt_two_pow_self (n := N))
    · have h1 : r j t ≤ ∑ t ∈ range (s + 1), r j t :=
        single_le_sum (f := fun t => r j t) (fun _ _ => Nat.zero_le _) (mem_range.mpr (by omega))
      have h2 : ∑ t ∈ range (s + 1), r j t ≤ ∑ j ∈ range k, ∑ t ∈ range (s + 1), r j t :=
        single_le_sum (f := fun j => ∑ t ∈ range (s + 1), r j t) (fun _ _ => Nat.zero_le _)
          (mem_range.mpr hj)
      have h3 := Nat.lt_two_pow_self (n := N)
      omega
  set B := 2 ^ c with hB
  set Q := 2 * B with hQ
  have hB2 : 2 ≤ B := by omega
  have hQ1 : 1 < Q := by omega
  have hQ0 : 0 < Q := by omega
  have hQc : Q = 2 ^ (c + 1) := by rw [hQ, hB, pow_succ']
  have pre (N M : ℕ) : N ⪯ M ↔ ∀ t, dig Q N t ⪯ dig Q M t := by
    rw [hQc]; exact pre_dig _ (by omega) N M
  -- the digits
  let l (i t : ℕ) := if (run prog r0 t).1 = i then 1 else 0
  let p (j t : ℕ) := if 0 < r j t then 1 else 0
  let d (i t : ℕ) := match prog[i]? with
    | some (.dec j _ _) => l i t * p j t
    | _ => 0
  have l1 : ∀ i t, l i t ≤ 1 := fun i t => by simp only [l]; split <;> omega
  have p1 : ∀ j t, p j t ≤ 1 := fun j t => by simp only [p]; split <;> omega
  have dl : ∀ i t, d i t ≤ l i t := by
    intro i t; simp only [d]; split
    · next j _ _ _ => nlinarith [p1 j t]
    · omega
  let I := num Q (fun _ => 1) (s + 1)
  let N (d : ℕ → ℕ) := num Q d (s + 1)
  have hI : (Q - 1) * I = Q ^ (s + 1) - 1 := geometric _ _ hQ0
  have dI := digit_I hQ1 hI
  have dBI : ∀ t, dig Q ((B - 1) * I) t = if t ≤ s then B - 1 else 0 := by
    intro t
    rw [dig_mul _ _ hQ0 (fun t => by rw [dI]; split <;> omega), dI]; split <;> omega
  have dN : ∀ d : ℕ → ℕ, (∀ t ≤ s, d t < Q) → ∀ t, dig Q (N d) t = if t ≤ s then d t else 0 := by
    intro d hd t
    rw [dig_num _ _ fun t ht => hd t (by omega)]; simp
  have dR : ∀ j < k, ∀ t, dig Q (N (r j)) t = if t ≤ s then r j t else 0 := fun j hj =>
    dN _ fun t ht => by have := hcr j hj t ht; omega
  have dL : ∀ i t, dig Q (N (l i)) t = if t ≤ s then l i t else 0 := fun i =>
    dN _ fun t _ => by have := l1 i t; omega
  have dP : ∀ j t, dig Q (N (p j)) t = if t ≤ s then p j t else 0 := fun j =>
    dN _ fun t _ => by have := p1 j t; omega
  have dD : ∀ i t, dig Q (N (d i)) t = if t ≤ s then d i t else 0 := fun i =>
    dN _ fun t _ => by have := l1 i t; have := dl i t; omega
  have dT : ∀ j < k, ∀ t, dig Q (N fun t => r j t + (B - 1) - B * p j t) t =
      if t ≤ s then r j t + (B - 1) - B * p j t else 0 := fun j hj =>
    dN _ fun t ht => by have := hcr j hj t ht; omega
  have sumL : ∀ (S : Finset ℕ) t, ∑ i ∈ S, (if t ≤ s then l i t else 0) ≤ 1 := by
    intro S t
    split
    · simp only [l, sum_ite_eq]; split <;> omega
    · simp
  refine ⟨s, c, B, Q, I, fun j => N (r j), fun i => N (l i), fun j => N (p j),
    fun j => N fun t => r j t + (B - 1) - B * p j t, fun i => N (d i), fun j => r j s,
    ⟨⟨rfl, hcl⟩, rfl, hI⟩, ⟨?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_, ?_⟩
  · intro j hj
    rw [pre]; intro t
    rw [dR j hj, dBI]
    split
    · next h => exact pre_max.mpr (hcr j hj t h)
    · exact zero_pre _
  · intro i _
    rw [pre]; intro t
    rw [dL, dI]
    split
    · exact (pre_bit (l1 i t) le_rfl).mpr (l1 i t)
    · exact zero_pre _
  · apply dig_ext hQ1
    intro t
    rw [dig_sum _ _ fun t => by simp only [dL]; exact lt_of_le_of_lt (sumL _ t) hQ1, dI]
    simp only [dL]
    split
    · simp only [l, sum_ite_eq, mem_range]
      rw [ite_eq_left (by have := run_le hM r0 t; omega)]
    · simp
  · apply dig_ext hQ1
    intro t
    have := dig_pow 1 s hQ1 t
    rw [one_mul] at this
    rw [dL, this]
    simp only [l]
    split_ifs with h1 h2 h3 h3
    · rfl
    · have := hs' t (by omega); omega
    · subst h3; exact absurd hs h2
    · rfl
    · omega
    · rfl
  · rw [pre]
    intro t
    cases t with
    | zero =>
      rw [dig_zero, Nat.mod_eq_of_lt hQ1, dL]
      simp only [Nat.zero_le, ite_true, l]
      exact fun _ h => h
    | succ t =>
      rw [dig_succ, Nat.div_eq_of_lt hQ1, dig_of_zero]; exact zero_pre _
  · intro j hj
    refine ⟨?_, ?_, ?_⟩
    · rw [pre]; intro t
      rw [dP, dI]
      split
      · exact (pre_bit (p1 j t) le_rfl).mpr (p1 j t)
      · exact zero_pre _
    · rw [pre]; intro t
      rw [dT j hj, dBI]
      split
      · next h =>
        refine pre_max.mpr ?_
        have := hcr j hj t h
        change r j t + (B - 1) - B * p j t < B
        simp only [p]; split <;> omega
      · exact zero_pre _
    · apply dig_ext hQ1
      intro t
      have b1 : ∀ t, B * dig Q (N (p j)) t < Q := fun t => by
        rw [dP]; split
        · have := p1 j t; nlinarith
        · omega
      have e : ∀ t ≤ s, B * p j t + (r j t + (B - 1) - B * p j t) = r j t + (B - 1) := by
        intro t _
        simp only [p]; split <;> omega
      rw [dig_add, dig_add, dig_mul _ _ hQ0 b1, dR j hj, dBI, dP, dT j hj]
      · split
        · next h => exact (e t h).symm
        · simp
      · intro t
        rw [dig_mul _ _ hQ0 b1, dP, dT j hj]
        split
        · next h => rw [e t h]; have := hcr j hj t h; omega
        · omega
      · intro t
        rw [dR j hj, dBI]
        split
        · next h => have := hcr j hj t h; omega
        · omega
  · intro i hi j a hl
    rw [pre]; intro t
    cases t with
    | zero => rw [(dig_shift hQ0 _).1]; exact zero_pre _
    | succ t =>
      rw [(dig_shift hQ0 _).2, dL, dL]
      by_cases hc : t ≤ s ∧ (run prog r0 t).1 = i
      · have ht : t < s := by
          refine lt_of_le_of_ne hc.1 ?_
          rintro rfl; omega
        have : (run prog r0 (t + 1)).1 = a := by rw [run_succ, next, hc.2, hl]
        simp only [l, hc.1, hc.2, this, show t + 1 ≤ s from ht, ite_true]
        exact fun _ h => h
      · have : (if t ≤ s then l i t else 0) = 0 := by
          split
          · simp only [l]; rw [ite_eq_right (by tauto)]
          · rfl
        rw [this]; exact zero_pre _
  · intro i hi j a b hl
    have hd : ∀ t, d i t = l i t * p j t := fun t => by simp only [d, hl]
    have dp : ∀ t, d i t ≤ p j t := fun t => by rw [hd]; nlinarith [l1 i t]
    have d1 : ∀ t, d i t ≤ 1 := fun t => (dl i t).trans (l1 i t)
    have DL : ∀ t, dig Q (N (d i)) t ≤ dig Q (N (l i)) t := fun t => by
      rw [dD, dL]; split
      exacts [dl i t, le_rfl]
    have LD : ∀ t, dig Q (N (l i) - N (d i)) t = if t ≤ s then l i t - d i t else 0 := fun t => by
      rw [dig_sub hQ1 _ _ DL, dL, dD]; split <;> rfl
    have LP : ∀ t, dig Q (N (l i) + N (p j)) t = if t ≤ s then l i t + p j t else 0 := fun t => by
      rw [dig_add _ _ fun t => by
        rw [dL, dP]; have := l1 i t; have := p1 j t; split <;> omega, dL, dP]
      split <;> rfl
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · rw [pre]; intro t
      rw [dD, dL]; split
      · exact (pre_bit (d1 t) (l1 i t)).mpr (dl i t)
      · exact zero_pre _
    · rw [pre]; intro t
      rw [dD, dP]; split
      · exact (pre_bit (d1 t) (p1 j t)).mpr (dp t)
      · exact zero_pre _
    · rw [pre]; intro t
      rw [dig_sub hQ1 _ _ fun t => by
        rw [dD, LP]; have := dl i t; split <;> omega, LP, dD, dI]
      split
      · have h1 : l i t + p j t - d i t ≤ 1 := by
          rw [hd]
          rcases (show l i t = 0 ∨ l i t = 1 by have := l1 i t; omega) with h | h <;> rw [h] <;>
          · have := p1 j t; omega
        exact (pre_bit h1 le_rfl).mpr h1
      · exact zero_pre _
    · rw [pre]; intro t
      cases t with
      | zero => rw [(dig_shift hQ0 _).1]; exact zero_pre _
      | succ t =>
        rw [(dig_shift hQ0 _).2, dD, dL]
        by_cases hc : (t ≤ s ∧ (run prog r0 t).1 = i) ∧ 0 < r j t
        · have ht : t < s := by
            refine lt_of_le_of_ne hc.1.1 ?_
            rintro rfl; omega
          have : (run prog r0 (t + 1)).1 = a := by
            rw [run_succ, next, hc.1.2, hl]
            simp only
            rw [ite_eq_right (by have := hc.2; simp only [r] at this; omega)]
          simp only [hd, l, p, hc.1.1, hc.1.2, hc.2, this, show t + 1 ≤ s from ht, ite_true]
          exact fun _ h => h
        · have : (if t ≤ s then d i t else 0) = 0 := by
            split
            · next h =>
              rw [hd]; simp only [l, p]
              by_cases h1 : (run prog r0 t).1 = i
              · rw [ite_eq_right (c := 0 < r j t) (by tauto), mul_zero]
              · rw [ite_eq_right h1, zero_mul]
            · rfl
          rw [this]; exact zero_pre _
    · rw [pre]; intro t
      cases t with
      | zero => rw [(dig_shift hQ0 _).1]; exact zero_pre _
      | succ t =>
        rw [(dig_shift hQ0 _).2, LD, dL]
        by_cases hc : (t ≤ s ∧ (run prog r0 t).1 = i) ∧ r j t = 0
        · have ht : t < s := by
            refine lt_of_le_of_ne hc.1.1 ?_
            rintro rfl; omega
          have : (run prog r0 (t + 1)).1 = b := by
            rw [run_succ, next, hc.1.2, hl]
            simp only
            rw [ite_eq_left (by have := hc.2; simp only [r] at this; omega)]
          simp only [hd, l, p, hc.1.1, hc.1.2, hc.2, this, show t + 1 ≤ s from ht, ite_true]
          exact fun _ h => h
        · have : (if t ≤ s then l i t - d i t else 0) = 0 := by
            split
            · next h =>
              rw [hd]; simp only [l, p]
              by_cases h1 : (run prog r0 t).1 = i
              · rw [ite_eq_left (c := 0 < r j t) (by
                  have : r j t ≠ 0 := by tauto
                  omega), mul_one, Nat.sub_self]
              · rw [ite_eq_right h1, zero_mul, Nat.sub_self]
            · rfl
          rw [this]; exact zero_pre _
  · have : r 0 0 = x := by simp [r, run, hr0, init]
    rw [← this]; have := hcr 0 hk 0 (Nat.zero_le _); omega
  · intro j hj
    refine ⟨by have := hcr j hj s le_rfl; omega, ?_⟩
    -- how the contents change at the time `t`
    have dSD : ∀ t, dig Q (∑ i ∈ range prog.length, if isDec prog j i then N (d i) else 0) t =
        ∑ i ∈ range prog.length, if isDec prog j i then (if t ≤ s then d i t else 0) else 0 := by
      have e : ∀ i t, dig Q (if isDec prog j i then N (d i) else 0) t =
          if isDec prog j i then (if t ≤ s then d i t else 0) else 0 := by
        intro i t; split
        exacts [dD i t, dig_of_zero t]
      intro t
      rw [dig_sum _ _ fun t => ?_]
      · exact sum_congr rfl fun i _ => e i t
      · refine lt_of_le_of_lt (le_trans (sum_le_sum fun i _ => ?_) (sumL (range prog.length) t)) hQ1
        rw [e]; have := dl i t; split_ifs <;> omega
    have dSL : ∀ t, dig Q (∑ i ∈ range prog.length, if isInc prog j i then N (l i) else 0) t =
        ∑ i ∈ range prog.length, if isInc prog j i then (if t ≤ s then l i t else 0) else 0 := by
      have e : ∀ i t, dig Q (if isInc prog j i then N (l i) else 0) t =
          if isInc prog j i then (if t ≤ s then l i t else 0) else 0 := by
        intro i t; split
        exacts [dL i t, dig_of_zero t]
      intro t
      rw [dig_sum _ _ fun t => ?_]
      · exact sum_congr rfl fun i _ => e i t
      · refine lt_of_le_of_lt (le_trans (sum_le_sum fun i _ => ?_) (sumL (range prog.length) t)) hQ1
        rw [e]; split_ifs <;> omega
    have change1 : ∀ t < s, r j (t + 1) + (∑ i ∈ range prog.length,
        if isDec prog j i then (if t ≤ s then d i t else 0) else 0) = r j t +
        ∑ i ∈ range prog.length, if isInc prog j i then (if t ≤ s then l i t else 0) else 0 := by
      intro t ht
      have hi := hs' t ht
      set i := (run prog r0 t).1 with hidef
      have li : ∀ i', i' ≠ i → l i' t = 0 := fun i' h => ite_eq_right (Ne.symm h)
      rw [sum_eq_single_of_mem i (mem_range.mpr hi) fun i' _ h => by
          have := dl i' t; rw [li i' h] at this; split_ifs <;> omega,
        sum_eq_single_of_mem i (mem_range.mpr hi) fun i' _ h => by
          rw [li i' h]; split_ifs <;> rfl]
      have l1 : l i t = 1 := ite_eq_left rfl
      obtain ⟨ln, hl⟩ : ∃ ln, prog[i]? = some ln := ⟨_, List.getElem?_eq_getElem hi⟩
      simp only [show t ≤ s from ht.le, ite_true, l1]
      have hr : r j (t + 1) = (next prog (run prog r0 t)).2 j := by simp only [r]; rw [run_succ]
      rw [hr, next, ← hidef, hl]
      cases ln with
      | inc j' a =>
        simp only [isInc, isDec, hl, Function.update_apply, beq_iff_eq]
        by_cases e : j = j'
        · subst e; simp [r]
        · rw [ite_eq_right e, ite_eq_right (Ne.symm e)]; simp [r]
      | dec j' a b =>
        have hd : d i t = p j' t := by simp only [d, hl, l1, one_mul]
        simp only [isInc, isDec, hl, beq_iff_eq, hd]
        by_cases e : j = j'
        · subst e
          simp only [p, ite_true]
          by_cases h0 : (run prog r0 t).2 j = 0
          · simp [r, h0]
          · simp only [r, h0, ite_false, Function.update_self]
            rw [ite_eq_left (by omega)]; simp; omega
        · rw [ite_eq_right (Ne.symm e)]
          split
          · simp [r]
          · simp [r, Function.update_of_ne e]
    have last : ∀ i ∈ range prog.length, l i s = 0 := fun i hi => by
      have := mem_range.mp hi
      exact ite_eq_right (by omega)
    have atEnd : ∀ t, s ≤ t → (∑ i ∈ range prog.length,
          if isDec prog j i then (if t ≤ s then d i t else 0) else 0) = 0 ∧
        (∑ i ∈ range prog.length, if isInc prog j i then (if t ≤ s then l i t else 0) else 0) =
          0 := by
      intro t ht
      constructor <;> refine sum_eq_zero fun i hi => ?_
      · split_ifs with h1 h2
        · obtain rfl : t = s := by omega
          have := dl i s; rw [last i hi] at this; omega
        · rfl
        · rfl
      · split_ifs with h1 h2
        · obtain rfl : t = s := by omega
          exact last i hi
        · rfl
        · rfl
    have hx : (if j = 0 then x else 0) = r j 0 := by
      simp only [r, run, Function.iterate_zero, id, hr0, init]
      by_cases h : j = 0
      · subst h; simp
      · rw [ite_eq_right h, dite_eq_right (by omega)]
    have le1 : ∀ t, (∑ i ∈ range prog.length,
          if isDec prog j i then (if t ≤ s then d i t else 0) else 0) ≤ 1 ∧
        (∑ i ∈ range prog.length, if isInc prog j i then (if t ≤ s then l i t else 0) else 0) ≤
          1 := by
      intro t
      constructor <;> refine le_trans (sum_le_sum fun i _ => ?_) (sumL (range prog.length) t)
      · have := dl i t; split_ifs <;> omega
      · split_ifs <;> omega
    have hrs := hcr j hj s le_rfl
    have hr00 := hcr j hj 0 (Nat.zero_le _)
    have b1 : ∀ t, dig Q (N (r j)) t + dig Q (r j s * Q ^ (s + 1)) t =
        if t ≤ s then r j t else if t = s + 1 then r j s else 0 := by
      intro t
      rw [dR j hj, dig_pow _ _ (by omega)]; split_ifs <;> omega
    have b1' : ∀ t, (if t ≤ s then r j t else if t = s + 1 then r j s else 0) < B := by
      intro t; split_ifs with h
      exacts [hcr j hj t h, hrs, by omega]
    have b2 : ∀ t, dig Q (N (r j) + ∑ i ∈ range prog.length, if isInc prog j i then N (l i) else 0) t
        = (if t ≤ s then r j t else 0) +
          ∑ i ∈ range prog.length, if isInc prog j i then (if t ≤ s then l i t else 0) else 0 := by
      intro t
      rw [dig_add _ _ fun t => ?_, dR j hj, dSL]
      rw [dR j hj, dSL]
      have := (le1 t).2
      split_ifs with h
      · have := hcr j hj t h; simp only [h, ite_true] at *; omega
      · simp only [h, ite_false] at *; omega
    rw [hx]
    apply dig_ext hQ1
    intro t
    rw [dig_add]
    · cases t with
      | zero =>
        rw [(dig_shift hQ0 _).1, (dig_cons (by omega) _).1, dig_add _ _ fun t => by
          rw [b1]; have := b1' t; omega, b1]
        simp
      | succ t =>
        rw [(dig_shift hQ0 _).2, (dig_cons (by omega) _).2, dig_add _ _ fun t => by
          rw [b1]; have := b1' t; omega, b1, b2, dSD]
        rcases lt_trichotomy t s with ht | rfl | ht
        · rw [ite_eq_left (by omega), ite_eq_left (by omega)]
          exact change1 t ht
        · rw [ite_eq_right (by omega), ite_eq_left rfl, ite_eq_left le_rfl, (atEnd _ le_rfl).1,
            (atEnd _ le_rfl).2]
        · rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
            (atEnd _ ht.le).1, (atEnd _ ht.le).2]
    · intro t
      rw [dig_add _ _ fun t => by rw [b1]; have := b1' t; omega, b1]
      have := b1' t
      cases t with
      | zero => rw [(dig_shift hQ0 _).1]; omega
      | succ t => rw [(dig_shift hQ0 _).2, dSD]; have := (le1 t).1; omega

/-! ### Step 3: the conditions describe a run -/

theorem determine (hM : Machine k prog) {s c B Q I : ℕ} {R L P T D e : ℕ → ℕ}
    (C : Conds k prog x s c B Q I R L P T D e) : Stops prog (init fun _ : Fin 1 => x) := by
  obtain ⟨⟨⟨hB, hlB⟩, hQ, hI⟩, ⟨c1, c2, c3, c4, c5⟩, c6, c7, c8, hxQ, c9⟩ := C
  have hQ1 : 1 < Q := by omega
  have hQ0 : 0 < Q := by omega
  have hQc : Q = 2 ^ (c + 1) := by rw [hQ, hB, pow_succ']
  have pre (N M : ℕ) : N ⪯ M ↔ ∀ t, dig Q N t ⪯ dig Q M t := by
    rw [hQc]; exact pre_dig _ (by omega) N M
  have dI := digit_I hQ1 hI
  have dBI : ∀ t, dig Q ((B - 1) * I) t = if t ≤ s then B - 1 else 0 := by
    intro t
    rw [dig_mul _ _ hQ0 (fun t => by rw [dI]; split <;> omega), dI]; split <;> omega
  -- the bounds of the digits
  have small : ∀ N, N ⪯ (B - 1) * I → ∀ t, dig Q N t < B ∧ (s < t → dig Q N t = 0) := by
    intro N h t
    have := (pre _ _).mp h t
    rw [dBI] at this
    split at this
    · exact ⟨by have := pre_le this; omega, by omega⟩
    · rw [pre_zero] at this; exact ⟨by omega, fun _ => this⟩
  have bit : ∀ N, N ⪯ I → ∀ t, dig Q N t ≤ 1 ∧ (s < t → dig Q N t = 0) := by
    intro N h t
    have := (pre _ _).mp h t
    rw [dI] at this
    split at this
    · exact ⟨pre_le this, by omega⟩
    · rw [pre_zero] at this; exact ⟨by omega, fun _ => this⟩
  -- exactly one digit `l_{i,t}` is 1
  have hsum : ∀ t, ∑ i ∈ range (prog.length + 1), dig Q (L i) t = if t ≤ s then 1 else 0 := by
    intro t
    rw [← dI t, ← c3, dig_sum]
    intro t
    calc _ ≤ ∑ i ∈ range (prog.length + 1), 1 :=
          sum_le_sum fun i hi => (bit _ (c2 i (mem_range.mp hi)) t).1
      _ < Q := by simp; omega
  have uniq : ∀ t i i', i ≤ prog.length → i' ≤ prog.length → dig Q (L i) t = 1 →
      i' ≠ i → dig Q (L i') t = 0 := by
    intro t i i' hi hi' h ne
    have h1 := sum_le_sum_of_subset (f := fun i => dig Q (L i) t)
      (show ({i, i'} : Finset ℕ) ⊆ range (prog.length + 1) by
        intro a ha; simp only [mem_insert, mem_singleton] at ha; rw [mem_range]; omega)
    rw [sum_pair (Ne.symm ne), hsum t] at h1
    split at h1 <;> omega
  have dl : ∀ t, dig Q (L prog.length) t = if t = s then 1 else 0 := by
    intro t; rw [c4]; simpa using dig_pow 1 s hQ1 t
  have start : dig Q (L 0) 0 = 1 := by
    have h := pre_le ((pre _ _).mp c5 0)
    rw [dig_zero, Nat.mod_eq_of_lt hQ1] at h
    have := (bit _ (c2 0 (by omega)) 0).1
    omega
  -- `p_{j,t}` is 1 exactly if `r_{j,t} ≥ 1`
  have hp : ∀ j < k, ∀ t ≤ s, dig Q (P j) t = if 0 < dig Q (R j) t then 1 else 0 := by
    intro j hj t ht
    obtain ⟨h1, h2, h3⟩ := c6 j hj
    have b1 : ∀ t, B * dig Q (P j) t < Q := fun t => by
      have := (bit _ h1 t).1; nlinarith
    have := congrArg (fun N => dig Q N t) h3
    rw [dig_add, dig_add, dig_mul _ _ hQ0 b1, dBI, ite_eq_left ht] at this
    · have a := (bit _ h1 t).1
      have b := (small _ (c1 j hj) t).1
      have d := (small _ h2 t).1
      rcases (show dig Q (P j) t = 0 ∨ dig Q (P j) t = 1 by omega) with h | h <;>
        rw [h] at this ⊢ <;> split <;> omega
    · intro t
      rw [dig_mul _ _ hQ0 b1]
      have a := (bit _ h1 t).1
      have d := (small _ h2 t).1
      nlinarith
    · intro t
      rw [dBI]
      have b := (small _ (c1 j hj) t).1
      split <;> omega
  -- `d_{i,t} = l_{i,t} p_{j,t}`
  have hd : ∀ i < prog.length, ∀ j a b, prog[i]? = some (.dec j a b) → ∀ t,
      dig Q (D i) t = dig Q (L i) t * dig Q (P j) t ∧
      dig Q (L i - D i) t = dig Q (L i) t - dig Q (D i) t := by
    intro i hi j a b hl t
    have hj : j < k := (hM _ (List.mem_of_getElem? hl)).1
    obtain ⟨h1, h2, h3, -, -⟩ := c8 i hi j a b hl
    have a1 := fun t => pre_le ((pre _ _).mp h1 t)
    have a2 := fun t => pre_le ((pre _ _).mp h2 t)
    have a3 := (bit _ h3 t).1
    have b1 := fun t => (bit _ (c2 i (by omega)) t).1
    have b2 := fun t => (bit _ (c6 j hj).1 t).1
    have lp : ∀ t, dig Q (L i + P j) t = dig Q (L i) t + dig Q (P j) t :=
      dig_add _ _ fun t => by
        have := b1 t; have := b2 t; omega
    rw [dig_sub hQ1 _ _ fun t => by rw [lp]; have := a1 t; omega, lp] at a3
    refine ⟨?_, dig_sub hQ1 _ _ a1 t⟩
    have := a1 t; have := a2 t; have := b1 t; have := b2 t
    rcases (show dig Q (L i) t = 0 ∨ dig Q (L i) t = 1 by omega) with h | h <;>
    rcases (show dig Q (P j) t = 0 ∨ dig Q (P j) t = 1 by omega) with h' | h' <;>
      simp only [h, h'] at * <;> omega
  have hdl : ∀ i < prog.length, ∀ j, isDec prog j i = true → ∀ t,
      dig Q (D i) t ≤ dig Q (L i) t := by
    intro i hi j h t
    unfold isDec at h
    split at h
    · next j' a b hl => exact pre_le ((pre _ _).mp (c8 i hi _ _ _ hl).1 t)
    · exact absurd h (by simp)
  -- the digits of the sixth condition
  have le1 : ∀ t, ∑ i ∈ range prog.length, dig Q (L i) t ≤ 1 := by
    intro t
    have := hsum t
    rw [sum_range_succ] at this
    split at this <;> omega
  have dSD : ∀ j t, dig Q (∑ i ∈ range prog.length, if isDec prog j i then D i else 0) t =
      ∑ i ∈ range prog.length, if isDec prog j i then dig Q (D i) t else 0 := by
    have e : ∀ j i t, dig Q (if isDec prog j i then D i else 0) t =
        if isDec prog j i then dig Q (D i) t else 0 := by
      intro j i t; split
      exacts [rfl, dig_of_zero t]
    intro j t
    rw [dig_sum _ _ fun t => ?_]
    · exact sum_congr rfl fun i _ => e j i t
    · refine lt_of_le_of_lt (le_trans (sum_le_sum fun i hi => ?_) (le1 t)) hQ1
      rw [e]; split
      · next h => exact hdl i (mem_range.mp hi) j h t
      · omega
  have dSL : ∀ j t, dig Q (∑ i ∈ range prog.length, if isInc prog j i then L i else 0) t =
      ∑ i ∈ range prog.length, if isInc prog j i then dig Q (L i) t else 0 := by
    have e : ∀ j i t, dig Q (if isInc prog j i then L i else 0) t =
        if isInc prog j i then dig Q (L i) t else 0 := by
      intro j i t; split
      exacts [rfl, dig_of_zero t]
    intro j t
    rw [dig_sum _ _ fun t => ?_]
    · exact sum_congr rfl fun i _ => e j i t
    · refine lt_of_le_of_lt (le_trans (sum_le_sum fun i hi => ?_) (le1 t)) hQ1
      rw [e]; split <;> omega
  have bD : ∀ j t, (∑ i ∈ range prog.length, if isDec prog j i then dig Q (D i) t else 0) ≤ 1 :=
    fun j t => le_trans (sum_le_sum fun i hi => by
      split
      · next h => exact hdl i (mem_range.mp hi) j h t
      · omega) (le1 t)
  have bL : ∀ j t, (∑ i ∈ range prog.length, if isInc prog j i then dig Q (L i) t else 0) ≤ 1 :=
    fun j t => le_trans (sum_le_sum fun i hi => by split <;> omega) (le1 t)
  have six : ∀ j < k, dig Q (R j) 0 = (if j = 0 then x else 0) ∧ ∀ t < s, dig Q (R j) (t + 1) +
      (∑ i ∈ range prog.length, if isDec prog j i then dig Q (D i) t else 0) = dig Q (R j) t +
        ∑ i ∈ range prog.length, if isInc prog j i then dig Q (L i) t else 0 := by
    intro j hj
    obtain ⟨he, h⟩ := c9 j hj
    have r1 := fun t => small _ (c1 j hj) t
    have b1 : ∀ t, dig Q (R j) t + dig Q (e j * Q ^ (s + 1)) t < Q := fun t => by
      rw [dig_pow _ _ he]
      have := r1 t
      split
      · rw [this.2 (by omega)]; omega
      · omega
    -- at the place `s + 1` the sums are 0
    have b2 : ∀ t, dig Q (R j + e j * Q ^ (s + 1)) t +
        dig Q (Q * ∑ i ∈ range prog.length, if isDec prog j i then D i else 0) t < Q := by
      intro t
      rw [dig_add _ _ b1, dig_pow _ _ he]
      cases t with
      | zero => rw [(dig_shift hQ0 _).1]; have := (r1 0).1; rw [ite_eq_right (by omega)]; omega
      | succ t =>
        rw [(dig_shift hQ0 _).2, dSD]
        have := bD j t
        split
        · next h =>
          have z : (∑ i ∈ range prog.length, if isDec prog j i then dig Q (D i) t else 0) = 0 := by
            refine sum_eq_zero fun i hi => ?_
            split
            · next h' =>
              have a := hdl i (mem_range.mp hi) j h' t
              have b := uniq t prog.length i le_rfl (by have := mem_range.mp hi; omega)
                (by rw [dl, ite_eq_left (by omega)]) (by have := mem_range.mp hi; omega)
              omega
            · rfl
          rw [z, (r1 _).2 (by omega)]; omega
        · have := (r1 (t + 1)).1; omega
    have b3 : ∀ t, dig Q (R j) t +
        dig Q (∑ i ∈ range prog.length, if isInc prog j i then L i else 0) t < Q := by
      intro t; rw [dSL]; have := bL j t; have := (r1 t).1; omega
    have hx' : (if j = 0 then x else 0) < Q := by split <;> omega
    constructor
    · have := congrArg (fun N => dig Q N 0) h
      rw [dig_add _ _ b2, dig_add _ _ b1, dig_pow _ _ he, (dig_shift hQ0 _).1,
        (dig_cons hx' _).1] at this
      simpa using this
    · intro t ht
      have := congrArg (fun N => dig Q N (t + 1)) h
      rw [dig_add _ _ b2, dig_add _ _ b1, dig_pow _ _ he, (dig_shift hQ0 _).2,
        (dig_cons hx' _).2, dig_add _ _ b3, dSD, dSL, ite_eq_right (by omega), add_zero] at this
      exact this
  -- the induction on the time
  have key : ∀ t ≤ s, dig Q (L (run prog (init fun _ : Fin 1 => x) t).1) t = 1 ∧
      ∀ j < k, (run prog (init fun _ : Fin 1 => x) t).2 j = dig Q (R j) t := by
    intro t
    induction t with
    | zero =>
      intro _
      refine ⟨start, fun j hj => ?_⟩
      rw [(six j hj).1]
      simp only [run, Function.iterate_zero, id, init]
      by_cases h : j = 0
      · subst h; simp
      · rw [ite_eq_right h, dite_eq_right (by omega)]
    | succ t ih =>
      intro ht
      obtain ⟨hl, hr⟩ := ih (by omega)
      have hle := run_le hM (init fun _ : Fin 1 => x) t
      rw [run_succ]
      generalize run prog (init fun _ : Fin 1 => x) t = C at hl hr hle ⊢
      obtain ⟨i, r⟩ := C
      simp only at hl hr hle ⊢
      have hi : i < prog.length := by
        refine lt_of_le_of_ne hle ?_
        rintro rfl
        rw [dl, ite_eq_right (by omega)] at hl; omega
      have next1 : ∀ N a, a ≤ prog.length → Q * N ⪯ L a → dig Q N t = 1 →
          dig Q (L a) (t + 1) = 1 := by
        intro N a ha h h1
        have h2 := pre_le ((pre _ _).mp h (t + 1))
        rw [(dig_shift hQ0 _).2, h1] at h2
        have := (bit _ (c2 a (by omega)) (t + 1)).1
        omega
      have six' : ∀ j < k, dig Q (R j) (t + 1) + (if isDec prog j i then dig Q (D i) t else 0) =
          r j + if isInc prog j i then 1 else 0 := by
        intro j hj
        have h := (six j hj).2 t (by omega)
        rw [sum_eq_single_of_mem i (mem_range.mpr hi) fun i' hi' ne => by
            split
            · next h' =>
              have := hdl i' (mem_range.mp hi') j h' t
              have := uniq t i i' (by omega) (by have := mem_range.mp hi'; omega) hl ne
              omega
            · rfl,
          sum_eq_single_of_mem i (mem_range.mpr hi) fun i' hi' ne => by
            rw [uniq t i i' (by omega) (by have := mem_range.mp hi'; omega) hl ne]
            split <;> rfl, hl, ← hr j hj] at h
        exact h
      obtain ⟨ln, hln⟩ : ∃ ln, prog[i]? = some ln := ⟨_, List.getElem?_eq_getElem hi⟩
      have hm := hM _ (List.mem_of_getElem? hln)
      cases ln with
      | inc j a =>
        simp only [next, hln]
        refine ⟨next1 _ a hm.2 (c7 i hi j a hln) hl, fun j' hj' => ?_⟩
        have := six' j' hj'
        simp only [isDec, isInc, hln, beq_iff_eq] at this
        by_cases ej : j' = j
        · subst ej; simp at this ⊢; omega
        · rw [Function.update_of_ne ej]
          rw [ite_eq_right (Ne.symm ej)] at this; simp at this; omega
      | dec j a b =>
        have hj : j < k := hm.1
        obtain ⟨-, -, -, h4, h5⟩ := c8 i hi j a b hln
        obtain ⟨d1, d2⟩ := hd i hi j a b hln t
        rw [hl, one_mul, hp j hj t (by omega), ← hr j hj] at d1
        rw [hl, d1] at d2
        simp only [next, hln]
        by_cases h0 : r j = 0
        · rw [h0] at d1 d2
          simp only [h0, ite_true]
          refine ⟨next1 _ b hm.2.2.1 h5 (by simpa using d2), fun j' hj' => ?_⟩
          have := six' j' hj'
          simp only [isDec, isInc, hln, d1] at this
          simp at this; omega
        · rw [ite_eq_left (by omega)] at d1
          simp only [h0, ite_false]
          refine ⟨next1 _ a hm.2.1 h4 d1, fun j' hj' => ?_⟩
          have := six' j' hj'
          simp only [isDec, isInc, hln, d1, beq_iff_eq] at this
          by_cases ej : j' = j
          · subst ej; simp at this ⊢; omega
          · rw [Function.update_of_ne ej]
            rw [ite_eq_right (Ne.symm ej)] at this; simp at this; omega
  -- at the time `s` the machine is in the last line
  refine ⟨s, ?_⟩
  by_contra hne
  have h1 := (key s le_rfl).1
  have h2 := uniq s prog.length _ le_rfl (run_le hM (init fun _ : Fin 1 => x) s)
    (by rw [dl, ite_eq_left rfl]) hne
  omega

end Arche.Lessons.MachinesAndEquations.Conditions
