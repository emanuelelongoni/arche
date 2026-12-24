import Arche.Lessons.RandomBits.Amplify
import Arche.Lessons.RandomBits.MachineCircuit

/-!
# Coins can be replaced by advice

Every problem in `BPP` has polynomial circuits. One word of random bits is good for all inputs of
length `n`; it is wired into the circuits for the test `R`, and further gates count the runs that
accept.
-/

namespace Arche.Lessons.RandomBits.Adleman

open Shared Amplify MachineCircuit Arche.Lessons.LowerBounds.Shannon

/-! ### Step 1: a good word -/

/-- With `p(n) = n + 1` some word of random bits gives the right answer for all inputs of
length `n`. -/
theorem good_word {L R : Set Word} {m : ℕ → ℕ} (h : Coins L R m) (n : ℕ) :
    ∃ w : Cube (18 * (n + 1) * m n), ∀ x : Cube n,
      pair (List.ofFn x) (List.ofFn w) ∈ repeated R (fun n => n + 1) m ↔ List.ofFn x ∈ L := by
  have each : ∀ x : Cube n, (chance fun w : Cube (18 * (n + 1) * m n) =>
      Wrong L (repeated R (fun n => n + 1) m) (List.ofFn x) (List.ofFn w)) ≤
      (2 : ℝ)⁻¹ ^ (n + 1) := by
    intro x
    have := partB h (fun n => n + 1) (fun n => by omega) (List.ofFn x)
    rwa [List.length_ofFn] at this
  have all := (chance_union fun (x : Cube n) (w : Cube (18 * (n + 1) * m n)) =>
    Wrong L (repeated R (fun n => n + 1) m) (List.ofFn x) (List.ofFn w)).trans
    (Finset.sum_le_sum fun x _ => each x)
  have half : ∑ _x : Cube n, (2 : ℝ)⁻¹ ^ (n + 1) = 1 / 2 := by
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool,
      Fintype.card_fin, nsmul_eq_mul]
    push_cast
    rw [pow_succ, ← mul_assoc, ← mul_pow]
    norm_num
  obtain ⟨w, hw⟩ := exists_of_chance (all.trans_lt (by rw [half]; norm_num))
  refine ⟨w, fun x => ?_⟩
  by_contra k
  exact hw ⟨x, k⟩

/-! ### Step 2: the circuit -/

section circuit
variable {n s : ℕ} {S : Set (Cube n → Bool)}

lemma twice_get (x : Word) : ∀ j, (twice x)[j]? = x[j / 2]? := by
  induction x with
  | nil => intro j; simp [twice]
  | cons b x ih =>
    intro j
    rcases j with _ | _ | j
    · simp [twice]
    · simp [twice]
    · have := ih j
      rw [show (j + 1 + 1) / 2 = j / 2 + 1 by omega]
      simpa [twice] using this

/-- The letter `j` of the pair `(x, w)`. -/
def letter (w : Word) (M : ℕ) (x : Cube n) (j : Fin M) : Bool :=
  (pair (List.ofFn x) w)[j.val]?.getD false

lemma ofFn_letter (w : Word) {M : ℕ} (hM : M = 2 * n + 2 + w.length) (x : Cube n) :
    List.ofFn (letter w M x) = pair (List.ofFn x) w := by
  refine List.ext_getElem (by simp [length_pair, hM]) fun j h₁ h₂ => ?_
  simp [letter, List.getElem?_eq_getElem h₂]

/-- Each letter of the pair `(x, w)` for a fixed `w` is a bit of `x` or a fixed bit. -/
lemma letter_mem (hS : ∀ i : Fin n, (fun x : Cube n => x i) ∈ S) (hc : ∀ b, (fun _ => b) ∈ S)
    (w : Word) (M : ℕ) (j : Fin M) : (fun x : Cube n => letter w M x j) ∈ S := by
  have len : ∀ x : Cube n, (twice (List.ofFn x)).length = 2 * n := by simp [length_twice]
  by_cases l : j.val < 2 * n
  · have e : (fun x : Cube n => letter w M x j) = fun x => x ⟨j.val / 2, by omega⟩ := by
      funext x
      have k : j.val / 2 < n := by omega
      simp only [letter, pair]
      rw [List.getElem?_append_left (by rw [len]; exact l), twice_get]
      simp [k]
    rw [e]; exact hS _
  · have e : (fun x : Cube n => letter w M x j) =
        fun _ => (false :: true :: w)[j.val - 2 * n]?.getD false := by
      funext x
      simp only [letter, pair]
      rw [List.getElem?_append_right (by rw [len]; omega), len]
    rw [e]; exact hc _

/-- The number of the runs before `i` that accept. -/
def count (b : ℕ → Cube n → Bool) (i : ℕ) (x : Cube n) : ℕ := ∑ j ∈ Finset.range i, (b j x).toNat

lemma count_succ (b : ℕ → Cube n → Bool) (i : ℕ) (x : Cube n) :
    count b (i + 1) x = count b i x + (b i x).toNat := Finset.sum_range_succ _ _

/-- Counting the values `1` among `t` bits, with `2 (t + 1)` gates for each bit. -/
lemma counter (h : Avail s S) (hc : ∀ b, (fun _ => b) ∈ S) (b : ℕ → Cube n → Bool) (t : ℕ)
    (hb : ∀ i < t, b i ∈ S) : Avail (s + t * ((t + 1) * 2))
      (S ∪ {f | ∃ a ≤ t, f = fun x => decide (a ≤ count b t x)}) := by
  refine Avail.rounds (fun i => S ∪ {f | ∃ a ≤ t, f = fun x => decide (a ≤ count b i x)})
    (fun i hi s hs => ?_) (h.mono le_rfl ?_)
  · have := hs.each (K := 2) (N := t + 1)
      (fun a : Fin (t + 1) => {fun x => decide (a.val ≤ count b (i + 1) x)}) fun a s S' hS hs => by
        have old : ∀ a ≤ t, (fun x => decide (a ≤ count b i x)) ∈ S' :=
          fun a ha => hS (.inr ⟨a, ha, rfl⟩)
        obtain ⟨a, ha⟩ := a
        cases a with
        | zero =>
          refine hs.mono (by omega) ?_
          rintro f (hf | hf)
          · exact hf
          · rw [Set.mem_singleton_iff.mp hf]
            simpa using old 0 (by omega)
        | succ a =>
          have g₁ := hs.gate (fun u v => u && v) (old a (by omega)) (hS (.inl (hb i hi)))
          have g₂ := g₁.gate (fun u v => u || v) (.inr (old (a + 1) (by omega))) (.inl rfl)
          refine g₂.mono le_rfl ?_
          rintro f (hf | hf)
          · exact .inr (.inr hf)
          · refine .inl ?_
            rw [Set.mem_singleton_iff.mp hf]
            funext x
            simp only [count_succ]
            cases b i x
            · simp
            · rw [Bool.eq_iff_iff]
              simp only [Bool.toNat_true, Bool.and_true, Bool.or_eq_true, decide_eq_true_eq]
              omega
    refine this.mono le_rfl ?_
    rintro f (hf | ⟨a, ha, rfl⟩)
    · exact .inl (.inl hf)
    · exact .inr (Set.mem_iUnion.mpr ⟨⟨a, by omega⟩, rfl⟩)
  · rintro f (hf | ⟨a, -, rfl⟩)
    · exact hf
    · have : (fun x : Cube n => decide (a ≤ count b 0 x)) = fun _ => decide (a ≤ 0) := by
        funext x; simp [count]
      rw [this]; exact hc _

/-- Step 2 with explicit numbers. If the test `R` has a circuit with `s` gates for the words of
length `2 n + 2 + m(n)`, then `L` has a circuit with at most `t s + 2 t (t + 1) + 3` gates for the
words of length `n`, where `t = 18 (n + 1)`. -/
theorem circuit {L R : Set Word} {m : ℕ → ℕ} (h : Coins L R m) (hn : 1 ≤ n) {s : ℕ}
    {f : Cube (2 * n + 2 + m n) → Bool} (hf : HasCircuit f s)
    (hR : ∀ y, f y = true ↔ List.ofFn y ∈ R) :
    ∃ s' ≤ 18 * (n + 1) * s + 2 * (18 * (n + 1)) * (18 * (n + 1) + 1) + 3,
      ∃ g : Cube n → Bool, HasCircuit g s' ∧ ∀ x, g x = true ↔ List.ofFn x ∈ L := by
  classical
  obtain ⟨w, hw⟩ := good_word h n
  let t := 18 * (n + 1)
  have ht : t = 18 * (n + 1) := rfl
  -- the two constant gates
  have v := avail_vars (n := n)
  have g₁ := v.gate (fun _ _ => false) ⟨⟨0, hn⟩, rfl⟩ ⟨⟨0, hn⟩, rfl⟩
  have g₂ := g₁.gate (fun _ _ => true) (.inl rfl) (.inl rfl)
  set S₀ : Set (Cube n → Bool) := insert (fun _ => true) (insert (fun _ => false)
    (Set.range fun (i : Fin n) (x : Cube n) => x i)) with hS₀
  have hv : ∀ i : Fin n, (fun x : Cube n => x i) ∈ S₀ := fun i => .inr (.inr ⟨i, rfl⟩)
  have hc : ∀ b, (fun _ => b) ∈ S₀ := by
    rintro (_ | _)
    · exact .inr (.inl rfl)
    · exact .inl rfl
  -- the `t` runs with fixed coins
  let u : Fin t → Word := fun i => List.ofFn (cut t (m n) w i)
  let run : Fin t → Cube n → Bool := fun i x => f (letter (u i) _ x)
  have g₃ := g₂.each (K := s) (fun i => {run i}) fun i s' S' hS hs =>
    (hs.wireFn hf (fun j x => letter (u i) _ x j) fun j =>
      letter_mem (fun i => hS (hv i)) (fun b => hS (hc b)) (u i) _ j).mono le_rfl (by
        rintro f (hf | hf)
        · exact .inr hf
        · exact .inl hf)
  have run_iff : ∀ i x, run i x = true ↔ pair (List.ofFn x) (u i) ∈ R := by
    intro i x
    rw [← ofFn_letter (u i) (M := 2 * n + 2 + m n) (by simp [u]) x]
    exact hR _
  -- the majority
  let b : ℕ → Cube n → Bool := fun i => if h : i < t then run ⟨i, h⟩ else fun _ => false
  have hb : ∀ i < t, b i ∈ S₀ ∪ ⋃ i, {run i} := fun i hi =>
    .inr (Set.mem_iUnion.mpr ⟨⟨i, hi⟩, by simp [b, hi]⟩)
  have g₄ := counter g₃ (fun b => .inl (hc b)) b t hb
  obtain ⟨s', hs', out⟩ := g₄.out (.inr ⟨t / 2 + 1, by omega, rfl⟩)
  refine ⟨s', hs'.trans (le_of_eq (by ring)), _, out, fun x => ?_⟩
  have number : count b t x = (Finset.univ.filter fun i => pair (List.ofFn x) (u i) ∈ R).card := by
    unfold count
    rw [Finset.sum_range, Finset.card_filter]
    refine Finset.sum_congr rfl fun i _ => ?_
    have := run_iff i x
    simp only [b, i.2, dite_true, Fin.eta]
    by_cases k : pair (List.ofFn x) (u i) ∈ R
    · simp [k, this.mpr k]
    · simp [k, Bool.eq_false_iff.mpr fun l => k (this.mp l)]
  rw [decide_eq_true_eq, number, ← hw x, mem_cut (p := fun n => n + 1) (List.length_ofFn)]
  change _ ↔ Majority R (List.ofFn x) u
  unfold Majority
  have : (Finset.univ.filter fun i => pair (List.ofFn x) (u i) ∈ R).card =
    (@Finset.filter _ (fun i => pair (List.ofFn x) (u i) ∈ R)
      (fun _ => Classical.propDecidable _) Finset.univ).card := by congr!
  rw [this]
  omega

end circuit

/-- `logic.complexity.adleman.proof`. Every problem in `BPP` has polynomial circuits. -/
theorem adleman {L : Set Word} (hL : L ∈ BPP) : PolyCircuits L := by
  obtain ⟨R, hR, C, k, -, h⟩ := hL
  obtain ⟨C₂, k₂, circuits⟩ := p_circuits hR
  refine ⟨18 * C₂ * (C + 3) ^ k₂ + 687, (k + 1) * k₂ + 2, fun n hn => ?_⟩
  obtain ⟨s, hs, f, hf, hfR⟩ := circuits (2 * n + 2 + poly C k n) (by omega)
  obtain ⟨s', hs', g, hg, hgL⟩ := circuit h hn hf hfR
  refine ⟨s', hs'.trans ?_, g, hg, hgL⟩
  have p : 1 ≤ (n + 1) ^ k := Nat.one_le_pow _ _ (by omega)
  have len : 2 * n + 2 + poly C k n + 1 ≤ (C + 3) * (n + 1) ^ (k + 1) := by
    unfold poly
    have a : (n + 1) ^ k * 1 ≤ (n + 1) ^ (k + 1) := by
      rw [pow_succ]; exact Nat.mul_le_mul_left _ (by omega)
    have b : 1 * (n + 1) ≤ (n + 1) ^ (k + 1) := by
      rw [pow_succ]; exact Nat.mul_le_mul_right _ p
    nlinarith
  have hs₂ : s ≤ C₂ * (C + 3) ^ k₂ * (n + 1) ^ ((k + 1) * k₂) := by
    refine hs.trans ?_
    unfold poly at len ⊢
    calc _ ≤ C₂ * ((C + 3) * (n + 1) ^ (k + 1)) ^ k₂ := by gcongr
      _ = _ := by rw [mul_pow, ← pow_mul]; ring
  unfold poly
  set X := (n + 1) ^ ((k + 1) * k₂) with hX
  have q : 1 ≤ X := Nat.one_le_pow _ _ (by omega)
  rw [pow_add, ← hX]
  calc _ ≤ 18 * (n + 1) * (C₂ * (C + 3) ^ k₂ * X) +
        2 * (18 * (n + 1)) * (18 * (n + 1) + 1) + 3 := by gcongr
    _ ≤ 18 * (n + 1) ^ 2 * (C₂ * (C + 3) ^ k₂ * X) + 687 * (X * (n + 1) ^ 2) := by
        have e₁ : n + 1 ≤ (n + 1) ^ 2 := by nlinarith
        have e₂ : 1 * (n + 1) ^ 2 ≤ X * (n + 1) ^ 2 := Nat.mul_le_mul_right _ q
        have e₃ : 18 * (n + 1) * (C₂ * (C + 3) ^ k₂ * X) ≤
          18 * (n + 1) ^ 2 * (C₂ * (C + 3) ^ k₂ * X) := by gcongr
        nlinarith
    _ = _ := by ring

end Arche.Lessons.RandomBits.Adleman
