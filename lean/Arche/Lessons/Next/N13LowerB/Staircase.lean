import Arche.Lessons.LowerBounds.Shannon

/-! Every number of gates up to `2^n/(4n)` is nearly reached by some function. -/

namespace Arche.Lessons.Next.N13LowerB.Staircase

open Arche.Lessons.LowerBounds.Shannon

variable {n : ℕ}

/-- `f` is computed by a circuit with at most `s` gates. -/
def Within (f : Cube n → Bool) (s : ℕ) : Prop := ∃ t ≤ s, HasCircuit f t

/-- For `n ≥ 5` some function is not computed with at most `2^n/(4n)` gates: by Shannon's theorem
at most `2^(2^(n-1))` of the `2^(2^n)` functions are. -/
theorem exists_hard (hn : 5 ≤ n) :
    ∃ g : Cube n → Bool, ¬ ∃ s : ℕ, (s : ℝ) ≤ 2 ^ n / (4 * n) ∧ HasCircuit g s := by
  by_contra! h
  obtain ⟨h1, h2⟩ := certificate.1 n hn
  rw [Set.eq_univ_of_forall (s := {f : Cube n → Bool | _}) h, Set.ncard_univ,
    Nat.card_eq_fintype_card, h1] at h2
  have h3 : 2 ^ (n - 1) < 2 ^ n := Nat.pow_lt_pow_right (by norm_num) (by omega)
  exact absurd h2 (not_le.2 (Nat.pow_lt_pow_right (by norm_num) h3))

/-- The function with the value `1` exactly at the inputs of a list. -/
def on (l : List (Cube n)) (x : Cube n) : Bool := decide (x ∈ l)

/-- Step 1. A way from the constant `0` to a function that is not computed with at most `s` gates;
each function differs from the one before at exactly one input. -/
theorem step1 (hn : 5 ≤ n) {s : ℕ} (hs : (s : ℝ) ≤ 2 ^ n / (4 * n)) :
    ∃ (r : ℕ) (f : ℕ → Cube n → Bool), (f 0 = fun _ => false) ∧ ¬ Within (f r) s ∧
      ∀ j < r, ∃ a, ∀ x, f (j + 1) x = xor (f j x) (decide (x = a)) := by
  obtain ⟨g, hg⟩ := exists_hard hn
  -- the inputs `a_1, …, a_r` with `g(a_j) = 1`
  let l : List (Cube n) := (Finset.univ.filter fun x => g x = true).toList
  have hl : l.Nodup := Finset.nodup_toList _
  refine ⟨l.length, fun j => on (l.take j), by funext x; simp [on], ?_, fun j hj => ?_⟩
  · have : on (l.take l.length) = g := by
      funext x; rw [List.take_length]; simp [on, l]
    dsimp only
    rw [this]
    rintro ⟨t, ht, h⟩
    exact hg ⟨t, le_trans (by exact_mod_cast ht) hs, h⟩
  · refine ⟨l[j], fun x => ?_⟩
    have hnot : l[j] ∉ l.take j := by
      intro h
      obtain ⟨i, hi, e⟩ := List.mem_take_iff_getElem.1 h
      have := (hl.getElem_inj_iff (hi := by omega) (hj := hj)).1 e
      omega
    simp only [on, List.take_add_one, List.getElem?_eq_getElem hj, Option.toList_some,
      List.mem_append, List.mem_singleton]
    by_cases h : x = l[j]
    · subst h; simp [hnot]
    · simp [h]

/-- With `k + 1` more gates the circuit `c` also computes the condition that the first `k + 2`
variables have the right values. -/
theorem conditions {r : ℕ} (c : Circuit n r) (a : Cube n) (k : ℕ) (hk : k + 2 ≤ n) :
    ∃ d : Circuit n (r + k + 1),
      (∀ x (i : Fin r), d.val x ⟨i, by omega⟩ = c.val x i) ∧
      ∀ x, d.val x (Fin.last _) = decide (∀ i : Fin n, (i : ℕ) < k + 2 → x i = a i) := by
  induction k with
  | zero =>
    refine ⟨.snoc c (fun u v => (u == a ⟨0, by omega⟩) && (v == a ⟨1, by omega⟩),
      .inl ⟨0, by omega⟩, .inl ⟨1, by omega⟩), fun x i => ?_, fun x => ?_⟩
    · exact Fin.snoc_castSucc (α := fun _ => Bool) _ _ i
    · simp only [Circuit.val, Nat.add_zero, Fin.snoc_last, Sum.elim_inl]
      rw [Bool.eq_iff_iff]
      simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq]
      refine ⟨fun h i hi => ?_, fun h => ⟨h _ (by simp), h _ (by simp)⟩⟩
      obtain ⟨i, hin⟩ := i
      obtain rfl | rfl : i = 0 ∨ i = 1 := by simp at hi; omega
      exacts [h.1, h.2]
  | succ k ih =>
    obtain ⟨d, h1, h2⟩ := ih (by omega)
    refine ⟨.snoc d (fun u v => u && (v == a ⟨k + 2, by omega⟩),
      .inr (Fin.last _), .inl ⟨k + 2, by omega⟩), fun x i => ?_, fun x => ?_⟩
    · rw [← h1 x i]
      exact Fin.snoc_castSucc (α := fun _ => Bool) _ _ (⟨i, by omega⟩ : Fin (r + k + 1))
    · change Fin.snoc (α := fun _ => Bool) _ _ (Fin.last (r + k + 1)) = _
      rw [Fin.snoc_last, Sum.elim_inl, Sum.elim_inr]
      change (d.val x (Fin.last (r + k)) && _) = _
      rw [h2, Bool.eq_iff_iff]
      simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq]
      refine ⟨fun h i hi => ?_, fun h => ⟨fun i hi => h i (by omega), h _ (by simp)⟩⟩
      rcases Nat.lt_or_ge i (k + 2) with h' | h'
      · exact h.1 i h'
      · obtain rfl : i = ⟨k + 2, by omega⟩ := Fin.ext (by simp; omega)
        exact h.2

/-- Step 2. One change costs at most `n` gates: `n - 1` for the function that is `1` only at `a`,
and one for the sum modulo `2`. -/
theorem step2 (hn : 2 ≤ n) {f f' : Cube n → Bool} {s : ℕ} (a : Cube n)
    (h : ∀ x, f' x = xor (f x) (decide (x = a))) (hf : Within f s) : Within f' (s + n) := by
  obtain ⟨t, ht, r, rfl, c, hc⟩ := hf
  obtain ⟨d, h1, h2⟩ := conditions c a (n - 2) (by omega)
  refine ⟨r + 1 + (n - 2) + 1 + 1, by omega, _, rfl,
    .snoc d (xor, .inr ⟨r, by omega⟩, .inr (Fin.last _)), fun x => ?_⟩
  change Fin.snoc (α := fun _ => Bool) _ _ (Fin.last _) = _
  have h1' := h1 x (Fin.last r)
  simp only [Fin.val_last] at h1'
  rw [Fin.snoc_last, Sum.elim_inr, Sum.elim_inr, h1', h2, hc, h]
  refine congrArg (xor (f x)) ?_
  rw [decide_eq_decide]
  exact ⟨fun h => funext fun i => h i (by omega), fun h i _ => by rw [h]⟩

/-- The constant `0` needs one gate. -/
theorem zero_within (hn : 1 ≤ n) {s : ℕ} (hs : 1 ≤ s) : Within (fun _ : Cube n => false) s :=
  ⟨1, hs, 0, rfl, .snoc .nil (fun _ _ => false, .inl ⟨0, hn⟩, .inl ⟨0, hn⟩), fun _ => rfl⟩

/-- `logic.lower-bounds.staircase.proof`. For `n ≥ 5` and an integer `s` with
`1 ≤ s ≤ 2^n/(4n)` some function of `n` bits is computed by a circuit with at most `s + n` gates,
but by no circuit with at most `s` gates. -/
theorem staircase (n : ℕ) (hn : 5 ≤ n) (s : ℕ) (h1 : 1 ≤ s) (hs : (s : ℝ) ≤ 2 ^ n / (4 * n)) :
    ∃ f : Cube n → Bool, (∃ t ≤ s + n, HasCircuit f t) ∧ ¬ ∃ t ≤ s, HasCircuit f t := by
  classical
  obtain ⟨r, f, h0, hr, step⟩ := step1 hn hs
  -- Step 3: the smallest `j` such that `f_j` is not computed with at most `s` gates
  have ex : ∃ j, ¬ Within (f j) s := ⟨r, hr⟩
  obtain ⟨j, hj⟩ : ∃ j, Nat.find ex = j + 1 := by
    refine Nat.exists_eq_succ_of_ne_zero fun h => ?_
    have := Nat.find_spec ex
    rw [h, h0] at this
    exact this (zero_within (by omega) h1)
  have hjr : j < r := by have := Nat.find_min' ex hr; omega
  have before : Within (f j) s := not_not.1 (Nat.find_min ex (m := j) (by omega))
  obtain ⟨a, ha⟩ := step j hjr
  refine ⟨f (j + 1), step2 (by omega) a ha before, ?_⟩
  have := Nat.find_spec ex
  rwa [hj] at this

#print axioms staircase
end Arche.Lessons.Next.N13LowerB.Staircase
