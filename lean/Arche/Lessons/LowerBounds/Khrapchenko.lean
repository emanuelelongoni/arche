import Mathlib.Analysis.Real.Sqrt
import Mathlib.InformationTheory.Hamming
import Arche.Lessons.LowerBounds.Formula

/-!
# Khrapchenko's bound for the size of a formula
-/

namespace Arche.Lessons.LowerBounds.Khrapchenko

open Formula

variable {n : ℕ}

/-- The pairs in `A × B` that differ in exactly one place. -/
def pairs (A B : Finset (Fin n → Bool)) : Finset ((Fin n → Bool) × (Fin n → Bool)) :=
  (A ×ˢ B).filter fun s => hammingDist s.1 s.2 = 1

theorem mem_pairs {A B : Finset (Fin n → Bool)} {s : (Fin n → Bool) × (Fin n → Bool)} :
    s ∈ pairs A B ↔ (s.1 ∈ A ∧ s.2 ∈ B) ∧ hammingDist s.1 s.2 = 1 := by
  simp [pairs]

/-- If `a` and `b` differ in exactly one place and differ at `i`, they agree elsewhere. -/
theorem agree {a b : Fin n → Bool} (h : hammingDist a b = 1) {i j : Fin n} (hi : a i ≠ b i)
    (hj : j ≠ i) : a j = b j := by
  by_contra hne
  obtain ⟨k, hk⟩ := Finset.card_eq_one.1 h
  have h1 : i ∈ ({k} : Finset (Fin n)) := hk ▸ Finset.mem_filter.2 ⟨Finset.mem_univ _, hi⟩
  have h2 : j ∈ ({k} : Finset (Fin n)) := hk ▸ Finset.mem_filter.2 ⟨Finset.mem_univ _, hne⟩
  exact hj ((Finset.mem_singleton.1 h2).trans (Finset.mem_singleton.1 h1).symm)

theorem third : ∀ {p q r : Bool}, p ≠ q → p ≠ r → q = r := by decide

/-- Step 1 for a literal. Every `a` belongs to at most one pair, and so does every `b`. -/
theorem literal (i : Fin n) (A B : Finset (Fin n → Bool)) (h : ∀ a ∈ A, ∀ b ∈ B, a i ≠ b i) :
    (pairs A B).card ≤ A.card ∧ (pairs A B).card ≤ B.card := by
  constructor
  · refine Finset.card_le_card_of_injOn Prod.fst (fun s hs => (mem_pairs.1 hs).1.1) ?_
    rintro ⟨a, b⟩ hs ⟨a', b'⟩ ht (rfl : a = a')
    obtain ⟨⟨ha, hb⟩, hd⟩ := mem_pairs.1 hs
    obtain ⟨⟨-, hb'⟩, hd'⟩ := mem_pairs.1 ht
    refine Prod.ext rfl (funext fun j => ?_)
    by_cases hj : j = i
    · subst hj
      exact third (h a ha b hb) (h a ha b' hb')
    · exact (agree hd (h a ha b hb) hj).symm.trans (agree hd' (h a ha b' hb') hj)
  · refine Finset.card_le_card_of_injOn Prod.snd (fun s hs => (mem_pairs.1 hs).1.2) ?_
    rintro ⟨a, b⟩ hs ⟨a', b'⟩ ht (rfl : b = b')
    obtain ⟨⟨ha, hb⟩, hd⟩ := mem_pairs.1 hs
    obtain ⟨⟨ha', -⟩, hd'⟩ := mem_pairs.1 ht
    refine Prod.ext (funext fun j => ?_) rfl
    by_cases hj : j = i
    · subst hj
      exact third (h a ha b hb).symm (h a' ha' b hb).symm
    · exact (agree hd (h a ha b hb) hj).trans (agree hd' (h a' ha' b hb) hj).symm

theorem card_pairs_right (A B : Finset (Fin n → Bool)) (p : (Fin n → Bool) → Prop)
    [DecidablePred p] : (pairs A B).card =
      (pairs A (B.filter p)).card + (pairs A (B.filter fun b => ¬ p b)).card := by
  rw [← Finset.card_filter_add_card_filter_not (s := pairs A B) fun s => p s.2]
  congr 2 <;> (ext s; simp only [mem_pairs, Finset.mem_filter]; tauto)

theorem card_pairs_left (A B : Finset (Fin n → Bool)) (p : (Fin n → Bool) → Prop)
    [DecidablePred p] : (pairs A B).card =
      (pairs (A.filter p) B).card + (pairs (A.filter fun a => ¬ p a) B).card := by
  rw [← Finset.card_filter_add_card_filter_not (s := pairs A B) fun s => p s.1]
  congr 2 <;> (ext s; simp only [mem_pairs, Finset.mem_filter]; tauto)

/-- Step 1, the inequality of Cauchy and Schwarz: from `h₁² ≤ l₁ a b₁` and `h₂² ≤ l₂ a b₂` follows
`(h₁ + h₂)² ≤ (l₁ + l₂) a (b₁ + b₂)`. -/
theorem add_up {h₁ h₂ l₁ l₂ a b₁ b₂ : ℕ} (e₁ : h₁ ^ 2 ≤ l₁ * (a * b₁))
    (e₂ : h₂ ^ 2 ≤ l₂ * (a * b₂)) : (h₁ + h₂) ^ 2 ≤ (l₁ + l₂) * (a * (b₁ + b₂)) := by
  have s₁ : (h₁ : ℝ) ≤ √a * (√l₁ * √b₁) := by
    rw [← Real.sqrt_mul (by positivity), ← Real.sqrt_mul (by positivity)]
    refine Real.le_sqrt_of_sq_le ?_
    have : (h₁ : ℝ) ^ 2 ≤ l₁ * (a * b₁) := by exact_mod_cast e₁
    linarith
  have s₂ : (h₂ : ℝ) ≤ √a * (√l₂ * √b₂) := by
    rw [← Real.sqrt_mul (by positivity), ← Real.sqrt_mul (by positivity)]
    refine Real.le_sqrt_of_sq_le ?_
    have : (h₂ : ℝ) ^ 2 ≤ l₂ * (a * b₂) := by exact_mod_cast e₂
    linarith
  have cs : √(l₁ : ℝ) * √b₁ + √l₂ * √b₂ ≤ √(l₁ + l₂) * √(b₁ + b₂) := by
    have := Real.sum_sqrt_mul_sqrt_le (Finset.univ : Finset (Fin 2))
      (f := ![(l₁ : ℝ), l₂]) (g := ![(b₁ : ℝ), b₂])
      (fun i => by fin_cases i <;> simp) (fun i => by fin_cases i <;> simp)
    simpa [Fin.sum_univ_two] using this
  have s : (h₁ + h₂ : ℝ) ≤ √a * (√(l₁ + l₂) * √(b₁ + b₂)) := by
    calc (h₁ + h₂ : ℝ) ≤ √a * (√l₁ * √b₁ + √l₂ * √b₂) := by rw [mul_add]; exact add_le_add s₁ s₂
      _ ≤ _ := mul_le_mul_of_nonneg_left cs (Real.sqrt_nonneg _)
  have t := pow_le_pow_left₀ (by positivity) s 2
  rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity),
    Real.sq_sqrt (by positivity)] at t
  have t' : ((h₁ + h₂ : ℕ) : ℝ) ^ 2 ≤ ((l₁ + l₂) * (a * (b₁ + b₂)) : ℕ) := by
    push_cast; linarith
  exact_mod_cast t'

/-- Step 1. The inequality for every formula with the value `1` on `A` and `0` on `B`. -/
theorem step_one (φ : Form n) : ∀ A B : Finset (Fin n → Bool), (∀ a ∈ A, φ.eval a = true) →
    (∀ b ∈ B, φ.eval b = false) → (pairs A B).card ^ 2 ≤ φ.size * (A.card * B.card) := by
  induction φ with
  | lit i c =>
    intro A B hA hB
    obtain ⟨h1, h2⟩ := literal i A B fun a ha b hb e => by
      have h1 := hA a ha
      have h2 := hB b hb
      simp only [Form.eval, e] at h1 h2
      simp [h1] at h2
    rw [Form.size, one_mul, sq]
    exact Nat.mul_le_mul h1 h2
  | and φ ψ hφ hψ =>
    intro A B hA hB
    have hA' : ∀ a ∈ A, φ.eval a = true ∧ ψ.eval a = true := fun a ha => by simpa using hA a ha
    rw [card_pairs_right A B fun b => φ.eval b = false,
      ← Finset.card_filter_add_card_filter_not (s := B) fun b => φ.eval b = false]
    refine add_up (hφ _ _ (fun a ha => (hA' a ha).1) fun b hb => (Finset.mem_filter.1 hb).2)
      (hψ _ _ (fun a ha => (hA' a ha).2) fun b hb => ?_)
    obtain ⟨hb, h⟩ := Finset.mem_filter.1 hb
    have := hB b hb
    simp only [Form.eval, Bool.and_eq_false_iff] at this
    exact this.resolve_left h
  | or φ ψ hφ hψ =>
    intro A B hA hB
    have hB' : ∀ b ∈ B, φ.eval b = false ∧ ψ.eval b = false := fun b hb => by simpa using hB b hb
    rw [card_pairs_left A B fun a => φ.eval a = true,
      ← Finset.card_filter_add_card_filter_not (s := A) fun a => φ.eval a = true, mul_comm (_ + _)]
    refine add_up ?_ ?_
    · rw [mul_comm B.card]
      exact hφ _ _ (fun a ha => (Finset.mem_filter.1 ha).2) fun b hb => (hB' b hb).1
    · rw [mul_comm B.card]
      refine hψ _ _ (fun a ha => ?_) fun b hb => (hB' b hb).2
      obtain ⟨ha, h⟩ := Finset.mem_filter.1 ha
      have := hA a ha
      simp only [Form.eval, Bool.or_eq_true] at this
      exact this.resolve_left h

/-- The parity: the value is `1` if the number of ones is odd. -/
def parity (n : ℕ) (x : Fin n → Bool) : Bool :=
  decide (Odd (Finset.univ.filter fun i => x i = true).card)

theorem parity_eq_sum (x : Fin n → Bool) : parity n x = decide (Odd (∑ i, (x i).toNat)) := by
  rw [parity, Finset.card_filter]
  congr 3
  funext i
  cases x i <;> rfl

/-- Change the place `i`. -/
def flip (i : Fin n) (x : Fin n → Bool) : Fin n → Bool := Function.update x i (!x i)

theorem flip_flip (i : Fin n) (x : Fin n → Bool) : flip i (flip i x) = x := by
  simp [flip]

theorem parity_flip (i : Fin n) (x : Fin n → Bool) : parity n (flip i x) = !parity n x := by
  have h : ∑ j ∈ Finset.univ.erase i, (flip i x j).toNat =
      ∑ j ∈ Finset.univ.erase i, (x j).toNat :=
    Finset.sum_congr rfl fun j hj => by simp [flip, Finset.ne_of_mem_erase hj]
  rw [parity_eq_sum, parity_eq_sum, ← Finset.add_sum_erase _ _ (Finset.mem_univ i),
    ← Finset.add_sum_erase _ (fun j => (x j).toNat) (Finset.mem_univ i), h]
  cases hx : x i <;> simp [flip, hx, Nat.odd_add, ← Nat.not_odd_iff_even]

theorem dist_flip (i : Fin n) (x : Fin n → Bool) : hammingDist x (flip i x) = 1 := by
  refine Finset.card_eq_one.2 ⟨i, ?_⟩
  ext j
  rw [Finset.mem_filter, Finset.mem_singleton]
  by_cases hj : j = i
  · subst hj; simp [flip]
  · simp [flip, hj]

theorem flip_ne {i j : Fin n} (x : Fin n → Bool) (h : flip i x = flip j x) : i = j := by
  by_contra hij
  have := congrFun h i
  simp [flip, hij] at this

/-- The words with an odd and with an even number of ones. -/
def odds (n : ℕ) : Finset (Fin n → Bool) := Finset.univ.filter fun x => parity n x = true
def evens (n : ℕ) : Finset (Fin n → Bool) := Finset.univ.filter fun x => parity n x = false

/-- Step 2. Both sets have `2 ^ (n - 1)` elements. -/
theorem card_odds_evens (hn : 1 ≤ n) :
    (odds n).card = 2 ^ (n - 1) ∧ (evens n).card = 2 ^ (n - 1) := by
  have e : (odds n).card = (evens n).card := by
    refine Finset.card_nbij' (flip ⟨0, hn⟩) (flip ⟨0, hn⟩) ?_ ?_ (fun x _ => flip_flip _ x)
      (fun x _ => flip_flip _ x)
    · intro x hx
      have hx := (Finset.mem_filter.1 hx).2
      exact Finset.mem_filter.2 ⟨Finset.mem_univ _, by rw [parity_flip, hx]; rfl⟩
    · intro x hx
      have hx := (Finset.mem_filter.1 hx).2
      exact Finset.mem_filter.2 ⟨Finset.mem_univ _, by rw [parity_flip, hx]; rfl⟩
  have t := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin n → Bool)))
    (fun x => parity n x = true)
  simp only [Bool.not_eq_true] at t
  change (odds n).card + (evens n).card = _ at t
  rw [Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin] at t
  have p : 2 ^ n = 2 * 2 ^ (n - 1) := by rw [← pow_succ', Nat.sub_add_cancel hn]
  omega

/-- Step 2. Every word with an odd number of ones has `n` neighbours, all of them in the other
set. -/
theorem card_pairs_parity (hn : 1 ≤ n) : (pairs (odds n) (evens n)).card = n * 2 ^ (n - 1) := by
  have e : pairs (odds n) (evens n) =
      (odds n ×ˢ (Finset.univ : Finset (Fin n))).image fun s => (s.1, flip s.2 s.1) := by
    ext ⟨a, b⟩
    simp only [mem_pairs, Finset.mem_image, Finset.mem_product, Finset.mem_univ, and_true,
      Prod.mk.injEq, Prod.exists]
    constructor
    · rintro ⟨⟨ha, hb⟩, hd⟩
      obtain ⟨i, hi⟩ := Finset.card_eq_one.1 hd
      have hi : a i ≠ b i := by
        have : i ∈ ({i} : Finset (Fin n)) := Finset.mem_singleton_self i
        rw [← hi] at this
        exact (Finset.mem_filter.1 this).2
      refine ⟨a, i, ha, rfl, funext fun j => ?_⟩
      by_cases hj : j = i
      · subst hj
        revert hi
        simp only [flip, Function.update_self]
        cases a j <;> cases b j <;> simp
      · simpa [flip, hj] using agree hd hi hj
    · rintro ⟨a, i, ha, rfl, rfl⟩
      refine ⟨⟨ha, Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩⟩, dist_flip i a⟩
      rw [parity_flip, (Finset.mem_filter.1 ha).2]
      rfl
  rw [e, Finset.card_image_of_injective, Finset.card_product, (card_odds_evens hn).1,
    Finset.card_univ, Fintype.card_fin, mul_comm]
  rintro ⟨a, i⟩ ⟨a', i'⟩ h
  obtain ⟨rfl, h⟩ := Prod.mk.inj h
  exact Prod.ext rfl (flip_ne a h)

/-- The parity of a word is the sum of the parities of its halves. -/
theorem parity_halves {N : ℕ} (x : Fin (N + N) → Bool) :
    parity (N + N) x = xor (parity N (x ∘ Fin.castAdd N)) (parity N (x ∘ Fin.natAdd N)) := by
  rw [parity_eq_sum, parity_eq_sum, parity_eq_sum, Fin.sum_univ_add]
  simp only [Function.comp_apply]
  generalize ∑ i, (x (Fin.castAdd N i)).toNat = a
  generalize ∑ i, (x (Fin.natAdd N i)).toNat = b
  by_cases h1 : Odd a <;> by_cases h2 : Odd b <;>
    simp [h1, h2, Nat.odd_add, ← Nat.not_odd_iff_even]

/-- Step 3. For `n = 2 ^ m` there is a formula of the size `n ^ 2` for the parity. -/
theorem step_three (m : ℕ) :
    ∃ φ : Form (2 ^ m), φ.Computes (parity (2 ^ m)) ∧ φ.size = (2 ^ m) ^ 2 := by
  induction m with
  | zero =>
    refine ⟨Form.lit 0 true, fun x => ?_, rfl⟩
    rw [parity_eq_sum]
    change x 0 = decide (Odd (∑ i : Fin 1, (x i).toNat))
    rw [Fin.sum_univ_one]
    cases x 0 <;> simp
  | succ m ih =>
    obtain ⟨χ, h, hs⟩ := ih
    rw [pow_succ, mul_two]
    generalize 2 ^ m = N at *
    let φ := χ.rename (Fin.castAdd N)
    let ψ := χ.rename (Fin.natAdd N)
    refine ⟨Form.or (Form.and φ ψ.neg) (Form.and φ.neg ψ), fun x => ?_, ?_⟩
    · have h1 : φ.eval x = parity N (x ∘ Fin.castAdd N) := by simp only [φ, Form.eval_rename, h _]
      have h2 : ψ.eval x = parity N (x ∘ Fin.natAdd N) := by simp only [ψ, Form.eval_rename, h _]
      simp only [Form.eval, Form.eval_neg, h1, h2, parity_halves]
      cases parity N (x ∘ Fin.castAdd N) <;> cases parity N (x ∘ Fin.natAdd N) <;> rfl
    · simp only [Form.size, Form.size_neg, φ, ψ, Form.size_rename, hs]
      ring

/-- `logic.lower-bounds.formula.proof`. If `f` is `1` on `A` and `0` on `B`, a formula for `f` has
at least `|H| ^ 2 / (|A| |B|)` literals, where `H` consists of the pairs in `A × B` that differ in
exactly one place. A formula for the parity of `n ≥ 1` bits has at least `n ^ 2` literals, and
this is attained if `n` is a power of `2`. -/
theorem khrapchenko :
    (∀ (n : ℕ) (f : (Fin n → Bool) → Bool) (A B : Finset (Fin n → Bool)), A.Nonempty →
      B.Nonempty → (∀ a ∈ A, f a = true) → (∀ b ∈ B, f b = false) → ∀ φ : Form n, φ.Computes f →
      (((A ×ˢ B).filter fun s => hammingDist s.1 s.2 = 1).card : ℚ) ^ 2 / (A.card * B.card) ≤
        φ.size) ∧
    (∀ n : ℕ, 1 ≤ n → ∀ φ : Form n, φ.Computes (parity n) → n ^ 2 ≤ φ.size) ∧
    ∀ m : ℕ, ∃ φ : Form (2 ^ m), φ.Computes (parity (2 ^ m)) ∧ φ.size = (2 ^ m) ^ 2 := by
  have main : ∀ (n : ℕ) (f : (Fin n → Bool) → Bool) (A B : Finset (Fin n → Bool)), A.Nonempty →
      B.Nonempty → (∀ a ∈ A, f a = true) → (∀ b ∈ B, f b = false) → ∀ φ : Form n, φ.Computes f →
      ((pairs A B).card : ℚ) ^ 2 / (A.card * B.card) ≤ φ.size := by
    intro n f A B hA hB h1 h0 φ hφ
    have h := step_one φ A B (fun a ha => (hφ a).trans (h1 a ha))
      fun b hb => (hφ b).trans (h0 b hb)
    have hA' : (0 : ℚ) < A.card := by exact_mod_cast hA.card_pos
    have hB' : (0 : ℚ) < B.card := by exact_mod_cast hB.card_pos
    rw [div_le_iff₀ (mul_pos hA' hB')]
    exact_mod_cast h
  refine ⟨main, fun n hn φ hφ => ?_, step_three⟩
  obtain ⟨h1, h2⟩ := card_odds_evens hn
  have hpos : 0 < 2 ^ (n - 1) := by positivity
  have h := main n (parity n) (odds n) (evens n) (Finset.card_pos.1 (h1 ▸ hpos))
    (Finset.card_pos.1 (h2 ▸ hpos)) (fun a ha => (Finset.mem_filter.1 ha).2)
    (fun b hb => (Finset.mem_filter.1 hb).2) φ hφ
  rw [card_pairs_parity hn, h1, h2] at h
  have e : ((n * 2 ^ (n - 1) : ℕ) : ℚ) ^ 2 / ((2 ^ (n - 1) : ℕ) * (2 ^ (n - 1) : ℕ)) = n ^ 2 := by
    push_cast
    field_simp
  rw [e] at h
  exact_mod_cast h

end Arche.Lessons.LowerBounds.Khrapchenko
