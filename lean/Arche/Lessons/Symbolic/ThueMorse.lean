import Arche.Lessons.Symbolic.Substitution

namespace Arche.Lessons.Symbolic.ThueMorse

open Arche.Lessons.Symbolic.Words Matrix

/-- `t_n` is the parity of the sum of the binary digits of `n`. -/
def t (n : ℕ) : Fin 2 := Fin.ofNat 2 (Nat.digits 2 n).sum

/-- The substitution `0 ↦ 01`, `1 ↦ 10`. -/
def ζ : Fin 2 → List (Fin 2) := ![[0, 1], [1, 0]]

/-- The sum of the binary digits is the number of ones. -/
lemma sum_eq_count (n : ℕ) : (Nat.digits 2 n).sum = (Nat.digits 2 n).count 1 := by
  have h : ∀ l : List ℕ, (∀ d ∈ l, d < 2) → l.sum = l.count 1 := by
    intro l
    induction l with
    | nil => simp
    | cons d l ih =>
      intro hl
      have hd := hl d (by simp)
      have := ih fun e he => hl e (by simp [he])
      interval_cases d <;> simp [this, add_comm]
  exact h _ fun d hd => Nat.digits_lt_base (by norm_num) hd

/-- Step 1: the binary representation of `2n` is that of `n` followed by `0`. -/
lemma t_even (n : ℕ) : t (2 * n) = t n := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · rfl
  · rw [t, Nat.digits_def' (by norm_num) (by omega), Nat.mul_mod_right,
      Nat.mul_div_cancel_left _ (by norm_num), List.sum_cons, zero_add, t]

/-- Step 1: the binary representation of `2n + 1` is that of `n` followed by `1`. -/
lemma t_odd (n : ℕ) : t (2 * n + 1) = 1 - t n := by
  rw [t, Nat.digits_def' (by norm_num) (by omega), show (2 * n + 1) % 2 = 1 by omega,
    show (2 * n + 1) / 2 = n by omega, List.sum_cons, t]
  generalize (Nat.digits 2 n).sum = s
  apply Fin.ext
  simp only [Fin.ofNat, Fin.sub_def, Fin.val_one]
  omega

lemma zeta_eq (b : Fin 2) : ζ b = [b, 1 - b] := by fin_cases b <;> rfl

lemma zeta_ne (b : Fin 2) : ζ b ≠ [] := by simp [zeta_eq]

/-- Step 1: `t_{2n} t_{2n+1} = ζ(t_n)`, so `ζ(t) = t`. -/
lemma fixed : image ζ t = t :=
  fixed_of_doubling zeta_ne fun n => by rw [zeta_eq, t_even, t_odd]

/-- Step 1: each `ζ(b)` contains both letters. -/
lemma primitive : Primitive ζ := by
  refine ⟨1, le_rfl, fun a b => ?_⟩
  have : pow ζ 1 b = ζ b := by simp [pow, act]
  rw [this]
  revert a b
  decide

/-- Step 1: the matrix of `ζ` has all entries `1`, and the column `v` has the entries `1/2`. -/
lemma half : Substitution.IsFreqVector ζ fun _ => (1 / 2 : ℝ) := by
  refine ⟨fun _ => by norm_num, by simp, 2, ?_⟩
  have e (a b : Fin 2) : Substitution.mat ζ a b = 1 := by
    have : (ζ b).count a = 1 := by revert a b; decide
    simp [Substitution.mat, this]
  funext a
  simp [mulVec, dotProduct, e]

/-- The pair `(i,q)` is bad if `t_{k+q} = t_k` for all `k` with `i ≤ k ≤ i + q`. -/
def Bad (i q : ℕ) : Prop := ∀ k, i ≤ k → k ≤ i + q → t (k + q) = t k

/-- Step 2: a bad pair with the even distance `2q'` gives one with `q'`. -/
lemma halve {i q' : ℕ} (h : Bad i (2 * q')) : ∃ i', Bad i' q' := by
  obtain ⟨i', rfl | rfl⟩ := Nat.even_or_odd' i
  · refine ⟨i', fun m h1 h2 => ?_⟩
    have := h (2 * m) (by omega) (by omega)
    rwa [← mul_add, t_even, t_even] at this
  · refine ⟨i', fun m h1 h2 => ?_⟩
    have := h (2 * m + 1) (by omega) (by omega)
    rw [show 2 * m + 1 + 2 * q' = 2 * (m + q') + 1 by ring, t_odd, t_odd] at this
    exact sub_right_injective this

/-- Step 3: for a bad pair with an odd distance the letters alternate, which is impossible. -/
lemma odd_not_bad {i q : ℕ} (hq : Odd q) : ¬ Bad i q := by
  intro h
  have flip : ∀ b : Fin 2, 1 - (1 - b) = b := by decide
  have ne : ∀ b : Fin 2, 1 - b ≠ b := by decide
  have ev {k : ℕ} (hk : Even k) : t (k + 1) = 1 - t k := by
    obtain ⟨m, rfl⟩ := hk
    rw [← two_mul, t_odd, t_even]
  have alt (k : ℕ) (h1 : i ≤ k) (h2 : k < i + q) : t (k + 1) = 1 - t k := by
    rcases Nat.even_or_odd k with hk | hk
    · exact ev hk
    · have e := ev (hk.add_odd hq)
      rwa [h k h1 h2.le, show k + q + 1 = k + 1 + q by ring, h (k + 1) (by omega) (by omega)] at e
  have go (s : ℕ) (hs : s ≤ q) : t (i + s) = if Even s then t i else 1 - t i := by
    induction s with
    | zero => simp
    | succ s ih =>
      rw [← add_assoc, alt (i + s) (by omega) (by omega), ih (by omega)]
      by_cases e : Even s <;> simp [e, Nat.even_add_one, flip]
  have a := go q le_rfl
  rw [ite_eq_right (Nat.not_even_iff_odd.mpr hq), h i le_rfl (by omega)] at a
  exact ne _ a.symm

/-- Step 4: there is no bad pair, by descent to the smallest `q`. -/
lemma not_bad (q : ℕ) (hq : 1 ≤ q) (i : ℕ) : ¬ Bad i q := by
  induction q using Nat.strong_induction_on generalizing i with
  | _ q ih =>
    intro h
    obtain ⟨q', rfl | rfl⟩ := Nat.even_or_odd' q
    · obtain ⟨i', h'⟩ := halve h
      exact ih q' (by omega) (by omega) i' h'
    · exact odd_not_bad ⟨q', rfl⟩ h

/-- In the product topology a sequence `y` is a limit of shifts of `x` exactly if each beginning
of `y` occurs in `x`. -/
lemma mem_closure_shifts {x y : ℕ → Fin 2} :
    y ∈ closure (Set.range fun k i => x (i + k)) ↔ ∀ n, ∃ k, word x k n = word y 0 n := by
  simp only [word_eq_iff, Nat.cast_id, zero_add]
  rw [mem_closure_iff]
  constructor
  · intro h n
    obtain ⟨_, hz, k, rfl⟩ := h ((Set.Iio n).pi fun i => {y i})
      (isOpen_set_pi (Set.finite_Iio n) fun _ _ => isOpen_discrete _) fun _ _ => rfl
    exact ⟨k, fun i hi => by rw [add_comm]; exact hz i hi⟩
  · intro h o ho hy
    obtain ⟨I, u, hu, sub⟩ := isOpen_pi_iff.mp ho y hy
    obtain ⟨k, hk⟩ := h (I.sup id + 1)
    refine ⟨_, sub fun i hi => ?_, k, rfl⟩
    have e := hk i (Nat.lt_succ_of_le (Finset.le_sup (f := id) hi))
    rw [add_comm] at e
    simpa only [e] using (hu i hi).2

/-- The shifts of a limit of shifts of `t` are again limits of shifts of `t`. -/
lemma shift_mem {x : ℕ → Fin 2} (hx : x ∈ closure (Set.range fun k i => t (i + k))) (k : ℕ) :
    (fun i => x (i + k)) ∈ closure (Set.range fun k i => t (i + k)) := by
  refine mem_closure_shifts.mpr fun n => ?_
  obtain ⟨j, hj⟩ := mem_closure_shifts.mp hx (k + n)
  refine ⟨j + k, word_eq_iff.mpr fun i hi => ?_⟩
  have := word_eq_iff.mp hj (k + i) (by omega)
  simpa [add_assoc, add_comm, add_left_comm] using this

/-- Step 5: the shifts of each `x` in the closure `X` of the shifts of `t` are dense in `X`. -/
lemma dense_shifts (ret : ∀ w, Occurs w t → Returns w t) {x : ℕ → Fin 2}
    (hx : x ∈ closure (Set.range fun k i => t (i + k))) :
    closure (Set.range fun k i => t (i + k)) ⊆ closure (Set.range fun k i => x (i + k)) := by
  intro y hy
  refine mem_closure_shifts.mpr fun n => ?_
  obtain ⟨j, hj⟩ := mem_closure_shifts.mp hy n
  obtain ⟨n₀, hn₀⟩ := ret (word y 0 n) ⟨j, by rwa [length_word]⟩
  obtain ⟨l, hl⟩ := mem_closure_shifts.mp hx n₀
  obtain ⟨a, b, hab⟩ := hl ▸ hn₀ l
  have len := congrArg List.length hab
  simp only [List.length_append, length_word] at len
  refine ⟨a.length, ?_⟩
  rw [← len, word_add, word_add] at hab
  obtain ⟨h, -⟩ := List.append_inj hab (by simp)
  obtain ⟨-, h⟩ := List.append_inj h (by simp)
  simpa using h.symm

/-- `top.symbolic.thue-morse.proof`: the definition through the number of ones and the first
sixteen letters; (a) `ζ(t) = t`, both letters have the frequency `1/2`, uniformly, and each word
that occurs in `t` occurs in every sufficiently long word of `t`; (b) no pair `(i,q)` is bad, and
no word `www` with `w` not empty occurs in `t`; (c) `t` is not periodic from any place on;
(d) for the closure `X` of the set of all shifts `σ^k(t)` in the product topology and every `x` in
`X`, the shifts `σ^k(x)` lie in `X` and are dense in `X`. -/
theorem thue_morse :
    ((∀ n, (t n : ℕ) = (Nat.digits 2 n).count 1 % 2) ∧
      word t 0 16 = [0,1,1,0, 1,0,0,1, 1,0,0,1, 0,1,1,0]) ∧
    ((ζ 0 = [0, 1] ∧ ζ 1 = [1, 0] ∧ image ζ t = t) ∧ (∀ a, HasFreq t a (1 / 2)) ∧
      ∀ w, Occurs w t → ∃ n₀, ∀ n ≥ n₀, ∀ k, w <:+: word t k n) ∧
    ((¬ ∃ i q, 1 ≤ q ∧ ∀ k, i ≤ k → k ≤ i + q → t (k + q) = t k) ∧
      ∀ w, w ≠ [] → ¬ Occurs (w ++ w ++ w) t) ∧
    (¬ ∃ q ≥ 1, ∃ k₀, ∀ k ≥ k₀, t (k + q) = t k) ∧
    let X : Set (ℕ → Fin 2) := closure (Set.range fun k => fun i => t (i + k))
    ∀ x ∈ X, (∀ k, (fun i => x (i + k)) ∈ X) ∧
      X ⊆ closure (Set.range fun k => fun i => x (i + k)) := by
  have sub := Substitution.substitution ζ zeta_ne primitive
  refine ⟨⟨fun n => by rw [← sum_eq_count]; rfl, ?_⟩, ⟨⟨rfl, rfl, fixed⟩, fun a => ?_, fun w hw => ?_⟩,
    ⟨?_, fun w hw => ?_⟩, ?_,
    fun x hx => ⟨shift_mem hx, dense_shifts (sub.2.2 1 le_rfl t fixed) hx⟩⟩
  · simp [word, List.range_succ, t]
  · exact sub.2.1.2 _ half 1 le_rfl t fixed a
  · exact (sub.2.2 1 le_rfl t fixed w hw).eventually
  · rintro ⟨i, q, hq, h⟩
    exact not_bad q hq i h
  · rintro ⟨i, h⟩
    refine not_bad w.length (List.length_pos_iff.mpr hw) i fun k h1 h2 => ?_
    rw [List.length_append, List.length_append, word_add, word_add] at h
    obtain ⟨h12, h3⟩ := List.append_inj h (by simp)
    obtain ⟨e1, e2⟩ := List.append_inj h12 (by simp)
    have pos := List.length_pos_iff.mpr hw
    have a := word_eq_iff.mp (e1.trans e2.symm)
    have b := word_eq_iff.mp (e2.trans h3.symm)
    simp only [Nat.cast_id] at a b
    rcases Nat.lt_or_ge k (i + w.length) with lt | ge
    · have := a (k - i) (by omega)
      rw [show i + (k - i) = k by omega,
        show i + w.length + (k - i) = k + w.length by omega] at this
      exact this.symm
    · obtain rfl : k = i + w.length := by omega
      have := b 0 pos
      simpa [add_assoc] using this.symm
  · rintro ⟨q, hq, k₀, h⟩
    exact not_bad q hq k₀ fun k hk _ => h k hk

end Arche.Lessons.Symbolic.ThueMorse
