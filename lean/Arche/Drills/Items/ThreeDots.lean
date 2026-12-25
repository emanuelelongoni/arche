import Mathlib.Basic.Real.Basic
import Mathlib.Topology.Algebra.Ring.Basic
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Tactic

set_option autoImplicit false

namespace Arche.Drills.Items.ThreeDots

/-!
Certificates for the drills of `library/drills/dev.set.numbers.reals.three-dots.yaml`.

A sequence of fractions `x₁, x₂, x₃, …` is a function `x : ℕ → ℚ` that is read only at the places
`n ≥ 1`. Lean's real numbers are built as in the drills: `Real.mk` sends a Cauchy sequence of fractions
to its class.
-/

/-- The sequence settles: for every `ε > 0` any two members differ by less than `ε` from some place
on. -/
def Settles (x : ℕ → ℚ) : Prop := ∀ ε > 0, ∃ N ≥ 1, ∀ m ≥ N, ∀ n ≥ N, |x m - x n| < ε

/-- A null sequence: for every `ε > 0` all members lie closer than `ε` to `0` from some place on. -/
def Null (d : ℕ → ℚ) : Prop := ∀ ε > 0, ∃ N ≥ 1, ∀ n ≥ N, |d n| < ε

theorem Settles.isCauSeq {x : ℕ → ℚ} (h : Settles x) : IsCauSeq abs x := fun ε hε => by
  obtain ⟨N, -, hN⟩ := h ε hε
  exact ⟨N, fun j hj => hN j hj N le_rfl⟩

/-- A sequence that settles, as a Cauchy sequence in the sense of Mathlib. -/
def Settles.cauSeq {x : ℕ → ℚ} (h : Settles x) : CauSeq ℚ abs := ⟨x, h.isCauSeq⟩

/-- The real number `[x]` that a sequence of fractions defines if it settles. -/
noncomputable def number (x : ℕ → ℚ) (h : Settles x) : ℝ := Real.mk h.cauSeq

/-- The sequence `x` settles and defines the real number `r`. -/
def Defines (x : ℕ → ℚ) (r : ℝ) : Prop := ∃ h : Settles x, number x h = r

/-- Two sequences define the same real number exactly if their differences form a null sequence. -/
theorem number_eq_iff {x y : ℕ → ℚ} (hx : Settles x) (hy : Settles y) :
    number x hx = number y hy ↔ Null (fun n => x n - y n) := by
  refine (Real.mk_eq (f := hx.cauSeq) (g := hy.cauSeq)).trans ?_
  constructor
  · intro h ε hε
    obtain ⟨N, hN⟩ := h ε hε
    exact ⟨max N 1, le_max_right _ _, fun n hn => hN n (le_trans (le_max_left _ _) hn)⟩
  · intro h ε hε
    obtain ⟨N, -, hN⟩ := h ε hε
    exact ⟨N, fun n hn => hN n hn⟩

/-- `[x] < [y]` says that `x` stays below `y` by some fixed `δ > 0` from some place on. -/
theorem number_lt_iff {x y : ℕ → ℚ} (hx : Settles x) (hy : Settles y) :
    number x hx < number y hy ↔ ∃ δ > 0, ∃ N ≥ 1, ∀ n ≥ N, x n + δ ≤ y n := by
  refine (Real.mk_lt (f := hx.cauSeq) (g := hy.cauSeq)).trans ?_
  constructor
  · rintro ⟨δ, hδ, N, hN⟩
    refine ⟨δ, hδ, max N 1, le_max_right _ _, fun n hn => ?_⟩
    have h : δ ≤ y n - x n := hN n (le_trans (le_max_left _ _) hn)
    linarith
  · rintro ⟨δ, hδ, N, -, hN⟩
    refine ⟨δ, hδ, N, fun n hn => ?_⟩
    change δ ≤ y n - x n
    linarith [hN n hn]

/-- A sequence that comes close to a fraction settles. -/
theorem settles_of_null {x : ℕ → ℚ} {q : ℚ} (h : Null (fun n => x n - q)) : Settles x := by
  intro ε hε
  obtain ⟨N, h1, hN⟩ := h (ε / 2) (by positivity)
  refine ⟨N, h1, fun m hm n hn => ?_⟩
  have a := abs_lt.1 (hN m hm)
  have b := abs_lt.1 (hN n hn)
  rw [abs_lt]
  constructor <;> linarith [a.1, a.2, b.1, b.2]

theorem settles_const (q : ℚ) : Settles (fun _ => q) :=
  fun ε hε => ⟨1, le_rfl, fun _ _ _ _ => by simpa using hε⟩

/-- A sequence defines the fraction `q` exactly if its differences from `q` form a null sequence. -/
theorem defines_iff {x : ℕ → ℚ} {q : ℚ} : Defines x (q : ℝ) ↔ Null (fun n => x n - q) := by
  have c : number (fun _ => q) (settles_const q) = (q : ℝ) := Real.mk_const
  constructor
  · rintro ⟨h, e⟩
    exact (number_eq_iff h (settles_const q)).1 (e.trans c.symm)
  · intro h
    exact ⟨settles_of_null h, ((number_eq_iff _ (settles_const q)).2 h).trans c⟩

/-- A sequence whose `n`th member is at most `1 / n` in absolute value is a null sequence. -/
theorem null_of_le {d : ℕ → ℚ} (h : ∀ n ≥ 1, |d n| ≤ 1 / n) : Null d := by
  intro ε hε
  obtain ⟨N, hN⟩ := exists_nat_one_div_lt hε
  refine ⟨N + 1, by omega, fun n hn => (h n (by omega)).trans_lt (lt_of_le_of_lt ?_ hN)⟩
  have : ((N : ℚ) + 1) ≤ n := by exact_mod_cast hn
  exact one_div_le_one_div_of_le (by positivity) this

theorem abs_sign_div (n : ℕ) : |(-1 : ℚ) ^ n / n| = 1 / n := by
  rw [abs_div, abs_pow, abs_neg, abs_one, one_pow, Nat.abs_cast]

/-! ### Lists that settle -/

/-- The sum `1 + 1/2 + 1/3 + … + 1/n`. -/
def harmonicSum (n : ℕ) : ℚ := ∑ k ∈ Finset.Icc 1 n, 1 / (k : ℚ)

theorem harmonicSum_succ (n : ℕ) : harmonicSum (n + 1) = harmonicSum n + 1 / ((n : ℚ) + 1) := by
  unfold harmonicSum
  rw [Finset.sum_Icc_succ_top (by omega)]
  push_cast
  rfl

theorem harmonicSum_double (n : ℕ) (hn : 1 ≤ n) : 1 / 2 ≤ harmonicSum (2 * n) - harmonicSum n := by
  have key : ∀ k ≤ n, (k : ℚ) * (1 / (2 * n)) ≤ harmonicSum (n + k) - harmonicSum n := by
    intro k
    induction k with
    | zero => intro _; simp
    | succ k ih =>
      intro hk
      have h := ih (by omega)
      rw [← add_assoc, harmonicSum_succ]
      have h2 : 1 / (2 * (n : ℚ)) ≤ 1 / (((n + k : ℕ) : ℚ) + 1) := by
        refine one_div_le_one_div_of_le (by positivity) ?_
        have : n + k + 1 ≤ 2 * n := by omega
        exact_mod_cast this
      push_cast at h2 ⊢
      linarith
  have h := key n le_rfl
  have hn' : (n : ℚ) ≠ 0 := by positivity
  have e : (n : ℚ) * (1 / (2 * n)) = 1 / 2 := by field_simp
  rw [e] at h
  rwa [two_mul]

/-- Drill `dev.set.numbers.reals.three-dots/which-settle`. Exactly the options 0 and 3 settle. The members
of option 0 come close to `0` and those of option 3 close to `1/2`. In option 1 neighbours always differ
by `2`. In option 2 the steps become smaller and smaller, even a null sequence, but from the `n`th member
to the `2n`th the sums grow by at least `1/2`. -/
theorem which_settle :
    (Settles (fun n => (-1) ^ n / n) ∧ ¬ Settles (fun n => (-1) ^ n) ∧ ¬ Settles harmonicSum ∧
      Settles (fun n => n / (2 * n + 1))) ∧
    (Null (fun n => (-1) ^ n / n) ∧ Null (fun n => n / (2 * n + 1) - 1 / 2)) ∧
    (∀ n : ℕ, |(-1 : ℚ) ^ (n + 1) - (-1) ^ n| = 2) ∧
    ((∀ n ≥ 1, harmonicSum (n + 2) - harmonicSum (n + 1) < harmonicSum (n + 1) - harmonicSum n) ∧
      (∀ n, 0 < harmonicSum (n + 1) - harmonicSum n) ∧
      Null (fun n => harmonicSum (n + 1) - harmonicSum n) ∧
      ∀ n ≥ 1, 1 / 2 ≤ harmonicSum (2 * n) - harmonicSum n) := by
  have n0 : Null (fun n => (-1) ^ n / n) := null_of_le fun n _ => (abs_sign_div n).le
  have n3 : Null (fun n => n / (2 * n + 1) - 1 / 2) := by
    refine null_of_le fun n hn => ?_
    have hn' : (0 : ℚ) < n := by exact_mod_cast hn
    have e : (n : ℚ) / (2 * n + 1) - 1 / 2 = -(1 / (2 * (2 * n + 1))) := by field_simp; ring
    rw [e, abs_neg, abs_of_pos (by positivity)]
    exact one_div_le_one_div_of_le hn' (by linarith)
  have nb : ∀ n : ℕ, |(-1 : ℚ) ^ (n + 1) - (-1) ^ n| = 2 := by
    intro n
    have e : (-1 : ℚ) ^ (n + 1) - (-1) ^ n = (-1) ^ n * (-2) := by ring
    rw [e, abs_mul, abs_pow, abs_neg, abs_one, one_pow]
    norm_num
  refine ⟨⟨settles_of_null (q := 0) (by simpa using n0), fun h => ?_, fun h => ?_,
    settles_of_null n3⟩, ⟨n0, n3⟩, nb, fun n hn => ?_, fun n => ?_, ?_, harmonicSum_double⟩
  · obtain ⟨N, -, hN⟩ := h 1 one_pos
    have := hN (N + 1) (by omega) N le_rfl
    simp only [nb] at this
    norm_num at this
  · obtain ⟨N, h1, hN⟩ := h (1 / 2) (by norm_num)
    have := (le_abs_self _).trans_lt (hN (2 * N) (by omega) N le_rfl)
    linarith [harmonicSum_double N h1]
  · have hn' : (0 : ℚ) < n := by exact_mod_cast hn
    have h : 1 / (((n + 1 : ℕ) : ℚ) + 1) < 1 / ((n : ℚ) + 1) :=
      one_div_lt_one_div_of_lt (by positivity) (by push_cast; linarith)
    linarith [harmonicSum_succ (n + 1), harmonicSum_succ n]
  · rw [harmonicSum_succ, add_sub_cancel_left]
    positivity
  · refine null_of_le fun n hn => ?_
    have hn' : (0 : ℚ) < n := by exact_mod_cast hn
    rw [harmonicSum_succ, add_sub_cancel_left, abs_of_pos (by positivity)]
    exact one_div_le_one_div_of_le hn' (by linarith)

/-- Drill `dev.set.numbers.reals.three-dots/same-number`. Exactly the options 0, 2 and 4 settle and define
the number `1`. The criterion of the question is the one for Lean's real numbers. Then the explanation:
the differences from `1`, on which side of `1` the members lie, the number `9/10` that option 1 defines,
and that option 3 does not settle. -/
theorem same_number :
    (Defines (fun n => 1 + 1 / n) 1 ∧
      ¬ Defines (fun n => if n ≤ 3 then 1 else 9 / 10) 1 ∧
      Defines (fun n => n / (n + 1)) 1 ∧
      ¬ Defines (fun n => if Odd n then 1 else 0) 1 ∧
      Defines (fun n => 1 + (-1) ^ n / n) 1) ∧
    (∀ (x y : ℕ → ℚ) (hx : Settles x) (hy : Settles y),
      number x hx = number y hy ↔ Null (fun n => x n - y n)) ∧
    (∀ n : ℕ, n ≥ 1 → |(1 + 1 / n : ℚ) - 1| = 1 / n ∧ |(n / (n + 1) : ℚ) - 1| = 1 / (n + 1) ∧
      |(1 + (-1) ^ n / n : ℚ) - 1| = 1 / n) ∧
    (∀ n : ℕ, n ≥ 1 → (1 : ℚ) < 1 + 1 / n ∧ (n / (n + 1) : ℚ) < 1 ∧
      (Odd n → (1 + (-1) ^ n / n : ℚ) < 1) ∧ (Even n → (1 : ℚ) < 1 + (-1) ^ n / n)) ∧
    Defines (fun n => if n ≤ 3 then 1 else 9 / 10) (9 / 10) ∧
    ¬ Settles (fun n => if Odd n then 1 else 0) := by
  have one : ∀ x : ℕ → ℚ, Defines x 1 ↔ Null (fun n => x n - 1) := fun x => by
    simpa using defines_iff (x := x) (q := 1)
  have d2 : ∀ n : ℕ, |(n / (n + 1) : ℚ) - 1| = 1 / (n + 1) := fun n => by
    have e : (n / (n + 1) : ℚ) - 1 = -(1 / (n + 1)) := by field_simp; ring
    rw [e, abs_neg, abs_of_pos (by positivity)]
  have d0 : ∀ n : ℕ, |(1 + 1 / n : ℚ) - 1| = 1 / n := fun n => by
    rw [add_sub_cancel_left, abs_of_nonneg (by positivity)]
  have d4 : ∀ n : ℕ, |(1 + (-1) ^ n / n : ℚ) - 1| = 1 / n := fun n => by
    rw [add_sub_cancel_left, abs_sign_div]
  have s3 : ¬ Settles (fun n => if Odd n then 1 else 0) := by
    intro h
    obtain ⟨N, -, hN⟩ := h 1 one_pos
    have := hN (2 * N + 1) (by omega) (2 * N) (by omega)
    norm_num [show ¬ Odd (2 * N) from Nat.not_odd_iff_even.2 (even_two_mul N)] at this
  refine ⟨⟨(one _).2 (null_of_le fun n _ => (d0 n).le), fun h => ?_,
    (one _).2 (null_of_le fun n hn => ?_), fun h => s3 h.1,
    (one _).2 (null_of_le fun n _ => (d4 n).le)⟩, fun x y hx hy => number_eq_iff hx hy,
    fun n _ => ⟨d0 n, d2 n, d4 n⟩, fun n hn => ?_, ?_, s3⟩
  · obtain ⟨N, -, hN⟩ := (one _).1 h (1 / 10) (by norm_num)
    have := hN (N + 4) (by omega)
    norm_num [show ¬ N + 4 ≤ 3 by omega] at this
  · have hn' : (0 : ℚ) < n := by exact_mod_cast hn
    rw [d2]
    exact one_div_le_one_div_of_le hn' (by linarith)
  · have hn' : (0 : ℚ) < n := by exact_mod_cast hn
    have hp : (0 : ℚ) < 1 / n := by positivity
    refine ⟨by linarith, by rw [div_lt_one (by positivity)]; linarith, fun ho => ?_, fun he => ?_⟩
    · rw [ho.neg_one_pow, neg_div]
      linarith
    · rw [he.neg_one_pow]
      linarith
  · have := (defines_iff (x := fun n => if n ≤ 3 then 1 else 9 / 10) (q := 9 / 10)).2
      fun ε hε => ⟨4, by omega, fun n hn => by simpa [show ¬ n ≤ 3 by omega] using hε⟩
    simpa using this

/-- Drill `dev.set.numbers.reals.three-dots/from-which-place`. The first place from which on all members
`1 - 1/10ⁿ` differ from `1` by less than `ε` is `1`, `2` and `4` for `ε = 1/7`, `1/50` and `1/1000`. Then
the comparisons of the explanation. -/
theorem from_which_place :
    (IsLeast {N : ℕ | N ≥ 1 ∧ ∀ n ≥ N, |(1 - 1 / 10 ^ n : ℚ) - 1| < 1 / 7} 1 ∧
      IsLeast {N : ℕ | N ≥ 1 ∧ ∀ n ≥ N, |(1 - 1 / 10 ^ n : ℚ) - 1| < 1 / 50} 2 ∧
      IsLeast {N : ℕ | N ≥ 1 ∧ ∀ n ≥ N, |(1 - 1 / 10 ^ n : ℚ) - 1| < 1 / 1000} 4) ∧
    ((1 - 1 / 10 ^ 1 : ℚ) = 0.9 ∧ (1 - 1 / 10 ^ 2 : ℚ) = 0.99 ∧ (1 - 1 / 10 ^ 3 : ℚ) = 0.999) ∧
    (∀ n : ℕ, |(1 - 1 / 10 ^ n : ℚ) - 1| = 1 / 10 ^ n) ∧
    ((1 / 10 : ℚ) < 1 / 7 ∧ (1 / 10 : ℚ) ≥ 1 / 50 ∧ (1 / 100 : ℚ) < 1 / 50 ∧
      |(1 - 1 / 10 ^ 3 : ℚ) - 1| = 1 / 1000) := by
  have e : ∀ n : ℕ, |(1 - 1 / 10 ^ n : ℚ) - 1| = 1 / 10 ^ n := fun n => by
    rw [sub_sub_cancel_left, abs_neg, abs_of_pos (by positivity)]
  have mono : ∀ N n : ℕ, N ≤ n → (1 / 10 ^ n : ℚ) ≤ 1 / 10 ^ N := fun N n h =>
    one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) h)
  refine ⟨⟨⟨⟨le_rfl, fun n hn => ?_⟩, fun N h => h.1⟩, ⟨⟨by omega, fun n hn => ?_⟩, fun N h => ?_⟩,
    ⟨⟨by omega, fun n hn => ?_⟩, fun N h => ?_⟩⟩, by norm_num, e, by norm_num, by norm_num,
    by norm_num, by rw [e]; norm_num⟩
  · rw [e]
    exact (mono 1 n hn).trans_lt (by norm_num)
  · rw [e]
    exact (mono 2 n hn).trans_lt (by norm_num)
  · by_contra hN
    have := h.2 1 (by omega)
    rw [e] at this
    norm_num at this
  · rw [e]
    exact (mono 4 n hn).trans_lt (by norm_num)
  · by_contra hN
    have := h.2 3 (by omega)
    rw [e] at this
    norm_num at this

/-! ### What survives in the class -/

/-- A sequence that settles and is no null sequence lies, from some place on, on one side of `0` and
farther from it than some fixed `δ > 0`. -/
theorem stays_away {x : ℕ → ℚ} (hx : Settles x) (h0 : ¬ Null x) :
    ∃ δ > 0, ∃ N ≥ 1, (∀ n ≥ N, δ < x n) ∨ ∀ n ≥ N, x n < -δ := by
  unfold Null at h0
  push Not at h0
  obtain ⟨ε, hε, far⟩ := h0
  obtain ⟨N, h1, hN⟩ := hx (ε / 2) (by positivity)
  obtain ⟨k, hk, hxk⟩ := far N h1
  refine ⟨ε / 2, by positivity, N, h1, ?_⟩
  rcases le_abs.1 hxk with h | h
  · exact Or.inl fun n hn => by linarith [(abs_lt.1 (hN k hk n hn)).2]
  · exact Or.inr fun n hn => by linarith [(abs_lt.1 (hN k hk n hn)).1]

/-- Drill `dev.set.numbers.reals.three-dots/away-from-zero`. For every sequence that settles and is no null
sequence the options 1 and 3 hold. Option 0 fails for `0, 1, 1, 1, …` and option 2 for the constant
sequence `1/2000`. Then the reason: from some place on all members lie on one side of `0`, farther from it
than some fixed `δ > 0`. -/
theorem away_from_zero :
    ((¬ ∀ x, Settles x → ¬ Null x → ∀ n ≥ 1, x n ≠ 0) ∧
      (∀ x, Settles x → ¬ Null x → {n | n ≥ 1 ∧ x n = 0}.Finite) ∧
      (¬ ∀ x, Settles x → ¬ Null x → ∃ N ≥ 1, ∀ n ≥ N, |x n| ≥ 1 / 1000) ∧
      (∀ x, Settles x → ¬ Null x → ∃ N ≥ 1, (∀ n ≥ N, 0 < x n) ∨ ∀ n ≥ N, x n < 0)) ∧
    (∀ x, Settles x → ¬ Null x →
      ∃ δ > 0, ∃ N ≥ 1, (∀ n ≥ N, δ < x n) ∨ ∀ n ≥ N, x n < -δ) ∧
    (Settles (fun n => if n = 1 then 0 else 1) ∧ ¬ Null (fun n => if n = 1 then 0 else 1)) ∧
    (Settles (fun _ => 1 / 2000) ∧ ¬ Null (fun _ => 1 / 2000) ∧ |(1 / 2000 : ℚ)| < 1 / 1000) := by
  have a1 : Settles (fun n => if n = 1 then 0 else 1) := fun ε hε =>
    ⟨2, by omega, fun m hm n hn => by
      simpa [show m ≠ 1 by omega, show n ≠ 1 by omega] using hε⟩
  have a2 : ¬ Null (fun n => if n = 1 then 0 else 1) := fun h => by
    obtain ⟨N, h1, hN⟩ := h 1 one_pos
    have := hN (N + 1) (by omega)
    simp [show N ≠ 0 by omega] at this
  have b1 : Settles (fun _ => 1 / 2000) := settles_const _
  have b2 : ¬ Null (fun _ => 1 / 2000) := fun h => by
    obtain ⟨N, -, hN⟩ := h (1 / 2000) (by norm_num)
    have := hN N le_rfl
    norm_num at this
  refine ⟨⟨fun h => h _ a1 a2 1 le_rfl (ite_eq_left rfl), fun x hx h0 => ?_, fun h => ?_,
    fun x hx h0 => ?_⟩, fun x hx h0 => stays_away hx h0, ⟨a1, a2⟩, b1, b2, by norm_num [abs_lt]⟩
  · obtain ⟨δ, hδ, N, -, h⟩ := stays_away hx h0
    refine (Set.finite_lt_nat N).subset fun n hn => ?_
    by_contra hlt
    have hn0 : x n = 0 := hn.2
    have hge : n ≥ N := not_lt.1 hlt
    rcases h with h | h
    · linarith [h n hge]
    · linarith [h n hge]
  · obtain ⟨N, -, hN⟩ := h _ b1 b2
    have := hN N le_rfl
    norm_num [abs_of_pos] at this
  · obtain ⟨δ, hδ, N, h1, h⟩ := stays_away hx h0
    exact ⟨N, h1, h.imp (fun h n hn => hδ.trans (h n hn)) fun h n hn => by linarith [h n hn]⟩

/-- Drill `dev.set.numbers.reals.three-dots/member-by-member`. If `x_n < y_n` for every `n`, then
`[x] ≤ [y]`; both `<` and `=` happen, so option 1 is right, the options 0 and 2 do not follow, and option 3
is false. Equality and order of the numbers are read off from the members as said here; in particular, if
`[y] < [x]`, then `y_n < x_n` from some place on. The examples are those of the notes and the
explanation. -/
theorem member_by_member :
    ((¬ ∀ x y hx hy, (∀ n ≥ 1, x n < y n) → number x hx < number y hy) ∧
      ((∀ x y hx hy, (∀ n ≥ 1, x n < y n) → number x hx ≤ number y hy) ∧
        (∃ x y hx hy, (∀ n ≥ 1, x n < y n) ∧ number x hx < number y hy) ∧
        ∃ x y hx hy, (∀ n ≥ 1, x n < y n) ∧ number x hx = number y hy) ∧
      (¬ ∀ x y hx hy, (∀ n ≥ 1, x n < y n) → number x hx = number y hy) ∧
      ¬ ∃ x y hx hy, (∀ n ≥ 1, x n < y n) ∧ number y hy < number x hx) ∧
    (∀ x y hx hy, (number x hx = number y hy ↔ Null (fun n => x n - y n)) ∧
      (number x hx < number y hy ↔ ∃ δ > 0, ∃ N ≥ 1, ∀ n ≥ N, x n + δ ≤ y n)) ∧
    (∀ x y hx hy, number y hy < number x hx → ∃ N ≥ 1, ∀ n ≥ N, y n < x n) ∧
    ((∀ n : ℕ, n ≥ 1 → (1 - 1 / n : ℚ) < 1) ∧
      Defines (fun n => 1 - 1 / n) 1 ∧ Defines (fun _ => 1) 1) ∧
    (Defines (fun _ => 0) 0 ∧ (0 : ℝ) < 1) := by
  have late : ∀ x y hx hy, number y hy < number x hx → ∃ N ≥ 1, ∀ n ≥ N, y n < x n := by
    intro x y hx hy h
    obtain ⟨δ, hδ, N, h1, hN⟩ := (number_lt_iff hy hx).1 h
    exact ⟨N, h1, fun n hn => by linarith [hN n hn]⟩
  have le : ∀ x y hx hy, (∀ n ≥ 1, x n < y n) → number x hx ≤ number y hy := by
    intro x y hx hy h
    by_contra hlt
    obtain ⟨N, h1, hN⟩ := late x y hx hy (not_le.1 hlt)
    exact lt_asymm (h N h1) (hN N le_rfl)
  have lt1 : ∀ n : ℕ, n ≥ 1 → (1 - 1 / n : ℚ) < 1 := fun n hn => by
    have hn' : (0 : ℚ) < n := by exact_mod_cast hn
    have : (0 : ℚ) < 1 / n := by positivity
    linarith
  have c1 : Defines (fun _ => 1) 1 := by
    simpa using (defines_iff (x := fun _ => 1) (q := 1)).2
      fun ε hε => ⟨1, le_rfl, fun _ _ => by simpa using hε⟩
  have c0 : Defines (fun _ => 0) 0 := by
    simpa using (defines_iff (x := fun _ => 0) (q := 0)).2
      fun ε hε => ⟨1, le_rfl, fun _ _ => by simpa using hε⟩
  have d1 : Defines (fun n => 1 - 1 / n) 1 := by
    have : Null (fun n => (1 - 1 / n : ℚ) - 1) := null_of_le fun n _ => by
      rw [sub_sub_cancel_left, abs_neg, abs_of_nonneg (by positivity)]
    simpa using (defines_iff (q := 1)).2 this
  obtain ⟨h1, e1⟩ := id c1
  obtain ⟨h0, e0⟩ := id c0
  obtain ⟨hd, ed⟩ := id d1
  have lt01 : number _ h0 < number _ h1 := by rw [e0, e1]; exact zero_lt_one
  refine ⟨⟨fun h => ?_, ⟨le, ⟨_, _, h0, h1, fun _ _ => zero_lt_one, lt01⟩,
    ⟨_, _, hd, h1, lt1, ed.trans e1.symm⟩⟩, fun h => ?_, ?_⟩,
    fun x y hx hy => ⟨number_eq_iff hx hy, number_lt_iff hx hy⟩, late, ⟨lt1, d1, c1⟩, c0,
    zero_lt_one⟩
  · exact (h _ _ hd h1 lt1).ne (ed.trans e1.symm)
  · exact lt01.ne (h _ _ h0 h1 fun _ _ => zero_lt_one)
  · rintro ⟨x, y, hx, hy, h, hlt⟩
    exact absurd (le x y hx hy h) (not_le.2 hlt)

open Filter Topology

/-- The partial sum `1 + 2 + 4 + … ` with `n` summands. -/
def doublingSum (R : Type*) [Ring R] (n : ℕ) : R := ∑ i ∈ Finset.range n, 2 ^ i

theorem doublingSum_succ (R : Type*) [Ring R] (n : ℕ) :
    2 * doublingSum R n + 1 = doublingSum R (n + 1) := by
  unfold doublingSum
  rw [Finset.sum_range_succ', Finset.mul_sum]
  simp [pow_succ']

/-- Drill `dev.set.numbers.reals.three-dots/doubling-for-ever`. In the order of the options: wherever the
sums have a limit `s`, the equation `2 s + 1 = s` is right; it gives `s = -1`, and for real numbers this is
its only solution; no real number is the limit of the sums; in particular `-1` is not. The equation is
proved in every ring with a topology in which limits are unique, so it says something although no such real
number exists. Then the explanation: the sums are `1, 3, 7, 15, …`, all summands are positive, and
the sums grow above every bound. -/
theorem doubling_for_ever :
    ((∀ (R : Type*) [Ring R] [TopologicalSpace R] [IsTopologicalRing R] [T2Space R] (s : R),
        Tendsto (doublingSum R) atTop (𝓝 s) → 2 * s + 1 = s) ∧
      ((∀ (R : Type*) [Ring R] (s : R), 2 * s + 1 = s ↔ s = -1) ∧ ∀ s : ℝ, 2 * s + 1 = s ↔ s = -1) ∧
      (¬ ∃ s : ℝ, Tendsto (doublingSum ℝ) atTop (𝓝 s)) ∧
      ¬ Tendsto (doublingSum ℝ) atTop (𝓝 (-1))) ∧
    (doublingSum ℝ 1 = 1 ∧ doublingSum ℝ 2 = 3 ∧ doublingSum ℝ 3 = 7 ∧ doublingSum ℝ 4 = 15) ∧
    (∀ i : ℕ, (0 : ℝ) < 2 ^ i) ∧
    (∀ n, 2 * doublingSum ℝ n + 1 = doublingSum ℝ (n + 1)) ∧
    (∀ B : ℝ, ∃ N, ∀ n ≥ N, B < doublingSum ℝ n) := by
  have big : ∀ n : ℕ, (n : ℝ) ≤ doublingSum ℝ n := by
    intro n
    unfold doublingSum
    calc (n : ℝ) = ∑ _i ∈ Finset.range n, (1 : ℝ) := by simp
      _ ≤ _ := Finset.sum_le_sum fun i _ => one_le_pow₀ (by norm_num)
  have bound : ∀ B : ℝ, ∃ N, ∀ n ≥ N, B < doublingSum ℝ n := by
    intro B
    obtain ⟨N, hN⟩ := exists_nat_gt B
    refine ⟨N, fun n hn => hN.trans_le (le_trans ?_ (big n))⟩
    exact_mod_cast hn
  have none : ¬ ∃ s : ℝ, Tendsto (doublingSum ℝ) atTop (𝓝 s) := by
    rintro ⟨s, hs⟩
    obtain ⟨N, hN⟩ := bound (s + 1)
    obtain ⟨M, hM⟩ := (hs.eventually (gt_mem_nhds (lt_add_one s))).exists_forall_of_atTop
    exact lt_asymm (hN _ (le_max_left N M)) (hM _ (le_max_right N M))
  refine ⟨⟨?_, ⟨?_, fun s => ?_⟩, none, fun h => none ⟨_, h⟩⟩, ?_, fun i => by positivity,
    doublingSum_succ ℝ, bound⟩
  · intro R _ _ _ _ s hs
    have h1 : Tendsto (fun n => 2 * doublingSum R n + 1) atTop (𝓝 (2 * s + 1)) :=
      (hs.const_mul 2).add_const 1
    have h2 : Tendsto (fun n => 2 * doublingSum R n + 1) atTop (𝓝 s) := by
      simp only [doublingSum_succ]
      exact hs.comp (tendsto_add_atTop_nat 1)
    exact tendsto_nhds_unique h1 h2
  · intro R _ s
    rw [two_mul, add_assoc, add_eq_left, add_eq_zero_iff_eq_neg]
  · constructor <;> intro h <;> linarith
  · unfold doublingSum
    norm_num [Finset.sum_range_succ]

end Arche.Drills.Items.ThreeDots
