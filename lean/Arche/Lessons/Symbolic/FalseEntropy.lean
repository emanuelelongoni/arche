import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Dynamics.PeriodicPts.Defs
import Arche.Lessons.Symbolic.Language

namespace Arche.Lessons.Symbolic.FalseEntropy

open Arche.Lessons.Symbolic.Subshift Arche.Lessons.Symbolic.Language
open Set Filter Topology Function

/-- The set of the places of the ones. -/
def E (x : Seq (Fin 2)) : Set ℤ := {i | x i = 1}

/-- The sequences without a one, with a single one, or with ones exactly on `a + qℤ`. -/
def X : Set (Seq (Fin 2)) :=
  {x | E x = ∅ ∨ (∃ a, E x = {a}) ∨ ∃ (a : ℤ) (q : ℕ), 1 ≤ q ∧ E x = {i | (q : ℤ) ∣ i - a}}

lemma translate_X {x : Seq (Fin 2)} (hx : x ∈ X) (c : ℤ) : Subshift.translate c x ∈ X := by
  have e (i : ℤ) : i ∈ E (Subshift.translate c x) ↔ i + c ∈ E x := Iff.rfl
  rcases hx with h | ⟨a, h⟩ | ⟨a, q, hq, h⟩
  · exact Or.inl (by ext i; rw [e, h]; simp)
  · refine Or.inr (Or.inl ⟨a - c, ?_⟩)
    ext i
    rw [e, h, mem_singleton_iff, mem_singleton_iff]
    omega
  · refine Or.inr (Or.inr ⟨a - c, q, hq, ?_⟩)
    ext i
    rw [e, h, mem_ofPred_eq, mem_ofPred_eq, show i + c - a = i - (a - c) by ring]

/-- After a one that is not the last one there is a next one. -/
lemma next_one {x : Seq (Fin 2)} {i j : ℤ} (lt : i < j) (hj : x j = 1) :
    ∃ d : ℕ, 1 ≤ d ∧ i + d ≤ j ∧ x (i + d) = 1 ∧ ∀ e : ℕ, 1 ≤ e → e < d → x (i + e) ≠ 1 := by
  classical
  have ex : ∃ d : ℕ, 1 ≤ d ∧ x (i + d) = 1 :=
    ⟨(j - i).toNat, by omega, by rwa [show i + ((j - i).toNat : ℤ) = j by omega]⟩
  obtain ⟨h1, h2⟩ := Nat.find_spec ex
  refine ⟨Nat.find ex, h1, ?_, h2, fun e he lt h => Nat.find_min ex lt ⟨he, h⟩⟩
  have := Nat.find_min' ex (m := (j - i).toNat)
    ⟨by omega, by rwa [show i + ((j - i).toNat : ℤ) = j by omega]⟩
  omega

/-- A member of `X` with successive ones at `i` and `i + d` has its ones exactly on `i + dℤ`. -/
lemma successive {y : Seq (Fin 2)} (hy : y ∈ X) {i : ℤ} {d : ℕ} (hd : 1 ≤ d) (h0 : y i = 1)
    (h1 : y (i + d) = 1) (h : ∀ e : ℕ, 1 ≤ e → e < d → y (i + e) ≠ 1) (k : ℤ) :
    y k = 1 ↔ (d : ℤ) ∣ k - i := by
  have m0 : i ∈ E y := h0
  have m1 : i + d ∈ E y := h1
  rcases hy with hE | ⟨a, hE⟩ | ⟨a, q, hq, hE⟩
  · rw [hE] at m0
    exact absurd m0 (notMem_empty _)
  · rw [hE, mem_singleton_iff] at m0 m1
    omega
  · have iff (k : ℤ) : y k = 1 ↔ (q : ℤ) ∣ k - a := by
      change k ∈ E y ↔ _
      rw [hE]; rfl
    have a0 := (iff i).mp h0
    have a1 := (iff _).mp h1
    have dvd : (q : ℤ) ∣ d := by
      have := dvd_sub a1 a0
      rwa [show i + (d : ℤ) - a - (i - a) = d by ring] at this
    have le : q ≤ d := Nat.le_of_dvd hd (by exact_mod_cast dvd)
    have eq : q = d := by
      by_contra ne
      refine h q hq (by omega) ((iff _).mpr ?_)
      rw [show i + (q : ℤ) - a = i - a + q by ring]
      exact dvd_add a0 dvd_rfl
    subst eq
    rw [iff, show k - a = k - i + (i - a) by ring]
    exact dvd_add_left a0

/-- `X` is closed: a limit with at least two ones is one of the periodic sequences. -/
lemma limit {x : Seq (Fin 2)} (h : ∀ n : ℕ, ∃ y ∈ X, Agree n x y) : x ∈ X := by
  by_cases two : ∃ i j, i < j ∧ x i = 1 ∧ x j = 1
  · obtain ⟨i, j, lt, hi, hj⟩ := two
    obtain ⟨d, hd, -, h1, hn⟩ := next_one lt hj
    refine Or.inr (Or.inr ⟨i, d, hd, ?_⟩)
    ext k
    obtain ⟨y, hy, ag⟩ := h (i.natAbs + d + k.natAbs)
    have s := successive hy hd ((ag i (by omega) (by omega)).symm.trans hi)
      ((ag (i + d) (by omega) (by omega)).symm.trans h1)
      (fun e he lt => by rw [← ag (i + e) (by omega) (by omega)]; exact hn e he lt) k
    change x k = 1 ↔ _
    rw [ag k (by omega) (by omega)]
    exact s
  · have sub : (E x).Subsingleton := by
      intro i hi j hj
      by_contra ne
      rcases lt_or_gt_of_ne ne with lt | lt
      · exact two ⟨i, j, lt, hi, hj⟩
      · exact two ⟨j, i, lt, hj, hi⟩
    rcases sub.eq_empty_or_singleton with e | e
    · exact Or.inl e
    · exact Or.inr (Or.inl e)

lemma subshift_X : IsSubshift X := by
  refine isSubshift_iff.mpr ⟨isClosed_of fun x hx => ?_, fun x => ⟨fun h => ?_, fun h => ?_⟩⟩
  · by_contra! c
    exact hx (limit fun n => (c n).imp fun y hy => ⟨hy.2, hy.1⟩)
  · have := translate_X h (-1)
    have e : Subshift.translate (-1) (shift x) = x := funext fun i => congrArg x (by ring)
    rwa [e] at this
  · exact translate_X h 1

/-- A word of length `n` contains no one, or one, or it is determined by the places of two
successive ones. -/
lemma words (n : ℕ) : (Ln X n).ncard ≤ 1 + n + n ^ 2 := by
  classical
  let w₀ : Seq (Fin 2) := fun _ => 0
  let w₁ : ℕ → Seq (Fin 2) := fun a k => if k = a then 1 else 0
  let w₂ : ℕ × ℕ → Seq (Fin 2) := fun p k => if ((p.2 : ℤ) - p.1) ∣ k - p.1 then 1 else 0
  let S : Finset (List (Fin 2)) := {word w₀ 0 n} ∪
    (Finset.range n).image (fun a => word (w₁ a) 0 n) ∪
    (Finset.range n ×ˢ Finset.range n).image (fun p => word (w₂ p) 0 n)
  have zero {b : Fin 2} (h : b ≠ 1) : b = 0 := by omega
  have sub : Ln X n ⊆ S := by
    intro w hw
    obtain ⟨x, hx, i, rfl⟩ := mem_Ln.mp hw
    simp only [S, Finset.coe_union, Finset.coe_image, Finset.coe_singleton, mem_union]
    by_cases one : ∃ a < n, x (i + a) = 1
    · obtain ⟨a, ha, xa⟩ := one
      by_cases other : ∃ b < n, b ≠ a ∧ x (i + b) = 1
      · -- two successive ones
        right
        obtain ⟨a, b, hab, hb, xa, xb⟩ : ∃ a b : ℕ, a < b ∧ b < n ∧ x (i + a) = 1 ∧
            x (i + b) = 1 := by
          obtain ⟨b, hb, ne, xb⟩ := other
          rcases lt_or_gt_of_ne ne with lt | lt
          · exact ⟨b, a, lt, ha, xb, xa⟩
          · exact ⟨a, b, lt, hb, xa, xb⟩
        obtain ⟨d, hd, le, h1, hn⟩ := next_one (show i + (a : ℤ) < i + b by omega) xb
        refine ⟨(a, a + d), by simp; omega, word_eq_iff.mpr fun k hk => ?_⟩
        have s := successive hx hd xa h1 hn (i + k)
        rw [show i + (k : ℤ) - (i + a) = 0 + k - a by ring] at s
        simp only [w₂]
        push_cast
        rw [add_sub_cancel_left]
        by_cases c : (d : ℤ) ∣ 0 + k - a
        · rw [ite_eq_left c, s.mpr c]
        · rw [ite_eq_right c, zero fun e => c (s.mp e)]
      · left; right
        push Not at other
        refine ⟨a, by simpa using ha, word_eq_iff.mpr fun k hk => ?_⟩
        by_cases c : k = a
        · subst c; simp [w₁, xa]
        · rw [zero (other k hk c)]
          simp [w₁, c]
    · left; left
      push Not at one
      exact word_eq_iff.mpr fun k hk => zero (one k hk)
  calc (Ln X n).ncard ≤ (S : Set (List (Fin 2))).ncard := ncard_le_ncard sub S.finite_toSet
    _ = S.card := ncard_coe_finset S
    _ ≤ 1 + n + n ^ 2 := by
      refine (Finset.card_union_le _ _).trans (Nat.add_le_add
        ((Finset.card_union_le _ _).trans (Nat.add_le_add ?_ ?_)) ?_)
      · simp
      · exact Finset.card_image_le.trans (by simp)
      · exact Finset.card_image_le.trans (by simp [sq])

/-- The sequence with ones exactly at the multiples of `q`. -/
def comb (q : ℕ) : Seq (Fin 2) := fun i => if (q : ℤ) ∣ i then 1 else 0

lemma comb_mem {q : ℕ} (hq : 1 ≤ q) : comb q ∈ X := by
  refine Or.inr (Or.inr ⟨0, q, hq, ?_⟩)
  ext i
  simp [E, comb]

lemma comb_period {q n : ℕ} : shift^[n] (comb q) = comb q ↔ q ∣ n := by
  constructor
  · intro h
    have := congrFun h 0
    rw [shift_iterate] at this
    simp only [comb, zero_add, dvd_zero, ite_true] at this
    by_contra c
    simp [Int.natCast_dvd_natCast, c] at this
  · intro h
    funext i
    rw [shift_iterate]
    have : (q : ℤ) ∣ i + n ↔ (q : ℤ) ∣ i := dvd_add_left (by exact_mod_cast h)
    simp [comb, this]

lemma comb_least (q : ℕ) : minimalPeriod shift (comb q) = q := by
  refine Nat.dvd_antisymm ?_ (comb_period.mp (iterate_minimalPeriod (f := shift)))
  exact IsPeriodicPt.minimalPeriod_dvd (comb_period.mpr dvd_rfl)

/-- `h(X) = 0`, because `|L_n(X)| ≤ 1 + n + n²`. -/
lemma entropy_X : entropy X = 0 := by
  have ne : X.Nonempty := ⟨comb 1, comb_mem le_rfl⟩
  refine tendsto_nhds_unique (entropy_limit ne).1 ?_
  have up : Tendsto (fun n : ℕ => 2 * (Real.log (n + 1) / n)) atTop (𝓝 0) := by
    have h := (Real.tendsto_pow_log_div_mul_add_atTop 1 (-1) 1 one_ne_zero).comp
      (tendsto_atTop_add_const_right atTop (1 : ℝ) tendsto_natCast_atTop_atTop)
    simpa [Function.comp_def] using h.const_mul 2
  refine squeeze_zero (fun n => div_nonneg (Real.log_natCast_nonneg _) n.cast_nonneg)
    (fun n => ?_) up
  rw [← mul_div_assoc]
  refine div_le_div_of_nonneg_right ?_ n.cast_nonneg
  have pos : (0 : ℝ) < (Ln X n).ncard := by exact_mod_cast ncard_pos ne n
  have le : ((Ln X n).ncard : ℝ) ≤ (n + 1) ^ 2 := by
    exact_mod_cast (words n).trans (by nlinarith)
  calc Real.log (Ln X n).ncard ≤ Real.log ((n + 1) ^ 2) := Real.log_le_log pos le
    _ = 2 * Real.log (n + 1) := by rw [Real.log_pow]; norm_num

/-- What is true: for `h(X) = 0` the number of the `x ∈ X` with `σ^n(x) = x` grows more slowly
than `e^{εn}`. -/
lemma slow {A : Type} [Finite A] {Y : Set (Seq A)} (hY : IsSubshift Y) (h0 : entropy Y = 0)
    {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n : ℕ => ({x ∈ Y | shift^[n] x = x}.ncard : ℝ) / Real.exp (ε * n)) atTop
      (𝓝 0) := by
  rcases Y.eq_empty_or_nonempty with rfl | ne
  · simp
  have lim := (entropy_limit ne).1
  rw [h0] at lim
  have small : ∀ᶠ n : ℕ in atTop, ({x ∈ Y | shift^[n] x = x}.ncard : ℝ) / Real.exp (ε * n) ≤
      Real.exp (-(ε / 2 * n)) := by
    filter_upwards [lim.eventually (gt_mem_nhds (half_pos hε)), eventually_ge_atTop 1] with n h hn
    have n0 : (0 : ℝ) < n := by exact_mod_cast hn
    have b : ({x ∈ Y | shift^[n] x = x}.ncard : ℝ) ≤ (Ln Y n).ncard := by
      exact_mod_cast (language.2.2.2.2 Y hY n hn).2.1
    have pos : (0 : ℝ) < (Ln Y n).ncard := by exact_mod_cast ncard_pos ne n
    rw [div_lt_iff₀ n0, Real.log_lt_iff_lt_exp pos] at h
    rw [div_le_iff₀ (Real.exp_pos _), ← Real.exp_add]
    refine (b.trans h.le).trans (Real.exp_le_exp.mpr ?_)
    linarith
  refine squeeze_zero' (Eventually.of_forall fun n => by positivity) small ?_
  exact Real.tendsto_exp_neg_atTop_nhds_zero.comp
    (tendsto_natCast_atTop_atTop.const_mul_atTop (half_pos hε))

/-- `top.symbolic.false-entropy.witness`: the claim is false, also for subshifts that are not
empty. The witness `X` is a subshift with `|L_n(X)| ≤ 1 + n + n²` and `h(X) = 0` that contains a
point with the least period `q` for each `q ≥ 1`. What is true: for each `n ≥ 1` a subshift has at
most `|L_n(X)|` points with `σ^n(x) = x`, and for `h(X) = 0` their number grows more slowly than
`e^{εn}` for every `ε > 0`. -/
theorem false_entropy :
    (¬ ∀ (A : Type) [Finite A] (Y : Set (Seq A)), IsSubshift Y → Y.Nonempty → entropy Y = 0 →
      {x ∈ Y | ∃ n ≥ 1, shift^[n] x = x}.Finite) ∧
    (IsSubshift X ∧ (∀ n ≥ 1, (Ln X n).ncard ≤ 1 + n + n ^ 2) ∧ entropy X = 0 ∧
      (∀ q ≥ 1, comb q ∈ X ∧ shift^[q] (comb q) = comb q ∧ minimalPeriod shift (comb q) = q) ∧
      {x ∈ X | ∃ n ≥ 1, shift^[n] x = x}.Infinite) ∧
    ∀ (A : Type) [Finite A] (Y : Set (Seq A)), IsSubshift Y →
      (∀ n ≥ 1, {x ∈ Y | shift^[n] x = x}.Finite ∧
        {x ∈ Y | shift^[n] x = x}.ncard ≤ (Ln Y n).ncard) ∧
      (entropy Y = 0 → ∀ ε > (0 : ℝ),
        Tendsto (fun n : ℕ => ({x ∈ Y | shift^[n] x = x}.ncard : ℝ) / Real.exp (ε * n)) atTop
          (𝓝 0)) := by
  have inf : {x ∈ X | ∃ n ≥ 1, shift^[n] x = x}.Infinite := by
    refine infinite_of_injective_forall_mem (f := fun q : ℕ => comb (q + 1)) (fun p q h => ?_)
      fun q => ⟨comb_mem (by omega), q + 1, by omega, comb_period.mpr dvd_rfl⟩
    have := congrArg (minimalPeriod shift) h
    simp only [comb_least] at this
    omega
  refine ⟨fun h => inf (h (Fin 2) X subshift_X ⟨_, comb_mem le_rfl⟩ entropy_X),
    ⟨subshift_X, fun n _ => words n, entropy_X,
      fun q hq => ⟨comb_mem hq, comb_period.mpr dvd_rfl, comb_least q⟩, inf⟩,
    fun A _ Y hY => ⟨fun n hn => ?_, fun h0 ε hε => slow hY h0 hε⟩⟩
  have := language.2.2.2.2 Y hY n hn
  exact ⟨this.1, this.2.1⟩

end Arche.Lessons.Symbolic.FalseEntropy
