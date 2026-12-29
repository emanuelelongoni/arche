import Arche.Lessons.RealLine.Forms
import Arche.Lessons.RealLine.Unique

/-! Certificate for `set.numbers.reals-work.proof`: classes of Cauchy sequences of rational numbers
form a complete ordered field. Everything is built here from the definition in `set.numbers.reals`;
Mathlib's `CauSeq`, its completion and its real numbers are not used. Sequences are indexed from `0`,
so the member `x₁` of the text is `x 0`. -/

namespace Arche.Lessons.First.W1Numbers.Reals

/-! ### The definitions of `set.numbers.reals` -/

/-- Cauchy sequences of rational numbers. -/
def IsCauchy (x : ℕ → ℚ) : Prop :=
  ∀ ε : ℚ, 0 < ε → ∃ N, ∀ m ≥ N, ∀ n ≥ N, |x m - x n| < ε

/-- Null sequences of rational numbers. -/
def IsNull (x : ℕ → ℚ) : Prop := ∀ ε : ℚ, 0 < ε → ∃ N, ∀ n ≥ N, |x n| < ε

/-- The relation that defines the order: `x n + δ ≤ y n` from some place on, for one `δ > 0`. -/
def Less (x y : ℕ → ℚ) : Prop := ∃ δ : ℚ, 0 < δ ∧ ∃ N, ∀ n ≥ N, x n + δ ≤ y n

/-- The set of Cauchy sequences. -/
abbrev Seq := {x : ℕ → ℚ // IsCauchy x}

/-- Two Cauchy sequences are equivalent if their difference is a null sequence. -/
def Equivalent (x y : Seq) : Prop := IsNull fun n => x.1 n - y.1 n

/-! ### Step 1: sums, products and classes -/

theorem cauchy_const (r : ℚ) : IsCauchy fun _ => r := fun ε hε => ⟨0, by simpa using hε⟩

theorem cauchy_add {x y : ℕ → ℚ} (hx : IsCauchy x) (hy : IsCauchy y) :
    IsCauchy fun n => x n + y n := by
  intro ε hε
  obtain ⟨N, hN⟩ := hx _ (half_pos hε)
  obtain ⟨M, hM⟩ := hy _ (half_pos hε)
  refine ⟨max N M, fun m hm n hn => ?_⟩
  have h1 := abs_lt.1 (hN m (le_of_max_le_left hm) n (le_of_max_le_left hn))
  have h2 := abs_lt.1 (hM m (le_of_max_le_right hm) n (le_of_max_le_right hn))
  exact abs_lt.2 ⟨by linarith, by linarith⟩

theorem cauchy_neg {x : ℕ → ℚ} (hx : IsCauchy x) : IsCauchy fun n => -x n := by
  intro ε hε
  obtain ⟨N, hN⟩ := hx ε hε
  refine ⟨N, fun m hm n hn => ?_⟩
  have h1 := abs_lt.1 (hN m hm n hn)
  exact abs_lt.2 ⟨by linarith, by linarith⟩

/-- A Cauchy sequence is bounded: only finitely many members come before the place `N`. -/
theorem bounded {x : ℕ → ℚ} (hx : IsCauchy x) : ∃ B : ℚ, 0 < B ∧ ∀ n, |x n| ≤ B := by
  obtain ⟨N, hN⟩ := hx 1 one_pos
  have h0 : 0 ≤ ∑ i ∈ Finset.range N, |x i| := Finset.sum_nonneg fun i _ => abs_nonneg _
  refine ⟨∑ i ∈ Finset.range N, |x i| + (|x N| + 1), by positivity, fun n => ?_⟩
  rcases lt_or_ge n N with h | h
  · have h1 := Finset.single_le_sum (f := fun i => |x i|) (fun i _ => abs_nonneg _)
      (Finset.mem_range.2 h)
    have h2 := abs_nonneg (x N)
    linarith
  · have h1 := hN n h N le_rfl
    have h2 : |x n| ≤ |x n - x N| + |x N| := by simpa using abs_add_le (x n - x N) (x N)
    linarith

theorem cauchy_mul {x y : ℕ → ℚ} (hx : IsCauchy x) (hy : IsCauchy y) :
    IsCauchy fun n => x n * y n := by
  obtain ⟨B, hB, hxB⟩ := bounded hx
  obtain ⟨C, hC, hyC⟩ := bounded hy
  intro ε hε
  obtain ⟨N, hN⟩ := hx (ε / (2 * C)) (by positivity)
  obtain ⟨M, hM⟩ := hy (ε / (2 * B)) (by positivity)
  refine ⟨max N M, fun m hm n hn => ?_⟩
  have h1 := hN m (le_of_max_le_left hm) n (le_of_max_le_left hn)
  have h2 := hM m (le_of_max_le_right hm) n (le_of_max_le_right hn)
  calc |x m * y m - x n * y n| = |x m * (y m - y n) + y n * (x m - x n)| := by ring_nf
    _ ≤ |x m| * |y m - y n| + |y n| * |x m - x n| := by
        simpa only [abs_mul] using abs_add_le (x m * (y m - y n)) (y n * (x m - x n))
    _ ≤ B * |y m - y n| + C * |x m - x n| :=
        add_le_add (mul_le_mul_of_nonneg_right (hxB m) (abs_nonneg _))
          (mul_le_mul_of_nonneg_right (hyC n) (abs_nonneg _))
    _ < B * (ε / (2 * B)) + C * (ε / (2 * C)) :=
        add_lt_add (mul_lt_mul_of_pos_left h2 hB) (mul_lt_mul_of_pos_left h1 hC)
    _ = ε := by field_simp; ring

theorem null_add {x y : ℕ → ℚ} (hx : IsNull x) (hy : IsNull y) : IsNull fun n => x n + y n := by
  intro ε hε
  obtain ⟨N, hN⟩ := hx _ (half_pos hε)
  obtain ⟨M, hM⟩ := hy _ (half_pos hε)
  refine ⟨max N M, fun n hn => ?_⟩
  have h1 := hN n (le_of_max_le_left hn)
  have h2 := hM n (le_of_max_le_right hn)
  exact (abs_add_le _ _).trans_lt (by linarith)

/-- The product of a null sequence with a Cauchy sequence, which is bounded, is a null sequence. -/
theorem null_mul {x y : ℕ → ℚ} (hx : IsNull x) (hy : IsCauchy y) : IsNull fun n => x n * y n := by
  obtain ⟨B, hB, hyB⟩ := bounded hy
  intro ε hε
  obtain ⟨N, hN⟩ := hx (ε / B) (by positivity)
  refine ⟨N, fun n hn => ?_⟩
  calc |x n * y n| = |x n| * |y n| := abs_mul _ _
    _ ≤ |x n| * B := by gcongr; exact hyB n
    _ < ε / B * B := by gcongr; exact hN n hn
    _ = ε := by field_simp

theorem null_neg {x : ℕ → ℚ} (hx : IsNull x) : IsNull fun n => -x n := by
  intro ε hε
  obtain ⟨N, hN⟩ := hx ε hε
  exact ⟨N, fun n hn => by rw [abs_neg]; exact hN n hn⟩

theorem null_zero : IsNull fun _ => 0 := fun ε hε => ⟨0, by simpa using hε⟩

theorem equivalent_equivalence : Equivalence Equivalent where
  refl x := by simpa [Equivalent] using null_zero
  symm {x y} h := by
    have h1 := null_neg h
    simpa only [Equivalent, neg_sub] using h1
  trans {x y z} h k := by
    have h1 := null_add h k
    simpa only [Equivalent, sub_add_sub_cancel] using h1

theorem add_independent {x x' y y' : ℕ → ℚ} (h : IsNull fun n => x n - x' n)
    (k : IsNull fun n => y n - y' n) : IsNull fun n => (x n + y n) - (x' n + y' n) := by
  have h1 := null_add h k
  have e : (fun n => (x n + y n) - (x' n + y' n)) = fun n => (x n - x' n) + (y n - y' n) := by
    funext n; ring
  rw [e]; exact h1

/-- First `x` is changed, by `(x - x') y`, and then `y`. -/
theorem mul_independent {x x' y y' : ℕ → ℚ} (hx' : IsCauchy x') (hy : IsCauchy y)
    (h : IsNull fun n => x n - x' n) (k : IsNull fun n => y n - y' n) :
    IsNull fun n => x n * y n - x' n * y' n := by
  have h1 := null_add (null_mul h hy) (null_mul k hx')
  have e : (fun n => x n * y n - x' n * y' n)
      = fun n => (x n - x' n) * y n + (y n - y' n) * x' n := by
    funext n; ring
  rw [e]; exact h1

/-- **Real numbers** are the classes of equivalent Cauchy sequences. -/
def R : Type := Quotient ⟨Equivalent, equivalent_equivalence⟩

/-- The class `[x]`. -/
def cls (x : ℕ → ℚ) (hx : IsCauchy x) : R := Quotient.mk ⟨Equivalent, equivalent_equivalence⟩ ⟨x, hx⟩

theorem cls_eq_iff {x y : ℕ → ℚ} (hx : IsCauchy x) (hy : IsCauchy y) :
    cls x hx = cls y hy ↔ IsNull fun n => x n - y n :=
  Quotient.eq (r := ⟨Equivalent, equivalent_equivalence⟩)

theorem cls_surj (ξ : R) : ∃ x hx, ξ = cls x hx := by
  obtain ⟨⟨x, hx⟩, h⟩ := Quotient.exists_rep ξ
  exact ⟨x, hx, h.symm⟩

instance : Add R :=
  ⟨Quotient.map₂ (fun x y => ⟨fun n => x.1 n + y.1 n, cauchy_add x.2 y.2⟩)
    fun _ _ h _ _ k => add_independent h k⟩

instance : Mul R :=
  ⟨Quotient.map₂ (fun x y => ⟨fun n => x.1 n * y.1 n, cauchy_mul x.2 y.2⟩)
    fun _ x' h y _ k => mul_independent x'.2 y.2 h k⟩

instance : Neg R :=
  ⟨Quotient.map (fun x => ⟨fun n => -x.1 n, cauchy_neg x.2⟩) fun x y h => by
    have h1 := null_neg h
    have e : (fun n => -x.1 n - -y.1 n) = fun n => -(x.1 n - y.1 n) := by funext n; ring
    change IsNull fun n => -x.1 n - -y.1 n
    rw [e]; exact h1⟩

instance : Zero R := ⟨cls (fun _ => 0) (cauchy_const 0)⟩
instance : One R := ⟨cls (fun _ => 1) (cauchy_const 1)⟩

theorem cls_add {x y : ℕ → ℚ} (hx : IsCauchy x) (hy : IsCauchy y) :
    cls x hx + cls y hy = cls (fun n => x n + y n) (cauchy_add hx hy) := rfl

theorem cls_mul {x y : ℕ → ℚ} (hx : IsCauchy x) (hy : IsCauchy y) :
    cls x hx * cls y hy = cls (fun n => x n * y n) (cauchy_mul hx hy) := rfl

theorem cls_neg {x : ℕ → ℚ} (hx : IsCauchy x) :
    -cls x hx = cls (fun n => -x n) (cauchy_neg hx) := rfl

theorem zero_def : (0 : R) = cls (fun _ => 0) (cauchy_const 0) := rfl
theorem one_def : (1 : R) = cls (fun _ => 1) (cauchy_const 1) := rfl

theorem cls_congr {x y : ℕ → ℚ} (hx : IsCauchy x) (hy : IsCauchy y) (h : ∀ n, x n = y n) :
    cls x hx = cls y hy := by
  obtain rfl : x = y := funext h
  rfl

/-- The laws of a commutative ring hold for each member, so they hold for the classes. -/
instance commRing : CommRing R := CommRing.ofMinimalAxioms
  (fun a b c => by
    obtain ⟨x, hx, rfl⟩ := cls_surj a
    obtain ⟨y, hy, rfl⟩ := cls_surj b
    obtain ⟨z, hz, rfl⟩ := cls_surj c
    exact cls_congr _ _ fun n => add_assoc _ _ _)
  (fun a => by
    obtain ⟨x, hx, rfl⟩ := cls_surj a
    exact cls_congr _ _ fun n => zero_add _)
  (fun a => by
    obtain ⟨x, hx, rfl⟩ := cls_surj a
    exact cls_congr _ _ fun n => neg_add_cancel _)
  (fun a b c => by
    obtain ⟨x, hx, rfl⟩ := cls_surj a
    obtain ⟨y, hy, rfl⟩ := cls_surj b
    obtain ⟨z, hz, rfl⟩ := cls_surj c
    exact cls_congr _ _ fun n => mul_assoc _ _ _)
  (fun a b => by
    obtain ⟨x, hx, rfl⟩ := cls_surj a
    obtain ⟨y, hy, rfl⟩ := cls_surj b
    exact cls_congr _ _ fun n => mul_comm _ _)
  (fun a => by
    obtain ⟨x, hx, rfl⟩ := cls_surj a
    exact cls_congr _ _ fun n => one_mul _)
  (fun a b c => by
    obtain ⟨x, hx, rfl⟩ := cls_surj a
    obtain ⟨y, hy, rfl⟩ := cls_surj b
    obtain ⟨z, hz, rfl⟩ := cls_surj c
    exact cls_congr _ _ fun n => mul_add _ _ _)

/-! ### Step 2: away from zero -/

theorem away {x : ℕ → ℚ} (hx : IsCauchy x) (h : ¬ IsNull x) :
    ∃ δ : ℚ, 0 < δ ∧ ∃ N, (∀ n ≥ N, δ ≤ x n) ∨ ∀ n ≥ N, x n ≤ -δ := by
  unfold IsNull at h
  push Not at h
  obtain ⟨ε, hε, far⟩ := h
  obtain ⟨N, hN⟩ := hx _ (half_pos hε)
  obtain ⟨k, hk, hxk⟩ := far N
  refine ⟨ε / 2, half_pos hε, N, ?_⟩
  rcases le_abs.1 hxk with h1 | h1
  · exact Or.inl fun n hn => by have h2 := abs_lt.1 (hN n hn k hk); linarith
  · exact Or.inr fun n hn => by have h2 := abs_lt.1 (hN n hn k hk); linarith

/-! ### Step 3: a field -/

theorem zero_ne_one' : (0 : R) ≠ 1 := by
  intro h
  rw [zero_def, one_def, cls_eq_iff] at h
  obtain ⟨N, hN⟩ := h 1 one_pos
  simpa using hN N le_rfl

/-- The inverse: `1 / x n` from the place `N` on, and `0` before. -/
theorem exists_inverse {a : R} (ha : a ≠ 0) : ∃ b : R, a * b = 1 := by
  obtain ⟨x, hx, rfl⟩ := cls_surj a
  have hn : ¬ IsNull x := fun h => ha ((cls_eq_iff _ _).2 (by simpa using h))
  obtain ⟨δ, hδ, N, hN⟩ := away hx hn
  have hN' : ∀ n ≥ N, δ ≤ |x n| := fun n hn => by
    rcases hN with h | h
    · exact (h n hn).trans (le_abs_self _)
    · exact le_abs.2 (Or.inr (by linarith [h n hn]))
  have ne : ∀ n ≥ N, x n ≠ 0 := fun n hn => abs_pos.1 (hδ.trans_le (hN' n hn))
  let z : ℕ → ℚ := fun n => if N ≤ n then 1 / x n else 0
  have zN : ∀ n ≥ N, z n = 1 / x n := fun n hn => ite_eq_left hn
  have hz : IsCauchy z := by
    intro ε hε
    obtain ⟨M, hM⟩ := hx (ε * (δ * δ)) (by positivity)
    refine ⟨max N M, fun m hm n hn => ?_⟩
    have hm1 := le_of_max_le_left hm
    have hn1 := le_of_max_le_left hn
    have h1 := hM n (le_of_max_le_right hn) m (le_of_max_le_right hm)
    have e : z m - z n = (x n - x m) / (x m * x n) := by
      have := ne m hm1
      have := ne n hn1
      rw [zN m hm1, zN n hn1]; field_simp
    have h2 : δ * δ ≤ |x m| * |x n| := mul_le_mul (hN' m hm1) (hN' n hn1) hδ.le (abs_nonneg _)
    calc |z m - z n| = |x n - x m| / (|x m| * |x n|) := by rw [e, abs_div, abs_mul]
      _ ≤ |x n - x m| / (δ * δ) := by gcongr
      _ < ε * (δ * δ) / (δ * δ) := by gcongr
      _ = ε := by field_simp
  refine ⟨cls z hz, ?_⟩
  rw [cls_mul, one_def, cls_eq_iff]
  intro ε hε
  refine ⟨N, fun n hn => ?_⟩
  have := ne n hn
  change |x n * z n - 1| < ε
  rw [zN n hn, mul_one_div_cancel this]
  simpa using hε

open Classical in
noncomputable instance field : Field R :=
  { commRing with
    inv := fun a => if h : a ≠ 0 then (exists_inverse h).choose else 0
    exists_pair_ne := ⟨0, 1, zero_ne_one'⟩
    mul_inv_cancel := fun a ha => by
      change a * (if h : a ≠ 0 then (exists_inverse h).choose else 0) = 1
      rw [dite_eq_left ha]
      exact (exists_inverse ha).choose_spec
    inv_zero := dite_eq_right (by simp)
    nnqsmul := _
    nnqsmul_def := fun _ _ => rfl
    qsmul := _
    qsmul_def := fun _ _ => rfl }

/-! ### Step 4: the order -/

/-- The order does not depend on the sequences: `y n - x n` changes by less than `δ / 2`. -/
theorem less_independent {x x' y y' : ℕ → ℚ} (h : IsNull fun n => x n - x' n)
    (k : IsNull fun n => y n - y' n) (l : Less x y) : Less x' y' := by
  obtain ⟨δ, hδ, N, hN⟩ := l
  obtain ⟨M, hM⟩ := h (δ / 4) (by positivity)
  obtain ⟨L, hL⟩ := k (δ / 4) (by positivity)
  refine ⟨δ / 2, half_pos hδ, max N (max M L), fun n hn => ?_⟩
  have h0 := hN n (le_of_max_le_left hn)
  have h1 := abs_lt.1 (hM n (le_of_max_le_left (le_of_max_le_right hn)))
  have h2 := abs_lt.1 (hL n (le_of_max_le_right (le_of_max_le_right hn)))
  linarith

theorem null_symm {x y : ℕ → ℚ} (h : IsNull fun n => x n - y n) : IsNull fun n => y n - x n := by
  have h1 := null_neg h
  simpa only [neg_sub] using h1

theorem less_iff {x x' y y' : ℕ → ℚ} (h : IsNull fun n => x n - x' n)
    (k : IsNull fun n => y n - y' n) : Less x y ↔ Less x' y' :=
  ⟨less_independent h k, less_independent (null_symm h) (null_symm k)⟩

instance : LT R :=
  ⟨Quotient.lift₂ (fun x y => Less x.1 y.1) fun _ _ _ _ h k => propext (less_iff h k)⟩

theorem cls_lt {x y : ℕ → ℚ} (hx : IsCauchy x) (hy : IsCauchy y) :
    cls x hx < cls y hy ↔ Less x y := Iff.rfl

theorem lt_irrefl' (a : R) : ¬ a < a := by
  obtain ⟨x, hx, rfl⟩ := cls_surj a
  rintro ⟨δ, hδ, N, hN⟩
  have := hN N le_rfl
  linarith

theorem lt_trans' {a b c : R} (h : a < b) (k : b < c) : a < c := by
  obtain ⟨x, hx, rfl⟩ := cls_surj a
  obtain ⟨y, hy, rfl⟩ := cls_surj b
  obtain ⟨z, hz, rfl⟩ := cls_surj c
  obtain ⟨δ, hδ, N, hN⟩ := h
  obtain ⟨δ', hδ', M, hM⟩ := k
  refine ⟨δ + δ', add_pos hδ hδ', max N M, fun n hn => ?_⟩
  have h1 := hN n (le_of_max_le_left hn)
  have h2 := hM n (le_of_max_le_right hn)
  simp only at h1 h2
  linarith

/-- Step 2, applied to `y - x`. -/
theorem trichotomy (a b : R) : a < b ∨ a = b ∨ b < a := by
  obtain ⟨x, hx, rfl⟩ := cls_surj a
  obtain ⟨y, hy, rfl⟩ := cls_surj b
  by_cases h : IsNull fun n => y n - x n
  · exact Or.inr (Or.inl ((cls_eq_iff hx hy).2 (null_symm h)))
  · have hc : IsCauchy fun n => y n - x n := by
      simpa only [sub_eq_add_neg] using cauchy_add hy (cauchy_neg hx)
    obtain ⟨δ, hδ, N, h1 | h1⟩ := away hc h
    · exact Or.inl ⟨δ, hδ, N, fun n hn => by have := h1 n hn; simp only at this ⊢; linarith⟩
    · exact Or.inr (Or.inr ⟨δ, hδ, N, fun n hn => by
        have := h1 n hn; simp only at this ⊢; linarith⟩)

/-- As usual `a ≤ b` means `a < b` or `a = b`. -/
instance : LE R := ⟨fun a b => a < b ∨ a = b⟩

theorem le_iff_lt_or_eq' (a b : R) : a ≤ b ↔ a < b ∨ a = b := Iff.rfl

noncomputable instance linearOrder : LinearOrder R where
  le_refl a := Or.inr rfl
  le_trans a b c h k := by
    rcases h with h | rfl
    · rcases k with k | rfl
      · exact Or.inl (lt_trans' h k)
      · exact Or.inl h
    · exact k
  lt_iff_le_not_ge a b := by
    refine ⟨fun h => ⟨Or.inl h, ?_⟩, fun h => ?_⟩
    · rintro (k | rfl)
      · exact lt_irrefl' _ (lt_trans' h k)
      · exact lt_irrefl' _ h
    · rcases h.1 with k | rfl
      · exact k
      · exact absurd (Or.inr rfl) h.2
  le_antisymm a b h k := by
    rcases h with h | h
    · rcases k with k | k
      · exact absurd (lt_trans' h k) (lt_irrefl' _)
      · exact k.symm
    · exact h
  le_total a b := by
    rcases trichotomy a b with h | h | h
    · exact Or.inl (Or.inl h)
    · exact Or.inl (Or.inr h)
    · exact Or.inr (Or.inl h)
  toDecidableLE := Classical.decRel _

theorem add_lt_add_left' {a b : R} (h : a < b) (c : R) : a + c < b + c := by
  obtain ⟨x, hx, rfl⟩ := cls_surj a
  obtain ⟨y, hy, rfl⟩ := cls_surj b
  obtain ⟨z, hz, rfl⟩ := cls_surj c
  obtain ⟨δ, hδ, N, hN⟩ := h
  refine ⟨δ, hδ, N, fun n hn => ?_⟩
  have := hN n hn
  simp only at this ⊢
  linarith

theorem mul_pos' {a b : R} (h : 0 < a) (k : 0 < b) : 0 < a * b := by
  obtain ⟨x, hx, rfl⟩ := cls_surj a
  obtain ⟨y, hy, rfl⟩ := cls_surj b
  obtain ⟨δ, hδ, N, hN⟩ := h
  obtain ⟨δ', hδ', M, hM⟩ := k
  refine ⟨δ * δ', mul_pos hδ hδ', max N M, fun n hn => ?_⟩
  have h1 := hN n (le_of_max_le_left hn)
  have h2 := hM n (le_of_max_le_right hn)
  simp only [zero_add] at h1 h2 ⊢
  exact mul_le_mul h1 h2 hδ'.le (hδ.le.trans h1)

theorem const_lt_iff (r t : ℚ) :
    cls (fun _ => r) (cauchy_const r) < cls (fun _ => t) (cauchy_const t) ↔ r < t := by
  constructor
  · rintro ⟨δ, hδ, N, hN⟩
    have := hN N le_rfl
    linarith
  · exact fun h => ⟨t - r, sub_pos.2 h, 0, fun n _ => by simp⟩

instance : IsOrderedAddMonoid R where
  add_le_add_left a b h c := by
    rcases h with h | rfl
    · exact Or.inl (add_lt_add_left' h c)
    · exact Or.inr rfl

instance : Nontrivial R := ⟨0, 1, zero_ne_one'⟩
instance : ZeroLEOneClass R := ⟨Or.inl ((const_lt_iff 0 1).2 one_pos)⟩

instance orderedRing : IsStrictOrderedRing R := IsStrictOrderedRing.of_mul_pos fun _ _ => mul_pos'

/-- A rational number is identified with the class of the constant sequence. -/
def ι : ℚ →+* R where
  toFun r := cls (fun _ => r) (cauchy_const r)
  map_zero' := rfl
  map_one' := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl

theorem ι_apply (r : ℚ) : ι r = cls (fun _ => r) (cauchy_const r) := rfl

theorem ι_lt {r t : ℚ} : ι r < ι t ↔ r < t := const_lt_iff r t

theorem ι_injective : Function.Injective ι := by
  intro r t h
  rcases lt_trichotomy r t with k | k | k
  · exact absurd (h ▸ ι_lt.2 k) (lt_irrefl' _)
  · exact k
  · exact absurd (h ▸ ι_lt.2 k) (lt_irrefl' _)

theorem ι_le {r t : ℚ} : ι r ≤ ι t ↔ r ≤ t := by rw [← not_lt, ι_lt, not_lt]

theorem ι_abs (r : ℚ) : ι |r| = |ι r| := by
  rcases le_total 0 r with h | h
  · rw [abs_of_nonneg h, abs_of_nonneg (by simpa using ι_le.2 h)]
  · rw [abs_of_nonpos h, abs_of_nonpos (by simpa using ι_le.2 h), map_neg]

/-! ### Step 5: no infinitely large numbers -/

/-- **Step 5 of set.numbers.reals-work.proof.** The field `R` is Archimedean. -/
theorem archimedean (a : R) : ∃ n : ℕ, a < n := by
  obtain ⟨x, hx, rfl⟩ := cls_surj a
  obtain ⟨B, -, hB⟩ := bounded hx
  obtain ⟨n, hn⟩ := exists_nat_gt B
  refine ⟨n + 1, ?_⟩
  rw [← map_natCast ι]
  refine ⟨1, one_pos, 0, fun k _ => ?_⟩
  have h1 := (le_abs_self (x k)).trans (hB k)
  push_cast
  linarith

instance : Archimedean R := archimedean_iff_nat_lt.2 archimedean

/-- Below every positive real number there is a positive rational number. -/
theorem rational_below {ε : R} (hε : 0 < ε) : ∃ r : ℚ, 0 < r ∧ ι r < ε := by
  obtain ⟨n, hn⟩ := archimedean ε⁻¹
  have h1 : (0 : R) < n := (inv_pos.2 hε).trans hn
  have h2 : (0 : ℚ) < n := by
    rw [← ι_lt, map_zero, map_natCast]; exact h1
  refine ⟨(n : ℚ)⁻¹, inv_pos.2 h2, ?_⟩
  rw [map_inv₀, map_natCast]
  exact inv_lt_of_inv_lt₀ hε hn

/-! ### Step 6: limits exist -/

/-- There is a fraction `q` with `q ≤ ξ < q + 1 / (k + 1)`. The proof takes `q = m / (k + 1)`, perhaps not
in lowest terms, where `m` is the largest integer that is at most `(k + 1) ξ`. -/
theorem fraction_below (ξ : R) (k : ℕ) :
    ∃ q : ℚ, ι q ≤ ξ ∧ ξ < ι (q + 1 / ((k : ℚ) + 1)) := by
  have hk : (0 : R) < (k : R) + 1 := by positivity
  obtain ⟨m, hm⟩ := exists_floor (((k : R) + 1) * ξ)
  have h1 : (m : R) ≤ ((k : R) + 1) * ξ := (hm m).1 le_rfl
  have h2 : ((k : R) + 1) * ξ < (m : R) + 1 := by
    by_contra h
    have h3 : m + 1 ≤ m := (hm (m + 1)).2 (by push_cast; exact not_lt.1 h)
    omega
  refine ⟨(m : ℚ) / ((k : ℚ) + 1), ?_, ?_⟩
  · simp only [map_div₀, map_add, map_one, map_natCast, map_intCast]
    rw [div_le_iff₀ hk]; linarith
  · simp only [map_div₀, map_add, map_one, map_natCast, map_intCast]
    rw [← add_div, lt_div_iff₀ hk]; linarith

/-- `1 / (k + 1)` is small from some place on. -/
theorem small_fraction {ε : ℚ} (hε : 0 < ε) : ∃ N : ℕ, ∀ k ≥ N, 1 / ((k : ℚ) + 1) < ε := by
  obtain ⟨N, hN⟩ := exists_nat_gt (1 / ε)
  refine ⟨N, fun k hk => ?_⟩
  have h1 : (N : ℚ) ≤ k := Nat.cast_le.2 hk
  have h2 : (0 : ℚ) < (k : ℚ) + 1 := by positivity
  rw [div_lt_iff₀ hε] at hN
  rw [div_lt_iff₀ h2]
  nlinarith

/-- **Step 6 of set.numbers.reals-work.proof.** Every Cauchy sequence of real numbers converges, with
positive `ε` in `R` in the hypothesis and in the conclusion. -/
theorem cauchy_converges (ξ : ℕ → R)
    (hξ : ∀ ε : R, 0 < ε → ∃ N, ∀ m ≥ N, ∀ n ≥ N, |ξ m - ξ n| < ε) :
    ∃ η : R, ∀ ε : R, 0 < ε → ∃ N, ∀ n ≥ N, |ξ n - η| < ε := by
  choose q hq1 hq2 using fun k => fraction_below (ξ k) k
  -- the sequence of the fractions is a Cauchy sequence
  have hq : IsCauchy q := by
    intro ε hε
    obtain ⟨N, hN⟩ := hξ (ι (ε / 3)) (by simpa using ι_lt.2 (show (0 : ℚ) < ε / 3 by positivity))
    obtain ⟨M, hM⟩ := small_fraction (show (0 : ℚ) < ε / 3 by positivity)
    refine ⟨max N M, fun k hk l hl => ?_⟩
    have h0 := abs_lt.1 (hN k (le_of_max_le_left hk) l (le_of_max_le_left hl))
    have hk1 := ι_lt.2 (hM k (le_of_max_le_right hk))
    have hl1 := ι_lt.2 (hM l (le_of_max_le_right hl))
    have a1 := hq1 k
    have a2 := hq2 k
    have b1 := hq1 l
    have b2 := hq2 l
    rw [map_add] at a2 b2
    have e : ι ε = ι (ε / 3) + ι (ε / 3) + ι (ε / 3) := by
      rw [← map_add, ← map_add]; congr 1; ring
    have hp : (0 : R) < ι (ε / 3) := by
      simpa using ι_lt.2 (show (0 : ℚ) < ε / 3 by positivity)
    rw [← ι_lt, ι_abs, map_sub, e]
    exact abs_lt.2 ⟨by linarith, by linarith⟩
  -- its class is the limit
  refine ⟨cls q hq, fun ε hε => ?_⟩
  obtain ⟨r, hr, hrε⟩ := rational_below hε
  obtain ⟨N, hN⟩ := hq (r / 2) (half_pos hr)
  obtain ⟨M, hM⟩ := small_fraction (half_pos hr)
  refine ⟨max N M, fun k hk => ?_⟩
  have hk1 := le_of_max_le_left hk
  have near1 : cls q hq ≤ ι (q k + r / 2) := by
    refine not_lt.1 fun h => ?_
    obtain ⟨δ, hδ, L, hL⟩ := h
    have h1 := hL (max N L) (le_max_right _ _)
    have h2 := abs_lt.1 (hN (max N L) (le_max_left _ _) k hk1)
    simp only at h1
    linarith
  have near2 : ι (q k - r / 2) ≤ cls q hq := by
    refine not_lt.1 fun h => ?_
    obtain ⟨δ, hδ, L, hL⟩ := h
    have h1 := hL (max N L) (le_max_right _ _)
    have h2 := abs_lt.1 (hN (max N L) (le_max_left _ _) k hk1)
    simp only at h1
    linarith
  have h3 := ι_lt.2 (hM k (le_of_max_le_right hk))
  have a1 := hq1 k
  have a2 := hq2 k
  have e : ι r = ι (r / 2) + ι (r / 2) := by rw [← map_add, add_halves]
  rw [map_add] at a2 near1
  rw [map_sub] at near2
  exact abs_lt.2 ⟨by linarith, by linarith⟩

/-! ### Step 7: complete -/

/-- By Steps 5 and 6 and the certified `ana.line.equivalent-forms`, from (d) to (a). -/
theorem complete (S : Set R) (h0 : S.Nonempty) (h1 : BddAbove S) : ∃ s, IsLUB S s :=
  (RealLine.Forms.forms R).2.2.2 ⟨archimedean, cauchy_converges⟩ S h0 h1

/-- **set.numbers.reals-work.proof.** The relation between Cauchy sequences is an equivalence
relation; sums, products and the order do not depend on the sequences; the operations and the order
of `R` are the ones given on sequences; with them `R` is an ordered field (the linear order is the
instance `linearOrder`), it is complete; and the constant sequences embed the rational numbers. -/
theorem reals_work :
    -- the relation is an equivalence relation
    Equivalence Equivalent ∧
    -- sums and products of Cauchy sequences are Cauchy sequences
    (∀ x y, IsCauchy x → IsCauchy y →
      IsCauchy (fun n => x n + y n) ∧ IsCauchy (fun n => x n * y n)) ∧
    -- sum, product and order do not depend on the sequences
    (∀ x x' y y', IsCauchy x → IsCauchy x' → IsCauchy y → IsCauchy y' →
      (IsNull fun n => x n - x' n) → (IsNull fun n => y n - y' n) →
      (IsNull fun n => (x n + y n) - (x' n + y' n)) ∧
      (IsNull fun n => x n * y n - x' n * y' n) ∧ (Less x y ↔ Less x' y')) ∧
    -- `R` is the set of classes, with the sum, the product and the order of the definition
    (∀ a : R, ∃ x hx, a = cls x hx) ∧
    (∀ x y hx hy, (cls x hx = cls y hy ↔ IsNull fun n => x n - y n) ∧
      cls x hx + cls y hy = cls (fun n => x n + y n) (cauchy_add hx hy) ∧
      cls x hx * cls y hy = cls (fun n => x n * y n) (cauchy_mul hx hy) ∧
      (cls x hx < cls y hy ↔ ∃ δ : ℚ, 0 < δ ∧ ∃ N, ∀ n ≥ N, x n + δ ≤ y n)) ∧
    -- it is an ordered field
    IsField R ∧ IsStrictOrderedRing R ∧
    (∀ a b : R, a ≤ b ↔ a < b ∨ a = b) ∧
    -- it is complete
    (∀ S : Set R, S.Nonempty → BddAbove S → ∃ s, IsLUB S s) ∧
    -- the constant sequences
    ∃ j : ℚ → R, (∀ r, j r = cls (fun _ => r) (cauchy_const r)) ∧ Function.Injective j ∧
      j 0 = 0 ∧ j 1 = 1 ∧ (∀ r t, j (r + t) = j r + j t) ∧ (∀ r t, j (r * t) = j r * j t) ∧
      ∀ r t, j r < j t ↔ r < t :=
  ⟨equivalent_equivalence, fun _ _ hx hy => ⟨cauchy_add hx hy, cauchy_mul hx hy⟩,
    fun _ _ _ _ _ hx' hy _ h k => ⟨add_independent h k, mul_independent hx' hy h k, less_iff h k⟩,
    cls_surj, fun _ _ hx hy => ⟨cls_eq_iff hx hy, rfl, rfl, Iff.rfl⟩,
    Field.toIsField R, orderedRing, le_iff_lt_or_eq', complete,
    ι, fun _ => rfl, ι_injective, rfl, rfl, fun _ _ => rfl, fun _ _ => rfl, fun _ _ => ι_lt⟩

/-- The second paragraph of `set.numbers.reals-work`, by the certified `ana.line.unique`: between `R`
and any complete ordered field there is exactly one bijective map that respects sums and products,
and it preserves the order. -/
theorem only_one {L : Type*} [Field L] [LinearOrder L] [IsStrictOrderedRing L]
    (hL : ∀ S : Set L, S.Nonempty → BddAbove S → ∃ s, IsLUB S s) :
    (∃! f : R → L, Function.Bijective f ∧ (∀ a b, f (a + b) = f a + f b) ∧
      ∀ a b, f (a * b) = f a * f b) ∧
    ∀ f : R → L, (Function.Bijective f ∧ (∀ a b, f (a + b) = f a + f b) ∧
      ∀ a b, f (a * b) = f a * f b) → StrictMono f :=
  RealLine.Unique.unique complete hL

end Arche.Lessons.First.W1Numbers.Reals
