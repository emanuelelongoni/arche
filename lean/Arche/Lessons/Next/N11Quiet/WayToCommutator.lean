import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic

/-!
# The way to a commutator, and when one more costs more

Certificates for `grp.quiet.area.proof` and `x.grp.quiet.dearer.solution`.
The group is the set of all triples of integers with the product of the atom. A word is a list
of elements of `{x, x⁻¹, y, y⁻¹}`, and its prefixes are the walk of Step 1.
-/

namespace Arche.Lessons.Next.N11Quiet.WayToCommutator

/-- The triples `(a, b, c)` of integers. -/
@[ext] structure H where
  a : ℤ
  b : ℤ
  c : ℤ
deriving DecidableEq

namespace H

instance : Mul H := ⟨fun g h => ⟨g.a + h.a, g.b + h.b, g.c + h.c + g.a * h.b⟩⟩
instance : One H := ⟨⟨0, 0, 0⟩⟩
instance : Inv H := ⟨fun g => ⟨-g.a, -g.b, -g.c + g.a * g.b⟩⟩

@[simp] lemma mul_a (g h : H) : (g * h).a = g.a + h.a := rfl
@[simp] lemma mul_b (g h : H) : (g * h).b = g.b + h.b := rfl
@[simp] lemma mul_c (g h : H) : (g * h).c = g.c + h.c + g.a * h.b := rfl
@[simp] lemma one_a : (1 : H).a = 0 := rfl
@[simp] lemma one_b : (1 : H).b = 0 := rfl
@[simp] lemma one_c : (1 : H).c = 0 := rfl
@[simp] lemma inv_a (g : H) : (g⁻¹).a = -g.a := rfl
@[simp] lemma inv_b (g : H) : (g⁻¹).b = -g.b := rfl
@[simp] lemma inv_c (g : H) : (g⁻¹).c = -g.c + g.a * g.b := rfl

instance : Group H where
  mul_assoc g h k := by ext <;> simp <;> ring
  one_mul g := by ext <;> simp
  mul_one g := by ext <;> simp
  inv_mul_cancel g := by ext <;> simp

end H

def x : H := ⟨1, 0, 0⟩
def y : H := ⟨0, 1, 0⟩
def z : H := ⟨0, 0, 1⟩

/-- The four factors that are allowed. -/
def letters : Set H := {x, x⁻¹, y, y⁻¹}

/-- The possible numbers of factors from `S` whose product is `g`. -/
def lengths (S : Set H) (g : H) : Set ℕ :=
  {n | ∃ w : List H, (∀ u ∈ w, u ∈ S) ∧ w.prod = g ∧ w.length = n}

lemma z_pow (m : ℕ) : z ^ m = ⟨0, 0, m⟩ := by
  induction m with
  | zero => rfl
  | succ m ih => rw [pow_succ, ih]; ext <;> simp [z]

/-! ### Step 1: the effect of one factor on the right -/

lemma mul_x (g : H) : g * x = ⟨g.a + 1, g.b, g.c⟩ := by ext <;> simp [x]
lemma mul_x_inv (g : H) : g * x⁻¹ = ⟨g.a - 1, g.b, g.c⟩ := by ext <;> simp [x]; ring
lemma mul_y (g : H) : g * y = ⟨g.a, g.b + 1, g.c + g.a⟩ := by ext <;> simp [y]
lemma mul_y_inv (g : H) : g * y⁻¹ = ⟨g.a, g.b - 1, g.c - g.a⟩ := by
  ext <;> simp [y] <;> ring

lemma ne₁ : x ≠ x⁻¹ := by decide
lemma ne₂ : x ≠ y := by decide
lemma ne₃ : x ≠ y⁻¹ := by decide
lemma ne₄ : x⁻¹ ≠ y := by decide
lemma ne₅ : [x⁻¹].count y⁻¹ = 0 := by decide
lemma ne₆ : y ≠ y⁻¹ := by decide
lemma ne₇ : [y⁻¹].count x⁻¹ = 0 := by decide

/-- The coordinates `a` and `b` of a word, and its length, by the numbers of its factors. -/
lemma counts (w : List H) (hw : ∀ u ∈ w, u ∈ letters) :
    w.prod.a = w.count x - w.count x⁻¹ ∧ w.prod.b = w.count y - w.count y⁻¹ ∧
    w.length = w.count x + w.count x⁻¹ + w.count y + w.count y⁻¹ := by
  induction w using List.reverseRecOn with
  | nil => simp
  | append_singleton w g ih =>
    obtain ⟨h1, h2, h3⟩ := ih fun u hu => hw u (by simp [hu])
    have hg : g ∈ letters := hw g (by simp)
    rw [List.prod_append, List.prod_singleton]
    rcases hg with rfl | rfl | rfl | rfl
    · rw [mul_x]
      simp [List.count_append, ne₁, ne₂, ne₃, h1, h2, h3]
      constructor <;> ring
    · rw [mul_x_inv]
      simp [List.count_append, ne₁.symm, ne₄, ne₅, h1, h2, h3]
      constructor <;> ring
    · rw [mul_y]
      simp [List.count_append, ne₂.symm, ne₄.symm, ne₆, h1, h2, h3]
      constructor <;> ring
    · rw [mul_y_inv]
      simp [List.count_append, ne₃.symm, ne₇, ne₆.symm, h1, h2, h3]
      constructor <;> ring

/-! ### Step 2: the lower bound -/

/-- The value of `a` after the first `i` factors. -/
def height (w : List H) (i : ℕ) : ℤ := (w.take i).prod.a

/-- If all heights lie between `lo` and `hi`, each `y` adds at most `hi` and each `y⁻¹` at most
`-lo` to `c`. -/
lemma c_le (lo hi : ℤ) (w : List H) (hw : ∀ u ∈ w, u ∈ letters)
    (hh : ∀ i ≤ w.length, lo ≤ height w i ∧ height w i ≤ hi) :
    w.prod.c ≤ w.count y * hi + w.count y⁻¹ * (-lo) := by
  induction w using List.reverseRecOn with
  | nil => simp
  | append_singleton w g ih =>
    have ih := ih (fun u hu => hw u (by simp [hu])) fun i hi' => by
      have := hh i (by simp; omega)
      rwa [height, List.take_append_of_le_length hi'] at this
    obtain ⟨hl, hu⟩ := hh w.length (by simp)
    rw [height, List.take_left] at hl hu
    have hg : g ∈ letters := hw g (by simp)
    rw [List.prod_append, List.prod_singleton]
    rcases hg with rfl | rfl | rfl | rfl
    · rw [mul_x]
      simpa [List.count_append, ne₂, ne₃] using ih
    · rw [mul_x_inv]
      simpa [List.count_append, ne₄, ne₅] using ih
    · rw [mul_y]
      simp [List.count_append, ne₆]
      linarith
    · rw [mul_y_inv]
      simp [List.count_append, ne₆.symm]
      linarith

/-- From the moment `i` to a later moment `j` the height grows at most by the number of factors
`x`, and falls at most by the number of factors `x⁻¹`. -/
lemma height_sub (w : List H) (hw : ∀ u ∈ w, u ∈ letters) {i j : ℕ} (hij : i ≤ j) :
    height w j - height w i ≤ w.count x ∧ height w i - height w j ≤ w.count x⁻¹ := by
  have e : w.take j = w.take i ++ (w.take j).drop i := by
    conv_lhs => rw [← List.take_append_drop i (w.take j)]
    rw [List.take_take, min_eq_left hij]
  have hs : ((w.take j).drop i).Sublist w := (List.drop_sublist _ _).trans (List.take_sublist _ _)
  have h := (counts _ fun u hu => hw u (hs.subset hu)).1
  have h1 := hs.count_le x
  have h2 := hs.count_le x⁻¹
  have e' : height w j = height w i + ((w.take j).drop i).prod.a := by
    unfold height
    conv_lhs => rw [e, List.prod_append]
    rfl
  constructor <;> omega

/-- `2√m ≤ n` says `4m ≤ n²`. -/
lemma two_sqrt_le (m n : ℕ) : 2 * √(m : ℝ) ≤ n ↔ 4 * m ≤ n ^ 2 := by
  have h0 : 2 * √(m : ℝ) = √((4 * m : ℕ) : ℝ) := by
    push_cast
    rw [Real.sqrt_mul (by norm_num), show (4 : ℝ) = 2 ^ 2 by norm_num,
      Real.sqrt_sq (by norm_num)]
  rw [h0, Real.sqrt_le_left (Nat.cast_nonneg n)]
  exact_mod_cast Iff.rfl

lemma lower (m : ℕ) (w : List H) (hw : ∀ u ∈ w, u ∈ letters) (hp : w.prod = z ^ m) :
    2 * ⌈2 * √(m : ℝ)⌉₊ ≤ w.length := by
  rw [z_pow] at hp
  obtain ⟨h1, h2, h3⟩ := counts w hw
  rw [hp] at h1 h2
  -- as many `x` as `x⁻¹`, as many `y` as `y⁻¹`
  obtain ⟨p, hpx⟩ : ∃ p, w.count x = p := ⟨_, rfl⟩
  obtain ⟨q, hqy⟩ : ∃ q, w.count y = q := ⟨_, rfl⟩
  have hpx' : w.count x⁻¹ = p := by simp only at h1; omega
  have hqy' : w.count y⁻¹ = q := by simp only at h2; omega
  -- the smallest and the largest height
  have hne : (Finset.range (w.length + 1)).Nonempty := ⟨0, by simp⟩
  obtain ⟨i₀, -, h₀⟩ := Finset.exists_min_image _ (height w) hne
  obtain ⟨i₁, -, h₁⟩ := Finset.exists_max_image _ (height w) hne
  have hrange : height w i₁ - height w i₀ ≤ p := by
    rcases le_total i₀ i₁ with h | h
    · have := (height_sub w hw h).1; rwa [hpx] at this
    · have := (height_sub w hw h).2; rwa [hpx'] at this
  have hc := c_le (height w i₀) (height w i₁) w hw fun i hi =>
    ⟨h₀ i (by simp; omega), h₁ i (by simp; omega)⟩
  rw [hp, hqy, hqy'] at hc
  have hm : (m : ℤ) ≤ q * (height w i₁ - height w i₀) := by simp only at hc; linarith
  have hm' : (m : ℤ) ≤ p * q :=
    hm.trans (by rw [mul_comm (p : ℤ)]; exact mul_le_mul_of_nonneg_left hrange (by positivity))
  have h4 : 4 * m ≤ (p + q) ^ 2 := by
    zify
    nlinarith [sq_nonneg ((p : ℤ) - q)]
  have : ⌈2 * √(m : ℝ)⌉₊ ≤ p + q := Nat.ceil_le.2 ((two_sqrt_le m (p + q)).2 h4)
  omega

/-! ### Step 3: a word of this length -/

/-- `q` whole numbers `0 ≤ h₁ ≤ … ≤ h_q ≤ p` with the sum `m`. -/
lemma exists_heights (p q m : ℕ) (hm : m ≤ p * q) : ∃ h : List ℕ,
    h.Pairwise (· ≤ ·) ∧ (∀ i ∈ h, i ≤ p) ∧ h.length = q ∧ h.sum = m := by
  rcases hm.eq_or_lt with rfl | hlt
  · exact ⟨List.replicate q p, by simp [List.pairwise_replicate],
      fun i hi => (List.eq_of_mem_replicate hi).le, by simp, by simp [mul_comm]⟩
  · have hp : 0 < p := Nat.pos_of_ne_zero (by rintro rfl; simp at hlt)
    have hk : m / p < q := Nat.div_lt_of_lt_mul hlt
    have hr : m % p ≤ p := (Nat.mod_lt m hp).le
    refine ⟨List.replicate (q - m / p - 1) 0 ++ (m % p) :: List.replicate (m / p) p,
      ?_, ?_, ?_, ?_⟩
    · rw [List.pairwise_append, List.pairwise_cons]
      refine ⟨by simp [List.pairwise_replicate], ⟨fun i hi => ?_, by
        simp [List.pairwise_replicate]⟩, fun i hi j _ => ?_⟩
      · rw [List.eq_of_mem_replicate hi]; exact hr
      · rw [List.eq_of_mem_replicate hi]; exact Nat.zero_le _
    · intro i hi
      simp only [List.mem_append, List.mem_cons, List.mem_replicate] at hi
      rcases hi with h | h | h
      · omega
      · omega
      · omega
    · simp; omega
    · simp [Nat.mod_add_div' m p]

/-- The way from the height `a` to the height `p`, with a factor `y` at each height of the list. -/
def up (p : ℕ) : ℕ → List ℕ → List H
  | a, [] => List.replicate (p - a) x
  | a, h :: t => List.replicate (h - a) x ++ y :: up p h t

lemma x_pow (n : ℕ) : x ^ n = ⟨n, 0, 0⟩ := by
  induction n with
  | zero => rfl
  | succ n ih => rw [pow_succ, ih]; ext <;> simp [x]

lemma up_spec (p : ℕ) (h : List ℕ) : ∀ a ≤ p, h.Pairwise (· ≤ ·) → (∀ i ∈ h, a ≤ i ∧ i ≤ p) →
    (∀ u ∈ up p a h, u = x ∨ u = y) ∧ (up p a h).length = (p - a) + h.length ∧
    (⟨a, 0, 0⟩ : H) * (up p a h).prod = ⟨p, h.length, h.sum⟩ := by
  induction h with
  | nil =>
    intro a ha _ _
    refine ⟨fun u hu => Or.inl (List.eq_of_mem_replicate hu), by simp [up], ?_⟩
    rw [up, List.prod_replicate, x_pow]
    ext <;> simp [ha]
  | cons i t ih =>
    intro a ha hs hb
    rw [List.pairwise_cons] at hs
    obtain ⟨hai, hip⟩ := hb i (by simp)
    obtain ⟨h1, h2, h3⟩ := ih i hip hs.2 fun j hj => ⟨hs.1 j hj, (hb j (by simp [hj])).2⟩
    refine ⟨fun u hu => ?_, ?_, ?_⟩
    · simp only [up, List.mem_append, List.mem_cons] at hu
      rcases hu with hu | hu | hu
      · exact Or.inl (List.eq_of_mem_replicate hu)
      · exact Or.inr hu
      · exact h1 u hu
    · simp [up, h2]; omega
    · have ea := congrArg H.a h3
      have eb := congrArg H.b h3
      have ec := congrArg H.c h3
      simp at ea eb ec
      rw [up, List.prod_append, List.prod_cons, List.prod_replicate, x_pow]
      ext
      · simp [y, hai]; linarith
      · simp [y, eb]; ring
      · simp [y, hai, eb] at *; linarith

lemma y_inv_pow (n : ℕ) : y⁻¹ ^ n = ⟨0, -n, 0⟩ := by
  induction n with
  | zero => rfl
  | succ n ih => rw [pow_succ, ih]; ext <;> simp [y]; ring

lemma x_inv_pow (n : ℕ) : x⁻¹ ^ n = ⟨-n, 0, 0⟩ := by
  induction n with
  | zero => rfl
  | succ n ih => rw [pow_succ, ih]; ext <;> simp [x]; ring

lemma upper (m : ℕ) : 2 * ⌈2 * √(m : ℝ)⌉₊ ∈ lengths letters (z ^ m) := by
  obtain ⟨s, hs⟩ : ∃ s, ⌈2 * √(m : ℝ)⌉₊ = s := ⟨_, rfl⟩
  have h4 : 4 * m ≤ s ^ 2 := (two_sqrt_le m s).1 (hs ▸ Nat.le_ceil _)
  -- `p = ⌊s/2⌋`, `q = ⌈s/2⌉` and `pq = ⌊s²/4⌋ ≥ m`
  have hpq : s / 2 * ((s + 1) / 2) = s ^ 2 / 4 := by
    rcases Nat.even_or_odd' s with ⟨k, rfl | rfl⟩
    · rw [show 2 * k / 2 = k by omega, show (2 * k + 1) / 2 = k by omega,
        show (2 * k) ^ 2 = 4 * (k * k) by ring]; omega
    · rw [show (2 * k + 1) / 2 = k by omega, show (2 * k + 1 + 1) / 2 = k + 1 by omega,
        show (2 * k + 1) ^ 2 = 4 * (k * (k + 1)) + 1 by ring]; omega
  have hsum : s / 2 + (s + 1) / 2 = s := by omega
  have hm : m ≤ s / 2 * ((s + 1) / 2) := by rw [hpq]; omega
  rw [hs]
  generalize s / 2 = p at *
  generalize (s + 1) / 2 = q at *
  obtain ⟨h, h1, h2, h3, h4⟩ := exists_heights p q m hm
  obtain ⟨u1, u2, u3⟩ := up_spec p h 0 (Nat.zero_le _) h1 fun i hi => ⟨Nat.zero_le _, h2 i hi⟩
  refine ⟨up p 0 h ++ List.replicate p x⁻¹ ++ List.replicate q y⁻¹, fun u hu => ?_, ?_, ?_⟩
  · simp only [List.mem_append] at hu
    rcases hu with (hu | hu) | hu
    · rcases u1 u hu with rfl | rfl <;> simp [letters]
    · rw [List.eq_of_mem_replicate hu]; simp [letters]
    · rw [List.eq_of_mem_replicate hu]; simp [letters]
  · have u3' : (up p 0 h).prod = ⟨p, q, m⟩ := by
      rw [← h3, ← h4, ← u3]; ext <;> simp
    rw [List.prod_append, List.prod_append, u3', List.prod_replicate, List.prod_replicate,
      x_inv_pow, y_inv_pow, z_pow]
    ext <;> simp
  · simp [u2, h3]; omega

/-! ### The theorem -/

lemma ceil_eq (m s : ℕ) (h : m = s ^ 2) : ⌈2 * √(m : ℝ)⌉₊ = 2 * s := by
  have : 2 * √(m : ℝ) = ((2 * s : ℕ) : ℝ) := by
    rw [h]; push_cast; rw [Real.sqrt_sq (Nat.cast_nonneg s)]
  rw [this, Nat.ceil_natCast]

/-- In the powers of `z` alone, `z ^ m` needs `m` factors. -/
lemma alone (m : ℕ) : IsLeast (lengths {z, z⁻¹} (z ^ m)) m := by
  refine ⟨⟨List.replicate m z, fun u hu => ?_, by simp, by simp⟩, ?_⟩
  · rw [List.eq_of_mem_replicate hu]; simp
  · rintro n ⟨w, hw, hp, rfl⟩
    have key : ∀ w : List H, (∀ u ∈ w, u ∈ ({z, z⁻¹} : Set H)) →
        w.prod.b = 0 ∧ w.prod.c ≤ w.length := by
      intro w
      induction w with
      | nil => simp
      | cons g w ih =>
        intro hw
        obtain ⟨h1, h2⟩ := ih fun u hu => hw u (by simp [hu])
        rcases hw g (by simp) with rfl | rfl
        · simp [z, h1]; linarith
        · simp [z, h1]; linarith
    have := (key w hw).2
    rw [hp, z_pow] at this
    simpa using this

/-- **Certifies `grp.quiet.area.proof`.** For `m ≥ 1` the smallest number of factors from
`{x, x⁻¹, y, y⁻¹}` with the product `z ^ m` is `2⌈2√m⌉`. Then the examples: `z = xyx⁻¹y⁻¹` needs
`4` factors, `z ^ 10000` needs `400`, but `10000` with factors `z` and `z⁻¹` alone, and `40000`
factors arise if each `z` is written with four. -/
theorem area :
    (∀ m : ℕ, 1 ≤ m → IsLeast (lengths letters (z ^ m)) (2 * ⌈2 * √(m : ℝ)⌉₊)) ∧
    (z = x * y * x⁻¹ * y⁻¹ ∧ IsLeast (lengths letters z) 4) ∧
    IsLeast (lengths letters (z ^ 10000)) 400 ∧
    IsLeast (lengths {z, z⁻¹} (z ^ 10000)) 10000 ∧
    ((List.replicate 10000 [x, y, x⁻¹, y⁻¹]).flatten.prod = z ^ 10000 ∧
      (List.replicate 10000 [x, y, x⁻¹, y⁻¹]).flatten.length = 40000) := by
  have main : ∀ m : ℕ, 1 ≤ m → IsLeast (lengths letters (z ^ m)) (2 * ⌈2 * √(m : ℝ)⌉₊) :=
    fun m _ => ⟨upper m, by rintro n ⟨w, hw, hp, rfl⟩; exact lower m w hw hp⟩
  have hz : z = x * y * x⁻¹ * y⁻¹ := by decide
  refine ⟨main, ⟨hz, ?_⟩, ?_, alone 10000, ?_, ?_⟩
  · have := main 1 le_rfl
    rwa [ceil_eq 1 1 (by norm_num), pow_one] at this
  · have := main 10000 (by norm_num)
    rwa [ceil_eq 10000 100 (by norm_num)] at this
  · have h4 : [x, y, x⁻¹, y⁻¹].prod = z := by decide
    rw [List.prod_flatten, List.map_replicate, List.prod_replicate, h4]
  · rw [List.length_flatten, List.map_replicate, List.sum_replicate]; rfl

/-! ### When one more costs more -/

/-- The smallest number of factors `x^{±1}, y^{±1}` with the product `z ^ m`. -/
noncomputable def ell (m : ℕ) : ℕ := sInf (lengths letters (z ^ m))

lemma ell_eq (m : ℕ) (hm : 1 ≤ m) : ell m = 2 * ⌈2 * √(m : ℝ)⌉₊ := (area.1 m hm).csInf_eq

/-- Step 1: `4m ≤ s² < 4m + 4` says that `s` lies between the two square roots. -/
lemma between (m s : ℕ) : (2 * √(m : ℝ) ≤ s ∧ (s : ℝ) < 2 * √((m + 1 : ℕ) : ℝ)) ↔
    4 * m ≤ s ^ 2 ∧ s ^ 2 < 4 * m + 4 := by
  rw [two_sqrt_le, ← not_le, two_sqrt_le, not_le, mul_add, mul_one]

lemma ceil_lt_iff (m : ℕ) : ⌈2 * √(m : ℝ)⌉₊ < ⌈2 * √((m + 1 : ℕ) : ℝ)⌉₊ ↔
    ∃ s : ℕ, 4 * m ≤ s ^ 2 ∧ s ^ 2 < 4 * m + 4 := by
  constructor
  · intro h
    exact ⟨⌈2 * √(m : ℝ)⌉₊, (between m _).1 ⟨Nat.le_ceil _, Nat.lt_ceil.1 h⟩⟩
  · rintro ⟨s, hs⟩
    obtain ⟨h1, h2⟩ := (between m s).2 hs
    exact (Nat.ceil_le.2 h1).trans_lt (Nat.lt_ceil.2 h2)

/-- Step 2: a square in the interval is `4m` or `4m + 1`. -/
lemma square_cases (m s : ℕ) (h : 4 * m ≤ s ^ 2 ∧ s ^ 2 < 4 * m + 4) :
    (∃ k, s = 2 * k ∧ s ^ 2 = 4 * m ∧ m = k ^ 2) ∨
    (∃ k, s = 2 * k + 1 ∧ s ^ 2 = 4 * m + 1 ∧ m = k * (k + 1)) := by
  rcases Nat.even_or_odd' s with ⟨k, rfl | rfl⟩
  · have e : (2 * k) ^ 2 = 4 * k ^ 2 := by ring
    exact Or.inl ⟨k, rfl, by omega, by omega⟩
  · have e : (2 * k + 1) ^ 2 = 4 * (k * (k + 1)) + 1 := by ring
    exact Or.inr ⟨k, rfl, by omega, by omega⟩

/-- **Certifies `x.grp.quiet.dearer.solution`.** For `m ≥ 1`, `ℓ(m + 1) > ℓ(m)` holds exactly for
`m = k²` and `m = k(k + 1)` with `k ≥ 1`, and then `ℓ(m + 1) = ℓ(m) + 2`. -/
theorem dearer (m : ℕ) (hm : 1 ≤ m) :
    (ell m < ell (m + 1) ↔ ∃ k : ℕ, 1 ≤ k ∧ (m = k ^ 2 ∨ m = k * (k + 1))) ∧
    (ell m < ell (m + 1) → ell (m + 1) = ell m + 2) := by
  rw [ell_eq m hm, ell_eq (m + 1) (by omega)]
  have step1 : 2 * ⌈2 * √(m : ℝ)⌉₊ < 2 * ⌈2 * √((m + 1 : ℕ) : ℝ)⌉₊ ↔
      ∃ s : ℕ, 4 * m ≤ s ^ 2 ∧ s ^ 2 < 4 * m + 4 := by
    rw [← ceil_lt_iff]; omega
  refine ⟨step1.trans ⟨?_, ?_⟩, fun hlt => ?_⟩
  · rintro ⟨s, hs⟩
    rcases square_cases m s hs with ⟨k, -, -, hk⟩ | ⟨k, -, -, hk⟩
    · exact ⟨k, Nat.pos_of_ne_zero (by rintro rfl; simp at hk; omega), Or.inl hk⟩
    · exact ⟨k, Nat.pos_of_ne_zero (by rintro rfl; simp at hk; omega), Or.inr hk⟩
  · rintro ⟨k, -, rfl | rfl⟩
    · exact ⟨2 * k, by ring_nf; omega⟩
    · exact ⟨2 * k + 1, by ring_nf; omega⟩
  · -- Step 3: two numbers in the interval would be squares that differ by at most `1`
    have hlt' : ⌈2 * √(m : ℝ)⌉₊ < ⌈2 * √((m + 1 : ℕ) : ℝ)⌉₊ := by omega
    suffices h : ¬ ⌈2 * √(m : ℝ)⌉₊ + 1 < ⌈2 * √((m + 1 : ℕ) : ℝ)⌉₊ by omega
    intro h
    have hs := (between m _).1 ⟨Nat.le_ceil _, Nat.lt_ceil.1 hlt'⟩
    have ht := (between m (⌈2 * √(m : ℝ)⌉₊ + 1)).1
      ⟨(Nat.le_ceil _).trans (by push_cast; linarith), Nat.lt_ceil.1 h⟩
    generalize ⌈2 * √(m : ℝ)⌉₊ = s at hs ht
    have hpos : 1 ≤ s := Nat.pos_of_ne_zero (by rintro rfl; simp at hs; omega)
    have hdiff : s ^ 2 + 3 ≤ (s + 1) ^ 2 := by nlinarith
    rcases square_cases m s hs with ⟨_, -, e, -⟩ | ⟨_, -, e, -⟩ <;>
      rcases square_cases m (s + 1) ht with ⟨_, -, e', -⟩ | ⟨_, -, e', -⟩ <;> omega

end Arche.Lessons.Next.N11Quiet.WayToCommutator
