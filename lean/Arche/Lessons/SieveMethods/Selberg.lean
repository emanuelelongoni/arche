import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Arche.Lessons.SieveMethods.Legendre

namespace Arche.Lessons.SieveMethods.Selberg
open Finset
open scoped ArithmeticFunction.Moebius
open Arche.Lessons.SieveMethods.Legendre

/-- The divisors of `P` up to `z`. -/
noncomputable def D (P : ℕ) (z : ℝ) : Finset ℕ := P.divisors.filter fun d => (d:ℝ) ≤ z

/-- The function `h(d) = ∏ p ∣ d, g p / (1 - g p)`. -/
noncomputable def h (g : ℕ → ℝ) (d : ℕ) : ℝ := G (fun p => g p / (1 - g p)) d

noncomputable def H (P : ℕ) (z : ℝ) (g : ℕ → ℝ) : ℝ := ∑ d ∈ D P z, h g d

/-- The quadratic form in the coefficients `l`. -/
noncomputable def Q (P : ℕ) (z : ℝ) (g l : ℕ → ℝ) : ℝ :=
  ∑ a ∈ D P z, ∑ b ∈ D P z, l a * l b * G g (a.lcm b)

variable {P : ℕ} {z : ℝ} {g : ℕ → ℝ}

lemma mem_D {d : ℕ} : d ∈ D P z ↔ (d ∣ P ∧ P ≠ 0) ∧ (d:ℝ) ≤ z := by
  rw [D, mem_filter, Nat.mem_divisors]

lemma one_mem (hP : Squarefree P) (hz : 1 ≤ z) : 1 ∈ D P z :=
  mem_D.mpr ⟨⟨one_dvd _, hP.ne_zero⟩, by simpa using hz⟩

lemma down {d k : ℕ} (hk : k ∈ D P z) (hd : d ∣ k) : d ∈ D P z := by
  obtain ⟨⟨h1, h2⟩, h3⟩ := mem_D.mp hk
  have hk0 : 0 < k := Nat.pos_of_ne_zero fun h => h2 (Nat.eq_zero_of_zero_dvd (h ▸ h1))
  exact mem_D.mpr ⟨⟨hd.trans h1, h2⟩, le_trans (by exact_mod_cast Nat.le_of_dvd hk0 hd) h3⟩

lemma sqfree (hP : Squarefree P) {d : ℕ} (hd : d ∈ D P z) : Squarefree d :=
  hP.squarefree_of_dvd (mem_D.mp hd).1.1

lemma G_mul (f : ℕ → ℝ) {a b : ℕ} (hab : a.Coprime b) : G f (a*b) = G f a * G f b := by
  rw [G, hab.primeFactors_mul, prod_union hab.disjoint_primeFactors]; rfl

lemma G_pos (hP : Squarefree P) {f : ℕ → ℝ} (hf : ∀ p ∈ P.primeFactors, 0 < f p) {d : ℕ}
    (hd : d ∣ P) : 0 < G f d :=
  prod_pos fun p hp => hf p (Nat.primeFactors_mono hd hP.ne_zero hp)

lemma h_pos (hP : Squarefree P) (hg : ∀ p ∈ P.primeFactors, 0 < g p ∧ g p < 1) {d : ℕ}
    (hd : d ∣ P) : 0 < h g d :=
  G_pos hP (fun p hp => div_pos (hg p hp).1 (sub_pos.mpr (hg p hp).2)) hd

/-- Step 1. The square of the sum of the coefficients over the common divisors is at least 0,
and 1 for `n` coprime to `P`. -/
theorem square (s : Finset ℕ) (w : ℕ → ℝ) (hw : ∀ n ∈ s, 0 ≤ w n) (hP : Squarefree P)
    (hz : 1 ≤ z) (X : ℝ) (r : ℕ → ℝ) (hA : ∀ d, d ∣ P → A s w d = X * G g d + r d)
    (l : ℕ → ℝ) (hl : l 1 = 1) :
    S s w P ≤ X * Q P z g l + ∑ a ∈ D P z, ∑ b ∈ D P z, |l a * l b * r (a.lcm b)| := by
  have h1 : S s w P ≤ ∑ n ∈ s, w n * (∑ d ∈ D P z with d ∣ n, l d) ^ 2 := by
    rw [S, sum_filter]
    refine sum_le_sum fun n hn => ?_
    split_ifs with hc
    · have : (D P z).filter (· ∣ n) = {1} := by
        ext d
        rw [mem_filter, mem_singleton]
        constructor
        · rintro ⟨h1, h2⟩
          exact Nat.eq_one_of_dvd_coprimes hc h2 (mem_D.mp h1).1.1
        · rintro rfl; exact ⟨one_mem hP hz, one_dvd _⟩
      rw [this, sum_singleton, hl]; simp
    · exact mul_nonneg (hw n hn) (sq_nonneg _)
  have h2 : ∑ n ∈ s, w n * (∑ d ∈ D P z with d ∣ n, l d) ^ 2 =
      ∑ a ∈ D P z, ∑ b ∈ D P z, l a * l b * A s w (a.lcm b) := by
    have h3 (n : ℕ) : w n * (∑ d ∈ D P z with d ∣ n, l d) ^ 2 =
        ∑ a ∈ D P z, ∑ b ∈ D P z, if a.lcm b ∣ n then l a * l b * w n else 0 := by
      rw [sum_filter, sq, sum_mul_sum, mul_sum]
      refine sum_congr rfl fun a _ => ?_
      rw [mul_sum]
      refine sum_congr rfl fun b _ => ?_
      simp only [Nat.lcm_dvd_iff]
      by_cases ha : a ∣ n <;> by_cases hb : b ∣ n <;> simp [ha, hb]
      ring
    rw [sum_congr rfl fun n _ => h3 n, sum_comm]
    refine sum_congr rfl fun a _ => ?_
    rw [sum_comm]
    refine sum_congr rfl fun b _ => ?_
    rw [A, mul_sum, sum_filter]
  rw [h2] at h1
  refine h1.trans ?_
  rw [Q, mul_sum, ← sum_add_distrib]
  refine sum_le_sum fun a ha => ?_
  rw [mul_sum, ← sum_add_distrib]
  refine sum_le_sum fun b hb => ?_
  rw [hA _ (Nat.lcm_dvd (mem_D.mp ha).1.1 (mem_D.mp hb).1.1)]
  have := le_abs_self (l a * l b * r (a.lcm b))
  linarith

/-- The coordinates `y k` of step 2. -/
noncomputable def y (P : ℕ) (z : ℝ) (g l : ℕ → ℝ) (k : ℕ) : ℝ :=
  ∑ d ∈ D P z with k ∣ d, l d * G g d

/-- `1 / g m` is the sum of `1 / h k` over the divisors of `m`. -/
lemma inv_g (hP : Squarefree P) (hg : ∀ p ∈ P.primeFactors, 0 < g p ∧ g p < 1) {m : ℕ}
    (hm : m ∣ P) : (G g m)⁻¹ = ∑ k ∈ m.divisors, (h g k)⁻¹ := by
  have hms := hP.squarefree_of_dvd hm
  simp only [h, G, ← prod_inv_distrib]
  rw [sum_divisors hms (fun t => ∏ p ∈ t, (g p / (1 - g p))⁻¹), ← prod_one_add]
  refine prod_congr rfl fun p hp => ?_
  have := (hg p (Nat.primeFactors_mono hm hP.ne_zero hp)).1
  field_simp
  ring

/-- `h d / g d` is the sum of `h k` over the divisors of `d`. -/
lemma h_div_g (hP : Squarefree P) (hg : ∀ p ∈ P.primeFactors, 0 < g p ∧ g p < 1) {d : ℕ}
    (hd : d ∣ P) : h g d / G g d = ∑ k ∈ d.divisors, h g k := by
  have hds := hP.squarefree_of_dvd hd
  simp only [h, G, ← prod_div_distrib]
  rw [sum_divisors hds (fun t => ∏ p ∈ t, (g p / (1 - g p))), ← prod_one_add]
  refine prod_congr rfl fun p hp => ?_
  obtain ⟨h1, h2⟩ := hg p (Nat.primeFactors_mono hd hP.ne_zero hp)
  have : 1 - g p ≠ 0 := by linarith
  field_simp
  ring

lemma primeFactors_lcm {a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0) :
    (a.lcm b).primeFactors = a.primeFactors ∪ b.primeFactors := by
  ext p
  simp only [mem_union, Nat.mem_primeFactors]
  constructor
  · rintro ⟨h1, h2, -⟩
    rcases (Nat.Prime.dvd_mul h1).mp (h2.trans (Nat.lcm_dvd_mul a b)) with h | h
    exacts [Or.inl ⟨h1, h, ha⟩, Or.inr ⟨h1, h, hb⟩]
  · rintro (⟨h1, h2, -⟩ | ⟨h1, h2, -⟩)
    exacts [⟨h1, h2.trans (Nat.dvd_lcm_left a b), Nat.lcm_ne_zero ha hb⟩,
      ⟨h1, h2.trans (Nat.dvd_lcm_right a b), Nat.lcm_ne_zero ha hb⟩]

lemma g_lcm (hP : Squarefree P) (hg : ∀ p ∈ P.primeFactors, 0 < g p ∧ g p < 1) {a b : ℕ}
    (ha : a ∣ P) (hb : b ∣ P) : G g (a.lcm b) = G g a * G g b * (G g (a.gcd b))⁻¹ := by
  have ha0 := (hP.squarefree_of_dvd ha).ne_zero
  have hb0 := (hP.squarefree_of_dvd hb).ne_zero
  have hc : G g (a.gcd b) ≠ 0 :=
    (G_pos hP (fun p hp => (hg p hp).1) ((Nat.gcd_dvd_left a b).trans ha)).ne'
  rw [eq_mul_inv_iff_mul_eq₀ hc]
  simp only [G]
  rw [primeFactors_lcm ha0 hb0, Nat.primeFactors_gcd ha0 hb0, prod_union_inter]

/-- Step 2. In the coordinates `y` the quadratic form is a sum of squares. -/
theorem diagonal (hP : Squarefree P) (hg : ∀ p ∈ P.primeFactors, 0 < g p ∧ g p < 1)
    (l : ℕ → ℝ) : Q P z g l = ∑ k ∈ D P z, y P z g l k ^ 2 / h g k := by
  have h1 : ∀ a ∈ D P z, ∀ b ∈ D P z, l a * l b * G g (a.lcm b) =
      ∑ k ∈ D P z, (if k ∣ a then l a * G g a else 0) * (if k ∣ b then l b * G g b else 0) *
        (h g k)⁻¹ := by
    intro a ha b hb
    have hf : (a.gcd b).divisors = (D P z).filter fun k => k ∣ a ∧ k ∣ b := by
      ext k
      rw [Nat.mem_divisors, mem_filter, Nat.dvd_gcd_iff]
      constructor
      · rintro ⟨h, _⟩; exact ⟨down ha h.1, h⟩
      · rintro ⟨_, h⟩
        exact ⟨h, Nat.gcd_ne_zero_left (sqfree hP ha).ne_zero⟩
    rw [g_lcm hP hg (mem_D.mp ha).1.1 (mem_D.mp hb).1.1,
      inv_g hP hg ((Nat.gcd_dvd_left a b).trans (mem_D.mp ha).1.1), hf, sum_filter, mul_sum, mul_sum]
    refine sum_congr rfl fun k _ => ?_
    by_cases ka : k ∣ a <;> by_cases kb : k ∣ b <;> simp [ka, kb]
    ring
  rw [Q, sum_congr rfl fun a ha => sum_congr rfl fun b hb => h1 a ha b hb,
    sum_congr rfl fun a _ => sum_comm, sum_comm]
  refine sum_congr rfl fun k _ => ?_
  rw [y, sum_filter, sq, sum_mul_sum, sum_div]
  refine sum_congr rfl fun a _ => ?_
  rw [sum_div]
  exact sum_congr rfl fun b _ => rfl

lemma detect_self {m : ℕ} (hm : m ≠ 0) :
    ∑ d ∈ m.divisors, (μ d : ℝ) = if m = 1 then 1 else 0 := by
  have h := detect hm m
  rw [filter_true_of_mem fun k hk => Nat.dvd_of_mem_divisors hk] at h
  simpa only [Nat.coprime_self] using h

/-- Step 2. The condition on the coordinates. -/
theorem condition (hP : Squarefree P) (hz : 1 ≤ z) (l : ℕ → ℝ) :
    ∑ k ∈ D P z, (μ k : ℝ) * y P z g l k = l 1 := by
  have h1 : ∀ k ∈ D P z, (μ k : ℝ) * y P z g l k =
      ∑ d ∈ D P z, if k ∣ d then (μ k : ℝ) * (l d * G g d) else 0 := by
    intro k _; rw [y, mul_sum, sum_filter]
  rw [sum_congr rfl h1, sum_comm]
  have h2 : ∀ d ∈ D P z, (∑ k ∈ D P z, if k ∣ d then (μ k : ℝ) * (l d * G g d) else 0) =
      if d = 1 then l 1 else 0 := by
    intro d hd
    have hf : (D P z).filter (· ∣ d) = d.divisors := by
      ext k; rw [mem_filter, Nat.mem_divisors]
      exact ⟨fun h => ⟨h.2, (sqfree hP hd).ne_zero⟩, fun h => ⟨down hd h.1, h.1⟩⟩
    rw [← sum_filter, hf, ← sum_mul]
    rw [detect_self (sqfree hP hd).ne_zero]
    split_ifs with h
    · subst h; simp [G]
    · simp
  rw [sum_congr rfl h2, sum_ite_eq' (D P z) 1, ite_eq_left (one_mem hP hz)]

/-- The sum of `μ (k / d)` over the numbers `d` between `j` and `k` in the order of divisibility. -/
lemma telescope {j k : ℕ} (hk : k ∈ D P z) (hj : j ∣ k) :
    ∑ d ∈ D P z with (j ∣ d ∧ d ∣ k), (μ (k / d) : ℝ) = if j = k then 1 else 0 := by
  have hk0 : k ≠ 0 := fun h => (mem_D.mp hk).1.2 (Nat.eq_zero_of_zero_dvd (h ▸ (mem_D.mp hk).1.1))
  obtain ⟨m, rfl⟩ := hj
  obtain ⟨hj0, hm0⟩ := mul_ne_zero_iff.mp hk0
  have : (if j = j * m then (1:ℝ) else 0) = if m = 1 then 1 else 0 := by
    congr 1; exact propext ⟨fun h => (Nat.mul_eq_left hj0).mp h.symm, fun h => by rw [h, mul_one]⟩
  rw [this, ← detect_self hm0]
  refine sum_bij' (fun d _ => j * m / d) (fun e _ => j * (m / e)) ?_ ?_ ?_ ?_ ?_
  · intro d hd
    obtain ⟨_, ⟨c, rfl⟩, h2⟩ := mem_filter.mp hd
    have hc : c ∣ m := (Nat.mul_dvd_mul_iff_left (Nat.pos_of_ne_zero hj0)).mp h2
    rw [Nat.mul_div_mul_left _ _ (Nat.pos_of_ne_zero hj0)]
    exact Nat.mem_divisors.mpr ⟨Nat.div_dvd_of_dvd hc, hm0⟩
  · intro e he
    have := Nat.div_dvd_of_dvd (Nat.dvd_of_mem_divisors he)
    have h2 : j * (m / e) ∣ j * m := Nat.mul_dvd_mul_left j this
    exact mem_filter.mpr ⟨down hk h2, Nat.dvd_mul_right _ _, h2⟩
  · intro d hd
    obtain ⟨_, ⟨c, rfl⟩, h2⟩ := mem_filter.mp hd
    have hc : c ∣ m := (Nat.mul_dvd_mul_iff_left (Nat.pos_of_ne_zero hj0)).mp h2
    rw [Nat.mul_div_mul_left _ _ (Nat.pos_of_ne_zero hj0), Nat.div_div_self hc hm0]
  · intro e he
    rw [Nat.mul_div_mul_left _ _ (Nat.pos_of_ne_zero hj0),
      Nat.div_div_self (Nat.dvd_of_mem_divisors he) hm0]
  · exact fun _ _ => rfl

/-- Step 2. The coefficients are recovered from the coordinates. -/
theorem inversion (hP : Squarefree P) (l : ℕ → ℝ) {d : ℕ} (hd : d ∈ D P z) :
    l d * G g d = ∑ k ∈ D P z with d ∣ k, (μ (k / d) : ℝ) * y P z g l k := by
  have hd0 : 0 < d := Nat.pos_of_ne_zero (sqfree hP hd).ne_zero
  have h1 : ∀ k ∈ D P z, (if d ∣ k then (μ (k / d) : ℝ) * y P z g l k else 0) =
      ∑ e ∈ D P z, if d ∣ k ∧ k ∣ e then l e * G g e * (μ (k / d) : ℝ) else 0 := by
    intro k _
    by_cases h : d ∣ k
    · simp only [h, true_and, ite_true, y, sum_filter, mul_sum]
      exact sum_congr rfl fun e _ => by split_ifs <;> ring
    · simp [h]
  have h2 : ∀ m, m ≠ 0 → d * m ∈ D P z →
      ∑ k ∈ D P z with (d ∣ k ∧ k ∣ d * m), (μ (k / d) : ℝ) = ∑ c ∈ m.divisors, (μ c : ℝ) := by
    intro m hm hdm
    refine sum_bij' (fun k _ => k / d) (fun c _ => d * c) ?_ ?_ ?_ ?_ ?_
    · intro k hk
      obtain ⟨_, ⟨c, rfl⟩, h⟩ := mem_filter.mp hk
      rw [Nat.mul_div_cancel_left _ hd0]
      exact Nat.mem_divisors.mpr ⟨(Nat.mul_dvd_mul_iff_left hd0).mp h, hm⟩
    · intro c hc
      have := Nat.mul_dvd_mul_left d (Nat.dvd_of_mem_divisors hc)
      exact mem_filter.mpr ⟨down hdm this, Nat.dvd_mul_right _ _, this⟩
    · exact fun k hk => Nat.mul_div_cancel' (mem_filter.mp hk).2.1
    · exact fun c _ => Nat.mul_div_cancel_left _ hd0
    · exact fun _ _ => rfl
  rw [sum_filter, sum_congr rfl h1, sum_comm]
  simp_rw [← sum_filter, ← mul_sum]
  rw [sum_eq_single_of_mem d hd]
  · have := h2 1 one_ne_zero (by rwa [mul_one])
    rw [mul_one] at this
    rw [this]; simp
  · intro e he hed
    by_cases h : d ∣ e
    · obtain ⟨m, rfl⟩ := h
      have hm : m ≠ 0 := right_ne_zero_of_mul (sqfree hP he).ne_zero
      rw [h2 m hm he, detect_self hm, ite_eq_right fun h => hed (by rw [h, mul_one]), mul_zero]
    · rw [filter_false_of_mem fun k _ hk => h (hk.1.trans hk.2), sum_empty, mul_zero]

/-- Coefficients with prescribed coordinates `v`. -/
noncomputable def coeff (P : ℕ) (z : ℝ) (g v : ℕ → ℝ) (d : ℕ) : ℝ :=
  (∑ k ∈ D P z with d ∣ k, (μ (k / d) : ℝ) * v k) / G g d

/-- Step 2. The coordinates can be chosen freely. -/
theorem free (hP : Squarefree P) (hg : ∀ p ∈ P.primeFactors, 0 < g p ∧ g p < 1)
    (v : ℕ → ℝ) {j : ℕ} (hj : j ∈ D P z) : y P z g (coeff P z g v) j = v j := by
  have h1 : y P z g (coeff P z g v) j =
      ∑ d ∈ D P z with j ∣ d, ∑ k ∈ D P z with d ∣ k, (μ (k / d) : ℝ) * v k := by
    refine sum_congr rfl fun d hd => ?_
    exact div_mul_cancel₀ _
      (G_pos hP (fun p hp => (hg p hp).1) (mem_D.mp (mem_filter.mp hd).1).1.1).ne'
  have h2 : y P z g (coeff P z g v) j =
      ∑ k ∈ D P z, v k * ∑ d ∈ D P z with (j ∣ d ∧ d ∣ k), (μ (k / d) : ℝ) := by
    have h3 : ∀ d ∈ D P z, (if j ∣ d then ∑ k ∈ D P z with d ∣ k, (μ (k / d) : ℝ) * v k else 0) =
        ∑ k ∈ D P z, if j ∣ d ∧ d ∣ k then v k * (μ (k / d) : ℝ) else 0 := by
      intro d _
      by_cases h : j ∣ d
      · simp only [h, true_and, ite_true, sum_filter]
        exact sum_congr rfl fun k _ => by split_ifs <;> ring
      · simp [h]
    rw [h1, sum_filter, sum_congr rfl h3, sum_comm]
    exact sum_congr rfl fun k _ => by rw [mul_sum, sum_filter]
  rw [h2, sum_eq_single_of_mem j hj]
  · rw [telescope hj dvd_rfl, ite_eq_left rfl, mul_one]
  · intro k hk hkj
    by_cases h : j ∣ k
    · rw [telescope hk h, ite_eq_right fun h => hkj h.symm, mul_zero]
    · rw [filter_false_of_mem fun d _ hd => h (hd.1.trans hd.2), sum_empty, mul_zero]

lemma H_pos (hP : Squarefree P) (hg : ∀ p ∈ P.primeFactors, 0 < g p ∧ g p < 1) (hz : 1 ≤ z) :
    0 < H P z g :=
  sum_pos (fun _ hd => h_pos hP hg (mem_D.mp hd).1.1) ⟨1, one_mem hP hz⟩

/-- The choice of step 3. -/
noncomputable def best (P : ℕ) (z : ℝ) (g : ℕ → ℝ) : ℕ → ℝ :=
  coeff P z g fun k => (μ k : ℝ) * h g k / H P z g

lemma mu_sq (hP : Squarefree P) {k : ℕ} (hk : k ∈ D P z) : (μ k : ℝ) ^ 2 = 1 := by
  rw [mu_card (sqfree hP hk), ← pow_mul, mul_comm, pow_mul]; simp

/-- Step 3. The choice satisfies the condition and gives `Q = 1 / H`. -/
theorem least (hP : Squarefree P) (hg : ∀ p ∈ P.primeFactors, 0 < g p ∧ g p < 1) (hz : 1 ≤ z) :
    best P z g 1 = 1 ∧ Q P z g (best P z g) = 1 / H P z g := by
  have hH := (H_pos hP hg hz).ne'
  constructor
  · rw [← condition (g := g) hP hz (best P z g), sum_congr rfl fun k hk => by
      rw [best, free hP hg _ hk, ← mul_div_assoc, ← mul_assoc, ← sq, mu_sq hP hk, one_mul],
      ← sum_div]
    exact div_self hH
  · rw [diagonal hP hg, sum_congr rfl fun k hk => show _ = h g k / H P z g ^ 2 by
      rw [best, free hP hg _ hk, div_pow, mul_pow, mu_sq hP hk, one_mul]
      have := (h_pos hP hg (mem_D.mp hk).1.1).ne'
      field_simp, ← sum_div]
    change H P z g / _ = _
    field_simp

/-- Step 3. No other choice gives a smaller value, by the inequality of Cauchy and Schwarz. -/
theorem optimal (hP : Squarefree P) (hg : ∀ p ∈ P.primeFactors, 0 < g p ∧ g p < 1) (hz : 1 ≤ z)
    (l : ℕ → ℝ) (hl : l 1 = 1) : 1 / H P z g ≤ Q P z g l := by
  rw [div_le_iff₀ (H_pos hP hg hz), diagonal hP hg, H]
  have := sum_sq_le_sum_mul_sum_of_sq_le_mul (D P z) (r := fun k => (μ k : ℝ) * y P z g l k)
    (f := fun k => y P z g l k ^ 2 / h g k) (g := h g)
    (fun k hk => div_nonneg (sq_nonneg _) (h_pos hP hg (mem_D.mp hk).1.1).le)
    (fun k hk => (h_pos hP hg (mem_D.mp hk).1.1).le) (fun k hk => by
      exact le_of_eq (by rw [mul_pow, mu_sq hP hk, one_mul,
        div_mul_cancel₀ _ (h_pos hP hg (mem_D.mp hk).1.1).ne']))
  rwa [condition hP hz, hl, one_pow] at this

/-- Step 4. The numbers `l * m` with `l ∣ d` and `d * m ∈ D` are different elements of `D`. -/
lemma products (hP : Squarefree P) (hg : ∀ p ∈ P.primeFactors, 0 < g p ∧ g p < 1) {d : ℕ}
    (hd : d ∈ D P z) :
    ∑ l ∈ d.divisors, ∑ k ∈ D P z with d ∣ k, h g (l * (k / d)) ≤ H P z g := by
  have hd0 : 0 < d := Nat.pos_of_ne_zero (sqfree hP hd).ne_zero
  have hc : ∀ x ∈ d.divisors ×ˢ (D P z).filter (d ∣ ·), ∃ m, x.2 = d * m ∧ d.Coprime m ∧
      x.1 ∣ d ∧ x.2 ∈ D P z ∧ x.2 / d = m := by
    intro x hx
    obtain ⟨h1, h2⟩ := mem_product.mp hx
    obtain ⟨h3, m, h4⟩ := mem_filter.mp h2
    refine ⟨m, h4, ?_, Nat.dvd_of_mem_divisors h1, h3, by rw [h4, Nat.mul_div_cancel_left _ hd0]⟩
    exact Nat.coprime_of_squarefree_mul (h4 ▸ sqfree hP h3)
  rw [← sum_product', ← sum_image (f := h g) (g := fun x : ℕ × ℕ => x.1 * (x.2 / d))]
  · refine sum_le_sum_of_subset_of_nonneg ?_ fun k hk _ => (h_pos hP hg (mem_D.mp hk).1.1).le
    intro k hk
    obtain ⟨x, hx, rfl⟩ := mem_image.mp hk
    obtain ⟨m, h1, -, h3, h4, h5⟩ := hc x hx
    simp only [h5]
    exact down h4 (h1 ▸ Nat.mul_dvd_mul_right h3 m)
  · intro x hx x' hx' he
    obtain ⟨m, h1, h2, h3, -, h5⟩ := hc x hx
    obtain ⟨m', h1', h2', h3', -, h5'⟩ := hc x' hx'
    simp only [h5, h5'] at he
    have e : x.1 = x'.1 := by
      have a : (x.1 * m).gcd d = x.1 := by
        rw [Nat.Coprime.gcd_mul_right_cancel _ h2.symm, Nat.gcd_eq_left h3]
      have b : (x'.1 * m').gcd d = x'.1 := by
        rw [Nat.Coprime.gcd_mul_right_cancel _ h2'.symm, Nat.gcd_eq_left h3']
      rw [← a, ← b, he]
    have hx0 : 0 < x'.1 := Nat.pos_of_dvd_of_pos h3' hd0
    rw [e] at he
    have := Nat.eq_of_mul_eq_mul_left hx0 he
    exact Prod.ext e (by rw [h1, h1', this])

/-- Step 4. The coefficients are at most 1 in absolute value. -/
theorem small (hP : Squarefree P) (hg : ∀ p ∈ P.primeFactors, 0 < g p ∧ g p < 1) (hz : 1 ≤ z)
    {d : ℕ} (hd : d ∈ D P z) : |best P z g d| ≤ 1 := by
  have hH := H_pos hP hg hz
  have hdP := (mem_D.mp hd).1.1
  have hG := G_pos hP (fun p hp => (hg p hp).1) hdP
  have hd0 : 0 < d := Nat.pos_of_ne_zero (sqfree hP hd).ne_zero
  have hm : ∀ {k}, k ∈ (D P z).filter (d ∣ ·) → ∃ m, k = d * m ∧ d.Coprime m ∧ k / d = m := by
    intro k hk
    obtain ⟨h3, m, h4⟩ := mem_filter.mp hk
    exact ⟨m, h4, Nat.coprime_of_squarefree_mul (h4 ▸ sqfree hP h3),
      by rw [h4, Nat.mul_div_cancel_left _ hd0]⟩
  -- the formula for the coefficient, with `k = d * m`
  have e1 : best P z g d = (μ d : ℝ) * (h g d / G g d) * (1 / H P z g) *
      ∑ k ∈ D P z with d ∣ k, h g (k / d) := by
    rw [best, coeff, div_eq_iff hG.ne', mul_sum, sum_mul]
    refine sum_congr rfl fun k hk => ?_
    obtain ⟨m, rfl, hc, h5⟩ := hm hk
    have hsq := mu_sq hP (down (mem_filter.mp hk).1 (Dvd.intro_left d rfl : m ∣ d * m))
    rw [h5, ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime hc,
      show h g (d*m) = h g d * h g m from G_mul _ hc]
    push_cast
    field_simp
    linear_combination ((μ d : ℝ) * h g d * h g m) * hsq
  have e2 : (h g d / G g d) * ∑ k ∈ D P z with d ∣ k, h g (k / d) ≤ H P z g := by
    refine le_trans (le_of_eq ?_) (products hP hg hd)
    rw [h_div_g hP hg hdP, sum_mul_sum]
    refine sum_congr rfl fun l hl => sum_congr rfl fun k hk => ?_
    obtain ⟨m, rfl, hc, h5⟩ := hm hk
    rw [h5]
    exact (G_mul _ (hc.coprime_dvd_left (Nat.dvd_of_mem_divisors hl))).symm
  have e3 : 0 ≤ (h g d / G g d) * ∑ k ∈ D P z with d ∣ k, h g (k / d) := by
    refine mul_nonneg (div_nonneg (h_pos hP hg hdP).le hG.le) (sum_nonneg fun k hk => ?_)
    obtain ⟨m, rfl, hc, h5⟩ := hm hk
    rw [h5]
    exact (h_pos hP hg ((Dvd.intro_left d rfl).trans
      (mem_D.mp (mem_filter.mp hk).1).1.1)).le
  have e4 : |(μ d : ℝ)| = 1 := by
    have := mu_sq hP hd
    rw [← sq_abs] at this
    exact (pow_eq_one_iff_of_nonneg (abs_nonneg _) two_ne_zero).mp this
  rw [e1, show (μ d : ℝ) * (h g d / G g d) * (1 / H P z g) * ∑ k ∈ D P z with d ∣ k, h g (k / d) =
    (μ d : ℝ) * (((h g d / G g d) * ∑ k ∈ D P z with d ∣ k, h g (k / d)) / H P z g) by ring,
    abs_mul, e4, one_mul, abs_of_nonneg (div_nonneg e3 hH.le), div_le_one hH]
  exact e2

/-- nt.sieves.selberg.proof: Selberg's upper bound. -/
theorem selberg (s : Finset ℕ) (w : ℕ → ℝ) (hw : ∀ n ∈ s, 0 ≤ w n) (P : ℕ) (hP : Squarefree P)
    (g : ℕ → ℝ) (hg : ∀ p ∈ P.primeFactors, 0 < g p ∧ g p < 1) (X : ℝ) (r : ℕ → ℝ)
    (hA : ∀ d, d ∣ P → A s w d = X * G g d + r d) (z : ℝ) (hz : 1 ≤ z) :
    S s w P ≤ X / (∑ d ∈ P.divisors with ((d:ℕ):ℝ) ≤ z, ∏ p ∈ d.primeFactors, g p / (1 - g p)) +
      ∑ a ∈ P.divisors with ((a:ℕ):ℝ) ≤ z, ∑ b ∈ P.divisors with ((b:ℕ):ℝ) ≤ z,
        |r (a.lcm b)| := by
  obtain ⟨h1, h2⟩ := least hP hg hz
  have h3 := square s w hw hP hz X r hA (best P z g) h1
  rw [h2, mul_one_div] at h3
  refine h3.trans (add_le_add_right (sum_le_sum fun a ha => sum_le_sum fun b hb => ?_) _)
  rw [abs_mul, abs_mul]
  refine mul_le_of_le_one_left (abs_nonneg _) ?_
  exact (mul_le_mul (small hP hg hz ha) (small hP hg hz hb) (abs_nonneg _) zero_le_one).trans
    (one_mul 1).le

end Arche.Lessons.SieveMethods.Selberg
