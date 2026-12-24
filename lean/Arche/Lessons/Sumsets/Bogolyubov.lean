import Arche.Lessons.FiniteFourier.Convolution
import Arche.Lessons.FiniteFourier.Energy
import Arche.Lessons.Sumsets.Shared

/-! Bogolyubov's theorem: 2A-2A contains a Bohr set. -/

noncomputable section
open Finset ComplexConjugate
open scoped Classical
namespace Arche.Lessons.Sumsets.Bogolyubov
open FiniteFourier.Convolution (conv inversion products)
variable {G : Type*} [AddCommGroup G] [Fintype G]

/-- The number of the s in S with f(s)=x, as a complex function of x. -/
def cnt {ι : Type*} (S : Finset ι) (f : ι → G) (x : G) : ℂ := #{s ∈ S | f s = x}

/-- The convolution counts sums. -/
lemma conv_cnt {ι κ : Type*} (S : Finset ι) (T : Finset κ) (f : ι → G) (g : κ → G) :
    conv (cnt S f) (cnt T g) = cnt (S ×ˢ T) fun q => f q.1 + g q.2 := by
  ext x
  simp only [conv, cnt, card_filter, sum_product]
  push_cast
  simp_rw [sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun s _ => ?_
  rw [Fintype.sum_eq_single (f s) fun y hy => by simp [hy.symm]]
  simp only [ite_true, one_mul]
  refine sum_congr rfl fun t _ => ?_
  have : g t = -f s + x ↔ f s + g t = x := by
    rw [eq_neg_add_iff_add_eq]
  simp only [this]

lemma ft_cnt {ι : Type*} (S : Finset ι) (f : ι → G) (χ : AddChar G ℂ) :
    FiniteFourier.Convolution.ft (cnt S f) χ = ∑ s ∈ S, conj (χ (f s)) := by
  simp only [FiniteFourier.Convolution.ft, cnt, card_filter]
  push_cast
  simp_rw [sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun s _ => ?_
  rw [Fintype.sum_eq_single (f s) fun y hy => by simp [hy.symm]]
  simp

/-- The coefficient of 1_A, a sum over A. -/
def coef (A : Finset G) (χ : AddChar G ℂ) : ℂ := ∑ x ∈ A, conj (χ x)

/-- r(x), the number of the (a,b,c,d) in A⁴ with a+b-c-d=x. -/
def r (A : Finset G) (x : G) : ℕ :=
  #{q ∈ (A ×ˢ A) ×ˢ (A ×ˢ A) | (q.1.1 + q.1.2) + (-q.2.1 + -q.2.2) = x}

/-- Step 1. The number of representations by the fourth powers of the coefficients. -/
lemma representations (A : Finset G) (x : G) :
    (Fintype.card G : ℝ) * r A x = ∑ χ : AddChar G ℂ, ‖coef A χ‖ ^ 4 * (χ x).re := by
  have e : (fun x => (r A x : ℂ)) =
      conv (conv (cnt A id) (cnt A id)) (conv (cnt A Neg.neg) (cnt A Neg.neg)) := by
    rw [conv_cnt, conv_cnt, conv_cnt]; rfl
  have t (χ : AddChar G ℂ) :
      FiniteFourier.Convolution.ft (fun x => (r A x : ℂ)) χ = ((‖coef A χ‖ ^ 4 : ℝ) : ℂ) := by
    rw [e, (products _ _ χ).1, (products _ _ χ).1, (products _ _ χ).1, ft_cnt, ft_cnt]
    have c : ∑ s ∈ A, conj (χ (-s)) = conj (coef A χ) := by
      simp only [coef, map_sum, AddChar.map_neg_eq_conj]
    rw [c]
    have := Complex.mul_conj' (coef A χ)
    change coef A χ * coef A χ * (conj (coef A χ) * conj (coef A χ)) = _
    calc _ = (coef A χ * conj (coef A χ)) ^ 2 := by ring
      _ = _ := by rw [this]; push_cast; ring
  have inv := inversion (fun x => (r A x : ℂ)) x
  simp_rw [t] at inv
  have := congrArg Complex.re inv
  rw [Complex.re_sum] at this
  simp only [Complex.re_ofReal_mul] at this
  rw [this, ← Complex.ofReal_natCast, ← Complex.ofReal_natCast, Complex.re_ofReal_mul,
    Complex.ofReal_re]

lemma parseval (A : Finset G) :
    ∑ χ : AddChar G ℂ, ‖coef A χ‖ ^ 2 = (Fintype.card G : ℝ) * #A := by
  have h := FiniteFourier.Energy.parseval fun x => if x ∈ A then 1 else 0
  simpa [coef, sum_ite, filter_mem_eq_inter] using h

omit [Fintype G] in
lemma coef_one (A : Finset G) : ‖coef A 1‖ = #A := by simp [coef]

/-- The density of A. -/
def density (A : Finset G) : ℝ := (#A : ℝ) / Fintype.card G

/-- The characters with a large coefficient. -/
def large (A : Finset G) : Finset (AddChar G ℂ) :=
  {χ | √(density A) * #A ≤ ‖coef A χ‖}

lemma density_pos (A : Finset G) (ne : A.Nonempty) : 0 < density A := by
  have : (0 : ℝ) < #A := by exact_mod_cast ne.card_pos
  unfold density; positivity

/-- Step 2. The set of the large coefficients contains 1 and is small. -/
lemma large_card (A : Finset G) (ne : A.Nonempty) :
    1 ∈ large A ∧ (#(large A) : ℝ) ≤ 1 / density A ^ 2 := by
  have pA : (0 : ℝ) < #A := by exact_mod_cast ne.card_pos
  have pG : (0 : ℝ) < Fintype.card G := by positivity
  have pα := density_pos A ne
  have le : density A ≤ 1 := by
    rw [density, div_le_one pG]; exact_mod_cast card_le_univ A
  constructor
  · refine mem_filter.mpr ⟨mem_univ _, ?_⟩
    rw [coef_one]
    exact mul_le_of_le_one_left pA.le (Real.sqrt_le_one.mpr le)
  have h : (#(large A) : ℝ) * (density A * (#A : ℝ) ^ 2) ≤ Fintype.card G * #A := by
    rw [← parseval, ← nsmul_eq_mul, ← sum_const]
    refine le_trans (sum_le_sum fun χ hχ => ?_)
      (sum_le_sum_of_subset_of_nonneg (subset_univ (large A)) fun _ _ _ => by positivity)
    have := pow_le_pow_left₀ (by positivity) (mem_filter.mp hχ).2 2
    rwa [mul_pow, Real.sq_sqrt pα.le] at this
  rw [le_div_iff₀ (by positivity)]
  have e : (#A : ℝ) = density A * Fintype.card G := by
    unfold density; field_simp
  refine le_of_mul_le_mul_right ?_ (mul_pos pG pA)
  calc _ = (#(large A) : ℝ) * (density A * #A * (density A * Fintype.card G)) := by ring
    _ = (#(large A) : ℝ) * (density A * (#A : ℝ) ^ 2) := by rw [← e]; ring
    _ ≤ _ := by rw [one_mul]; exact h

/-- Step 3. The number of representations is positive. -/
lemma positive (A : Finset G) (ne : A.Nonempty) (x : G)
    (h : ∀ χ ∈ large A, 0 ≤ (χ x).re) : 0 < r A x := by
  have pA : (0 : ℝ) < #A := by exact_mod_cast ne.card_pos
  have pG : (0 : ℝ) < Fintype.card G := by positivity
  have pα := density_pos A ne
  obtain ⟨triv, -⟩ := large_card A ne
  have e : density A * Fintype.card G = #A := by unfold density; field_simp
  have inside : (#A : ℝ) ^ 4 ≤ ∑ χ ∈ large A, ‖coef A χ‖ ^ 4 * (χ x).re := by
    refine le_trans (le_of_eq ?_) (single_le_sum (fun χ hχ => mul_nonneg (by positivity) (h χ hχ))
      triv)
    rw [coef_one]; simp
  have sq_out : ∑ χ ∈ (large A)ᶜ, ‖coef A χ‖ ^ 2 ≤ (Fintype.card G : ℝ) * #A - (#A : ℝ) ^ 2 := by
    have s := sum_add_sum_compl (large A) fun χ => ‖coef A χ‖ ^ 2
    rw [parseval] at s
    have := single_le_sum (f := fun χ => ‖coef A χ‖ ^ 2) (fun χ _ => by positivity) triv
    simp only [coef_one] at this
    linarith
  have outside : -(density A * (#A : ℝ) ^ 2 * (Fintype.card G * #A - (#A : ℝ) ^ 2)) ≤
      ∑ χ ∈ (large A)ᶜ, ‖coef A χ‖ ^ 4 * (χ x).re := by
    calc _ ≤ -(density A * (#A : ℝ) ^ 2 * ∑ χ ∈ (large A)ᶜ, ‖coef A χ‖ ^ 2) := by gcongr
      _ = ∑ χ ∈ (large A)ᶜ, -(density A * (#A : ℝ) ^ 2 * ‖coef A χ‖ ^ 2) := by
          rw [mul_sum, sum_neg_distrib]
      _ ≤ _ := by
          refine sum_le_sum fun χ hχ => ?_
          have small : ‖coef A χ‖ ≤ √(density A) * #A := by
            by_contra c
            exact mem_compl.mp hχ (mem_filter.mpr ⟨mem_univ _, (not_le.mp c).le⟩)
          have s2 := pow_le_pow_left₀ (norm_nonneg _) small 2
          rw [mul_pow, Real.sq_sqrt pα.le] at s2
          have re : -1 ≤ (χ x).re := by
            have := Complex.abs_re_le_norm (χ x)
            rw [χ.norm_apply] at this
            exact (abs_le.mp this).1
          have p4 : 0 ≤ ‖coef A χ‖ ^ 4 := by positivity
          have p2 : 0 ≤ ‖coef A χ‖ ^ 2 := by positivity
          nlinarith [mul_le_mul_of_nonneg_right s2 p2]
  have all := representations A x
  rw [← sum_add_sum_compl (large A)] at all
  have low : density A * (#A : ℝ) ^ 4 ≤ Fintype.card G * r A x := by
    have : density A * (#A : ℝ) ^ 2 * (Fintype.card G * #A - (#A : ℝ) ^ 2) =
        (#A : ℝ) ^ 4 - density A * (#A : ℝ) ^ 4 := by
      calc _ = (density A * Fintype.card G) * (#A : ℝ) ^ 3 - density A * (#A : ℝ) ^ 4 := by ring
        _ = _ := by rw [e]; ring
    linarith
  have : (0 : ℝ) < Fintype.card G * r A x := lt_of_lt_of_le (by positivity) low
  exact_mod_cast pos_of_mul_pos_right this pG.le

/-- The first claim, for one finite abelian group. -/
lemma group (A : Finset G) (ne : A.Nonempty) :
    ∃ Γ : Finset (AddChar G ℂ), 1 ≤ #Γ ∧ (#Γ : ℝ) ≤ 1 / ((#A : ℝ) / Fintype.card G) ^ 2 ∧
      ∀ x, (∀ χ ∈ Γ, 0 ≤ (χ x).re) →
        ∃ a ∈ A, ∃ b ∈ A, ∃ c ∈ A, ∃ d ∈ A, x = a + b - c - d := by
  obtain ⟨m, le⟩ := large_card A ne
  refine ⟨large A, card_pos.mpr ⟨_, m⟩, le, fun x hx => ?_⟩
  obtain ⟨⟨⟨a, b⟩, c, d⟩, hq⟩ := card_pos.mp (positive A ne x hx)
  simp only [mem_filter, mem_product] at hq
  obtain ⟨⟨⟨ha, hb⟩, hc, hd⟩, e⟩ := hq
  exact ⟨a, ha, b, hb, c, hc, d, hd, by rw [← e]; abel⟩

/-- Step 4. The characters of ℤ/N have a nonnegative real part where ‖ξx/N‖ ≤ 1/4. -/
lemma re_nonneg {N : ℕ} [NeZero N] (ξ x : ZMod N) (h : Shared.size ξ x ≤ 1 / 4) :
    0 ≤ ((AddChar.zmodAddEquiv ξ : AddChar (ZMod N) ℂ) x).re := by
  set t : ℝ := (ξ.val : ℝ) * x.val / N with ht
  have val : (AddChar.zmodAddEquiv ξ : AddChar (ZMod N) ℂ) x = Circle.exp (2 * Real.pi * t) := by
    have h := AddChar.zmod_intCast N (ξ.val : ℤ) (x.val : ℤ)
    have e1 : (((ξ.val : ℤ)) : ZMod N) = ξ := by simp
    have e2 : (((x.val : ℤ)) : ZMod N) = x := by simp
    rw [e1, e2] at h
    exact congrArg (fun z : Circle => (z : ℂ)) (h.trans (by rw [ht]; push_cast; rfl))
  rw [val, Circle.coe_exp, Complex.exp_ofReal_mul_I_re,
    show 2 * Real.pi * t = 2 * Real.pi * (t - round t) + (round t : ℤ) * (2 * Real.pi) by ring,
    Real.cos_add_int_mul_two_pi]
  have b := abs_le.mp (show |t - round t| ≤ 1 / 4 from h)
  have := Real.pi_pos
  exact Real.cos_nonneg_of_mem_Icc ⟨by nlinarith, by nlinarith⟩

/-- nt.sumsets.bogolyubov.proof -/
theorem bogolyubov :
    (∀ (G : Type*) [AddCommGroup G] [Fintype G] (A : Finset G), A.Nonempty →
      ∃ Γ : Finset (AddChar G ℂ), 1 ≤ #Γ ∧ (#Γ : ℝ) ≤ 1 / ((#A : ℝ) / Fintype.card G) ^ 2 ∧
        ∀ x, (∀ χ ∈ Γ, 0 ≤ (χ x).re) →
          ∃ a ∈ A, ∃ b ∈ A, ∃ c ∈ A, ∃ d ∈ A, x = a + b - c - d) ∧
    ∀ (N : ℕ) [NeZero N] (A : Finset (ZMod N)), A.Nonempty →
      ∃ Γ : Finset (ZMod N), 1 ≤ #Γ ∧ (#Γ : ℝ) ≤ 1 / ((#A : ℝ) / N) ^ 2 ∧
        ∀ x ∈ Shared.bohr Γ (1 / 4),
          ∃ a ∈ A, ∃ b ∈ A, ∃ c ∈ A, ∃ d ∈ A, x = a + b - c - d := by
  refine ⟨fun G _ _ A ne => group A ne, fun N _ A ne => ?_⟩
  obtain ⟨Γ, one, le, h⟩ := group A ne
  let e := (AddChar.zmodAddEquiv (n := N)).symm
  have size : #(Γ.image e) = #Γ := card_image_of_injective _ e.injective
  refine ⟨Γ.image e, by rwa [size], by rw [size]; simpa only [ZMod.card] using le, fun x hx => h x fun χ hχ => ?_⟩
  have := re_nonneg (e χ) x (Shared.mem_bohr.mp hx _ (mem_image_of_mem _ hχ))
  rwa [AddEquiv.apply_symm_apply] at this
end Arche.Lessons.Sumsets.Bogolyubov
