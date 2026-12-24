import Arche.Lessons.YesNoFunctions.Noise
import Mathlib.Analysis.MeanInequalities

/-! Bonami's inequality, one variable at a time. -/
namespace Arche.Lessons.YesNoFunctions.Bonami
open Finset hiding inf
open Shared Expansion Noise

/-- The operator `T` with the parameter `1/√3`. -/
noncomputable abbrev T {n : ℕ} (f : Cube (Fin n) → ℝ) : Cube (Fin n) → ℝ := noise (1 / √3) f

lemma rho_sq : (1 / √3 : ℝ) ^ 2 = 1 / 3 := by
  rw [div_pow, Real.sq_sqrt (by norm_num)]; norm_num

/-! ### Step 1: two points -/

/-- The fourth powers multiplied out; the terms with odd powers of `b` cancel. -/
lemma two_point_eq (a b : ℝ) :
    1 / 2 * (a + b * (1 / √3)) ^ 4 + 1 / 2 * (a - b * (1 / √3)) ^ 4
      = a ^ 4 + 2 * a ^ 2 * b ^ 2 + 1 / 9 * b ^ 4 := by
  generalize h : (1 / √3 : ℝ) = r
  have hr : r ^ 2 = 1 / 3 := h ▸ rho_sq
  linear_combination (6 * a ^ 2 * b ^ 2 + b ^ 4 * (r ^ 2 + 1 / 3)) * hr

/-- Part (a). -/
lemma two_point (a b : ℝ) :
    1 / 2 * (a + b / √3) ^ 4 + 1 / 2 * (a - b / √3) ^ 4 ≤ (a ^ 2 + b ^ 2) ^ 2 := by
  have h := two_point_eq a b
  rw [mul_one_div] at h
  rw [h]
  nlinarith [sq_nonneg (b ^ 2)]

/-! ### Step 2: induction on the number of variables -/

variable {n : ℕ}

/-- The point without its last coordinate. -/
def init (x : Cube (Fin (n + 1))) : Cube (Fin n) := fun i => x i.castSucc

/-- A set of the first `n` places, as a set of places. -/
abbrev up (S : Finset (Fin n)) : Finset (Fin (n + 1)) := S.map Fin.castSuccEmb

lemma last_notMem (S : Finset (Fin n)) : Fin.last n ∉ up S := by
  simp [up, Fin.castSucc_ne_last]

/-- A sum over all sets of places: the sets without and the sets with the last place. -/
lemma sum_sets (F : Finset (Fin (n + 1)) → ℝ) :
    ∑ S, F S = ∑ S : Finset (Fin n), F (up S) + ∑ S, F (insert (Fin.last n) (up S)) := by
  have h : (univ : Finset (Fin (n + 1))) = insert (Fin.last n) (up univ) := by
    ext i
    refine Fin.lastCases ?_ (fun j => ?_) i <;> simp [up]
  have h1 : (up (univ : Finset (Fin n))).powerset = univ.image up := by
    ext S
    simp only [mem_powerset, up, subset_map_iff, mem_image, mem_univ, true_and]
    constructor
    · rintro ⟨u, -, rfl⟩; exact ⟨u, rfl⟩
    · rintro ⟨u, rfl⟩; exact ⟨u, subset_univ _, rfl⟩
  have hi : Function.Injective (up : Finset (Fin n) → _) := map_injective _
  rw [← powerset_univ, h, sum_powerset_insert (last_notMem _), h1,
    sum_image hi.injOn, sum_image hi.injOn]

lemma chi_up (S : Finset (Fin n)) (x : Cube (Fin (n + 1))) : chi (up S) x = chi S (init x) := by
  simp [chi, up, init]

lemma chi_insert_up (S : Finset (Fin n)) (x : Cube (Fin (n + 1))) :
    chi (insert (Fin.last n) (up S)) x = sgn (x (Fin.last n)) * chi S (init x) := by
  rw [← chi_up]
  exact prod_insert (last_notMem S)

lemma card_insert_up (S : Finset (Fin n)) : #(insert (Fin.last n) (up S)) = #S + 1 := by
  rw [card_insert_of_notMem (last_notMem S), card_map]

/-- In a sum of functions `χ_S` collect the terms without and those with the last variable. -/
lemma collect (c : Finset (Fin (n + 1)) → ℝ) (x : Cube (Fin (n + 1))) :
    ∑ S, c S * chi S x = ∑ S, c (up S) * chi S (init x)
      + sgn (x (Fin.last n)) * ∑ S, c (insert (Fin.last n) (up S)) * chi S (init x) := by
  rw [sum_sets]
  congr 1
  · simp only [chi_up]
  · rw [mul_sum]
    exact sum_congr rfl fun S _ => by rw [chi_insert_up]; ring

/-- The mean over the last variable is taken first. -/
lemma mean_last (F : Cube (Fin n) → ℤˣ → ℝ) :
    mean (fun x : Cube (Fin (n + 1)) => F (init x) (x (Fin.last n)))
      = mean (fun y => 1 / 2 * F y 1 + 1 / 2 * F y (-1)) := by
  unfold mean
  rw [← (Fin.snocEquiv fun _ : Fin (n + 1) => ℤˣ).sum_comp, Fintype.sum_prod_type, sum_comm]
  have h : ∀ (y : Cube (Fin n)) (u : ℤˣ),
      F (init ((Fin.snocEquiv fun _ : Fin (n + 1) => ℤˣ) (u, y)))
        ((Fin.snocEquiv fun _ : Fin (n + 1) => ℤˣ) (u, y) (Fin.last n)) = F y u := by
    intro y u
    congr 1
    · funext i; simp [init, Fin.snocEquiv]
    · simp [Fin.snocEquiv]
  simp only [h, sum_units, Fintype.card_fin]
  rw [sum_div, sum_div]
  exact sum_congr rfl fun y _ => by rw [pow_succ]; ring

/-- The inequality of Cauchy and Schwarz for mean values. -/
lemma mean_cauchy_schwarz (u v : Cube (Fin n) → ℝ) :
    mean (fun x => u x * v x) ≤ √(mean fun x => u x ^ 2) * √(mean fun x => v x ^ 2) := by
  unfold mean
  have hN : (0 : ℝ) < 2 ^ Fintype.card (Fin n) := by positivity
  rw [← Real.sqrt_mul (by positivity), div_mul_div_comm, Real.sqrt_div' _ (by positivity),
    Real.sqrt_mul_self hN.le, Real.sqrt_mul (by positivity)]
  gcongr
  exact Real.sum_mul_le_sqrt_mul_sqrt _ _ _

/-- Part (b), by induction on `n`. -/
lemma fourth_moment : ∀ (n : ℕ) (f : Cube (Fin n) → ℝ),
    mean (fun x => T f x ^ 4) ≤ mean (fun x => f x ^ 2) ^ 2
  | 0, f => by
    -- the function is a constant `c`, and both sides are `c ^ 4`
    have hf : f = fun _ => f 1 := funext fun x => congrArg f (Subsingleton.elim _ _)
    have hT : T f = fun _ => f 1 := by
      funext x
      rw [hf]
      simp only [T, noise, ← sum_mul, sum_weight, one_mul]
    rw [hT, hf]
    simp only [mean_const]
    exact le_of_eq (by ring)
  | n + 1, f => by
    let c := coeff f
    let g : Cube (Fin n) → ℝ := fun y => ∑ S, c (up S) * chi S y
    let h : Cube (Fin n) → ℝ := fun y => ∑ S, c (insert (Fin.last n) (up S)) * chi S y
    -- `Tf = Tg + (x_n / √3) Th`
    have hT : ∀ x, T f x = T g (init x) + T h (init x) * (1 / √3) * sgn (x (Fin.last n)) := by
      intro x
      have hg := noise_of_expansion (1 / √3) (f := g) (fun _ => rfl) (init x)
      have hh := noise_of_expansion (1 / √3) (f := h) (fun _ => rfl) (init x)
      rw [T, noise_expansion, collect (fun S => (1 / √3) ^ #S * coeff f S) x, T, T, hg, hh]
      simp only [card_map, card_insert_up]
      rw [mul_sum, sum_mul, sum_mul]
      congr 1
      exact sum_congr rfl fun S _ => by rw [pow_succ]; ring
    -- the mean over `x_n` first, by the formula of step 1
    have h4 : mean (fun x => T f x ^ 4) = mean (fun y => T g y ^ 4)
        + 2 * mean (fun y => T g y ^ 2 * T h y ^ 2) + 1 / 9 * mean (fun y => T h y ^ 4) := by
      simp only [hT]
      rw [mean_last (fun y u => (T g y + T h y * (1 / √3) * sgn u) ^ 4)]
      rw [← mean_const_mul, ← mean_const_mul, ← mean_add, ← mean_add]
      congr 1
      funext y
      have := two_point_eq (T g y) (T h y)
      rw [sgn_neg, sgn_one]
      linear_combination this
    let A := mean (fun y => g y ^ 2)
    let B := mean (fun y => h y ^ 2)
    have hA : 0 ≤ A := mean_nonneg fun _ => sq_nonneg _
    have hB : 0 ≤ B := mean_nonneg fun _ => sq_nonneg _
    have ihg : mean (fun y => T g y ^ 4) ≤ A ^ 2 := fourth_moment n g
    have ihh : mean (fun y => T h y ^ 4) ≤ B ^ 2 := fourth_moment n h
    have mixed : mean (fun y => T g y ^ 2 * T h y ^ 2) ≤ A * B := by
      refine (mean_cauchy_schwarz _ _).trans ?_
      simp only [← pow_mul]
      exact mul_le_mul (Real.sqrt_le_iff.2 ⟨hA, ihg⟩) (Real.sqrt_le_iff.2 ⟨hB, ihh⟩)
        (Real.sqrt_nonneg _) hA
    -- `E(f²) = A + B`
    have hf : mean (fun x => f x ^ 2) = A + B := by
      have eA : A = ∑ S, c (up S) ^ 2 := by
        simp only [A, pow_two]
        exact mean_mul_of_expansion (fun _ => rfl) (fun _ => rfl)
      have eB : B = ∑ S, c (insert (Fin.last n) (up S)) ^ 2 := by
        simp only [B, pow_two]
        exact mean_mul_of_expansion (fun _ => rfl) (fun _ => rfl)
      rw [mean_sq, sum_sets, eA, eB]
    rw [h4, hf]
    nlinarith [sq_nonneg B]

/-! ### Step 3: low degree -/

/-- Part (c), for every real number `d ≥ 0`. -/
lemma low_degree {d : ℝ} (f : Cube (Fin n) → ℝ)
    (hf : ∀ S : Finset (Fin n), d < #S → coeff f S = 0) :
    mean (fun x => f x ^ 4) ≤ 9 ^ d * mean (fun x => f x ^ 2) ^ 2 := by
  let u : Cube (Fin n) → ℝ := fun x => ∑ S, √3 ^ #S * coeff f S * chi S x
  have hTu : T u = f := by
    funext x
    rw [T, noise_of_expansion (1 / √3) (f := u) (fun _ => rfl), expansion f x]
    refine sum_congr rfl fun S _ => ?_
    rw [← mul_assoc, ← mul_pow, one_div_mul_cancel (by positivity), one_pow, one_mul]
  have hu : mean (fun x => u x ^ 2) = ∑ S : Finset (Fin n), 3 ^ #S * coeff f S ^ 2 := by
    simp only [pow_two (u _)]
    rw [mean_mul_of_expansion (f := u) (g := u) (fun _ => rfl) (fun _ => rfl)]
    refine sum_congr rfl fun S _ => ?_
    have : (√3 ^ #S) ^ 2 = (3 : ℝ) ^ #S := by
      rw [← pow_mul, mul_comm, pow_mul, Real.sq_sqrt (by norm_num)]
    linear_combination coeff f S ^ 2 * this
  have hle : mean (fun x => u x ^ 2) ≤ 3 ^ d * mean (fun x => f x ^ 2) := by
    rw [hu, mean_sq, mul_sum]
    refine sum_le_sum fun S _ => ?_
    rcases lt_or_ge d (#S : ℝ) with h | h
    · simp [hf S h]
    · rw [← Real.rpow_natCast 3]
      gcongr
      norm_num
  have h9 : ((3 : ℝ) ^ d) ^ 2 = 9 ^ d := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num), mul_comm, Real.rpow_mul (by norm_num)]
    norm_num
  calc mean (fun x => f x ^ 4) = mean (fun x => T u x ^ 4) := by rw [hTu]
    _ ≤ mean (fun x => u x ^ 2) ^ 2 := fourth_moment n u
    _ ≤ (3 ^ d * mean (fun x => f x ^ 2)) ^ 2 := by
        gcongr
        exact mean_nonneg fun _ => sq_nonneg _
    _ = _ := by rw [mul_pow, h9]

/-! ### Step 4: the dual form -/

/-- The inequality of Hölder for mean values, with the exponents `4/3` and `4`: both sides are
multiplied by `2^(-n) = 2^(-3n/4) 2^(-n/4)`. -/
lemma mean_holder (f g : Cube (Fin n) → ℝ) :
    mean (fun x => f x * g x)
      ≤ mean (fun x => |f x| ^ (4 / 3 : ℝ)) ^ (3 / 4 : ℝ) * mean (fun x => g x ^ 4) ^ (1 / 4 : ℝ) := by
  have h := Real.inner_le_Lp_mul_Lq univ f g (p := 4 / 3) (q := 4)
    (Real.holderConjugate_iff.2 ⟨by norm_num, by norm_num⟩)
  have h4 : ∀ x, |g x| ^ (4 : ℝ) = g x ^ 4 := fun x => by
    rw [show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    exact Even.pow_abs (by decide) _
  simp only [h4] at h
  rw [show (1 / (4 / 3) : ℝ) = 3 / 4 by norm_num] at h
  have hN : (0 : ℝ) < 2 ^ Fintype.card (Fin n) := by positivity
  unfold mean
  rw [Real.div_rpow (sum_nonneg fun _ _ => by positivity) hN.le,
    Real.div_rpow (sum_nonneg fun _ _ => by positivity) hN.le, div_mul_div_comm,
    ← Real.rpow_add hN, show (3 / 4 + 1 / 4 : ℝ) = 1 by norm_num, Real.rpow_one]
  gcongr

/-- Part (d). -/
lemma dual_form (f : Cube (Fin n) → ℝ) :
    mean (fun x => T f x ^ 2) ≤ mean (fun x => |f x| ^ (4 / 3 : ℝ)) ^ (3 / 2 : ℝ) := by
  let q := mean (fun x => T f x ^ 2)
  let P := mean (fun x => |f x| ^ (4 / 3 : ℝ))
  have hP : 0 ≤ P := mean_nonneg fun _ => by positivity
  have hq0 : 0 ≤ q := mean_nonneg fun _ => sq_nonneg _
  change q ≤ P ^ (3 / 2 : ℝ)
  rcases hq0.eq_or_lt with h0 | hq
  · rw [← h0]; positivity
  have e1 : q = mean (fun x => f x * T (T f) x) := by
    rw [noise_symm]
    simp only [q, pow_two]
  have e2 : mean (fun x => T (T f) x ^ 4) ^ (1 / 4 : ℝ) ≤ q ^ (1 / 2 : ℝ) := by
    calc mean (fun x => T (T f) x ^ 4) ^ (1 / 4 : ℝ) ≤ (q ^ 2) ^ (1 / 4 : ℝ) := by
          refine Real.rpow_le_rpow (mean_nonneg fun _ => by positivity)
            (fourth_moment n (T f)) (by norm_num)
      _ = _ := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul hq0]
          norm_num
  have e3 : q ≤ P ^ (3 / 4 : ℝ) * q ^ (1 / 2 : ℝ) := by
    calc q = _ := e1
      _ ≤ _ := mean_holder f (T (T f))
      _ ≤ _ := by gcongr
  -- divide by `q^(1/2)` and take squares
  have hr : 0 < q ^ (1 / 2 : ℝ) := by positivity
  have hqq : q ^ (1 / 2 : ℝ) * q ^ (1 / 2 : ℝ) = q := by
    rw [← Real.rpow_add hq]; norm_num
  have hPP : P ^ (3 / 4 : ℝ) * P ^ (3 / 4 : ℝ) = P ^ (3 / 2 : ℝ) := by
    rw [← Real.rpow_add_of_nonneg hP (by norm_num) (by norm_num)]; norm_num
  have e4 : q ^ (1 / 2 : ℝ) ≤ P ^ (3 / 4 : ℝ) := by
    refine le_of_mul_le_mul_right ?_ hr
    rw [hqq]
    exact e3
  rw [← hqq, ← hPP]
  exact mul_le_mul e4 e4 hr.le (by positivity)

/-- Certifies `comb.boolean.bonami.proof`: the parts (a) to (d), with `T = T_{1/√3}`. In (c) the
number `d` may be any real number `d ≥ 0`. -/
theorem bonami :
    (∀ a b : ℝ, 1 / 2 * (a + b / √3) ^ 4 + 1 / 2 * (a - b / √3) ^ 4 ≤ (a ^ 2 + b ^ 2) ^ 2) ∧
    ∀ (n : ℕ) (f : Cube (Fin n) → ℝ),
      mean (fun x => noise (1 / √3) f x ^ 4) ≤ mean (fun x => f x ^ 2) ^ 2 ∧
      (∀ d : ℝ, 0 ≤ d → (∀ S : Finset (Fin n), d < #S → coeff f S = 0) →
        mean (fun x => f x ^ 4) ≤ 9 ^ d * mean (fun x => f x ^ 2) ^ 2) ∧
      mean (fun x => noise (1 / √3) f x ^ 2)
        ≤ mean (fun x => |f x| ^ (4 / 3 : ℝ)) ^ (3 / 2 : ℝ) :=
  ⟨two_point, fun n f => ⟨fourth_moment n f, fun _ _ hf => low_degree f hf, dual_form f⟩⟩

end Arche.Lessons.YesNoFunctions.Bonami
