import Arche.Lessons.LowerBounds.Approximation
import Mathlib.Data.Nat.Choose.Central
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Analysis.Real.Sqrt
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.LinearAlgebra.Span.Basic

/-! Smolensky's bound: a polynomial of small degree over the field with three elements is equal to
the parity at few inputs. -/

namespace Arche.Lessons.LowerBounds.ParityDegree

open Finset MvPolynomial WideCircuit
open Approximation (bit)

abbrev F := ZMod 3
variable {n : ℕ}

/-! ### Step 1: products of signs -/

/-- The sign `y_i = 1 - 2 x_i`. -/
def sign (i : Fin n) (x : Cube n) : F := 1 - 2 * bit (x i)

/-- The product `y_S` of the signs with `i ∈ S`. -/
def y (S : Finset (Fin n)) : Cube n → F := fun x => ∏ i ∈ S, sign i x

theorem sign_sq (i : Fin n) (x : Cube n) : sign i x * sign i x = 1 := by
  unfold sign bit; cases x i <;> decide

/-- With `y_i² = 1` a product of two of these functions is again one of them. -/
theorem y_mul (S T : Finset (Fin n)) : y S * y T = y (symmDiff S T) := by
  funext x
  have h : ∀ i, (if i ∈ S then sign i x else 1) * (if i ∈ T then sign i x else 1)
      = if i ∈ symmDiff S T then sign i x else 1 := fun i => by
    by_cases hS : i ∈ S <;> by_cases hT : i ∈ T <;> simp [hS, hT, sign_sq, Finset.mem_symmDiff]
  have e : ∀ A : Finset (Fin n), y A x = ∏ i, if i ∈ A then sign i x else 1 := fun A => by
    simp [y, Finset.prod_ite_mem]
  rw [Pi.mul_apply, e, e, e, ← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun i _ => h i

/-- The combinations of the `y_S` with `|S| ≤ k`. -/
def V (n k : ℕ) : Submodule F (Cube n → F) :=
  Submodule.span F (Set.range fun S : {S : Finset (Fin n) // S.card ≤ k} => y S.1)

theorem y_mem {S : Finset (Fin n)} {k : ℕ} (h : S.card ≤ k) : y S ∈ V n k :=
  Submodule.subset_span ⟨⟨S, h⟩, rfl⟩

theorem V_mono {j k : ℕ} (h : j ≤ k) : V n j ≤ V n k := by
  refine Submodule.span_le.2 ?_
  rintro _ ⟨S, rfl⟩
  exact y_mem (S.2.trans h)

theorem mul_mem {j k : ℕ} {f g : Cube n → F} (hf : f ∈ V n j) (hg : g ∈ V n k) :
    f * g ∈ V n (j + k) := by
  induction hf using Submodule.span_induction with
  | zero => rw [zero_mul]; exact zero_mem _
  | add a b _ _ ha hb => rw [add_mul]; exact add_mem ha hb
  | smul r a _ ha => rw [smul_mul_assoc]; exact Submodule.smul_mem _ r ha
  | mem a ha =>
    obtain ⟨S, rfl⟩ := ha
    induction hg using Submodule.span_induction with
    | zero => rw [mul_zero]; exact zero_mem _
    | add a b _ _ ha hb => rw [mul_add]; exact add_mem ha hb
    | smul r a _ ha => rw [mul_smul_comm]; exact Submodule.smul_mem _ r ha
    | mem b hb =>
      obtain ⟨T, rfl⟩ := hb
      rw [y_mul]
      refine y_mem ?_
      have := S.2; have := T.2
      have h : symmDiff S.1 T.1 ⊆ S.1 ∪ T.1 := by
        intro i hi; rw [Finset.mem_symmDiff] at hi; rw [Finset.mem_union]; tauto
      have := (Finset.card_le_card h).trans (Finset.card_union_le _ _)
      omega

theorem one_mem (k : ℕ) : (1 : Cube n → F) ∈ V n k := by
  have : (1 : Cube n → F) = y ∅ := by funext x; simp [y]
  rw [this]; exact y_mem (by simp)

theorem pow_mem' {k : ℕ} {f : Cube n → F} (hf : f ∈ V n k) (e : ℕ) : f ^ e ∈ V n (e * k) := by
  induction e with
  | zero => rw [pow_zero]; exact one_mem _
  | succ e ih => rw [pow_succ, add_mul, one_mul]; exact mul_mem ih hf

theorem prod_mem' {ι : Type*} (s : Finset ι) (f : ι → Cube n → F) (e : ι → ℕ)
    (h : ∀ i ∈ s, f i ∈ V n (e i)) : ∏ i ∈ s, f i ∈ V n (∑ i ∈ s, e i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using one_mem 0
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha]
    exact mul_mem (h a (mem_insert_self _ _)) (ih fun i hi => h i (mem_insert_of_mem hi))

/-- `x_i = (1 - y_i)/2`. -/
theorem var_mem (i : Fin n) : (fun x : Cube n => (bit (x i) : F)) ∈ V n 1 := by
  have : (fun x : Cube n => (bit (x i) : F)) = (2 : F) • ((1 : Cube n → F) - y {i}) := by
    funext x
    simp only [Pi.smul_apply, Pi.sub_apply, Pi.one_apply, y, Finset.prod_singleton, sign, bit]
    cases x i <;> decide
  rw [this]
  exact Submodule.smul_mem _ _ (sub_mem (one_mem _) (y_mem (by simp)))

/-- A polynomial of degree at most `D` is on the cube a combination of the `y_S`, `|S| ≤ D`. -/
theorem poly_mem (P : MvPolynomial (Fin n) F) {D : ℕ} (h : P.totalDegree ≤ D) :
    (fun x : Cube n => MvPolynomial.eval (fun i => bit (x i)) P) ∈ V n D := by
  have e : (fun x : Cube n => MvPolynomial.eval (fun i => bit (x i)) P) =
      ∑ d ∈ P.support, P.coeff d • ∏ i, (fun x : Cube n => (bit (x i) : F)) ^ d i := by
    funext x
    rw [MvPolynomial.eval_eq']
    simp [Finset.sum_apply, Finset.prod_apply]
  rw [e]
  refine Submodule.sum_mem _ fun d hd => Submodule.smul_mem _ _ ?_
  refine V_mono ?_ (prod_mem' univ _ (fun i => d i * 1) fun i _ => pow_mem' (var_mem i) (d i))
  have := (MvPolynomial.le_totalDegree hd).trans h
  rw [Finsupp.sum_fintype _ _ (fun _ => rfl)] at this
  simpa using this

/-- Every function on the cube is a combination of the `y_S`: the function that is `1` at the
point with the signs `ε_i` and `0` elsewhere is `∏ (1 + ε_i y_i)/2`. -/
theorem all_mem (h : Cube n → F) : h ∈ V n n := by
  classical
  have hpt : ∀ a : Cube n, (∏ i, ((2 : F) • ((1 : Cube n → F) + sign i a • y {i}))) =
      fun x => if x = a then 1 else 0 := fun a => by
    funext x
    rw [Finset.prod_apply]
    have hf : ∀ i, ((2 : F) • ((1 : Cube n → F) + sign i a • y {i})) x =
        if x i = a i then 1 else 0 := fun i => by
      simp only [Pi.smul_apply, Pi.add_apply, Pi.one_apply, y, Finset.prod_singleton, sign, bit]
      cases x i <;> cases a i <;> decide
    simp only [hf]
    by_cases hx : x = a
    · simp [hx]
    · obtain ⟨i, hi⟩ := Function.ne_iff.1 hx
      rw [ite_eq_right hx]
      exact Finset.prod_eq_zero (mem_univ i) (ite_eq_right hi)
  have e : h = ∑ a, h a • ∏ i, ((2 : F) • ((1 : Cube n → F) + sign i a • y {i})) := by
    funext x
    simp only [hpt, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mul_ite, mul_one, mul_zero]
    simp
  rw [e]
  refine Submodule.sum_mem _ fun a _ => Submodule.smul_mem _ _ ?_
  have := prod_mem' univ (fun i => (2 : F) • ((1 : Cube n → F) + sign i a • y {i})) (fun _ => 1)
    fun i _ => Submodule.smul_mem _ _ (add_mem (one_mem _)
      (Submodule.smul_mem _ _ (y_mem (by simp))))
  simpa using this

/-- The parity is `1` if and only if the product of all signs is `-1`. -/
theorem parity_sign (x : Cube n) : y univ x = 1 - 2 * bit (parity n x) := by
  have h : y univ x = (-1) ^ ones x := by
    have : ∀ i, sign i x = if x i = true then (-1 : F) else 1 := fun i => by
      unfold sign bit; cases x i <;> decide
    simp only [y, this, ones]
    rw [Finset.prod_ite]; simp
  rw [h, parity]
  rcases Nat.even_or_odd (ones x) with h | h
  · rw [h.neg_one_pow, decide_eq_false (Nat.not_odd_iff_even.2 h)]; decide
  · rw [h.neg_one_pow, decide_eq_true h]; decide

/-- The set `G` of the inputs at which `P` is the parity. -/
def G (P : MvPolynomial (Fin n) F) : Finset (Cube n) :=
  univ.filter fun x => MvPolynomial.eval (fun i => bit (x i)) P = bit (parity n x)

/-- Every function on `G` is a combination of the `y_S` with `|S| ≤ n/2 + D`. -/
theorem step1 (P : MvPolynomial (Fin n) F) {D : ℕ} (hP : P.totalDegree ≤ D) (h : Cube n → F) :
    ∃ g ∈ V n (n / 2 + D), ∀ x ∈ G P, g x = h x := by
  have key : ∀ f ∈ V n n, ∃ g ∈ V n (n / 2 + D), ∀ x ∈ G P, g x = f x := by
    intro f hf
    induction hf using Submodule.span_induction with
    | zero => exact ⟨0, zero_mem _, fun _ _ => rfl⟩
    | add a b _ _ ha hb =>
      obtain ⟨g, hg, h1⟩ := ha
      obtain ⟨g', hg', h2⟩ := hb
      exact ⟨g + g', add_mem hg hg', fun x hx => by simp [h1 x hx, h2 x hx]⟩
    | smul r a _ ha =>
      obtain ⟨g, hg, h1⟩ := ha
      exact ⟨r • g, Submodule.smul_mem _ _ hg, fun x hx => by simp [h1 x hx]⟩
    | mem a ha =>
      obtain ⟨⟨S, hS⟩, rfl⟩ := ha
      by_cases hc : S.card ≤ n / 2 + D
      · exact ⟨y S, y_mem hc, fun _ _ => rfl⟩
      · -- `y_S = (1 - 2 P) y_{S'}` on `G`
        have hq : ((1 : Cube n → F) -
            (2 : F) • fun x : Cube n => MvPolynomial.eval (fun i => bit (x i)) P) ∈ V n D :=
          sub_mem (one_mem _) (Submodule.smul_mem _ _ (poly_mem P hP))
        have hS' : Sᶜ.card ≤ n / 2 := by
          rw [Finset.card_compl, Fintype.card_fin]; omega
        refine ⟨_, V_mono (by omega) (mul_mem hq (y_mem hS')), fun x hx => ?_⟩
        have hx' := (Finset.mem_filter.1 hx).2
        simp only [Pi.mul_apply, Pi.sub_apply, Pi.one_apply, Pi.smul_apply, smul_eq_mul, hx']
        rw [← parity_sign, ← Pi.mul_apply, y_mul]
        congr 1
        ext i; simp [Finset.mem_symmDiff]
  exact key h (all_mem h)

/-! ### Step 2: the first inequality -/

theorem card_small (n k : ℕ) :
    Fintype.card {S : Finset (Fin n) // S.card ≤ k} = ∑ i ∈ range (k + 1), n.choose i := by
  classical
  rw [Fintype.card_subtype, Finset.card_eq_sum_card_fiberwise (f := Finset.card)
    (t := range (k + 1)) (fun S hS => by simpa [Nat.lt_succ_iff] using hS)]
  refine Finset.sum_congr rfl fun i hi => ?_
  have : (univ.filter fun S : Finset (Fin n) => S.card ≤ k).filter (fun S => S.card = i) =
      (univ : Finset (Fin n)).powersetCard i := by
    ext S
    simp only [Finset.mem_filter, mem_univ, true_and, Finset.mem_powersetCard, subset_univ]
    have := Finset.mem_range.1 hi
    exact ⟨fun h => h.2, fun h => ⟨by omega, h⟩⟩
  rw [this, Finset.card_powersetCard, card_univ, Fintype.card_fin]

theorem step2 (P : MvPolynomial (Fin n) F) {D : ℕ} (hP : P.totalDegree ≤ D) :
    (G P).card ≤ ∑ i ∈ range (n / 2 + D + 1), n.choose i := by
  classical
  -- the map from the coefficients to the functions on `G` is surjective
  let Φ : ({S : Finset (Fin n) // S.card ≤ n / 2 + D} → F) → (G P → F) :=
    fun a x => ∑ S, a S * y S.1 x.1
  have hΦ : Function.Surjective Φ := by
    intro h
    obtain ⟨g, hg, hgh⟩ := step1 P hP fun x => if hx : x ∈ G P then h ⟨x, hx⟩ else 0
    obtain ⟨a, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun F).1 hg
    refine ⟨a, funext fun x => ?_⟩
    have := hgh x.1 x.2
    rw [dite_eq_left x.2] at this
    rw [← this]
    simp [Φ, Finset.sum_apply]
  have h := Fintype.card_le_of_surjective Φ hΦ
  rw [Fintype.card_fun, Fintype.card_fun, ZMod.card, card_small, Fintype.card_coe] at h
  exact (Nat.pow_le_pow_iff_right (by norm_num)).1 h

/-! ### Step 3: the middle binomial coefficient -/

/-- `(2m+1) a_m² ≤ 1` for `a_m = 4^{-m} C(2m,m)`. -/
theorem central (m : ℕ) : (2 * m + 1) * m.centralBinom ^ 2 ≤ (4 ^ m) ^ 2 := by
  induction m with
  | zero => simp
  | succ m ih =>
    have h := Nat.succ_mul_centralBinom_succ m
    have h2 : (m + 1) ^ 2 * ((2 * (m + 1) + 1) * (m + 1).centralBinom ^ 2) ≤
        (m + 1) ^ 2 * (4 ^ (m + 1)) ^ 2 := by
      calc _ = (2 * m + 3) * ((m + 1) * (m + 1).centralBinom) ^ 2 := by ring
        _ = 4 * ((2 * m + 1) * (2 * m + 3)) * ((2 * m + 1) * m.centralBinom ^ 2) := by
            rw [h]; ring
        _ ≤ 4 * (2 * m + 2) ^ 2 * (4 ^ m) ^ 2 := by
            refine Nat.mul_le_mul (Nat.mul_le_mul le_rfl ?_) ih
            nlinarith
        _ = _ := by ring
    exact Nat.le_of_mul_le_mul_left h2 (by positivity)

theorem middle_sq (n : ℕ) : n * n.choose (n / 2) ^ 2 ≤ (2 ^ n) ^ 2 := by
  rcases Nat.even_or_odd' n with ⟨m, rfl | rfl⟩
  · have := central m
    rw [Nat.centralBinom] at this
    rw [show 2 * m / 2 = m by omega, pow_mul]
    refine le_trans (Nat.mul_le_mul_right _ (by omega)) this
  · -- `C(2m+1, m) = ½ C(2m+2, m+1)`
    have h := central (m + 1)
    have e : (m + 1).centralBinom = 2 * (2 * m + 1).choose m := by
      rw [Nat.centralBinom, show 2 * (m + 1) = 2 * m + 1 + 1 by ring, Nat.choose_succ_succ,
        Nat.choose_symm_half]
      ring
    rw [e] at h
    rw [show (2 * m + 1) / 2 = m by omega]
    have e2 : (4 ^ (m + 1)) ^ 2 = 4 * (2 ^ (2 * m + 1)) ^ 2 := by
      rw [show (4 : ℕ) = 2 ^ 2 by norm_num, ← pow_mul, ← pow_mul, ← pow_mul, ← pow_add]
      congr 1; ring
    rw [e2] at h
    nlinarith

theorem middle (hn : 1 ≤ n) : (n.choose (n / 2) : ℝ) ≤ 2 ^ n / √n := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have h : (n : ℝ) * (n.choose (n / 2) : ℝ) ^ 2 ≤ (2 ^ n) ^ 2 := by exact_mod_cast middle_sq n
  rw [le_div_iff₀ (Real.sqrt_pos.2 hn')]
  refine le_of_sq_le_sq ?_ (by positivity)
  rw [mul_pow, Real.sq_sqrt hn'.le]; linarith

/-! ### Step 4: the second inequality -/

/-- The sum over `i ≤ n/2` is at most `2^{n-1} + ½ C(n, ⌊n/2⌋)`, by the symmetry. -/
theorem lower_half (n : ℕ) :
    2 * ∑ i ∈ range (n / 2 + 1), n.choose i ≤ 2 ^ n + n.choose (n / 2) := by
  have hsym : ∑ i ∈ range (n / 2), n.choose i = ∑ i ∈ Ico (n - n / 2 + 1) (n + 1), n.choose i := by
    refine Finset.sum_bij' (fun i _ => n - i) (fun i _ => n - i) ?_ ?_ ?_ ?_ ?_
    · intro i hi; rw [mem_range] at hi; rw [mem_Ico]; omega
    · intro i hi; rw [mem_Ico] at hi; rw [mem_range]; omega
    · intro i hi; rw [mem_range] at hi; omega
    · intro i hi; rw [mem_Ico] at hi; omega
    · intro i hi; rw [mem_range] at hi; exact (Nat.choose_symm (by omega)).symm
  have hle : ∑ i ∈ range (n / 2 + 1), n.choose i + ∑ i ∈ Ico (n - n / 2 + 1) (n + 1), n.choose i
      ≤ 2 ^ n := by
    rw [← Nat.sum_range_choose, ← Finset.sum_range_add_sum_Ico _ (show n / 2 + 1 ≤ n + 1 by omega)]
    refine Nat.add_le_add_left (Finset.sum_le_sum_of_subset ?_) _
    intro i hi; rw [mem_Ico] at hi ⊢; omega
  rw [← hsym] at hle
  rw [Finset.sum_range_succ] at hle ⊢
  omega

theorem step4 (hn : 1 ≤ n) (D : ℕ) :
    ((∑ i ∈ range (n / 2 + D + 1), n.choose i : ℕ) : ℝ) ≤
      2 ^ n * (1 / 2 + (D + 1 / 2) / √n) := by
  have h1 : ∑ i ∈ range (n / 2 + D + 1), n.choose i ≤
      ∑ i ∈ range (n / 2 + 1), n.choose i + D * n.choose (n / 2) := by
    rw [← Finset.sum_range_add_sum_Ico _ (show n / 2 + 1 ≤ n / 2 + D + 1 by omega)]
    refine Nat.add_le_add_left ((Finset.sum_le_card_nsmul _ _ _ fun i _ =>
      Nat.choose_le_middle i n).trans (le_of_eq ?_)) _
    simp
  have h2 : (2 : ℝ) * (∑ i ∈ range (n / 2 + 1), n.choose i : ℕ) ≤ 2 ^ n + n.choose (n / 2) := by
    exact_mod_cast lower_half n
  have h1' : ((∑ i ∈ range (n / 2 + D + 1), n.choose i : ℕ) : ℝ) ≤
      (∑ i ∈ range (n / 2 + 1), n.choose i : ℕ) + D * n.choose (n / 2) := by exact_mod_cast h1
  have h3 := middle hn
  have h4 : (D : ℝ) * n.choose (n / 2) ≤ D * (2 ^ n / √n) := by gcongr
  have e : (2 : ℝ) ^ n * (1 / 2 + (D + 1 / 2) / √n) =
      2 ^ n / 2 + D * (2 ^ n / √n) + (2 ^ n / √n) / 2 := by ring
  rw [e]; linarith

/-- Over the field with two elements the parity is `x_1 + ⋯ + x_n`, of degree `1`. -/
theorem two_elements (n : ℕ) :
    (∑ i, X i : MvPolynomial (Fin n) (ZMod 2)).totalDegree ≤ 1 ∧
      ∀ x : Cube n, MvPolynomial.eval (fun i => bit (x i)) (∑ i, X i : MvPolynomial (Fin n) (ZMod 2))
        = bit (parity n x) := by
  refine ⟨totalDegree_finsetSum_le fun i _ => by simp, fun x => ?_⟩
  have h : ∑ i, (bit (x i) : ZMod 2) = (ones x : ZMod 2) := by simp [bit, ones]
  rw [map_sum]
  simp only [eval_X, h, parity]
  rcases Nat.even_or_odd (ones x) with h | h
  · rw [decide_eq_false (Nat.not_odd_iff_even.2 h), (ZMod.natCast_eq_zero_iff_even).2 h]; rfl
  · rw [decide_eq_true h, (ZMod.natCast_eq_one_iff_odd).2 h]; rfl

/-- `logic.lower-bounds.parity-degree.proof`. A polynomial of degree at most `D` over the field
with three elements is the parity on a set `G` with
`|G| ≤ ∑_{0 ≤ i ≤ n/2+D} C(n,i) ≤ 2^n (1/2 + (D+1/2)/√n)`. Over the field with two elements the
parity is a polynomial of degree at most `1`. -/
theorem certificate (n D : ℕ) (hn : 1 ≤ n) :
    (∀ P : MvPolynomial (Fin n) (ZMod 3), P.totalDegree ≤ D →
      let G := univ.filter fun x : Cube n =>
        MvPolynomial.eval (fun i => bit (x i)) P = bit (parity n x)
      G.card ≤ ∑ i ∈ range (n / 2 + D + 1), n.choose i ∧
      ((∑ i ∈ range (n / 2 + D + 1), n.choose i : ℕ) : ℝ) ≤
        2 ^ n * (1 / 2 + (D + 1 / 2) / √n)) ∧
    ∃ P : MvPolynomial (Fin n) (ZMod 2), P.totalDegree ≤ 1 ∧
      ∀ x : Cube n, MvPolynomial.eval (fun i => bit (x i)) P = bit (parity n x) :=
  ⟨fun P hP => ⟨step2 P hP, step4 hn D⟩, _, two_elements n⟩

end Arche.Lessons.LowerBounds.ParityDegree
