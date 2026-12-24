import Arche.Lessons.Quantum.Shared2

/-! ana.quantum.deutsch-jozsa.proof. -/

open Matrix
open scoped ComplexOrder
open Arche.Lessons.Quantum.Shared Arche.Lessons.Quantum.Shared2

noncomputable section
namespace Arche.Lessons.Quantum.DeutschJozsa

variable {n : ℕ}

/-- The set `{0,1}^n`. -/
abbrev Str (n : ℕ) := Fin n → Fin 2

/-- `x · y = ∑ x_i y_i`. -/
def dot (x y : Str n) : ℕ := ∑ i, (x i : ℕ) * (y i : ℕ)

/-- `√N`. -/
def len (n : ℕ) : ℂ := ((√(2 ^ n : ℝ) : ℝ) : ℂ)

/-- `W e_x = (1/√N) ∑_y (-1)^{x·y} e_y`. -/
def W (n : ℕ) : Op (Str n) := of fun y x => (len n)⁻¹ * (-1) ^ dot x y

/-- `O_f e_x = (-1)^{f(x)} e_x`. -/
def O (f : Str n → Fin 2) : Op (Str n) := diagonal fun x => (-1) ^ (f x : ℕ)

def Constant (f : Str n → Fin 2) : Prop := ∃ c, ∀ x, f x = c

/-- The value 1 is taken exactly `N/2` times. -/
def Balanced (f : Str n → Fin 2) : Prop := (Finset.univ.filter fun x => f x = 1).card = 2 ^ n / 2

theorem W_basis (x : Str n) :
    W n *ᵥ Pi.single x 1 = (len n)⁻¹ • ∑ y, (-1 : ℂ) ^ dot x y • (Pi.single y 1 : Str n → ℂ) := by
  ext y
  simp [W, Finset.sum_apply, Pi.single_apply]

theorem O_basis (f : Str n → Fin 2) (x : Str n) :
    O f *ᵥ Pi.single x 1 = (-1 : ℂ) ^ (f x : ℕ) • (Pi.single x 1 : Str n → ℂ) := by
  ext y
  by_cases h : y = x
  · subst h; simp [O, mulVec_diagonal]
  · simp [O, mulVec_diagonal, h]

theorem len_sq (n : ℕ) : len n * len n = 2 ^ n := by
  rw [len, ← Complex.ofReal_mul, Real.mul_self_sqrt (by positivity)]
  norm_num

theorem len_star (n : ℕ) : star (len n)⁻¹ = (len n)⁻¹ := by
  rw [star_inv₀, len, Complex.star_def, Complex.conj_ofReal]

theorem inv_sq (n : ℕ) : (len n)⁻¹ * (len n)⁻¹ = (2 ^ n)⁻¹ := by rw [← mul_inv, len_sq]

theorem pow_two_even (hn : 1 ≤ n) : 2 * (2 ^ n / 2) = 2 ^ n :=
  Nat.mul_div_cancel' (dvd_pow_self 2 (by omega))

/-- The state before the measurement. -/
def final (f : Str n → Fin 2) : Str n → ℂ := W n *ᵥ (O f *ᵥ (W n *ᵥ Pi.single 0 1))

/-- `O_f W e₀ = (1/√N) ∑ (-1)^{f(x)} e_x`. -/
theorem before (f : Str n → Fin 2) (x : Str n) :
    (O f *ᵥ (W n *ᵥ Pi.single 0 1)) x = (len n)⁻¹ * (-1) ^ (f x : ℕ) := by
  have w : (W n *ᵥ Pi.single 0 1) x = (len n)⁻¹ := by
    rw [mulVec_single_one]
    simp [W, dot]
  rw [O, mulVec_diagonal, w, mul_comm]

/-- Step 1: the coefficient of `e₀` in `W O_f W e₀`. -/
theorem amplitude (f : Str n → Fin 2) : final f 0 = (2 ^ n)⁻¹ * ∑ x, (-1 : ℂ) ^ (f x : ℕ) := by
  rw [final, mulVec, dotProduct, Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [before, ← inv_sq]
  simp [W, dot]
  ring

/-- For a constant function the sum of the signs is `±N`. -/
theorem sum_constant {f : Str n → Fin 2} (h : Constant f) :
    ∑ x, (-1 : ℂ) ^ (f x : ℕ) = 2 ^ n ∨ ∑ x, (-1 : ℂ) ^ (f x : ℕ) = -2 ^ n := by
  obtain ⟨c, hc⟩ := h
  simp only [hc]
  fin_cases c <;> simp

/-- For a balanced function the sum of the signs is 0. -/
theorem sum_balanced (hn : 1 ≤ n) {f : Str n → Fin 2} (h : Balanced f) :
    ∑ x, (-1 : ℂ) ^ (f x : ℕ) = 0 := by
  have e (x : Str n) : (-1 : ℂ) ^ (f x : ℕ) = 1 - 2 * if f x = 1 then 1 else 0 := by
    generalize f x = c
    fin_cases c <;> norm_num
  simp only [e, Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_boole]
  rw [h]
  have := pow_two_even hn
  have c : (2 : ℂ) * ((2 ^ n / 2 : ℕ) : ℂ) = 2 ^ n := by exact_mod_cast this
  rw [c]
  simp

/-- `∑_y (-1)^{(x+x')·y}` is 0 for `x ≠ x'`: the sum is a product over the coordinates. -/
theorem character_sum (x x' : Str n) :
    ∑ y, (-1 : ℂ) ^ dot x y * (-1) ^ dot x' y = if x = x' then 2 ^ n else 0 := by
  have e (y : Str n) : (-1 : ℂ) ^ dot x y * (-1) ^ dot x' y =
      ∏ i, (-1 : ℂ) ^ (((x i : ℕ) + (x' i : ℕ)) * (y i : ℕ)) := by
    rw [← pow_add, dot, dot, ← Finset.sum_add_distrib, Finset.prod_pow_eq_pow_sum]
    exact congrArg _ (Finset.sum_congr rfl fun i _ => (add_mul _ _ _).symm)
  simp only [e]
  rw [← Fintype.prod_sum fun i (b : Fin 2) => (-1 : ℂ) ^ (((x i : ℕ) + (x' i : ℕ)) * (b : ℕ))]
  have factor (a b : Fin 2) :
      ∑ c : Fin 2, (-1 : ℂ) ^ (((a : ℕ) + (b : ℕ)) * (c : ℕ)) = if a = b then 2 else 0 := by
    fin_cases a <;> fin_cases b <;> norm_num [Fin.sum_univ_two]
  simp only [factor]
  split_ifs with h
  · subst h; simp
  · obtain ⟨i, hi⟩ := Function.ne_iff.mp h
    exact Finset.prod_eq_zero (Finset.mem_univ i) (ite_eq_right hi)

/-- `W` preserves inner products. -/
theorem W_isometry (n : ℕ) : (W n)ᴴ * W n = 1 := by
  ext x x'
  have e (y : Str n) : (W n)ᴴ x y * W n y x' =
      (2 ^ n)⁻¹ * ((-1 : ℂ) ^ dot x y * (-1) ^ dot x' y) := by
    rw [conjTranspose_apply, W, of_apply, of_apply, star_mul', len_star, star_pow, star_neg, star_one,
      ← inv_sq]
    ring
  rw [Matrix.mul_apply, Finset.sum_congr rfl fun y _ => e y, ← Finset.mul_sum, character_sum,
    Matrix.one_apply]
  split_ifs <;> simp

theorem O_isometry (f : Str n → Fin 2) : (O f)ᴴ * O f = 1 := by
  rw [O, diagonal_conjTranspose, diagonal_mul_diagonal, ← diagonal_one]
  congr 1
  funext x
  rw [Pi.star_apply, star_pow, star_neg, star_one, ← mul_pow]
  simp

theorem isometry_unit {ι : Type*} [Fintype ι] [DecidableEq ι] {A : Op ι} (hA : Aᴴ * A = 1) {v : ι → ℂ}
    (hv : IsUnitVec v) : IsUnitVec (A *ᵥ v) := by
  rw [IsUnitVec, star_mulVec, ← dotProduct_mulVec, mulVec_mulVec, hA, one_mulVec]
  exact hv

/-- So the squares of the coefficients are probabilities. -/
theorem final_unit (f : Str n → Fin 2) : IsUnitVec (final f) :=
  isometry_unit (W_isometry n) (isometry_unit (O_isometry f) (isometry_unit (W_isometry n)
    ((standard_orthonormal (0 : Str n) 0).trans (ite_eq_left rfl))))

/-! Step 2. An ordinary method asks for values of `f` one after another. Each question may depend on
the answers before it. -/

/-- A method: give an answer (`true` means constant), or ask for `f x` and go on accordingly. -/
inductive Method (n : ℕ) : Type
  | answer (b : Bool) : Method n
  | ask (x : Str n) (next : Fin 2 → Method n) : Method n

namespace Method

/-- The answer for `f`. -/
def run (f : Str n → Fin 2) : Method n → Bool
  | answer b => b
  | ask x next => run f (next (f x))

/-- The places whose values are asked for when the function is `f`. -/
def asked (f : Str n → Fin 2) : Method n → Finset (Str n)
  | answer _ => ∅
  | ask x next => insert x (asked f (next (f x)))

/-- The number of questions in the worst case. -/
def depth : Method n → ℕ
  | answer _ => 0
  | ask _ next => max (depth (next 0)) (depth (next 1)) + 1

/-- The method is always right: for every constant or balanced `f` it tells which of the two holds. -/
def Right (t : Method n) : Prop :=
  ∀ f : Str n → Fin 2, (Constant f → t.run f = true) ∧ (Balanced f → t.run f = false)

theorem card_asked_le (f : Str n → Fin 2) (t : Method n) : (t.asked f).card ≤ t.depth := by
  induction t with
  | answer b => simp [asked]
  | ask x next ih =>
    refine (Finset.card_insert_le _ _).trans (Nat.add_le_add_right ?_ 1)
    refine (ih (f x)).trans ?_
    generalize f x = c
    fin_cases c
    · exact le_max_left _ _
    · exact le_max_right _ _

/-- The answer depends only on the values that were asked for. -/
theorem run_congr {f g : Str n → Fin 2} (t : Method n) (h : ∀ x ∈ t.asked f, f x = g x) :
    t.run f = t.run g := by
  induction t with
  | answer b => rfl
  | ask x next ih =>
    rw [run, run, ← h x (Finset.mem_insert_self _ _)]
    exact ih (f x) fun y hy => h y (Finset.mem_insert_of_mem hy)

/-- After at most `N/2` values, all of them 0, the function can still be constant or balanced. -/
theorem lower {t : Method n} (hn : 1 ≤ n) (h : t.Right) : 2 ^ n / 2 + 1 ≤ (t.asked 0).card := by
  by_contra hc
  have even := pow_two_even hn
  have room : 2 ^ n / 2 ≤ (t.asked 0)ᶜ.card := by
    rw [Finset.card_compl]
    simp only [Fintype.card_pi, Fintype.card_fin, Finset.prod_const, Finset.card_univ]
    omega
  obtain ⟨T, hT, cT⟩ := Finset.exists_subset_card_eq room
  let g : Str n → Fin 2 := fun x => if x ∈ T then 1 else 0
  have bal : Balanced g := by
    rw [Balanced, ← cT]
    congr 1
    ext x
    simp [g]
  have same : t.run 0 = t.run g := run_congr t fun x hx => by
    have : x ∉ T := fun h => Finset.mem_compl.mp (hT h) hx
    simp [g, this]
  rw [(h 0).1 ⟨0, fun _ => rfl⟩, (h g).2 bal] at same
  exact absurd same (by decide)

/-- Compare the values at the places of a list with `b`. -/
def scan (b : Fin 2) : List (Str n) → Method n
  | [] => answer true
  | x :: l => ask x fun a => if a = b then scan b l else answer false

theorem scan_run (f : Str n → Fin 2) (b : Fin 2) (l : List (Str n)) :
    (scan b l).run f = true ↔ ∀ x ∈ l, f x = b := by
  induction l with
  | nil => simp [scan, run]
  | cons x l ih =>
    rw [scan, run, List.forall_mem_cons]
    split_ifs with h
    · simp [h, ih]
    · simp [h, run]

theorem scan_depth (b : Fin 2) (l : List (Str n)) : (scan b l).depth ≤ l.length := by
  induction l with
  | nil => simp [scan, depth]
  | cons x l ih =>
    rw [scan, depth, List.length_cons]
    refine Nat.add_le_add_right (max_le ?_ ?_) 1 <;> split_ifs <;> simp [depth, ih]

/-- `N/2 + 1` questions are enough: ask for so many different values and compare them. -/
theorem enough (hn : 1 ≤ n) : ∃ t : Method n, t.Right ∧ t.depth ≤ 2 ^ n / 2 + 1 := by
  have even := pow_two_even hn
  have pos : 0 < 2 ^ n := by positivity
  have total : Fintype.card (Str n) = 2 ^ n := by simp
  obtain ⟨S, -, cS⟩ := Finset.exists_subset_card_eq (s := (Finset.univ : Finset (Str n)))
    (n := 2 ^ n / 2 + 1) (by rw [Finset.card_univ, total]; omega)
  obtain ⟨x, l, hl⟩ : ∃ x l, S.toList = x :: l := by
    rcases h : S.toList with _ | ⟨x, l⟩
    · have := congrArg List.length h
      rw [Finset.length_toList, cS] at this
      simp at this
    · exact ⟨x, l, rfl⟩
  have len : l.length + 1 = 2 ^ n / 2 + 1 := by
    rw [← cS, ← Finset.length_toList, hl, List.length_cons]
  refine ⟨ask x fun b => scan b l, fun f => ⟨fun ⟨c, hc⟩ => ?_, fun hf => ?_⟩, ?_⟩
  · rw [run, scan_run]
    exact fun y _ => (hc y).trans (hc x).symm
  · rw [run, ← Bool.not_eq_true, scan_run]
    intro h
    have all : ∀ y ∈ S, f y = f x := fun y hy => by
      rw [← Finset.mem_toList, hl, List.mem_cons] at hy
      rcases hy with rfl | hy
      · rfl
      · exact h y hy
    have split := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Str n)))
      (fun y => f y = 1)
    rw [hf, Finset.card_univ, total] at split
    by_cases h1 : f x = 1
    · have : S ⊆ Finset.univ.filter fun y => f y = 1 := fun y hy =>
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, (all y hy).trans h1⟩
      have := Finset.card_le_card this
      rw [hf] at this
      omega
    · have : S ⊆ Finset.univ.filter fun y => ¬ f y = 1 := fun y hy =>
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun e => h1 ((all y hy).symm.trans e)⟩
      have := Finset.card_le_card this
      omega
  · rw [depth, ← len]
    exact Nat.add_le_add_right (max_le (scan_depth _ _) (scan_depth _ _)) 1

end Method

/-- ana.quantum.deutsch-jozsa.proof. -/
theorem deutsch_jozsa (hn : 1 ≤ n) :
    (∀ f : Str n → Fin 2,
      IsState (ketbra (final f)) ∧
      IsMeasurement (fun x : Str n => ketbra (Pi.single x 1 : Str n → ℂ)) ∧
      final f 0 = (2 ^ n)⁻¹ * ∑ x, (-1 : ℂ) ^ (f x : ℕ) ∧
      (Constant f → mean (ketbra (final f)) (ketbra (Pi.single 0 1)) = 1) ∧
      (Balanced f → mean (ketbra (final f)) (ketbra (Pi.single 0 1)) = 0)) ∧
    (∀ t : Method n, t.Right → ∃ f : Str n → Fin 2, (Constant f ∨ Balanced f) ∧
      2 ^ n / 2 + 1 ≤ (t.asked f).card) ∧
    (∀ t : Method n, t.depth ≤ 2 ^ n / 2 → ¬ t.Right) ∧
    ∃ t : Method n, t.Right ∧ t.depth ≤ 2 ^ n / 2 + 1 := by
  refine ⟨fun f => ⟨ketbra_state (final_unit f), standard_measurement, amplitude f, fun h => ?_,
    fun h => ?_⟩, fun t ht => ⟨0, Or.inl ⟨0, fun _ => rfl⟩, Method.lower hn ht⟩, fun t ht h => ?_,
    Method.enough hn⟩
  · rw [prob_coord, amplitude]
    rcases sum_constant h with e | e <;> rw [e] <;> simp
  · rw [prob_coord, amplitude, sum_balanced hn h]
    simp
  · have := (Method.lower hn h).trans (Method.card_asked_le 0 t)
    omega

end Arche.Lessons.Quantum.DeutschJozsa
