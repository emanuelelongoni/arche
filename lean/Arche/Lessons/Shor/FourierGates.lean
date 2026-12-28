import Arche.Lessons.Shor.Shared
import Mathlib.LinearAlgebra.Matrix.Hermitian
import Mathlib.LinearAlgebra.UnitaryGroup
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Algebra.Order.Group.Unbundled.Int
import Mathlib.Tactic

/-!
# The Fourier transform in a few small steps

`ana.quantum.fourier-gates.proof`. The space `H` of `n` quantum bits, the tensor product of `n`
copies of `ℂ²`, is modelled by the functions `(Fin n → Fin 2) → ℂ` on bit strings: the vector
`e_{x₁} ⊗ ⋯ ⊗ e_{xₙ}` is the indicator of the string `x`, and the tensor product of vectors
`v₁, …, vₙ` of `ℂ² = (Fin 2 → ℂ)` is `b ↦ ∏ₖ vₖ (bₖ)`. The bit with the number `k` of the prose is
the index `k - 1 : Fin n`, and the string `b` stands for the number `val b = ∑ bₖ 2^{n-1-k}`.
The map `Φ` is the matrix `M`; it is unitary when `M ∈ unitaryGroup`, that is `Mᴴ M = 1`.
-/

open Finset Real

namespace Arche.Lessons.Shor.FourierGates

open Shared

variable {n : ℕ}

/-- Bit strings of length `n`; the index `k : Fin n` is the bit `k + 1` of the prose. -/
abbrev Bits (n : ℕ) := Fin n → Fin 2

/-- Vectors of `H`, in the coordinates of the basis `e_x`. -/
abbrev Vec (n : ℕ) := Bits n → ℂ

/-- The number `x = ∑ₖ xₖ 2^{n-k}` (with `k` from `1`) of a bit string. -/
def val (b : Bits n) : ℕ := ∑ k, (b k : ℕ) * 2 ^ (n - 1 - k)

/-- The basis vector `e_x`. -/
def e (a : Bits n) : Vec n := Pi.single a 1

/-- The tensor product of `n` vectors of `ℂ²`. -/
def tens (v : Fin n → Fin 2 → ℂ) : Vec n := fun b => ∏ k, v k (b k)

/-- The matrix of `Φ`: `Φ e_x = N^{-1/2} ∑_y e^{2πixy/N} e_y`. -/
noncomputable def M (n : ℕ) : Matrix (Bits n) (Bits n) ℂ :=
  fun y x => (1 / Real.sqrt (2 ^ n) : ℝ) * ex (val x * val y / 2 ^ n)

/-- The map `Φ`. -/
noncomputable def Φ (n : ℕ) : Vec n →ₗ[ℂ] Vec n := Matrix.mulVecLin (M n)

/-- The factor `(e₀ + e^{2πiϑₖ} e₁)/√2` with `ϑₖ = x / 2^k`, for the bit `k` (index `k - 1`). -/
noncomputable def factor (x : ℕ) (k : Fin n) : Fin 2 → ℂ :=
  fun t => (1 / Real.sqrt 2 : ℝ) * ex (t * (x / 2 ^ ((k : ℕ) + 1)))

/-- `val b = ∑ b_i 2^i` with the bits read in the reverse order: so `val` is a bijection onto
`{0, …, 2^n - 1}`. -/
lemma val_eq (b : Bits n) : val b = (finFunctionFinEquiv (b ∘ Fin.rev) : ℕ) := by
  rw [finFunctionFinEquiv_apply, val]
  rw [← Equiv.sum_comp (Fin.revPerm (n := n))]
  refine sum_congr rfl fun k _ => ?_
  simp [Fin.revPerm, Fin.val_rev]
  left; omega

lemma val_injective : Function.Injective (val (n := n)) := by
  intro a b h
  rw [val_eq, val_eq] at h
  have := finFunctionFinEquiv.injective (Fin.ext h)
  funext k
  have := congrFun this (Fin.rev k)
  simpa using this

lemma val_lt (b : Bits n) : val b < 2 ^ n := by
  rw [val_eq]; exact (finFunctionFinEquiv (b ∘ Fin.rev)).2

/-- `val b / 2^n = ∑ₖ bₖ / 2^{k}` (with `k` from `1`). -/
lemma val_div (b : Bits n) : (val b : ℝ) / 2 ^ n = ∑ k : Fin n, (b k : ℝ) / 2 ^ ((k : ℕ) + 1) := by
  rw [val, Nat.cast_sum, sum_div]
  refine sum_congr rfl fun k _ => ?_
  have hk := k.2
  push_cast
  rw [div_eq_div_iff (by positivity) (by positivity), mul_assoc, ← pow_add,
    show n - 1 - (k : ℕ) + ((k : ℕ) + 1) = n by omega]

/-- Step 1, part (a): `Φ e_x = ⊗ₖ (e₀ + e^{2πiϑₖ} e₁)/√2` with `ϑₖ = x / 2^k`. -/
theorem part_a (a : Bits n) : Φ n (e a) = tens (factor (val a)) := by
  funext y
  have hcol : Φ n (e a) y = M n y a := by
    simp only [Φ, e, Matrix.mulVecLin_apply, Matrix.mulVec_single_one, Matrix.col_apply]
  have hsq : Real.sqrt (2 ^ n) = Real.sqrt 2 ^ n := by
    rw [show (2 : ℝ) ^ n = (Real.sqrt 2 ^ n) ^ 2 by
      rw [← pow_mul, mul_comm, pow_mul, Real.sq_sqrt (by norm_num)]]
    exact Real.sqrt_sq (by positivity)
  have hex : ex (val a * val y / 2 ^ n) = ∏ k, ex ((y k : ℕ) * (val a / 2 ^ ((k : ℕ) + 1))) := by
    rw [← ex_sum]; congr 1
    rw [mul_div_assoc, val_div, mul_sum]
    refine sum_congr rfl fun k _ => ?_
    ring
  rw [hcol, M, tens]
  simp only [factor]
  rw [prod_mul_distrib, prod_const, card_univ, Fintype.card_fin, ← hex, hsq]
  push_cast
  ring

lemma M_eq (a y : Bits n) : M n y a = tens (factor (val a)) y := by
  rw [← part_a]
  simp only [Φ, e, Matrix.mulVecLin_apply, Matrix.mulVec_single_one, Matrix.col_apply]

lemma star_ex (t : ℝ) : star (ex t) = ex (-t) := by
  unfold ex
  rw [show star (Complex.exp (2 * π * t * Complex.I)) =
    (starRingEnd ℂ) (Complex.exp (2 * π * t * Complex.I)) from rfl, ← Complex.exp_conj]
  congr 1; simp only [map_mul, Complex.conj_ofReal, Complex.conj_I, map_ofNat]; push_cast; ring

/-- The inner product of the factors with the number `k` of `Φ e_x` and `Φ e_{x'}` is
`(1 + e^{2πi(x' - x)/2^k}) / 2`. -/
lemma inner_factor (x x' : ℕ) (k : Fin n) :
    ∑ t : Fin 2, star (factor x k t) * factor x' k t =
      (1 / 2 : ℂ) * (1 + ex (((x' : ℝ) - x) / 2 ^ ((k : ℕ) + 1))) := by
  simp only [Fin.sum_univ_two, factor, star_mul', star_ex, Complex.star_def, Complex.conj_ofReal]
  have h2 : ((1 / Real.sqrt 2 : ℝ) : ℂ) * ((1 / Real.sqrt 2 : ℝ) : ℂ) = 1 / 2 := by
    rw [← Complex.ofReal_mul, div_mul_div_comm, one_mul, Real.mul_self_sqrt (by norm_num)]
    push_cast; ring
  have h0 : ex (-(((0 : Fin 2) : ℕ) * ((x : ℝ) / 2 ^ ((k : ℕ) + 1)))) *
      ex (((0 : Fin 2) : ℕ) * ((x' : ℝ) / 2 ^ ((k : ℕ) + 1))) = 1 := by
    simp only [Fin.val_zero, Nat.cast_zero, zero_mul, neg_zero]
    rw [show ex 0 = 1 by simpa using ex_int 0]; ring
  have h1 : ex (-(((1 : Fin 2) : ℕ) * ((x : ℝ) / 2 ^ ((k : ℕ) + 1)))) *
      ex (((1 : Fin 2) : ℕ) * ((x' : ℝ) / 2 ^ ((k : ℕ) + 1))) = ex (((x' : ℝ) - x) / 2 ^ ((k : ℕ) + 1)) := by
    rw [← ex_add]; congr 1; simp; ring
  calc _ = ((1 / Real.sqrt 2 : ℝ) : ℂ) * ((1 / Real.sqrt 2 : ℝ) : ℂ) *
        (ex (-(((0 : Fin 2) : ℕ) * ((x : ℝ) / 2 ^ ((k : ℕ) + 1)))) *
          ex (((0 : Fin 2) : ℕ) * ((x' : ℝ) / 2 ^ ((k : ℕ) + 1))) +
        ex (-(((1 : Fin 2) : ℕ) * ((x : ℝ) / 2 ^ ((k : ℕ) + 1)))) *
          ex (((1 : Fin 2) : ℕ) * ((x' : ℝ) / 2 ^ ((k : ℕ) + 1)))) := by ring
    _ = _ := by rw [h2, h0, h1]

/-- Step 2: the vectors `Φ e_x` are orthonormal, so `Φ` is unitary. -/
theorem unitary : M n ∈ Matrix.unitaryGroup (Bits n) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff']
  ext a a'
  rw [Matrix.mul_apply]
  simp only [Matrix.star_apply, M_eq, tens, star_prod]
  simp_rw [← prod_mul_distrib]
  rw [← Fintype.prod_sum (fun k t => star (factor (val a) k t) * factor (val a') k t)]
  simp_rw [inner_factor]
  by_cases h : a = a'
  · subst h
    simp only [sub_self, zero_div, show ex 0 = 1 by simpa using ex_int 0, Matrix.one_apply_eq]
    norm_num
  · rw [Matrix.one_apply_ne h]
    -- the highest power `2^m` of `2` that divides `x' - x` has `m < n`
    set d : ℤ := (val a' : ℤ) - val a with hd
    have hd0 : d ≠ 0 := by
      rw [hd, sub_ne_zero]; intro h'; exact h (val_injective (by exact_mod_cast h'.symm))
    obtain ⟨m, o, ho, hmo⟩ := Nat.exists_eq_two_pow_mul_odd (Int.natAbs_ne_zero.mpr hd0)
    have hm : m < n := by
      have h1 : d.natAbs < 2 ^ n := by
        have := val_lt a; have := val_lt a'; rw [hd]; omega
      have h2 : 2 ^ m ≤ d.natAbs := by
        rw [hmo]; exact Nat.le_mul_of_pos_right _ ho.pos
      exact (Nat.pow_lt_pow_iff_right (by norm_num)).mp (lt_of_le_of_lt h2 h1)
    apply prod_eq_zero (i := ⟨m, hm⟩) (mem_univ _)
    -- `(x' - x) / 2^{m+1}` is an odd multiple of `1/2`
    obtain ⟨q, rfl⟩ := ho
    have hdq : (d : ℝ) / 2 ^ (m + 1) = (d.sign * q : ℤ) + d.sign * (1 / 2 : ℝ) := by
      have : (d : ℝ) = ((d.sign * (d.natAbs : ℤ) : ℤ) : ℝ) := by rw [Int.sign_mul_natAbs]
      rw [this, hmo]; push_cast; field_simp; ring
    have hsign : d.sign = 1 ∨ d.sign = -1 := by
      rcases lt_or_gt_of_ne hd0 with h' | h'
      · right; exact Int.sign_eq_neg_one_of_neg h'
      · left; exact Int.sign_eq_one_of_pos h'
    have hex : ex ((d : ℝ) / 2 ^ (m + 1)) = -1 := by
      rw [hdq, ex_add, ex_int, one_mul]
      rcases hsign with h' | h'
      · rw [h']; simpa using ex_half
      · rw [h']
        rw [show (((-1 : ℤ) : ℝ) * (1 / 2)) = (((-1 : ℤ) : ℝ)) + 1 / 2 by push_cast; ring, ex_add, ex_int,
          one_mul, ex_half]
    have : ((val a' : ℝ) - val a) = d := by rw [hd]; push_cast; ring
    rw [this, hex]; ring

/-! ### Part (b): the gates -/

/-- The operator `W` on the bit `j`: `W e₀ = (e₀ + e₁)/√2`, `W e₁ = (e₀ - e₁)/√2`. -/
noncomputable def Wg (j : Fin n) : Vec n →ₗ[ℂ] Vec n where
  toFun v b := ((1 / Real.sqrt 2 : ℝ) : ℂ) *
    (v (Function.update b j 0) + (if b j = 0 then 1 else -1) * v (Function.update b j 1))
  map_add' v w := by funext b; simp only [Pi.add_apply]; ring
  map_smul' c v := by funext b; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; ring

/-- The multiplier of the operator `C_{j,l}`: `e^{2πi/2^{l-j+1}}` if both bits are `1`. -/
noncomputable def mult (j l : Fin n) (b : Bits n) : ℂ :=
  if b j = 1 ∧ b l = 1 then ex (1 / 2 ^ ((l : ℕ) - j + 1)) else 1

/-- The operator `C_{j,l}` on the bits `j` and `l`. -/
noncomputable def Cg (j l : Fin n) : Vec n →ₗ[ℂ] Vec n where
  toFun v b := mult j l b * v b
  map_add' v w := by funext b; simp only [Pi.add_apply]; ring
  map_smul' c v := by funext b; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; ring

/-- The exchange of the bits `j` and `l`. -/
def Xg (j l : Fin n) : Vec n →ₗ[ℂ] Vec n where
  toFun v b := v (b ∘ Equiv.swap j l)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- The operator that reverses the order of the bits. -/
def Rev (n : ℕ) : Vec n →ₗ[ℂ] Vec n where
  toFun v b := v (b ∘ Fin.rev)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- The gates: `W` on one bit, `C` and the exchange `X` on two bits. -/
inductive Gate (n : ℕ)
  | W (j : Fin n)
  | C (j l : Fin n)
  | X (j l : Fin n)

noncomputable def Gate.lin : Gate n → (Vec n →ₗ[ℂ] Vec n)
  | .W j => Wg j
  | .C j l => Cg j l
  | .X j l => Xg j l

def Gate.isW : Gate n → Bool
  | .W _ => true
  | _ => false

def Gate.isC : Gate n → Bool
  | .C _ _ => true
  | _ => false

/-- The gates of a list applied one after the other, the first one first. -/
noncomputable def run : List (Gate n) → (Vec n →ₗ[ℂ] Vec n)
  | [] => LinearMap.id
  | g :: gs => (run gs).comp g.lin

lemma run_cons (g : Gate n) (gs : List (Gate n)) (v : Vec n) : run (g :: gs) v = run gs (g.lin v) :=
  rfl

lemma run_append (L₁ L₂ : List (Gate n)) (v : Vec n) : run (L₁ ++ L₂) v = run L₂ (run L₁ v) := by
  induction L₁ generalizing v with
  | nil => rfl
  | cons g gs ih => rw [List.cons_append, run_cons, ih, run_cons]

/-- The bits after `j`. -/
def after (j : Fin n) : List (Fin n) := (List.finRange n).filter fun l => decide (j < l)

/-- One stage: `W` on the bit `j`, then `C_{j,l}` for `l = j + 1, …, n - 1`. -/
def stage (j : Fin n) : List (Gate n) := Gate.W j :: (after j).map (Gate.C j)

/-- The stages for the bits `0, …, J - 1`. -/
def upTo (n J : ℕ) : List (Gate n) :=
  (List.range J).flatMap fun j => if h : j < n then stage ⟨j, h⟩ else []

/-- The circuit: all `n` stages. -/
def circuit (n : ℕ) : List (Gate n) := upTo n n

/-- The `⌊n/2⌋` exchanges of the bits `j` and `n - 1 - j`, `j < n/2`. -/
def swaps (n : ℕ) : List (Gate n) :=
  (List.range (n / 2)).flatMap fun j => if h : j < n then [Gate.X ⟨j, h⟩ ⟨n - 1 - j, by omega⟩] else []

lemma upTo_succ (J : ℕ) (hJ : J < n) : upTo n (J + 1) = upTo n J ++ stage ⟨J, hJ⟩ := by
  rw [upTo, List.range_succ, List.flatMap_append, ← upTo]; simp [hJ]

lemma run_C (j : Fin n) (L : List (Fin n)) (v : Vec n) :
    run (L.map (Gate.C j)) v = fun b => (L.map fun l => mult j l b).prod * v b := by
  induction L generalizing v with
  | nil => funext b; simp [run]
  | cons l L ih =>
    rw [List.map_cons, run_cons, ih]
    funext b
    simp only [Gate.lin, Cg, LinearMap.coe_mk, AddHom.coe_mk, List.map_cons, List.prod_cons]
    ring

lemma after_prod (j : Fin n) (f : Fin n → ℂ) : ((after j).map f).prod = ∏ l ∈ Ioi j, f l := by
  unfold after
  rw [← List.prod_toFinset _ ((List.nodup_finRange n).filter _)]
  congr 1; ext l; simp

/-- The state after the stages of the bits `k < J`: the bits `k < J` carry the factor with
`ϑ_{n-k}`, the others are still `e_{a_k}`. -/
noncomputable def St (a : Bits n) (J : ℕ) : Vec n := fun b =>
  (∏ k ∈ univ.filter (fun k : Fin n => (k : ℕ) < J),
    ((1 / Real.sqrt 2 : ℝ) : ℂ) * ex ((b k : ℕ) * (val a / 2 ^ (n - k)))) *
  (if ∀ k : Fin n, J ≤ k → b k = a k then 1 else 0)

lemma St_zero (a : Bits n) : St a 0 = e a := by
  funext b
  by_cases h : b = a
  · subst h; simp [St, e]
  · simp only [St, e, Pi.single_eq_of_ne h]
    simp only [Nat.not_lt_zero, filter_false, prod_empty, one_mul, zero_le, true_imp_iff]
    rw [ite_eq_right_iff]; intro h'; exact absurd (funext h') h

/-- Modulo `1`, `x / 2^{n-j} ≡ x_j/2 + ∑_{l>j} x_l / 2^{l-j+1}` (with `0`-based indices), as an
identity of exponentials for a bit `t`. -/
lemma ex_split (a : Bits n) (j : Fin n) (t : ℕ) :
    ex (t * (val a / 2 ^ (n - j))) =
      ex (t * a j / 2) * ∏ l ∈ Ioi j, ex (t * a l / 2 ^ ((l : ℕ) - j + 1)) := by
  have hterm : ∀ l : Fin n, ex (t * ((a l : ℕ) * 2 ^ (n - 1 - l) / 2 ^ (n - j))) =
      if (l : ℕ) < j then 1 else if l = j then ex (t * a j / 2)
        else ex (t * a l / 2 ^ ((l : ℕ) - j + 1)) := by
    intro l
    have hl := l.2; have hj := j.2
    split_ifs with h1 h2
    · rw [show (t : ℝ) * ((a l : ℕ) * 2 ^ (n - 1 - l) / 2 ^ (n - j)) =
          ((t * (a l : ℕ) * 2 ^ ((j : ℕ) - 1 - l) : ℕ) : ℤ) by
        push_cast
        rw [show n - 1 - (l : ℕ) = ((j : ℕ) - 1 - l) + (n - j) by omega, pow_add]
        field_simp]
      exact ex_int _
    · subst h2; congr 1
      rw [show n - (l : ℕ) = (n - 1 - l) + 1 by omega, pow_succ]
      field_simp
    · have hjl : (j : ℕ) < l := by
        rcases lt_trichotomy (l : ℕ) j with h | h | h
        · exact absurd h h1
        · exact absurd (Fin.ext h) h2
        · exact h
      congr 1
      rw [show n - (j : ℕ) = (n - 1 - l) + ((l : ℕ) - j + 1) by omega, pow_add]
      field_simp
  have hval : (t : ℝ) * (val a / 2 ^ (n - j)) =
      ∑ l, (t : ℝ) * ((a l : ℕ) * 2 ^ (n - 1 - l) / 2 ^ (n - j)) := by
    rw [val, Nat.cast_sum, sum_div, mul_sum]; push_cast; rfl
  rw [hval, ex_sum]
  simp_rw [hterm]
  have hsplit : ∀ l : Fin n, (if (l : ℕ) < j then (1 : ℂ) else if l = j then ex (t * a j / 2)
        else ex (t * a l / 2 ^ ((l : ℕ) - j + 1))) =
      (if l = j then ex (t * a j / 2) else 1) *
        (if j < l then ex (t * a l / 2 ^ ((l : ℕ) - j + 1)) else 1) := by
    intro l
    rcases lt_trichotomy (l : ℕ) j with h | h | h
    · have h' : l ≠ j := fun e => by rw [e] at h; exact lt_irrefl _ h
      have h'' : ¬ j < l := fun e => by rw [Fin.lt_def] at e; omega
      simp [h, h', h'']
    · have h' : l = j := Fin.ext h
      subst h'; simp
    · have h' : l ≠ j := fun e => by rw [e] at h; exact lt_irrefl _ h
      have h'' : j < l := Fin.lt_def.mpr h
      simp [h', h'', show ¬ (l : ℕ) < j by omega]
  simp_rw [hsplit]
  rw [prod_mul_distrib, prod_ite_eq' univ j]
  simp only [mem_univ, ite_true]
  rw [← prod_filter]
  congr 2
  ext l; simp

/-- The factor with `ϑ_{n-k}` (`0`-based `k`) carried by the bit `k` after its stage. -/
noncomputable def fac (a : Bits n) (b : Bits n) (k : Fin n) : ℂ :=
  ((1 / Real.sqrt 2 : ℝ) : ℂ) * ex ((b k : ℕ) * (val a / 2 ^ (n - k)))

/-- Apply `W` to the bit `J`: its factor becomes `(e₀ + e^{2πi x_J/2} e₁)/√2`. -/
lemma W_St (a : Bits n) (J : Fin n) (b : Bits n) :
    Wg J (St a J) b = (∏ k ∈ univ.filter (fun k : Fin n => (k : ℕ) < J), fac a b k) *
      (((1 / Real.sqrt 2 : ℝ) : ℂ) * ex ((b J : ℕ) * (a J : ℕ) / 2)) *
      (if ∀ k : Fin n, J < k → b k = a k then 1 else 0) := by
  have hP : ∀ t : Fin 2, (∏ k ∈ univ.filter (fun k : Fin n => (k : ℕ) < J),
      ((1 / Real.sqrt 2 : ℝ) : ℂ) * ex (((Function.update b J t) k : ℕ) * (val a / 2 ^ (n - k)))) =
      ∏ k ∈ univ.filter (fun k : Fin n => (k : ℕ) < J), fac a b k := by
    intro t
    refine prod_congr rfl fun k hk => ?_
    have : k ≠ J := by
      intro h; simp only [mem_filter, mem_univ, true_and] at hk; rw [h] at hk; exact lt_irrefl _ hk
    rw [Function.update_of_ne this]; rfl
  have hI : ∀ t : Fin 2, (∀ k : Fin n, (J : ℕ) ≤ k → (Function.update b J t) k = a k) ↔
      (t = a J ∧ ∀ k : Fin n, J < k → b k = a k) := by
    intro t
    constructor
    · intro h
      refine ⟨by simpa using h J le_rfl, fun k hk => ?_⟩
      have := h k (le_of_lt (Fin.lt_def.mp hk))
      rwa [Function.update_of_ne (ne_of_gt hk)] at this
    · rintro ⟨rfl, h⟩ k hk
      rcases eq_or_ne k J with rfl | hne
      · simp
      · rw [Function.update_of_ne hne]
        exact h k (Fin.lt_def.mpr (lt_of_le_of_ne hk (fun e => hne (Fin.ext e.symm))))
  simp only [Wg, LinearMap.coe_mk, AddHom.coe_mk, St, hP]
  have h0 : ex 0 = 1 := by simpa using ex_int 0
  have hfin : ∀ x : Fin 2, x = 0 ∨ x = 1 := by
    intro x; rw [Fin.ext_iff, Fin.ext_iff]; have := x.isLt; simp; omega
  have hI0 := hI 0
  have hI1 := hI 1
  by_cases hb : ∀ k : Fin n, J < k → b k = a k
  · rcases hfin (a J) with ha | ha
    · have h0' := hI0.mpr ⟨ha.symm, hb⟩
      have h1' : ¬ (∀ k : Fin n, (J : ℕ) ≤ k → Function.update b J 1 k = a k) :=
        fun h => absurd ((hI1.mp h).1.trans ha) (by decide)
      rw [ite_eq_left h0', ite_eq_right h1', ite_eq_left hb, ha]
      simp [h0]; ring
    · have h0' : ¬ (∀ k : Fin n, (J : ℕ) ≤ k → Function.update b J 0 k = a k) :=
        fun h => absurd ((hI0.mp h).1.trans ha) (by decide)
      have h1' := hI1.mpr ⟨ha.symm, hb⟩
      rw [ite_eq_right h0', ite_eq_left h1', ite_eq_left hb, ha]
      rcases hfin (b J) with hb0 | hb0
      · rw [hb0]; simp [h0]; ring
      · rw [hb0]; simp only [Fin.isValue, one_ne_zero, ite_false, Fin.val_one, Nat.cast_one, one_mul,
          ex_half]; ring
  · have h0' : ¬ (∀ k : Fin n, (J : ℕ) ≤ k → Function.update b J 0 k = a k) :=
      fun h => hb (hI0.mp h).2
    have h1' : ¬ (∀ k : Fin n, (J : ℕ) ≤ k → Function.update b J 1 k = a k) :=
      fun h => hb (hI1.mp h).2
    rw [ite_eq_right h0', ite_eq_right h1', ite_eq_right hb]
    ring

/-- One stage: `W` on the bit `J` and `C_{J,l}` for `l > J` turn the state `St a J` into
`St a (J + 1)`. -/
lemma stage_St (a : Bits n) (J : Fin n) : run (stage J) (St a J) = St a ((J : ℕ) + 1) := by
  rw [stage, run_cons, run_C]
  funext b
  rw [after_prod]
  simp only [Gate.lin]
  rw [W_St]
  by_cases hb : ∀ k : Fin n, J < k → b k = a k
  · have hb' : ∀ k : Fin n, (J : ℕ) + 1 ≤ k → b k = a k := fun k hk => hb k (Fin.lt_def.mpr hk)
    rw [ite_eq_left hb]
    simp only [St]
    rw [ite_eq_left hb']
    -- the multipliers of the `C_{J,l}` on the support
    have hm : ∀ l ∈ Ioi J, mult J l b = ex ((b J : ℕ) * (a l : ℕ) / 2 ^ ((l : ℕ) - J + 1)) := by
      intro l hl
      have := hb l (mem_Ioi.mp hl)
      have h0 : ex 0 = 1 := by simpa using ex_int 0
      unfold mult; rw [this]
      generalize a l = x; generalize b J = y
      fin_cases x <;> fin_cases y <;> simp [h0]
    rw [prod_congr rfl hm]
    have hfilt : univ.filter (fun k : Fin n => (k : ℕ) < (J : ℕ) + 1) =
        insert J (univ.filter (fun k : Fin n => (k : ℕ) < J)) := by
      ext k; simp only [mem_filter, mem_univ, true_and, mem_insert]
      constructor
      · intro h; rcases Nat.lt_succ_iff_lt_or_eq.mp h with h | h
        · right; exact h
        · left; exact Fin.ext h
      · rintro (rfl | h) <;> omega
    rw [hfilt, prod_insert (by simp)]
    have hJ : fac a b J = ((1 / Real.sqrt 2 : ℝ) : ℂ) * (ex ((b J : ℕ) * (a J : ℕ) / 2) *
        ∏ l ∈ Ioi J, ex ((b J : ℕ) * (a l : ℕ) / 2 ^ ((l : ℕ) - J + 1))) := by
      unfold fac; rw [ex_split a J (b J)]
    change _ = (fac a b J * ∏ k ∈ univ.filter (fun k : Fin n => (k : ℕ) < J), fac a b k) * 1
    rw [hJ]; ring
  · have hb' : ¬ ∀ k : Fin n, (J : ℕ) + 1 ≤ k → b k = a k :=
      fun h => hb fun k hk => h k (Fin.lt_def.mp hk)
    rw [ite_eq_right hb]
    simp only [St]
    rw [ite_eq_right hb']; ring

/-- After the stages of the bits `0, …, J - 1` the state is `St a J`. -/
lemma run_upTo (a : Bits n) : ∀ J ≤ n, run (upTo n J) (e a) = St a J := by
  intro J
  induction J with
  | zero => intro _; simp [upTo, run, St_zero]
  | succ J ih =>
    intro hJ
    rw [upTo_succ J (by omega), run_append, ih (by omega)]
    exact stage_St a ⟨J, by omega⟩

/-- Reversing the order of the bits after all stages gives `Φ e_x`. -/
lemma rev_St (a : Bits n) : Rev n (St a n) = Φ n (e a) := by
  rw [part_a]
  funext b
  simp only [Rev, LinearMap.coe_mk, AddHom.coe_mk, St, tens, factor, Function.comp_apply]
  rw [ite_eq_left (by simp), mul_one]
  have hf : univ.filter (fun k : Fin n => (k : ℕ) < n) = univ := by ext k; simp
  rw [hf, ← Equiv.prod_comp (Fin.revPerm (n := n))]
  refine prod_congr rfl fun k _ => ?_
  simp only [Fin.revPerm_apply, Fin.rev_rev, Fin.val_rev]
  congr 3
  rw [show n - (n - (k + 1)) = (k : ℕ) + 1 by omega]

/-- The exchanges of the bits `j` and `n - 1 - j` for `j < K`. -/
def swapsUpTo (n K : ℕ) : List (Gate n) :=
  (List.range K).flatMap fun j => if h : j < n then [Gate.X ⟨j, h⟩ ⟨n - 1 - j, by omega⟩] else []

/-- The permutation of the bits after `K` exchanges. -/
def τ (n K : ℕ) (i : Fin n) : Fin n := if (i : ℕ) < K ∨ n - 1 - i < K then Fin.rev i else i

lemma swap_τ (K : ℕ) (hK : K + 1 ≤ n / 2) (i : Fin n) :
    Equiv.swap (⟨K, by omega⟩ : Fin n) ⟨n - 1 - K, by omega⟩ (τ n K i) = τ n (K + 1) i := by
  have hi := i.2
  simp only [τ, Equiv.swap_apply_def]
  split_ifs <;> simp only [Fin.ext_iff, Fin.val_rev] at * <;> omega

lemma swapsUpTo_length : ∀ K ≤ n, (swapsUpTo n K).length = K := by
  intro K; induction K with
  | zero => intro _; simp [swapsUpTo]
  | succ K ih =>
    intro hK
    rw [swapsUpTo, List.range_succ, List.flatMap_append, ← swapsUpTo, List.length_append,
      ih (by omega)]
    simp [show K < n by omega]

lemma run_swapsUpTo (v : Vec n) : ∀ K ≤ n / 2, run (swapsUpTo n K) v = fun b => v (b ∘ τ n K) := by
  intro K
  induction K with
  | zero => intro _; funext b; simp [swapsUpTo, run]; rfl
  | succ K ih =>
    intro hK
    have hKn : K < n := by omega
    rw [swapsUpTo, List.range_succ, List.flatMap_append, ← swapsUpTo, run_append, ih (by omega)]
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, dite_eq_left hKn]
    funext b
    simp only [run, Gate.lin, Xg, LinearMap.coe_comp, LinearMap.coe_mk, AddHom.coe_mk,
      Function.comp_apply, LinearMap.id_coe, id_eq]
    congr 1
    funext i
    simp only [Function.comp_apply]
    rw [swap_τ K hK i]

/-- The reversal of the bits is the product of the `⌊n/2⌋` exchanges. -/
lemma rev_eq_swaps : Rev n = run (swaps n) := by
  have hs : swaps n = swapsUpTo n (n / 2) := rfl
  apply LinearMap.ext; intro v
  rw [hs, run_swapsUpTo v (n / 2) le_rfl]
  funext b
  simp only [Rev, LinearMap.coe_mk, AddHom.coe_mk]
  congr 1; funext i
  simp only [Function.comp_apply, τ]
  have hi := i.2
  split_ifs with h
  · rfl
  · congr 1; ext; simp only [Fin.val_rev]; push Not at h; omega

lemma countP_stage_W (j : Fin n) : (stage j).countP Gate.isW = 1 := by
  simp [stage, Gate.isW, List.countP_cons]

lemma countP_stage_C (j : Fin n) : (stage j).countP Gate.isC = n - 1 - j := by
  rw [stage, List.countP_cons_of_neg (by simp [Gate.isC]), List.countP_map,
    (List.countP_eq_length (p := Gate.isC ∘ Gate.C j) (l := after j)).mpr (fun _ _ => rfl),
    ← Fin.card_Ioi j]
  unfold after
  rw [← List.toFinset_card_of_nodup ((List.nodup_finRange n).filter _)]
  congr 1; ext l; simp

lemma countP_upTo (p : Gate n → Bool) (J : ℕ) (hJ : J < n) :
    (upTo n (J + 1)).countP p = (upTo n J).countP p + (stage ⟨J, hJ⟩).countP p := by
  rw [upTo_succ J hJ, List.countP_append]

lemma count_W : ∀ J ≤ n, (upTo n J).countP Gate.isW = J := by
  intro J; induction J with
  | zero => intro _; simp [upTo]
  | succ J ih => intro hJ; rw [countP_upTo _ J (by omega), ih (by omega), countP_stage_W]

lemma count_C : ∀ J ≤ n, 2 * (upTo n J).countP Gate.isC + J * (J + 1) = 2 * J * n := by
  intro J; induction J with
  | zero => intro _; simp [upTo]
  | succ J ih =>
    intro hJ
    have := ih (by omega)
    rw [countP_upTo _ J (by omega), countP_stage_C]
    simp only at this ⊢
    have h1 : n - 1 - J + J + 1 = n := by omega
    nlinarith

lemma C_lt (j l : Fin n) (h : Gate.C j l ∈ circuit n) : j < l := by
  simp only [circuit, upTo, List.mem_flatMap, List.mem_range] at h
  obtain ⟨i, hi, hmem⟩ := h
  rw [dite_eq_left (show i < n by omega)] at hmem
  simp only [stage, List.mem_cons, reduceCtorEq, false_or, List.mem_map, Gate.C.injEq] at hmem
  obtain ⟨l', hl', rfl, rfl⟩ := hmem
  simp [after] at hl'; exact hl'

/-- Step 3, part (b): `Φ` is the reversal of the bits after the circuit; the circuit has `n`
operators `W` on one bit and `n(n-1)/2` operators `C_{j,l}` with `j < l` on two bits, and nothing
else; the reversal is the product of `⌊n/2⌋` exchanges of two bits. -/
theorem part_b :
    Φ n = (Rev n).comp (run (circuit n)) ∧
    (∀ g ∈ circuit n, g.isW = true ∨ g.isC = true) ∧
    (circuit n).countP Gate.isW = n ∧ 2 * (circuit n).countP Gate.isC = n * (n - 1) ∧
    (∀ j l, Gate.C j l ∈ circuit n → j < l) ∧
    Rev n = run (swaps n) ∧ (swaps n).length = n / 2 ∧
    (∀ g ∈ swaps n, ∃ j l, g = Gate.X j l) := by
  refine ⟨?_, ?_, count_W n le_rfl, ?_, C_lt, rev_eq_swaps, ?_, ?_⟩
  · apply LinearMap.pi_ext
    intro a x
    have : Pi.single a x = x • e a := by
      funext b; simp [e, Pi.single_apply]
    rw [this, map_smul, map_smul, LinearMap.comp_apply, circuit, run_upTo a n le_rfl, rev_St]
  · intro g hg
    simp only [circuit, upTo, List.mem_flatMap, List.mem_range] at hg
    obtain ⟨i, hi, hmem⟩ := hg
    rw [dite_eq_left (show i < n by omega)] at hmem
    simp only [stage, List.mem_cons, List.mem_map] at hmem
    rcases hmem with rfl | ⟨l, _, rfl⟩
    · left; rfl
    · right; rfl
  · have := count_C n le_rfl
    rw [circuit]
    rcases n with _ | n
    · simp [upTo]
    · simp only [Nat.add_sub_cancel] at this ⊢; nlinarith
  · exact swapsUpTo_length (n / 2) (by omega)
  · intro g hg
    simp only [swaps, List.mem_flatMap, List.mem_range] at hg
    obtain ⟨j, hj, hmem⟩ := hg
    rw [dite_eq_left (show j < n by omega)] at hmem
    simp only [List.mem_singleton] at hmem
    exact ⟨_, _, hmem⟩

/-- `ana.quantum.fourier-gates.proof`: (a) `Φ e_x = ⊗ₖ (e₀ + e^{2πiϑₖ} e₁)/√2` and `Φ` is unitary;
(b) `Φ` is the reversal of the bits after `n` operators `W` on one bit and `n(n-1)/2` operators
`C_{j,l}` on two bits, and the reversal is a product of `⌊n/2⌋` exchanges. -/
theorem certificate (n : ℕ) :
    (∀ a : Bits n, Φ n (e a) = tens (factor (val a))) ∧
    M n ∈ Matrix.unitaryGroup (Bits n) ℂ ∧
    (Φ n = (Rev n).comp (run (circuit n)) ∧
      (∀ g ∈ circuit n, g.isW = true ∨ g.isC = true) ∧
      (circuit n).countP Gate.isW = n ∧ 2 * (circuit n).countP Gate.isC = n * (n - 1) ∧
      (∀ j l, Gate.C j l ∈ circuit n → j < l) ∧
      Rev n = run (swaps n) ∧ (swaps n).length = n / 2 ∧
      (∀ g ∈ swaps n, ∃ j l, g = Gate.X j l)) :=
  ⟨part_a, unitary, part_b⟩


end Arche.Lessons.Shor.FourierGates
