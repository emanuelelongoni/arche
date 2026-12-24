import Mathlib.Analysis.Fourier.ZMod
import Mathlib.Tactic

/-! Steps 1 and 2 of nt.additive.increment.proof: the count of solutions of
`x + z = 2 y` by waves modulo `n = 2 N + 1`, and the large coefficient. A function
on `ℤ/n` that is `0` outside `I = {1, …, N}` is given by its values on `I`. -/

open Finset ComplexConjugate
namespace Arche.Lessons.Additive.IncrementFourier

noncomputable section

/-- The wave `x ↦ e^{-2πikx/n}` with `n = 2 N + 1`. -/
def wave (N : ℕ) (k : ZMod (2*N+1)) (x : ℕ) : ℂ := ZMod.stdAddChar (-((x : ZMod (2*N+1)) * k))

/-- The Fourier coefficient of a function on `I = {1, …, N}`, continued by `0` to `ℤ/n`. -/
def hat (N : ℕ) (f : ℕ → ℂ) (k : ZMod (2*N+1)) : ℂ := ∑ x ∈ Icc 1 N, f x * wave N k x

/-- `Λ(f₁, f₂, f₃)`, the sum over the solutions of `x + z = 2 y` in `I`. -/
def Lam (N : ℕ) (f g h : ℕ → ℂ) : ℂ :=
  ∑ x ∈ Icc 1 N, ∑ y ∈ Icc 1 N, ∑ z ∈ Icc 1 N, if x + z = 2*y then f x * g y * h z else 0

/-- Orthogonality: the waves detect the residue `0`. -/
private lemma detect (N : ℕ) (b : ZMod (2*N+1)) :
    ∑ k : ZMod (2*N+1), ZMod.stdAddChar (k * b) = if b = 0 then ((2*N+1 : ℕ) : ℂ) else 0 := by
  rw [AddChar.sum_mulShift b (ZMod.isPrimitive_stdAddChar (2*N+1)), ZMod.card]
  split <;> simp

/-- In `I` the congruence `x + z ≡ 2 y` modulo `2 N + 1` is an equation. -/
private lemma congruence {N x y z : ℕ} (hx : x ∈ Icc 1 N) (hy : y ∈ Icc 1 N) (hz : z ∈ Icc 1 N) :
    2*(y : ZMod (2*N+1)) - x - z = 0 ↔ x + z = 2*y := by
  rw [mem_Icc] at hx hy hz
  have h : 2*(y : ZMod (2*N+1)) - x - z = 0 ↔ ((x+z : ℕ) : ZMod (2*N+1)) = ((2*y : ℕ) : ZMod _) := by
    push_cast
    rw [sub_sub, sub_eq_zero, eq_comm]
  rw [h, ZMod.natCast_eq_natCast_iff]
  constructor
  · intro h
    exact Nat.ModEq.eq_of_lt_of_lt h (by omega) (by omega)
  · intro h; rw [h]

/-- Step 1, the formula `Λ = (1/n) ∑ f̂₁(k) f̂₂(-2k) f̂₃(k)`. -/
theorem formula (N : ℕ) (f g h : ℕ → ℂ) :
    ∑ k, hat N f k * hat N g (-(2*k)) * hat N h k = ((2*N+1 : ℕ) : ℂ) * Lam N f g h := by
  have expand (k : ZMod (2*N+1)) : hat N f k * hat N g (-(2*k)) * hat N h k =
      ∑ x ∈ Icc 1 N, ∑ y ∈ Icc 1 N, ∑ z ∈ Icc 1 N,
        f x * g y * h z * ZMod.stdAddChar (k * (2*(y : ZMod (2*N+1)) - (x : ZMod (2*N+1)) - (z : ZMod (2*N+1)))) := by
    unfold hat
    rw [sum_mul_sum, sum_mul]
    refine sum_congr rfl fun x _ => ?_
    rw [sum_mul]
    refine sum_congr rfl fun y _ => ?_
    rw [mul_sum]
    refine sum_congr rfl fun z _ => ?_
    unfold wave
    rw [show k * (2*(y : ZMod (2*N+1)) - x - z) = -(x*k) + -(y * -(2*k)) + -(z*k) by ring,
      AddChar.map_add_eq_mul, AddChar.map_add_eq_mul]
    ring
  simp_rw [expand]
  unfold Lam
  rw [sum_comm, mul_sum]
  refine sum_congr rfl fun x hx => ?_
  rw [sum_comm, mul_sum]
  refine sum_congr rfl fun y hy => ?_
  rw [sum_comm, mul_sum]
  refine sum_congr rfl fun z hz => ?_
  rw [← mul_sum, detect]
  simp only [congruence hx hy hz]
  split <;> ring

/-- The sum of the squares, `∑ |f̂(k)|² = n ∑ |f(x)|²`. -/
theorem parseval (N : ℕ) (f : ℕ → ℂ) :
    ∑ k, ‖hat N f k‖^2 = (2*N+1 : ℕ) * ∑ x ∈ Icc 1 N, ‖f x‖^2 := by
  apply Complex.ofReal_injective
  push_cast
  have expand (k : ZMod (2*N+1)) : ((‖hat N f k‖ : ℂ))^2 =
      ∑ x ∈ Icc 1 N, ∑ y ∈ Icc 1 N,
        f x * conj (f y) * ZMod.stdAddChar (k * ((y : ZMod (2*N+1)) - (x : ZMod (2*N+1)))) := by
    rw [← Complex.mul_conj']
    unfold hat
    rw [map_sum, sum_mul_sum]
    refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
    unfold wave
    rw [map_mul, ← AddChar.map_neg_eq_conj,
      show k * ((y : ZMod (2*N+1)) - x) = -(x*k) + -(-(y*k)) by ring, AddChar.map_add_eq_mul]
    ring
  simp_rw [expand]
  rw [sum_comm, mul_sum]
  refine sum_congr rfl fun x hx => ?_
  rw [sum_comm]
  have same (y : ℕ) (hy : y ∈ Icc 1 N) : (y : ZMod (2*N+1)) - x = 0 ↔ y = x := by
    rw [mem_Icc] at hx hy
    rw [sub_eq_zero, ZMod.natCast_eq_natCast_iff]
    exact ⟨fun h => Nat.ModEq.eq_of_lt_of_lt h (by omega) (by omega), fun h => by rw [h]⟩
  rw [sum_eq_single_of_mem x hx]
  · rw [← mul_sum, detect, ite_eq_left (by simp), Complex.mul_conj']
    push_cast
    ring
  · intro y hy hyx
    rw [← mul_sum, detect, ite_eq_right (by rwa [same y hy]), mul_zero]

/-- As `n` is odd, `k ↦ -2k` is a bijection of `ℤ/n`. -/
private lemma doubling (N : ℕ) : Function.Bijective fun k : ZMod (2*N+1) => -(2*k) := by
  apply Finite.injective_iff_bijective.mp
  intro a b h
  have h2 : IsUnit (2 : ZMod (2*N+1)) := by
    have := (ZMod.isUnit_iff_coprime 2 (2*N+1)).mpr (by simp)
    simpa using this
  exact h2.mul_left_cancel (neg_injective h)

/-- nt.additive.increment.proof, step 1, the Cauchy–Schwarz estimate after
permuting the factors to put the chosen transform first. -/
theorem spectral {ι : Type} (s : Finset ι) (a b c : ι → ℂ) (M B : ℝ)
    (hm : 0 ≤ M) (ha : ∀ i ∈ s, ‖a i‖ ≤ M)
    (hb : ∑ i ∈ s, ‖b i‖^2 ≤ B) (hc : ∑ i ∈ s, ‖c i‖^2 ≤ B) :
    ‖∑ i ∈ s, a i * b i * c i‖ ≤ M * B := by
  have bp : 0 ≤ B := le_trans (by positivity) hb
  calc
    _ ≤ ∑ i ∈ s, ‖a i * b i * c i‖ := norm_sum_le _ _
    _ ≤ M * ∑ i ∈ s, ‖b i‖ * ‖c i‖ := by
      rw [mul_sum]
      refine sum_le_sum fun i hi => ?_
      rw [norm_mul, norm_mul, mul_assoc]
      exact mul_le_mul_of_nonneg_right (ha i hi) (by positivity)
    _ ≤ M * B := by
      apply mul_le_mul_of_nonneg_left _ hm
      refine (Real.sum_mul_le_sqrt_mul_sqrt s (fun i => ‖b i‖) (fun i => ‖c i‖)).trans ?_
      exact (mul_le_mul (Real.sqrt_le_sqrt hb) (Real.sqrt_le_sqrt hc)
        (by positivity) (by positivity)).trans_eq (Real.mul_self_sqrt bp)

private lemma squares (N : ℕ) (f : ℕ → ℂ) (hf : ∀ x ∈ Icc 1 N, ‖f x‖ ≤ 1) :
    ∑ k, ‖hat N f k‖^2 ≤ (2*N+1 : ℕ) * (N:ℝ) := by
  rw [parseval]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  calc _ ≤ ∑ _x ∈ Icc 1 N, (1:ℝ) := sum_le_sum fun x hx => pow_le_one₀ (norm_nonneg _) (hf x hx)
    _ = N := by simp

/-- nt.additive.increment.proof, step 1: `|Λ(f₁, f₂, f₃)| ≤ N max |f̂ⱼ|` for each `j`. -/
theorem counting (N : ℕ) (f g h : ℕ → ℂ) (M : ℝ)
    (hf : ∀ x ∈ Icc 1 N, ‖f x‖ ≤ 1) (hg : ∀ x ∈ Icc 1 N, ‖g x‖ ≤ 1)
    (hh : ∀ x ∈ Icc 1 N, ‖h x‖ ≤ 1)
    (small : (∀ k, ‖hat N f k‖ ≤ M) ∨ (∀ k, ‖hat N g k‖ ≤ M) ∨ (∀ k, ‖hat N h k‖ ≤ M)) :
    ‖Lam N f g h‖ ≤ N * M := by
  have hm : 0 ≤ M := by
    rcases small with s | s | s <;> exact (norm_nonneg _).trans (s 0)
  have hg' : ∑ k, ‖hat N g (-(2*k))‖^2 ≤ (2*N+1 : ℕ) * (N:ℝ) := by
    rw [(doubling N).sum_comp fun k => ‖hat N g k‖^2]
    exact squares N g hg
  have key : ‖∑ k, hat N f k * hat N g (-(2*k)) * hat N h k‖ ≤ M * ((2*N+1 : ℕ) * (N:ℝ)) := by
    rcases small with s | s | s
    · exact spectral univ _ _ _ M _ hm (fun k _ => s k) hg' (squares N h hh)
    · simp_rw [mul_comm (hat N f _)]
      exact spectral univ _ _ _ M _ hm (fun k _ => s _) (squares N f hf) (squares N h hh)
    · simp_rw [mul_comm _ (hat N h _), ← mul_assoc (hat N h _)]
      exact spectral univ _ _ _ M _ hm (fun k _ => s k) (squares N f hf) hg'
  rw [formula, norm_mul, Complex.norm_natCast] at key
  refine le_of_mul_le_mul_left (key.trans_eq ?_) (by positivity : (0:ℝ) < (2*N+1 : ℕ))
  ring

/-- `1_A - δ` on `I`. -/
def balance (A : Finset ℕ) (δ : ℝ) (x : ℕ) : ℝ :=
  (if x ∈ A then 1 else 0) - δ

/-- The indicator function of `A`. -/
def ind (A : Finset ℕ) (x : ℕ) : ℂ := if x ∈ A then 1 else 0

/-- A set without nontrivial progressions has only the trivial solutions: `Λ(1_A,1_A,1_A) = |A|`. -/
private lemma trivialCount (N : ℕ) (A : Finset ℕ) (sub : A ⊆ Icc 1 N)
    (free : ¬ ∃ x d : ℕ, 1 ≤ d ∧ x ∈ A ∧ x+d ∈ A ∧ x+2*d ∈ A) :
    Lam N (ind A) (ind A) (ind A) = A.card := by
  have only {x y z : ℕ} (hx : x ∈ A) (hy : y ∈ A) (hz : z ∈ A) (h : x + z = 2*y) :
      x = y ∧ z = y := by
    rcases lt_trichotomy x y with l | l | l
    · exact (free ⟨x, y-x, by omega, hx, by rwa [show x+(y-x) = y by omega],
        by rwa [show x+2*(y-x) = z by omega]⟩).elim
    · omega
    · exact (free ⟨z, y-z, by omega, hz, by rwa [show z+(y-z) = y by omega],
        by rwa [show z+2*(y-z) = x by omega]⟩).elim
  have point (y : ℕ) (hy : y ∈ Icc 1 N) :
      (∑ x ∈ Icc 1 N, ∑ z ∈ Icc 1 N, if x + z = 2*y then ind A x * ind A y * ind A z else 0) =
        ind A y := by
    by_cases ha : y ∈ A
    · rw [sum_eq_single_of_mem y hy, sum_eq_single_of_mem y hy]
      · simp [ind, ha, two_mul]
      · intro z _ hz
        rw [ite_eq_right (by omega)]
      · intro x _ hx
        refine sum_eq_zero fun z _ => ?_
        split_ifs with e
        · by_cases h1 : x ∈ A
          · by_cases h3 : z ∈ A
            · exact (hx (only h1 ha h3 e).1).elim
            · simp [ind, h3]
          · simp [ind, h1]
        · rfl
    · simp [ind, ha]
  unfold Lam
  rw [sum_comm, sum_congr rfl point]
  change ∑ y ∈ Icc 1 N, (if y ∈ A then (1:ℂ) else 0) = A.card
  simp [inter_eq_right.mpr sub]

/-- Every pair of the same parity gives a solution, so `Λ(1_I,1_I,1_I) ≥ N²/2`. -/
private lemma fullCount (N : ℕ) :
    ∃ T : ℝ, Lam N 1 1 1 = T ∧ (N:ℝ)^2 / 2 ≤ T := by
  let s : ℝ := ∑ x ∈ Icc 1 N, (-1:ℝ)^x
  refine ⟨((N:ℝ)^2 + s^2) / 2, ?_, by nlinarith [sq_nonneg s]⟩
  have pair (x : ℕ) (hx : x ∈ Icc 1 N) (z : ℕ) (hz : z ∈ Icc 1 N) :
      (∑ y ∈ Icc 1 N, if x + z = 2*y then (1:ℂ) * 1 * 1 else 0) =
        (((1 + (-1)^x * (-1)^z) / 2 : ℝ) : ℂ) := by
    rw [mem_Icc] at hx hz
    rw [← pow_add]
    rcases Nat.even_or_odd (x+z) with e | o
    · obtain ⟨y, hy⟩ := e
      rw [sum_eq_single_of_mem y (mem_Icc.mpr ⟨by omega, by omega⟩), ite_eq_left (by omega),
        Even.neg_one_pow ⟨y, hy⟩]
      · norm_num
      · intro w _ hw
        rw [ite_eq_right (by omega)]
    · rw [o.neg_one_pow, sum_eq_zero]
      · norm_num
      · intro y _
        rw [ite_eq_right]
        intro h
        exact (Nat.not_even_iff_odd.mpr o) ⟨y, by omega⟩
  unfold Lam
  have swap : (∑ x ∈ Icc 1 N, ∑ y ∈ Icc 1 N, ∑ z ∈ Icc 1 N,
      if x + z = 2*y then (1 : ℕ → ℂ) x * (1 : ℕ → ℂ) y * (1 : ℕ → ℂ) z else 0) =
      ∑ x ∈ Icc 1 N, ∑ z ∈ Icc 1 N, (((1 + (-1)^x * (-1)^z) / 2 : ℝ) : ℂ) := by
    refine sum_congr rfl fun x hx => ?_
    rw [sum_comm]
    exact sum_congr rfl fun z hz => pair x hx z hz
  rw [swap]
  simp_rw [← Complex.ofReal_sum]
  congr 1
  simp_rw [← sum_div, sum_add_distrib, ← mul_sum, ← sum_mul]
  simp [s, sq]

/-- The expansion of `Λ(u + f, u + f, u + f)` into eight members. -/
private lemma eight (N : ℕ) (u f : ℕ → ℂ) :
    Lam N (u+f) (u+f) (u+f) = Lam N u u u +
      (Lam N u u f + Lam N u f u + Lam N u f f + Lam N f u u + Lam N f u f +
        Lam N f f u + Lam N f f f) := by
  unfold Lam
  simp only [← sum_add_distrib]
  refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => sum_congr rfl fun z _ => ?_
  split_ifs
  · simp only [Pi.add_apply]; ring
  · simp

/-- nt.additive.increment.proof, step 2, the numerical deduction from
the seven error terms and the diagonal count. -/
theorem coefficient (N δ M : ℝ) (hn : 0 < N) (hd : 0 < δ)
    (large : 4 / δ^3 ≤ N) (count : δ^3 * N^2 / 2 ≤ N + 7*N*M) :
    δ^3 / 28 * N ≤ M := by
  have h := (div_le_iff₀ (by positivity : 0 < δ^3)).mp large
  apply le_of_mul_le_mul_left _ hn
  linarith [mul_le_mul_of_nonneg_right h hn.le]

/-- nt.additive.increment.proof, step 2: for `N ≥ 4/δ³` a set of density `δ` without
three numbers in progression has a coefficient `|f̂(k)| ≥ (δ³/28) N` of `f = 1_A - δ`. -/
theorem large (N : ℕ) (hN : 0 < N) (A : Finset ℕ) (sub : A ⊆ Icc 1 N) (δ : ℝ) (hd : 0 < δ)
    (hu : δ ≤ 1) (big : 4 / δ^3 ≤ N)
    (free : ¬ ∃ x d : ℕ, 1 ≤ d ∧ x ∈ A ∧ x+d ∈ A ∧ x+2*d ∈ A) :
    ∃ k, δ^3 / 28 * N ≤ ‖hat N (fun x => (balance A δ x : ℂ)) k‖ := by
  let f : ℕ → ℂ := fun x => (balance A δ x : ℂ)
  let u : ℕ → ℂ := fun _ => (δ : ℂ)
  obtain ⟨k, -, hk⟩ := exists_max_image univ (fun k => ‖hat N f k‖) univ_nonempty
  refine ⟨k, ?_⟩
  set M := ‖hat N f k‖ with hM
  have small (l) : ‖hat N f l‖ ≤ M := hk l (mem_univ l)
  have hf : ∀ x ∈ Icc 1 N, ‖f x‖ ≤ 1 := by
    intro x _
    simp only [f, Complex.norm_real, Real.norm_eq_abs, balance]
    split <;> rw [abs_le] <;> constructor <;> linarith
  have hu' : ∀ x ∈ Icc 1 N, ‖u x‖ ≤ 1 := by
    intro x _
    simp only [u, Complex.norm_real, Real.norm_eq_abs]
    rwa [abs_of_pos hd]
  have split : ind A = u + f := by
    funext x
    simp only [ind, u, f, balance, Pi.add_apply]
    split <;> simp
  have main : Lam N u u u = (δ:ℂ)^3 * Lam N 1 1 1 := by
    unfold Lam
    simp only [mul_sum, u, Pi.one_apply]
    refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => sum_congr rfl fun z _ => ?_
    split_ifs <;> ring
  obtain ⟨T, hT, hT2⟩ := fullCount N
  have e := trivialCount N A sub free
  rw [split, eight, main, hT] at e
  have c (a b d : ℕ → ℂ) (ha hb hd small) : ‖Lam N a b d‖ ≤ N * M :=
    counting N a b d M ha hb hd small
  have rest : ‖Lam N u u f + Lam N u f u + Lam N u f f + Lam N f u u + Lam N f u f +
        Lam N f f u + Lam N f f f‖ ≤ 7 * (N * M) := by
    have h1 := c u u f hu' hu' hf (.inr (.inr small))
    have h2 := c u f u hu' hf hu' (.inr (.inl small))
    have h3 := c u f f hu' hf hf (.inr (.inl small))
    have h4 := c f u u hf hu' hu' (.inl small)
    have h5 := c f u f hf hu' hf (.inl small)
    have h6 := c f f u hf hf hu' (.inl small)
    have h7 := c f f f hf hf hf (.inl small)
    refine (norm_add_le _ _).trans ?_
    refine (add_le_add_left (norm_add₄_le.trans (add_le_add_left (add_le_add_left
      (add_le_add_left (norm_add₃_le) _) _) _)) _).trans ?_
    linarith
  have card : (A.card : ℝ) ≤ N := by
    have := card_le_card sub
    rw [Nat.card_Icc] at this
    exact_mod_cast this
  have bound : δ^3 * T ≤ A.card + 7 * (N * M) := by
    have eq : ((δ^3 * T : ℝ) : ℂ) = (A.card : ℝ) - (Lam N u u f + Lam N u f u + Lam N u f f +
        Lam N f u u + Lam N f u f + Lam N f f u + Lam N f f f) := by
      push_cast
      rw [← e]
      ring
    have := (le_abs_self (δ^3 * T)).trans_eq (Complex.norm_real _).symm
    rw [eq] at this
    refine this.trans ((norm_sub_le _ _).trans (add_le_add ?_ rest))
    simp
  refine coefficient N δ M (by exact_mod_cast hN) hd big ?_
  have := mul_le_mul_of_nonneg_left hT2 (by positivity : 0 ≤ δ^3)
  linarith

end

end Arche.Lessons.Additive.IncrementFourier
