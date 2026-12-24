import Arche.Lessons.Complexity.StraightLine
import Arche.Lessons.FiniteFourier.Fast

/-!
# Multiplying polynomials with three fast Fourier transforms

The transform and the whole computation are straight-line programs whose constants are complex
numbers. The index `k : Fin (2^r)` stands for the residue class of `k`.
-/

namespace Arche.Lessons.Complexity.Polynomials

open Polynomial Finset ZMod StraightLine
open FiniteFourier.Fast (w splitSum periodic half)
open FiniteFourier.Fast renaming dft → finite
noncomputable section
variable {n : ℕ} [NeZero n]

/-- The coefficients as a function on `ℤ/n`, filled up with zeros. -/
def pad (p : ℂ[X]) (x : ZMod n) := p.coeff x.val

/-- The transform of the coefficients consists of the values at the roots of unity. -/
lemma evaluate (p : ℂ[X]) (hp : p.natDegree < n) (k : ZMod n) :
    𝓕 (pad p) k = p.eval (stdAddChar (-k)) := by
  rw [dft_apply, eval_eq_sum_range' hp]
  refine sum_bij (fun j _ => j.val) (fun j _ => mem_range.mpr j.val_lt) ?_ ?_ ?_
  · intro j _ l _ h
    simpa using congrArg (fun t : ℕ => (t : ZMod n)) h
  · intro i hi
    exact ⟨i,mem_univ _,ZMod.val_natCast_of_lt (mem_range.mp hi)⟩
  · intro j _
    rw [← AddChar.map_nsmul_eq_pow, nsmul_eq_mul, ZMod.natCast_zmod_val,
      mul_neg, smul_eq_mul, mul_comm]
    rfl

/-- Multiply the values and transform back, at `-x` and with the factor `1/n`. -/
theorem recover (m : ℕ) (f g : ℂ[X]) (hf : f.natDegree < m) (hg : g.natDegree < m)
    (hn : 2*m ≤ n) (x : ZMod n) :
    (n : ℂ)⁻¹ * 𝓕 (fun k : ZMod n => 𝓕 (pad f) k * 𝓕 (pad g) k) (-x) =
      (f*g).coeff x.val := by
  have hh : (f*g).natDegree < n := lt_of_le_of_lt natDegree_mul_le (by omega)
  have point : (fun k : ZMod n => 𝓕 (pad f) k * 𝓕 (pad g) k) =
      𝓕 (pad (f*g) : ZMod n → ℂ) := by
    funext k
    rw [evaluate f (by omega), evaluate g (by omega), evaluate _ hh, eval_mul]
  rw [point, dft_dft]
  simp [smul_eq_mul, pad, NeZero.ne n]

open Real

/-- The bound for one transform of length `2^r`. -/
def fftCost (r : ℕ) : ℝ := 3/2 * r * 2^r

/-- The operations of three transforms, `n` products and `n` divisions. -/
theorem budget (m : ℕ) (hm : 1 ≤ m) :
    let r := Nat.clog 2 (2*m)
    2*m ≤ 2^r ∧
    2*fftCost r + 2^r + (fftCost r + 2^r) ≤ 44*m*(1 + logb 2 m) := by
  intro r
  obtain ⟨lo,hi⟩ := padding (2*m) (by omega)
  refine ⟨lo,?_⟩
  have b : (2:ℝ)^r ≤ 2*(2*(m:ℝ)) := by exact_mod_cast hi
  have lr := logb_le_logb_of_le (by norm_num : (1:ℝ) < 2) (by positivity) b
  have mp : (0:ℝ) < m := by exact_mod_cast hm
  rw [logb_pow, logb_mul (by norm_num) (by positivity),
    logb_mul (by norm_num) mp.ne', show logb 2 2 = 1 from div_self (log_pos (by norm_num : (1:ℝ) < 2)).ne'] at lr
  have lm : 0 ≤ logb 2 m := div_nonneg (log_nonneg (by exact_mod_cast hm))
    (log_nonneg (by norm_num))
  unfold fftCost
  calc
    _ = (9/2*(r:ℝ)+2)*2^r := by ring
    _ ≤ (9/2*(2+logb 2 m)+2)*(2*(2*m)) := by
      gcongr
      linarith
    _ ≤ _ := by nlinarith

/-! ### The fast Fourier transform as a program -/

/-- The even places. -/
def even {r : ℕ} (i : Fin (2^r)) : Fin (2^(r+1)) := ⟨2*i, by rw [pow_succ']; omega⟩
/-- The odd places. -/
def odd {r : ℕ} (i : Fin (2^r)) : Fin (2^(r+1)) := ⟨2*i+1, by rw [pow_succ']; omega⟩

/-- Transform the even places and the odd places, multiply the second transform by powers of the
root of unity, and compute the sums (lower half) and the differences (upper half). -/
def fft : (r : ℕ) → Circuit (Fin (2^r)) ℂ (Fin (2^r))
  | 0 => .inputs _ _
  | r+1 => ((((Circuit.inputs _ _).call even (fft r)).call (.inl ∘ odd) (fft r)).call .inr
      (.layer fun k : Fin (2^r) => (.mul, .inr (w (2*2^r) ^ k.val), .inl k))).call id
      (.layer fun t : Fin 2 × Fin (2^r) => (if t.1 = 0 then .add else .sub,
        .inl (.inl (.inl (.inr t.2))), .inl (.inr t.2)))
      |>.wire fun k => .inl (.inr ((halves r).symm k))

/-- The number of operations is `r 2^(r-1) + r 2^r`. -/
lemma size_fft (r : ℕ) : 2 * (fft r).size = 3 * r * 2^r := by
  induction r with
  | zero => rfl
  | succ r ih =>
    simp only [fft, Circuit.size_wire, Circuit.size_call, Circuit.size_inputs, Circuit.size_layer,
      Fintype.card_prod, Fintype.card_fin]
    rw [pow_succ]
    linarith

lemma eval_fft (r : ℕ) (f : ℕ → ℂ) (k : Fin (2^r)) :
    (fft r).eval id (fun i => f i) k = finite (2^r) f k := by
  induction r generalizing f with
  | zero =>
    have one : k = 0 := Subsingleton.elim (α := Fin 1) _ _
    subst one
    simp [fft, finite]
  | succ r ih =>
    have pos : 0 < 2^r := by positivity
    have e := ih fun y => f (2*y)
    have o := ih fun y => f (2*y+1)
    obtain ⟨⟨s, j⟩, rfl⟩ := (halves r).surjective k
    have val : (halves r (s, j)).val = j.val + 2^r * s.val := rfl
    rw [fft, Circuit.eval_wire, Equiv.symm_apply_apply, Sum.elim_inl, Circuit.eval_call_new,
      Circuit.eval_layer]
    simp only [Sum.elim_inl, Function.comp_apply, id_eq, Circuit.eval_call_old,
      Circuit.eval_call_new, Circuit.eval_layer, Sum.elim_inr, Circuit.eval_inputs, Op.run]
    have e' : (fft r).eval id ((fun i : Fin (2^(r+1)) => f i) ∘ even) j =
        finite (2^r) (fun y => f (2*y)) j := e j
    have o' : (fft r).eval id (((((Circuit.inputs (Fin (2^(r+1))) ℂ).call even (fft r)).eval id
        fun i => f i)) ∘ (.inl ∘ odd)) j = finite (2^r) (fun y => f (2*y+1)) j := by
      rw [← o j]
      congr 1
    rw [e', o', val, show finite (2^(r+1)) f = finite (2*2^r) f by rw [pow_succ']]
    fin_cases s
    · simp [splitSum pos]
    · simp [splitSum pos, periodic pos, pow_add, half pos, sub_eq_add_neg]

/-- The sums in the program are the Fourier transform on `ℤ/n`. -/
lemma finite_eq (F : ZMod n → ℂ) (k : ℕ) : finite n (fun j => F (j : ZMod n)) k = 𝓕 F (k : ZMod n) := by
  rw [dft_apply, finite]
  refine sum_bij (fun j _ => (j : ZMod n)) (fun _ _ => mem_univ _) ?_ ?_ ?_
  · intro i hi j hj h
    have := congrArg ZMod.val h
    rwa [ZMod.val_natCast_of_lt (mem_range.mp hi), ZMod.val_natCast_of_lt (mem_range.mp hj)] at this
  · exact fun j _ => ⟨j.val, mem_range.mpr j.val_lt, ZMod.natCast_zmod_val j⟩
  · intro j _
    have root : stdAddChar (-((j : ZMod n) * (k : ZMod n))) = w n ^ (k*j) := by
      have h := stdAddChar_coe (N := n) (-((j:ℤ) * k))
      push_cast at h
      rw [h, w, inv_pow, ← Complex.exp_natCast_mul, ← Complex.exp_neg]
      congr 1
      push_cast
      ring
    rw [root, smul_eq_mul, mul_comm]

lemma eval_dft (r : ℕ) (F : ZMod (2^r) → ℂ) (k : Fin (2^r)) :
    (fft r).eval id (fun i => F (i.val : ZMod (2^r))) k = 𝓕 F (k.val : ZMod (2^r)) :=
  (eval_fft r (fun j => F (j : ZMod (2^r))) k).trans (finite_eq F k)

/-! ### The product -/

/-- The place of `-k` modulo `2^r`. -/
def opposite {r : ℕ} (k : Fin (2^r)) : Fin (2^r) := ⟨(-(k.val : ZMod (2^r))).val, ZMod.val_lt _⟩

/-- Step 1: transform both lists of `m` coefficients, filled up with the constant 0, multiply the
values, transform the products and multiply by `1/n`. The value for `x` is read at `-x`. -/
def multiply (m r : ℕ) : Circuit (Fin m ⊕ Fin m) ℂ (Fin (2^r)) :=
  let start : Circuit (Fin m ⊕ Fin m) ℂ (Fin (2^r) ⊕ Fin (2^r)) := (Circuit.inputs _ _).wire
    (Sum.elim (fun i => if h : i.val < m then .inl (.inl ⟨i, h⟩) else .inr 0)
      fun i => if h : i.val < m then .inl (.inr ⟨i, h⟩) else .inr 0)
  let values := (start.call .inl (fft r)).call (.inl ∘ .inr) (fft r)
  let products := values.call id
    (.layer fun k : Fin (2^r) => (.mul, .inl (.inl (.inr k)), .inl (.inr k)))
  let back := products.call .inr (fft r)
  (back.call id (.layer fun k : Fin (2^r) =>
    (.mul, .inr ((2^r : ℕ) : ℂ)⁻¹, .inl (.inr (opposite k))))).wire (.inl ∘ .inr)

/-- Three transforms, `n` products of values and `n` products with `1/n`. -/
lemma size_multiply (m r : ℕ) :
    ((multiply m r).size : ℝ) = 2*fftCost r + 2^r + (fftCost r + 2^r) := by
  have h : (2:ℝ) * (fft r).size = 3 * r * 2^r := by exact_mod_cast size_fft r
  simp only [multiply, Circuit.size_wire, Circuit.size_call, Circuit.size_inputs,
    Circuit.size_layer, Fintype.card_fin, fftCost]
  push_cast
  linarith

/-- The coefficients of two polynomials as inputs. -/
def load (m : ℕ) (f g : ℂ[X]) : Fin m ⊕ Fin m → ℂ :=
  Sum.elim (fun i => f.coeff i) fun i => g.coeff i

lemma eval_multiply (m r : ℕ) (f g : ℂ[X]) (hf : f.natDegree < m) (hg : g.natDegree < m)
    (hn : 2*m ≤ 2^r) (x : Fin (2^r)) :
    (multiply m r).eval id (load m f g) x = (f*g).coeff x := by
  have low (i : Fin (2^r)) : ((i.val : ZMod (2^r))).val = i.val := ZMod.val_natCast_of_lt i.isLt
  have fill (p : ℂ[X]) (hp : p.natDegree < m) (i : Fin (2^r)) (h : ¬ i.val < m) :
      p.coeff i = 0 := coeff_eq_zero_of_natDegree_lt (by omega)
  have trans (p : ℂ[X]) (k : Fin (2^r)) :
      (fft r).eval id (fun i => p.coeff i.val) k = 𝓕 (pad p) (k.val : ZMod (2^r)) := by
    rw [← eval_dft]
    simp only [pad, low]
  have answer := recover (n := 2^r) m f g hf hg hn (x.val : ZMod (2^r))
  rw [low] at answer
  rw [← answer]
  have minus : (((opposite x).val : ℕ) : ZMod (2^r)) = -(x.val : ZMod (2^r)) :=
    ZMod.natCast_zmod_val _
  simp only [multiply, Circuit.eval_wire, Function.comp_apply, Sum.elim_inl,
    Circuit.eval_call_new, Circuit.eval_layer, Op.run, Sum.elim_inr, id_eq]
  rw [← minus, ← eval_dft]
  congr 2
  funext k
  simp only [Function.comp_apply, Circuit.eval_call_new, Circuit.eval_call_old,
    Circuit.eval_layer, Op.run, Sum.elim_inl, id_eq]
  rw [← trans f k, ← trans g k]
  congr 2 <;> funext i <;> by_cases h : i.val < m <;>
    simp [load, h, fill f hf, fill g hg]

/-- logic.complexity.polynomials.proof. With `C = 44` there is for every `m ≥ 1` one program with
complex constants, of length at most `C m (1 + log₂ m)`, that computes all coefficients of `fg`
from the coefficients of `f` and `g`, for all polynomials of degrees less than `m`. -/
theorem polynomials : ∃ C : ℝ, ∀ m : ℕ, 1 ≤ m →
    ∃ P : Circuit (Fin m ⊕ Fin m) ℂ (Fin (2*m-1)),
      (P.size : ℝ) ≤ C * m * (1 + logb 2 m) ∧
      ∀ f g : ℂ[X], f.degree < m → g.degree < m →
        (∀ j, P.eval id (load m f g) j = (f*g).coeff j) ∧ ∀ j, 2*m-1 ≤ j → (f*g).coeff j = 0 := by
  refine ⟨44, fun m hm => ?_⟩
  obtain ⟨le, bound⟩ := budget m hm
  set r := Nat.clog 2 (2*m)
  refine ⟨(multiply m r).wire fun j => .inl (j.castLE (by omega)), ?_, fun f g hf hg => ?_⟩
  · rw [Circuit.size_wire, size_multiply]
    exact bound
  have nat (p : ℂ[X]) (h : p.degree < m) : p.natDegree < m := by
    rcases eq_or_ne p 0 with rfl | ne
    · simpa using Nat.pos_of_ne_zero (by omega : m ≠ 0)
    · exact (natDegree_lt_iff_degree_lt ne).mpr h
  have hf := nat f hf
  have hg := nat g hg
  refine ⟨fun j => ?_, fun j hj => coeff_eq_zero_of_natDegree_lt
    (natDegree_mul_le.trans_lt (by omega))⟩
  rw [Circuit.eval_wire, Sum.elim_inl, eval_multiply m r f g hf hg le]
  rfl
end

end Arche.Lessons.Complexity.Polynomials
