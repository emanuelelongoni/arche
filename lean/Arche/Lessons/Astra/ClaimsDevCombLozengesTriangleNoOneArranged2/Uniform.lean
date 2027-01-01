import Arche.Lessons.Astra.ClaimsDevCombLozengesTriangleNoOneArranged2.Bijection
import Arche.Lessons.Astra.ClaimsDevCombLozengesTriangleNoOneArranged2.Transfer
import Arche.Lessons.Astra.ClaimsDevCombLozengesTriangleNoOneArranged2.Kernel
import Arche.Lessons.Astra.ClaimsDevCombLozengesTriangleNoOneArranged2.Variance

/-! The generating polynomial of the number of walkers visiting A at time t.
Its matrix factors through the powers of the position on the cut. Only the
positions in A contribute to the perturbation of the moment matrix. -/

/- Adapted from #3175, commit 48db35bdc2, to keep the drill proofs independent
of the as-yet unattached counting and variance lemmas on that branch. -/
namespace Arche.Lessons.Astra.ClaimsDevCombLozengesTriangleNoOneArranged2.Uniform

open Arche.Lessons.Astra.ClaimsDevCombLozengesTriangleNoOneArranged2.Shared
open Arche.Lessons.Tilings.Lozenges Arche.Lessons.Tilings.Lozenges.Tri Finset
open Arche.Lessons.Astra.ClaimsDevCombLozengesTriangleNoOneArranged1
open scoped Classical

noncomputable section

open Arche.Lessons.Astra.ClaimsDevCombLozengesTriangleNoOneArranged2.Transfer
open Matrix

def sites (n : ℕ) : Finset ℤ := Ico 0 ((n : ℤ)+n)

def mark (A : Set ℤ) (s : ℝ) (x : ℤ) : ℝ := if x ∈ A then 1+s else 1

variable {n t : ℕ}

theorem weight (hn : 0 < n) (ht : t ≤ n+n) (A : Set ℤ) (s : ℝ) (T : Tiling n n n) :
    (1+s)^hits t A T =
      ∏ i, restrictTo (sites n) (mark A s)
        (walk (packed 0 n) (Bijection.equiv n n n hn hn T).val t i) := by
  let r := Bijection.equiv n n n hn hn T
  have inj := (r.property.1 t ht).injective
  rw [hits,Bijection.walker_id n t hn ht T,filter_image,card_image_of_injective _ inj,
    ← prod_const,prod_filter]
  refine prod_congr rfl fun i _ => ?_
  have h := Pairs.point_slot r ht i
  have hs : walk (packed 0 n) r.val t i ∈ sites n :=
    mem_Ico.mpr ⟨h.2.1,h.2.2.1⟩
  rw [restrictTo,ite_eq_left hs,mark]

def cut (n t : ℕ) (A : Set ℤ) (s : ℝ) :=
  rows (packed 0 n) (kernel t (n+n-t) (packed n n) (sites n) (mark A s))

theorem generating [Fintype (Tiling n n n)] (hn : 0 < n) (ht : t ≤ n+n)
    (A : Set ℤ) (s : ℝ) :
    (∑ T : Tiling n n n, (1+s)^hits t A T) = (cut n t A s).det := by
  rw [cut,← marked (packed_mono 0 n).monotone (packed_mono n n) _ _ _ _ ht,
    total_family]
  exact Fintype.sum_equiv (Bijection.equiv n n n hn hn) _ _ (weight hn ht A s)

/-- Columns of powers, scaled by the square root of the product of the
two nonnegative binomial weights. -/
def columns (n : ℕ) (w : ℤ → ℝ) : Matrix (Fin n) ↥(sites n) ℝ :=
  of fun k x => (x.val : ℝ)^k.val * Real.sqrt (w x.val)

def masked (A : Set ℤ) (V : Matrix (Fin n) ↥(sites n) ℝ) :=
  of fun k (x : ↥(sites n)) => if x.val ∈ A then V k x else 0

/-- After the two changes of basis, each site contributes its own
rank-one matrix. -/
theorem gram_entry (V : Matrix (Fin n) ↥(sites n) ℝ) (A : Set ℤ) (s : ℝ)
    (i j : Fin n) :
    (V * Vᵀ + s • (masked A V * (masked A V)ᵀ)) i j =
      ∑ x : ↥(sites n), V i x * mark A s x.val * V j x := by
  simp only [Matrix.add_apply,Matrix.smul_apply,Matrix.mul_apply,Matrix.transpose_apply,
    smul_eq_mul,mul_sum,← sum_add_distrib]
  refine sum_congr rfl fun x _ => ?_
  by_cases hx : x.val ∈ A <;> simp [mark,masked,hx]
  ring

def evalRow (L : Matrix (Fin n) (Fin n) ℝ) (i : Fin n) (x : ℤ) :=
  ∑ k : Fin n, L i k * (x : ℝ)^k.val

theorem transform (L R : Matrix (Fin n) (Fin n) ℝ) (w : ℤ → ℝ)
    (hw : ∀ x, 0 ≤ w x) (A : Set ℤ) (s : ℝ) (i j : Fin n) :
    let V := columns n w
    let D := masked A V
    (L * (V * Vᵀ + s • (D * Dᵀ)) * Rᵀ) i j =
      ∑ x ∈ sites n, evalRow L i x * mark A s x * evalRow R j x * w x := by
  intro V D
  have he : V * Vᵀ + s • (D * Dᵀ) =
      V * (of fun x j => mark A s x.val * V j x) := by
    ext k l
    rw [gram_entry,Matrix.mul_apply]
    exact sum_congr rfl fun x _ => by rw [Matrix.of_apply,mul_assoc]
  rw [he,← Matrix.mul_assoc,Matrix.mul_assoc (L * V),Matrix.mul_apply]
  refine Eq.trans ?_ (sum_coe_sort (sites n) _)
  refine sum_congr rfl fun x _ => ?_
  have hv (k : Fin n) : V k x = (x.val : ℝ)^k.val * Real.sqrt (w x.val) := rfl
  simp only [Matrix.mul_apply,Matrix.of_apply,Matrix.transpose_apply,hv,evalRow]
  simp only [← mul_assoc, ← sum_mul]
  have hr : ∑ k : Fin n, mark A s x.val * (x.val : ℝ)^k.val *
      Real.sqrt (w x.val) * R j k =
      (∑ k : Fin n, R j k * (x.val : ℝ)^k.val) * mark A s x.val * Real.sqrt (w x.val) := by
    simp only [sum_mul]
    exact sum_congr rfl fun k _ => by ring
  rw [hr]
  linear_combination
    (∑ k : Fin n, L i k * (x.val : ℝ)^k.val) * (∑ k : Fin n, R j k * (x.val : ℝ)^k.val) *
      mark A s x.val * Real.sq_sqrt (hw x.val)


def cutWeight (n t : ℕ) (x : ℤ) : ℝ :=
  Kernel.mass n t x * Kernel.mass n (n+n-t) (x + ((n : ℤ) - t))

theorem decomposition (ht : t ≤ n+n) (A : Set ℤ) :
    let V := columns n (cutWeight n t)
    ∃ k : ℝ, ∀ s : ℝ,
      (cut n t A s).det = k * (V * Vᵀ + s • (masked A V * (masked A V)ᵀ)).det := by
  obtain ⟨L,eL⟩ := Kernel.factor n t 0
  obtain ⟨R,eR⟩ := Kernel.factor n (n+n-t) ((n : ℤ)-t)
  have hw (x : ℤ) : 0 ≤ cutWeight n t x := mul_nonneg (Kernel.mass_nn ..) (Kernel.mass_nn ..)
  intro V
  let D := masked A V
  refine ⟨L.det * R.det,fun s => ?_⟩
  have e : cut n t A s = L * (V * Vᵀ + s • (D * Dᵀ)) * Rᵀ := by
    ext i j
    rw [transform L R (cutWeight n t) hw]
    simp only [cut,rows,Matrix.of_apply,kernel,packed,Nat.cast_zero,zero_add]
    refine sum_congr rfl fun x _ => ?_
    have hl := eL i x
    simp only [add_zero] at hl
    rw [hl,Kernel.flip n t ht j x,eR]
    dsimp [cutWeight,evalRow]
    ring
  rw [e,Matrix.det_mul,Matrix.det_mul,Matrix.det_transpose]
  ring

/-- An explicit nonintersecting family rises for its first n steps. -/
theorem sample (n : ℕ) (hn : 0 < n) :
    Finite (Tiling n n n) ∧ Nonempty (Tiling n n n) := by
  let r : Table n (n+n) := fun j _ => decide (j.val < n)
  have eq (t : ℕ) (ht : t ≤ n+n) (i : Fin n) :
      walk (packed 0 n) r t i = (i.val : ℤ) + min t n := by
    induction t with
    | zero => simp [packed]
    | succ t ih =>
      rw [walk_step _ _ _ (by omega),ih (by omega)]
      simp only [rise,r,decide_eq_true_eq]
      split <;> omega
  have hg : Good (packed 0 n) (packed n n) r := by
    constructor
    · intro t ht i j hij
      rw [eq t ht,eq t ht]
      omega
    · funext i
      rw [eq _ le_rfl,packed]
      omega
  let E := Bijection.equiv n n n hn hn
  exact ⟨Finite.of_injective _ E.injective,⟨E.symm ⟨r,hg⟩⟩⟩

theorem fluctuations [Fintype (Tiling n n n)] [Nonempty (Tiling n n n)]
    (hn : 0 < n) (ht : t ≤ n+n) (A : Set ℤ) :
    variance (hits (n := n) t A) ≤ mean (hits (n := n) t A) := by
  obtain ⟨k,hk⟩ := decomposition ht A
  let V := columns n (cutWeight n t)
  exact Variance.gram_bound (hits (n := n) t A) (V * Vᵀ) (masked A V) k
    (by rw [transpose_mul,transpose_transpose])
    (fun s => (generating hn ht A s).trans (hk s))

end

end Arche.Lessons.Astra.ClaimsDevCombLozengesTriangleNoOneArranged2.Uniform
