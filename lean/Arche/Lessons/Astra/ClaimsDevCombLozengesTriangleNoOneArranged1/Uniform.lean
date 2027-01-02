import Arche.Lessons.Astra.ClaimsDevCombLozengesTriangleNoOneArranged1.Enumeration
import Arche.Lessons.Astra.ClaimsDevCombLozengesTriangleNoOneArranged1.Kernel
import Arche.Lessons.Astra.ClaimsDevCombLozengesTriangleNoOneArranged1.Variance

/-! The generating polynomial of the number of walkers visiting A at time t.
Its matrix factors through the powers of the position on the cut. Only the
positions in A contribute to the perturbation of the moment matrix. -/

namespace Arche.Lessons.Astra.ClaimsDevCombLozengesTriangleNoOneArranged1.Uniform

open Arche.Lessons.Astra.ClaimsDevCombLozengesTriangleNoOneArranged1.Shared
open Arche.Lessons.Tilings.Lozenges Arche.Lessons.Tilings.Lozenges.Tri Finset
open scoped Classical

noncomputable section

open Arche.Lessons.Astra.ClaimsDevCombLozengesTriangleNoOneArranged1.Transfer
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

theorem decomposition (ht : t ≤ n+n) (A : Set ℤ) :
    ∃ (V : Matrix (Fin n) ↥(sites n) ℝ) (k : ℝ), ∀ s : ℝ,
      (cut n t A s).det = k * (V * Vᵀ + s • (masked A V * (masked A V)ᵀ)).det := by
  obtain ⟨L,u,hu,eL⟩ := Kernel.factor n t 0
  obtain ⟨R,v,hv,eR⟩ := Kernel.factor n (n+n-t) ((n : ℤ)-t)
  let w := fun x => u x * v x
  have hw (x : ℤ) : 0 ≤ w x := mul_nonneg (hu x) (hv x)
  let V := columns n w
  let D := masked A V
  refine ⟨V,L.det * R.det,fun s => ?_⟩
  have e : cut n t A s = L * (V * Vᵀ + s • (D * Dᵀ)) * Rᵀ := by
    ext i j
    rw [transform L R w hw]
    simp only [cut,rows,Matrix.of_apply,kernel,packed,Nat.cast_zero,zero_add]
    refine sum_congr rfl fun x _ => ?_
    have hl := eL i x
    rw [add_zero] at hl
    rw [hl,Kernel.flip n t ht j x,eR]
    dsimp [w,evalRow]
    ring
  rw [e,Matrix.det_mul,Matrix.det_mul,Matrix.det_transpose]
  ring

theorem hits_le (n t : ℕ) (A : Set ℤ) (T : Tiling n n n) : hits t A T ≤ n := by
  unfold hits Columns.walker_positions
  exact (card_filter_le _ _).trans (card_image_le.trans (by simp))

theorem mean_le [Fintype (Tiling n n n)] [Nonempty (Tiling n n n)]
    (t : ℕ) (A : Set ℤ) : mean (hits (n := n) t A) ≤ n := by
  rw [mean,finsum_eq_sum_of_fintype,Nat.card_eq_fintype_card]
  apply (div_le_iff₀ (by exact_mod_cast Fintype.card_pos (α := Tiling n n n))).mpr
  calc
    _ ≤ ∑ _ : Tiling n n n, (n : ℝ) := sum_le_sum fun T _ => by exact_mod_cast hits_le n t A T
    _ = _ := by simp [mul_comm]

theorem on_one_line (n t : ℕ) (hn : 1 ≤ n) (ht : 0 < t) (ht' : t < 2*n) (A : Set ℤ) :
    Finite (Tiling n n n) ∧ Nonempty (Tiling n n n) ∧
    variance (hits (n := n) t A) ≤ mean (hits (n := n) t A) ∧
    mean (hits (n := n) t A) ≤ n ∧ variance (hits (n := n) t A) ≤ n := by
  obtain ⟨fin,ne,_⟩ := Enumeration.count n n n hn hn hn
  let _ : Fintype (Tiling n n n) := Fintype.ofFinite _
  have internal : 0 < t ∧ t < n+n := ⟨ht,by omega⟩
  obtain ⟨V,k,hk⟩ := decomposition internal.2.le A
  have hv := Variance.gram_bound (hits (n := n) t A) (V * Vᵀ) (masked A V) k
    (by rw [transpose_mul,transpose_transpose])
    (fun s => (generating hn internal.2.le A s).trans (hk s))
  have hm := mean_le (n := n) t A
  exact ⟨fin,ne,hv,hm,hv.trans hm⟩

end

end Arche.Lessons.Astra.ClaimsDevCombLozengesTriangleNoOneArranged1.Uniform
