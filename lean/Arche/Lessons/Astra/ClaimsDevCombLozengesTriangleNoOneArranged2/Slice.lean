import Arche.Lessons.Astra.ClaimsDevCombLozengesTriangleNoOneArranged2.Uniform
import Arche.Lessons.Astra.ClaimsDevCombLozengesTriangleNoOneArranged2.Hahn
import Arche.Lessons.Astra.ClaimsDevCombLozengesTriangleNoOneArranged2.Spectral
import Arche.Lessons.Astra.ClaimsDevCombLozengesTriangleNoOneArranged2.Labels

/-! The two factorial weights on the cut, in the coordinate starting at its lower end. -/

namespace Arche.Lessons.Astra.ClaimsDevCombLozengesTriangleNoOneArranged2.Slice

open Finset Arche.Lessons.Astra.ClaimsDevCombLozengesTriangleNoOneArranged2.Uniform Spectral Shared HahnDefs Labels
open scoped Classical Topology
noncomputable section

/-- The extra sites beyond the original n, and the coordinate of the first site. -/
def extra (n t : ℕ) := min t (n+n-t)
def lo (n t : ℕ) : ℤ := max 0 ((t : ℤ)-n)

def atRow (n t y : ℕ) := cutWeight n t (lo n t + y)

variable {n t : ℕ}

theorem extra_le (n t : ℕ) : extra n t ≤ n := by unfold extra; omega

theorem support (ht : t ≤ n+n) (x : ℤ) :
    (0 ≤ x - lo n t ∧ x - lo n t < (↑(n+extra n t) : ℤ)) ↔
      (0 ≤ x ∧ x < (t : ℤ) + n) ∧
        (0 ≤ x + ((n : ℤ)-t) ∧ x+((n : ℤ)-t) < ((n+n-t : ℕ) : ℤ)+n) := by
  unfold lo extra
  omega

theorem on_line {x : ℤ} (hp : valid n (t,x)) :
    t < n+n ∧ 0 ≤ x - lo n t ∧ x - lo n t < (↑(n+extra n t) : ℤ) := by
  rw [valid,face,Arche.Lessons.Tilings.Lozenges.inside_up] at hp
  dsimp only at hp
  unfold lo extra
  omega

theorem positive (ht : t ≤ n+n) (y : ℕ) (hy : y < n+extra n t) : 0 < atRow n t y := by
  have hs := (support ht (lo n t + y)).mp (by omega)
  exact mul_pos (Kernel.mass_pos hs.1) (Kernel.mass_pos hs.2)

theorem vanish (ht : t ≤ n+n) {x : ℤ}
    (hx : ¬ (0 ≤ x - lo n t ∧ x - lo n t < (↑(n+extra n t) : ℤ))) :
    cutWeight n t x = 0 := by
  rw [support ht] at hx
  unfold cutWeight Kernel.mass
  split_ifs <;> first | tauto | simp


theorem real_coeff (ht : t ≤ n+n) {x : ℤ} {y : ℕ} (e : x = lo n t + y) :
    B n (extra n t) y = ((t : ℝ) + n - 1 - x) * (2*(n : ℝ) - 1 - x) ∧
    E n (extra n t) y = (x : ℝ) * ((n : ℝ) - t + x) := by
  subst x
  by_cases h : t ≤ n
  · have hl : lo n t = 0 := by unfold lo; omega
    have hm : extra n t = t := by unfold extra; omega
    rw [hl,hm]
    unfold B E
    push_cast
    constructor <;> ring
  · have hl : lo n t = (t : ℤ) - n := by unfold lo; omega
    have hm : extra n t = n+n-t := by unfold extra; omega
    rw [hl,hm]
    unfold B E
    rw [Nat.cast_sub ht]
    push_cast
    constructor <;> ring

theorem balance (ht : t ≤ n+n) (y : ℕ) (hy : y+1 < n+extra n t) :
    atRow n t y * B n (extra n t) y = atRow n t (y+1) * E n (extra n t) (y+1) := by
  let x := lo n t + y
  have hx : x+1 = lo n t + (↑(y+1 : ℕ) : ℤ) := by dsimp [x]; omega
  have a := (support ht x).mp (by dsimp [x]; omega)
  have b := (support ht (x+1)).mp (by dsimp [x]; omega)
  have hL := Kernel.balance a.1.1 b.1.2
  have hR := Kernel.balance (t := n+n-t) (n := n) a.2.1 (by have := b.2.2; omega)
  have h := congrArg₂ (fun u v : ℝ => u * v) hL hR
  unfold atRow cutWeight
  rw [← hx,(real_coeff ht (x := x) (y := y) rfl).1,(real_coeff ht hx).2]
  rw [Nat.cast_sub ht] at h
  dsimp only [x] at h ⊢
  push_cast at h ⊢
  rw [add_right_comm (lo n t + y) 1 ((n : ℤ)-t)]
  convert h using 1 <;> ring1

open Matrix hiding J

abbrev Vectors (n t : ℕ) := Fin (n+extra n t) → Fin (n+extra n t) → ℝ

def index (ht : t ≤ n+n) (y : Fin (n+extra n t)) : ↥(sites n) :=
  ⟨lo n t + y.val,mem_Ico.mpr (by unfold lo; have := y.isLt; unfold extra at *; omega)⟩

/-- Extend the first n rows by zero at impossible sites. -/
def low (v : Vectors n t) : Matrix (Fin n) ↥(sites n) ℝ :=
  of fun k z => coord (v (Fin.castAdd (extra n t) k)) (z.val - lo n t)

theorem low_at (ht : t ≤ n+n) (v : Vectors n t) (k : Fin n) (y : Fin (n+extra n t)) :
    low v k (index ht y) = v (Fin.castAdd (extra n t) k) y := by
  simp [low,index]

theorem gram (ht : t ≤ n+n) {v : Vectors n t} (ho : ortho v) : low v * (low v)ᵀ = 1 := by
  ext i j
  rw [Matrix.mul_apply,Matrix.one_apply]
  have hi : Function.Injective (index ht) := by
    intro a b h
    have := congrArg Subtype.val h
    simp [index] at this
    exact Fin.ext this
  have he := ho (Fin.castAdd (extra n t) i) (Fin.castAdd (extra n t) j)
  simp only [Fin.castAdd_inj] at he
  rw [← he]
  symm
  refine Fintype.sum_of_injective (index ht) hi _ _ ?_ ?_
  · intro z hz
    have h : ¬ (0 ≤ z.val - lo n t ∧ (z.val - lo n t).toNat < n+extra n t) := by
      intro hk
      apply hz
      exact ⟨⟨_,hk.2⟩,Subtype.ext (by simp only [index]; omega)⟩
    simp only [low,Matrix.of_apply,coord,h,dite_false,zero_mul]
  · intro y
    simp only [Matrix.transpose_apply, low_at ht]

theorem decomposition_low (hn : 0 < n) (ht : t ≤ n+n) :
    ∃ v : Vectors n t, ortho v ∧
      eigen (J n (extra n t)) (fun k => eig n k.val) v ∧
      ∃ C : Matrix (Fin n) (Fin n) ℝ, Uniform.columns n (cutWeight n t) = C * low v := by
  obtain ⟨v,ho,he,C,hC⟩ :=
    Hahn.basis n (extra n t) hn (extra_le n t) (atRow n t)
      (positive ht) (balance ht) (lo n t)
  refine ⟨v,ho,he,C,?_⟩
  ext i z
  by_cases hz : 0 ≤ z.val - lo n t ∧ z.val - lo n t < (↑(n+extra n t) : ℤ)
  · let y : Fin (n+extra n t) := ⟨(z.val - lo n t).toNat,by omega⟩
    have e : z = index ht y := by
      apply Subtype.ext
      simp only [index,y]
      omega
    rw [e,Matrix.mul_apply]
    simp only [low_at ht]
    rw [← hC i y]
    simp [Uniform.columns,index,atRow]
  · have h : ¬ (0 ≤ z.val - lo n t ∧ (z.val - lo n t).toNat < n+extra n t) := by omega
    simp only [Uniform.columns,vanish ht hz,Matrix.mul_apply,low,Matrix.of_apply,coord,h,dite_false,
      Real.sqrt_zero,mul_zero,sum_const_zero]

end

end Arche.Lessons.Astra.ClaimsDevCombLozengesTriangleNoOneArranged2.Slice
