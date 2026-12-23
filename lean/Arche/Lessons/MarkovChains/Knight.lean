import Mathlib
import Arche.Lessons.MarkovChains.Kac

namespace Arche.Lessons.MarkovChains.Knight

open Finset
abbrev Square := Fin 8 × Fin 8
def moves : Fin 8 → ℤ × ℤ :=
  ![(2,1),(2,-1),(-2,1),(-2,-1),(1,2),(1,-2),(-1,2),(-1,-2)]

def fits (d : ℤ) (x : Fin 8) : Bool :=
  decide (0 ≤ (x.val : ℤ) + d ∧ (x.val : ℤ) + d < 8)

def sources (i : Fin 8) : Finset Square :=
  (univ.filter (fun x => fits (moves i).1 x = true)) ×ˢ (univ.filter (fun x => fits (moves i).2 x = true))

def degree (s : Square) := ∑ i, if s ∈ sources i then 1 else 0

lemma perMove (i : Fin 8) : (sources i).card = 42 := by
  unfold sources
  rw [card_product]
  fin_cases i <;> decide

lemma total : ∑ s, degree s = 336 := by
  unfold degree
  rw [sum_comm]
  have count (i : Fin 8) : (∑ s : Square, if s ∈ sources i then 1 else 0 : ℕ) = 42 := by
    simpa using perMove i
  simp only [count]
  norm_num

noncomputable section

def edge (s t : Square) : ℝ :=
  ∑ i : Fin 8, if (t.1.val : ℤ) = s.1.val + (moves i).1 ∧
    (t.2.val : ℤ) = s.2.val + (moves i).2 then 1 else 0

lemma nn (s t) : 0 ≤ edge s t := sum_nonneg fun i _ => by split <;> norm_num

lemma sym (s t) : edge s t = edge t s := by
  let e : Equiv.Perm (Fin 8) :=
    ⟨![3,2,1,0,7,6,5,4],![3,2,1,0,7,6,5,4],by intro i; fin_cases i <;> rfl,
      by intro i; fin_cases i <;> rfl⟩
  apply Fintype.sum_equiv e
  intro i
  have neg : moves (e i) = (-(moves i).1,-(moves i).2) := by fin_cases i <;> rfl
  rw [neg]
  simp only
  split_ifs <;> first | rfl | omega

lemma row (s) : ∑ t, edge s t = degree s := by
  unfold edge degree
  rw [sum_comm,Nat.cast_sum]
  apply sum_congr rfl
  intro i _
  simp only [sources,mem_product,mem_filter,mem_univ,true_and,fits,decide_eq_true_eq]
  split_ifs with h
  · let t : Square := (⟨(s.1.val + (moves i).1).toNat,by omega⟩,
      ⟨(s.2.val + (moves i).2).toNat,by omega⟩)
    rw [sum_eq_single t]
    · simp [t,Int.toNat_of_nonneg h.1.1,Int.toNat_of_nonneg h.2.1]
    · intro u _ ne
      split
      · exact False.elim (ne (Prod.ext (Fin.ext (by simp [t]; omega))
          (Fin.ext (by simp [t]; omega))))
      · rfl
    · simp
  · rw [Nat.cast_zero]
    apply sum_eq_zero
    intro t _
    split <;> first | rfl | omega

lemma positive (s : Square) : 0 < (degree s : ℝ) := by
  have all : ∀ a b : Fin 8, 0 < degree (a,b) := by decide +kernel
  exact_mod_cast all s.1 s.2

def walk : Kac.Chain Square where
  p := Matrix.of fun s t => edge s t / degree s
  pos := fun s t => div_nonneg (nn s t) (positive s).le
  row := fun s => by simp only [Matrix.of_apply,← sum_div,row,div_self (positive s).ne']

/-- x.prob.chains.knight.solution. Connectivity is given in the problem. -/
theorem corner (connected : ∀ s t, Relation.ReflTransGen (fun u v => 0 < edge u v) s t)
    (s : Square) (x : s.1 = 0 ∨ s.1 = 7) (y : s.2 = 0 ∨ s.2 = 7) :
    (∑' t, Kac.later walk {s} t s) = 168 := by
  have irr (u v) : Kac.Reach walk u v := by
    induction connected u v with
    | refl => exact .refl
    | tail _ h ih => exact .tail ih (div_pos h (positive _))
  have inv (z) : ∑ t, (degree t : ℝ) * walk.p t z = degree z := by
    simp only [walk,Matrix.of_apply,fun t => mul_div_cancel₀ _ (positive t).ne',
      fun t => sym t z,row]
  have stat := Kac.normalize walk (fun t => (degree t : ℝ)) (fun t => (positive t).le)
    (sum_pos (fun t _ => positive t) univ_nonempty) inv
  obtain ⟨π,_,uniq,ret⟩ := Kac.kac walk irr
  have formula := (ret s).1.symm
  rw [← uniq _ stat,← Nat.cast_sum] at formula
  have two : degree s = 2 := by
    rcases s with ⟨i,j⟩
    change i = 0 ∨ i = 7 at x
    change j = 0 ∨ j = 7 at y
    rcases x with rfl|rfl <;> rcases y with rfl|rfl <;> decide
  simp only [total,two] at formula
  have e := congrArg (fun z : ℝ => z⁻¹) formula
  norm_num at e
  linarith

end
end Arche.Lessons.MarkovChains.Knight
