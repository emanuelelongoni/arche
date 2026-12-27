import Mathlib

namespace Arche.Lessons.Astra.ClaimsDevChemShapesThirdChangeThreeBottles2.Eight
open DihedralGroup
local notation "R" => ZMod 8
local notation "G" => DihedralGroup 8

def act : G → R → R
  | r k, x => k+x
  | sr k, x => -k-x

def keeps (a d : R) (g : G) :=
  (act g a = a ∧ act g (a+d) = a+d) ∨ (act g a = a+d ∧ act g (a+d) = a)

def reaches (a d x y : R) := ∃ g, keeps a d g ∧ act g x = y

private def rel (d x y : R) :=
  x = y ∨ d-x = y ∨ (d+d = 0 ∧ (d+x = y ∨ -x = y))

private theorem criterion (a d x y : R) : reaches a d (a+x) (a+y) ↔ rel d x y := by
  unfold reaches keeps rel
  constructor
  · rintro ⟨k|k,h,t⟩ <;> simp only [act] at h t
    · rcases h with ⟨h,_⟩|⟨h,j⟩
      · left; linear_combination t - h
      · right; right; refine ⟨?_,.inl ?_⟩
        · linear_combination j - h
        · linear_combination t - h
    · rcases h with ⟨h,j⟩|⟨h,_⟩
      · right; right; refine ⟨?_,.inr ?_⟩
        · linear_combination h - j
        · linear_combination t - h
      · right; left; linear_combination t - h
  · rintro (rfl|rfl|⟨h,rfl|rfl⟩)
    · exact ⟨r 0,Or.inl (by simp [act]),by simp [act]⟩
    · exact ⟨sr (-(a+a+d)),Or.inr (by simp only [act]; constructor <;> abel),
        by simp only [act]; abel⟩
    · refine ⟨r d,.inr ⟨add_comm _ _,?_⟩,by simp only [act]; abel⟩
      simp only [act]
      linear_combination h
    · refine ⟨sr (-(a+a)),.inl ⟨by simp only [act]; abel,?_⟩,by simp only [act]; abel⟩
      simp only [act]
      linear_combination -h

def Count (d : R) (n : ℕ) : Prop :=
  ∀ a : R, ∃ p : Fin n → R,
    (∀ i, p i ≠ a ∧ p i ≠ a+d) ∧
    (∀ x, x ≠ a → x ≠ a+d → ∃! i, reaches a d (p i) x)

private theorem table (d : R) {n : ℕ} (q : Fin n → R)
    (free : ∀ i, q i ≠ 0 ∧ q i ≠ d)
    (hits : ∀ x : R, x ≠ 0 → x ≠ d → ∃! i, rel d (q i) x) : Count d n := by
  intro a
  refine ⟨fun i => a+q i,fun i => by simpa using free i,?_⟩
  intro x ha hb
  obtain ⟨y,rfl⟩ : ∃ y, x = a+y := ⟨x-a,by abel⟩
  simp only [criterion]
  exact hits y (by simpa using ha) (by simpa using hb)

theorem certificate :
    Nat.card G = 16 ∧ (∀ g h : G, ∀ x, act (g*h) x = act g (act h x)) ∧
    Count 1 3 ∧ Count 2 4 ∧ Count 3 3 ∧ Count 4 2 := by
  refine ⟨by simp,?_,?_,?_,?_,?_⟩
  · rintro (i|i) (j|j) x <;> simp [act] <;> abel
  · apply table 1 ![2,3,4]  <;> simp only [ExistsUnique,rel] <;> decide
  · apply table 2 ![1,3,4,5]  <;> simp only [ExistsUnique,rel] <;> decide
  · apply table 3 ![1,4,5]  <;> simp only [ExistsUnique,rel] <;> decide
  · apply table 4 ![1,2]  <;> simp only [ExistsUnique,rel] <;> decide

end Arche.Lessons.Astra.ClaimsDevChemShapesThirdChangeThreeBottles2.Eight
