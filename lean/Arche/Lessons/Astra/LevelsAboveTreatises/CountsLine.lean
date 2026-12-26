import Arche.Lessons.Astra.LevelsAboveTreatises.CountsPoints

namespace Arche.Lessons.Astra.LevelsAboveTreatises.CountsLine

open Arche.Lessons.Quivers Arche.Lessons.Quivers.Graphs Finset
noncomputable section

abbrev Nodes (m l : ℕ) := Option (Arm ![m,m,l])
abbrev Values (m l : ℕ) := Nodes m l → ℤ

variable {m l : ℕ}

/-- Differences on the long arm, beginning at the common knot and ending at zero. -/
def steps (x : Values m l) (i : Fin (l+1)) : ℤ := line x 2 i - line x 2 (i+1)

lemma last (x : Values m l) : line x 2 (l+1) = 0 := by simp [line]

lemma total (x : Values m l) : ∑ i, steps x i = x none := by
  unfold steps
  rw [Fin.sum_univ_eq_sum_range (fun i => line x 2 i - line x 2 (i+1))]
  have e (k : ℕ) : ∑ i ∈ range k, (line x 2 i - line x 2 (i+1)) =
      x none - line x 2 k := by
    induction k with
    | zero => simp [line]
    | succ k ih => rw [sum_range_succ,ih]; ring
  rw [e,last,sub_zero]

lemma squares (f : ℕ → ℤ) (k : ℕ) :
    ∑ i ∈ range k, (f i - f (i+1))^2 = f 0^2 - f k^2 +
      2 * ∑ i ∈ range k, (f (i+1)^2 - f i * f (i+1)) := by
  induction k with
  | zero => simp
  | succ k ih => rw [sum_range_succ,ih,sum_range_succ]; ring

lemma squareSteps (x : Values m l) :
    ∑ i, steps x i ^ 2 = x none ^ 2 +
      2 * ∑ i ∈ range l, (line x 2 (i+1)^2 - line x 2 i * line x 2 (i+1)) := by
  unfold steps
  rw [Fin.sum_univ_eq_sum_range (fun i => (line x 2 i - line x 2 (i+1))^2),
    squares, sum_range_succ,last]
  simp [show line x 2 0 = x none by rfl]

def restore (d : Fin (l+1) → ℤ) (k : ℕ) :=
  ∑ i, if k ≤ i.val then d i else 0

def fromSteps (m : ℕ) (u v : ℤ) (d : Fin (l+1) → ℤ) : Values m l
  | none => restore d 0
  | some ⟨k,i⟩ => if k = 0 then u else if k = 1 then v else restore d (i.val+1)

lemma restored (m : ℕ) (u v : ℤ) (d : Fin (l+1) → ℤ) (i : ℕ) :
    line (fromSteps m u v d) 2 i = restore d i := by
  cases i with
  | zero => rfl
  | succ i =>
    by_cases h : i < l
    · simp [line, h, fromSteps]
    · have hz (j : Fin (l+1)) : ¬ i+1 ≤ j.val := by omega
      simp [line, h, restore,hz]

lemma recover (m : ℕ) (u v : ℤ) (d : Fin (l+1) → ℤ) : steps (fromSteps m u v d) = d := by
  funext i
  rw [steps, restored, restored, restore, restore, ← sum_sub_distrib,
    sum_eq_single i]
  · simp
  · intro j _ hj
    have e : i.val ≤ j.val ↔ i.val+1 ≤ j.val := by omega
    simp [e]
  · simp

lemma unique {x y : Values m l} (hm : m ≤ 1) (hd : steps x = steps y)
    (hu : line x 0 1 = line y 0 1) (hv : line x 1 1 = line y 1 1) : x = y := by
  have hc : x none = y none := by rw [← total x, ← total y, hd]
  have hl (k : ℕ) (hk : k ≤ l) : line x 2 k = line y 2 k := by
    induction k with
    | zero => exact hc
    | succ k ih =>
      have h := congrFun hd ⟨k,by omega⟩
      change line x 2 k - line x 2 (k+1) = line y 2 k - line y 2 (k+1) at h
      rw [ih (by omega)] at h
      exact sub_right_inj.mp h
  funext i
  rcases i with _|⟨k,t⟩
  · exact hc
  rw [← line_succ x k t, ← line_succ y k t]
  fin_cases k
  · change Fin m at t
    rw [show t.val = 0 by omega]
    exact hu
  · change Fin m at t
    rw [show t.val = 0 by omega]
    exact hv
  · exact hl _ t.isLt

open CountsPoints

theorem transfer {I : Type} [Fintype I] {n : ℕ} (b : Bool) (q : (I → ℤ) → ℤ)
    (f : (I → ℤ) → Fin n → ℤ)
    (sq : ∀ x, ∑ i, f x i ^ 2 = 2 * q x)
    (sum : ∀ x, b = true → (∑ i, f x i) = 0)
    (inj : Function.Injective f)
    (sur : ∀ y : Point n b, ∃ x, f x = y.val)
    (zero : q 0 = 0) :
    (∀ x, x ≠ 0 → 0 < q x) ∧
    Nat.card {x // q x = 1} = n.choose 2 * (if b then 2 else 4) := by
  constructor
  · intro x hx
    have nonneg (x : I → ℤ) (i : Fin n) (_ : i ∈ univ) := sq_nonneg (f x i)
    by_contra! h
    have eq : ∑ i, f x i ^ 2 = 0 := le_antisymm (by rw [sq]; omega) (sum_nonneg (nonneg x))
    have z : ∑ i, f 0 i ^ 2 = 0 := by rw [sq,zero,mul_zero]
    apply hx
    apply inj
    funext i
    exact (sq_eq_zero_iff.mp ((sum_eq_zero_iff_of_nonneg (nonneg x)).mp eq i (mem_univ i))).trans
      (sq_eq_zero_iff.mp ((sum_eq_zero_iff_of_nonneg (nonneg 0)).mp z i (mem_univ i))).symm
  · let g : {x // q x = 1} → Point n b :=
      fun x => ⟨f x.val,by rw [sq,x.property,mul_one],sum x.val⟩
    have hg : Function.Bijective g := by
      constructor
      · exact fun _ _ h => Subtype.ext (inj (congrArg Subtype.val h))
      · intro y
        obtain ⟨x,hx⟩ := sur y
        have h := sq x
        rw [hx,y.property.1] at h
        exact ⟨⟨x,by omega⟩,Subtype.ext hx⟩
    exact (Nat.card_congr (Equiv.ofBijective g hg)).trans (count n b)

end
end Arche.Lessons.Astra.LevelsAboveTreatises.CountsLine
