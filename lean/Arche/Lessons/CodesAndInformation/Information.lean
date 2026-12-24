import Mathlib
import Arche.Lessons.FiniteChance.Entropy

namespace Arche.Lessons.CodesAndInformation.Information
open Finset Real
open FiniteChance.Space (Law const)
open FiniteChance.Entropy (info mass nn group law H pair C trivialH same given more gibbs joint)
noncomputable section
open scoped Classical
variable {Ω α β γ : Type} [Fintype Ω] [Fintype α] [Fintype β] [Fintype γ]

variable (p : Law Ω) (X : Ω → α) (Y : Ω → β) (Z : Ω → γ)

omit [Fintype α] in
/-- prob.codes.information.proof (a). Expand joint masses on each positive fiber. -/
theorem splitH : C p X Y = ∑ y ∈ univ, H (given p Y y) X * mass p Y y :=
  FiniteChance.Entropy.splitH p X Y

omit [Fintype α] in
/-- prob.codes.information.proof (a). Telescope the entropies of successive prefixes. -/
theorem chain (V : ℕ → Ω → α) (n : ℕ) :
    H p (fun i (j : Fin n) => V j i) =
    ∑ k ∈ range n, C p (V k) (fun i (j : Fin k) => V j i) := by
  induction n with
  | zero =>
    rw [sum_range_zero, ← trivialH p]
    exact same p _ _ (by simp [funext_iff])
  | succ n ih =>
    rw [sum_range_succ, ← ih, C, add_sub_cancel]
    apply same
    intro i j
    simp only [pair, Prod.mk.injEq, funext_iff]
    constructor
    · exact fun h => ⟨h (Fin.last n), fun k => h k.castSucc⟩
    · rintro ⟨a,b⟩ k
      exact Fin.lastCases a b k

/-- prob.codes.information.proof (b). A deterministic observation adds no entropy. -/
theorem processing (f : β → γ) : C p X Y ≤ C p X (f ∘ Y) := by
  have h := more p X (f ∘ Y) Y
  unfold C at *
  rw [same p (pair (f ∘ Y) Y) Y (by simp [pair]; grind),
    same p (pair X (pair (f ∘ Y) Y)) (pair X Y) (by simp [pair]; grind)] at h
  exact h

private lemma limited (s : Finset α) (n : ℕ) (hn : 0 < n) (size : #s ≤ n)
    (hs : ∀ i, 0 < p.w i → X i ∈ s) : H p X ≤ log n / log 2 := by
  let q (x : α) := if x ∈ s then (n : ℝ)⁻¹ else 0
  have t : ∑ x, q x ≤ 1 := by
    have e : ∑ x, q x = (#s : ℝ) / n := by simp [q, div_eq_mul_inv]
    rw [e, div_le_one (by positivity)]
    exact_mod_cast size
  have pos (x) (hx : 0 < mass p X x) : 0 < q x := by
    by_cases h : x ∈ s
    · simp [q,h,hn]
    exfalso
    apply hx.not_ge
    apply sum_nonpos
    intro i _
    split
    · next e => exact le_of_not_gt fun hi => h (e ▸ hs i hi)
    · exact le_rfl
  have d := (gibbs (law p X) q (fun x => by unfold q; split <;> positivity) t pos).1
  change (∑ x, info (mass p X x) * mass p X x) ≤ ∑ x, info (q x) * mass p X x at d
  rw [group, group] at d
  apply d.trans_eq
  rw [← const p (log n / log 2)]
  apply sum_congr rfl
  intro i _
  rcases (p.pos i).eq_or_lt with e|e
  · simp [← e]
  simp [q, hs i e, info]

def errorBit (U : Ω → α) (i : Ω) : Bool := decide (X i ≠ U i)
def binaryH (e : ℝ) := info e * e + info (1-e) * (1-e)

/-- prob.codes.information.proof (c), with guesses in the same alphabet. -/
theorem fano (f : β → α) (m : ℕ) (hm : 2 ≤ m) (size : Fintype.card α ≤ m) :
    let e := mass p (errorBit X (f ∘ Y)) true
    C p X Y ≤ binaryH e + e * (log (m-1 : ℕ) / log 2) := by
  let U := f ∘ Y
  let B := errorBit X U
  let T := pair B U
  let L := log (m-1 : ℕ) / log 2
  have chainE : C p X U = C p B U + C p X T := by
    have eq := same p (pair X T) (pair X U) (by
      intro i j
      simp only [T, pair, B, errorBit, Prod.mk.injEq]
      grind)
    unfold C
    rw [eq]
    unfold T
    ring
  have bit : H p B = binaryH (mass p B true) := by
    have h : ∑ b, mass p B b = 1 := (law p B).total
    rw [Fintype.sum_bool] at h
    have e : mass p B false = 1 - mass p B true := by linarith
    rw [← show ∑ b, info (mass p B b) * mass p B b = H p B from group p B _, Fintype.sum_bool, e]
    rfl
  have rest : C p X T ≤ mass p B true * L := by
    rw [splitH, Fintype.sum_prod_type, Fintype.sum_bool]
    have total : ∑ z, mass p T (true,z) = mass p B true := by
      unfold mass
      rw [sum_comm]
      apply sum_congr rfl
      intro i _
      by_cases h : B i = true <;> simp [T, pair, h]
    rw [← total, sum_mul, ← sum_add_distrib]
    apply sum_le_sum
    intro z _
    have fiber (b : Bool) (i) (hi : 0 < (given p T (b,z)).w i)
        (h : 0 < mass p T (b,z)) : (X i ≠ z) ↔ b = true := by
      have e : T i = (b,z) := by
        by_contra ne
        simp [given,h,ne] at hi
      simp only [T, pair, Prod.mk.injEq] at e
      rw [← e.1, ← e.2]
      simp [B,errorBit]
    have good : H (given p T (false,z)) X * mass p T (false,z) ≤ 0 := by
      rcases (nn p T (false,z)).eq_or_lt with h|h
      · simp [← h]
      have a := limited (given p T (false,z)) X {z} 1 (by decide) (by simp)
        (fun i hi => by simpa using fiber false i hi h)
      simp at a
      exact mul_nonpos_of_nonpos_of_nonneg a h.le
    apply (add_le_of_nonpos_right good).trans
    rw [mul_comm _ L]
    rcases (nn p T (true,z)).eq_or_lt with h|h
    · simp [← h]
    apply mul_le_mul_of_nonneg_right _ h.le
    apply limited _ _ (univ.erase z) _ (by omega)
    · simp only [card_erase_of_mem (mem_univ z), card_univ]
      omega
    · intro i hi
      exact mem_erase.mpr ⟨(fiber true i hi h).mpr rfl, mem_univ _⟩
  apply (processing p X Y f).trans
  rw [show C p X (f ∘ Y) = _ from chainE]
  exact add_le_add ((joint p B U).2.1.trans_eq bit) rest
end
end Arche.Lessons.CodesAndInformation.Information
