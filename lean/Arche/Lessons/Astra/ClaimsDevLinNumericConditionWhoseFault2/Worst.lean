import Mathlib

namespace Arche.Lessons.Astra.ClaimsDevLinNumericConditionWhoseFault2.Worst
noncomputable section

abbrev V := ℝ × ℝ
def plus : V := (1, 1)
def minus : V := (1, -1)
def length (x : V) := Real.sqrt (x.1^2 + x.2^2)
def solve (x : V) : V := ((x.1+x.2)/20) • plus + (5*(x.1-x.2)) • minus

lemma sqLength (x : V) : (length x)^2 = x.1^2 + x.2^2 :=
  Real.sq_sqrt (by positivity)

lemma positive {x : V} (hx : x ≠ 0) : 0 < length x := by
  apply Real.sqrt_pos_of_pos
  by_contra! h
  exact hx (Prod.ext (by simp; nlinarith [sq_nonneg x.2]) (by simp; nlinarith [sq_nonneg x.1]))

lemma bounds (x : V) :
    length x / 10 ≤ length (solve x) ∧ length (solve x) ≤ 10 * length x ∧
    (length (solve x) = length x / 10 ↔ x.1 = x.2) ∧
    (length (solve x) = 10 * length x ↔ x.1 = -x.2) := by
  have hj := sqLength (solve x)
  simp only [solve, plus, minus, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
    smul_eq_mul] at hj
  have lo : (length (solve x))^2 - (length x / 10)^2 = 9999/200*(x.1-x.2)^2 := by
    unfold solve plus minus
    rw [hj,div_pow,sqLength]
    ring
  have hi : (10*length x)^2 - (length (solve x))^2 = 9999/200*(x.1+x.2)^2 := by
    unfold solve plus minus
    rw [hj]
    nlinarith only [sqLength x]
  have hx : 0 ≤ length x := Real.sqrt_nonneg _
  have hs : 0 ≤ length (solve x) := Real.sqrt_nonneg _
  refine ⟨by nlinarith [sq_nonneg (x.1-x.2)], by nlinarith [sq_nonneg (x.1+x.2)], ?_, ?_⟩
  · constructor
    · intro h
      rw [h] at lo
      nlinarith
    · intro h
      rw [h] at lo
      nlinarith
  · constructor
    · intro h
      rw [h] at hi
      nlinarith
    · intro h
      rw [h] at hi
      nlinarith

theorem worst_change (A : V →ₗ[ℝ] V)
    (hp : A plus = (10:ℝ) • plus) (hm : A minus = (0.1:ℝ) • minus)
    (b e : V) (hb : b ≠ 0) (he : length e = length b / 100) :
    (∀ x, A (solve x) = x ∧ solve (A x) = x) ∧
    let r := length (solve (b + e) - solve b) / length (solve b)
    r ≤ 1 ∧
    (r = 1 ↔ b.1 = b.2 ∧ e.1 = -e.2) ∧
    (b.1 = -b.2 → e.1 = -e.2 → r = 1/100) ∧
    (b.1 = -b.2 → e.1 = e.2 → r = 1/10000) ∧
    (b.1 = b.2 → e.1 = e.2 → r = 1/100) := by
  constructor
  · intro x
    constructor
    · rw [solve, map_add, map_smul, map_smul, hp, hm]
      ext <;> simp [plus,minus] <;> ring
    · have h : A x = ((x.1+x.2)/2) • ((10:ℝ) • plus) + ((x.1-x.2)/2) • ((0.1:ℝ) • minus) := by
        rw [← hp, ← hm, ← map_smul, ← map_smul, ← map_add]
        congr 1
        ext <;> simp [plus,minus] <;> ring
      rw [h]
      ext <;> simp [solve,plus,minus] <;> ring
  · have lin : solve (b+e) - solve b = solve e := by
      ext <;> simp [solve,plus,minus] <;> ring
    obtain ⟨lo, _, bl, bh⟩ := bounds b
    obtain ⟨_, hi, el, eh⟩ := bounds e
    have pos : 0 < length (solve b) := by linarith [positive hb]
    dsimp only
    rw [lin, div_le_iff₀ pos, div_eq_iff (ne_of_gt pos), div_eq_iff (ne_of_gt pos),
      div_eq_iff (ne_of_gt pos), ← bl, ← bh, ← el, ← eh]
    constructor
    · linarith
    constructor
    · constructor
      · intro h
        constructor <;> linarith
      · rintro ⟨h,k⟩
        linarith
    · refine ⟨?_,?_,?_⟩ <;> intro h k <;> linarith

end
end Arche.Lessons.Astra.ClaimsDevLinNumericConditionWhoseFault2.Worst
