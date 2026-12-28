import Arche.Lessons.ContinuedFractions.EverySequence

set_option autoImplicit false

namespace Arche.Lessons.Astra.ClaimsDevNtApproxConvergentsNameForEveryNumber1.Cylinder

open Arche.Lessons.Approximation.ContinuedFraction
open Arche.Lessons.ContinuedFractions.EverySequence

noncomputable section

def between (x u v : ℝ) : Prop := u < x ∧ x < v ∨ v < x ∧ x < u

lemma peel {x : ℝ} (hx : Irrational x) (d : ℤ) {u v : ℝ} (hu : 1 ≤ u) (hv : 1 ≤ v) :
    (a x 0 = d ∧ between (t x 1) u v) ↔ between x (d + u⁻¹) (d + v⁻¹) := by
  have up : 0 < u := by linarith
  have vp : 0 < v := by linarith
  have hfloor (h : between x (d + u⁻¹) (d + v⁻¹)) : a x 0 = d := by
    have ub := inv_le_one_of_one_le₀ hu
    have vb := inv_le_one_of_one_le₀ hv
    apply Int.floor_eq_iff.mpr
    change (d : ℝ) ≤ x ∧ x < d + 1
    rcases h with h | h <;> constructor <;> linarith [inv_pos.mpr up, inv_pos.mpr vp]
  have iff' (h : a x 0 = d) : between (t x 1) u v ↔ between x (d + u⁻¹) (d + v⁻¹) := by
    have hp : 0 < x - d := sub_pos.mpr (by rw [← h]; exact gap hx 0)
    have ht : t x 1 = (x - d)⁻¹ := by
      change 1 / (x - a x 0) = _
      rw [h, one_div]
    have lt (w : ℝ) (hw : 0 < w) : w < t x 1 ↔ x < d + w⁻¹ := by
      rw [ht, lt_inv_comm₀ hw hp]
      constructor <;> intro H <;> linarith
    have gt (w : ℝ) (hw : 0 < w) : t x 1 < w ↔ d + w⁻¹ < x := by
      rw [ht, inv_lt_comm₀ hp hw]
      constructor <;> intro H <;> linarith
    unfold between
    rw [lt u up, gt v vp, lt v vp, gt u up]
    tauto
  exact ⟨fun h => (iff' h.1).mp h.2, fun h => ⟨hfloor h, (iff' (hfloor h)).mpr h⟩⟩

lemma bounds (s : ℕ → ℤ) (k : ℕ) (hs : ∀ i ≤ k, 1 ≤ s i) :
    (0 ≤ Q s k ∧ Q s k ≤ P s k) ∧ (0 < Q s (k+1) ∧ Q s (k+1) ≤ P s (k+1)) := by
  induction k with
  | zero => simp [P, Q, hs 0 le_rfl]
  | succ k ih =>
    obtain ⟨⟨h₀, h₁⟩, h₂, h₃⟩ := ih (fun i hi => hs i (by omega))
    have ha : 0 < s (k+1) := hs _ le_rfl
    refine ⟨⟨h₂.le, h₃⟩, ?_⟩
    rw [Q, P]
    exact ⟨add_pos_of_pos_of_nonneg (mul_pos ha h₂) h₀,
      add_le_add (mul_le_mul_of_nonneg_left h₃ ha.le) h₁⟩

def mediant (s : ℕ → ℤ) (k : ℕ) : ℝ :=
  ((P s (k+1) : ℝ) + P s k) / ((Q s (k+1) : ℝ) + Q s k)

lemma endpoints (s : ℕ → ℤ) (k : ℕ) (hs : ∀ i < k+1, 1 ≤ s (i+1)) :
    let b := fun i => s (i+1)
    1 ≤ r b k ∧ 1 ≤ mediant b k ∧
    r s (k+1) = s 0 + (r b k)⁻¹ ∧ mediant s (k+1) = s 0 + (mediant b k)⁻¹ := by
  let b := fun i => s (i+1)
  obtain ⟨⟨h₀, h₁⟩, h₂, h₃⟩ := bounds b k (fun i hi => hs i (by omega))
  have A : 0 < (Q b (k+1) : ℝ) := by exact_mod_cast h₂
  have B : 0 < (Q b (k+1) : ℝ) + Q b k := by exact_mod_cast add_pos_of_pos_of_nonneg h₂ h₀
  have C : 0 < (P b (k+1) : ℝ) := by exact_mod_cast h₂.trans_le h₃
  have D : 0 < (P b (k+1) : ℝ) + P b k := by
    exact_mod_cast (add_pos_of_pos_of_nonneg h₂ h₀).trans_le (add_le_add h₃ h₁)
  dsimp only
  refine ⟨(one_le_div A).mpr (by exact_mod_cast h₃),
    (one_le_div B).mpr (by exact_mod_cast add_le_add h₃ h₁), ?_, ?_⟩
  · unfold r
    rw [(shift s (k+1)).1, (shift s (k+1)).2, inv_div]
    push_cast
    dsimp [b] at C
    field_simp
  · unfold mediant
    rw [(shift s (k+1)).1, (shift s (k+1)).2, (shift s k).1, (shift s k).2, inv_div]
    push_cast
    dsimp [b] at D
    field_simp
    ring

theorem certificate (s : ℕ → ℤ) (k : ℕ) (hs : ∀ i < k, 1 ≤ s (i+1))
    (x : ℝ) (hx : Irrational x) :
    (∀ i ≤ k, a x i = s i) ↔ between x (r s k) (mediant s k) := by
  induction k generalizing s x with
  | zero =>
    simp [r, mediant, Q, P, between, a, t, Int.floor_eq_iff]
    have hn := hx.ne_int (s 0)
    constructor
    · intro h
      exact Or.inl ⟨lt_of_le_of_ne h.1 hn.symm, h.2⟩
    · rintro (h | h)
      · exact ⟨h.1.le, h.2⟩
      · linarith
  | succ k ih =>
    obtain ⟨hu, hv, e, f⟩ := endpoints s k hs
    rw [e, f, ← peel hx (s 0) hu hv,
      ← ih (fun i => s (i+1)) (fun i hi => hs (i+1) (by omega)) _ (irr hx 1)]
    constructor
    · intro h
      refine ⟨h 0 (by omega), fun i hi => ?_⟩
      unfold a
      rw [← t_shift]
      exact h (i+1) (by omega)
    · rintro ⟨hd, h⟩ (_ | i) hi
      · exact hd
      · unfold a
        rw [t_shift]
        exact h i (by omega)

end
end Arche.Lessons.Astra.ClaimsDevNtApproxConvergentsNameForEveryNumber1.Cylinder
