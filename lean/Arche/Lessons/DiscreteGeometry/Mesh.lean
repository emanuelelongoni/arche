import Arche.Lessons.DiscreteGeometry.Tucker
import Mathlib.Analysis.Normed.Group.Basic
import Mathlib.Analysis.Normed.Module.Basic

/-! The repeated barycentric subdivisions of the cross-polytope lie on it, and their simplices
become arbitrarily small. Used for `geo.discrete.borsuk-ulam.proof`, Step 2. -/

namespace Arche.Lessons.DiscreteGeometry.Mesh
open Finset Tucker

variable {n : ℕ}

/-- A simplex of a division has at least one and at most `n` vertices. -/
lemma card_le (k : ℕ) : ∀ s ∈ division n k, s.Nonempty ∧ #s ≤ n := by
  induction k with
  | zero =>
    rintro s ⟨hs, ε, -, h⟩
    refine ⟨hs, ?_⟩
    have : s ⊆ univ.image fun i : Fin n => Pi.single i (ε i) := fun x hx => by
      obtain ⟨i, rfl⟩ := h x hx
      exact mem_image_of_mem _ (mem_univ i)
    exact (card_le_card this).trans (card_image_le.trans (by simp))
  | succ k ih =>
    intro s hs
    rw [division_succ] at hs
    obtain ⟨c, hne, hK, hc, rfl⟩ := hs
    refine ⟨hne.image _, card_image_le.trans ?_⟩
    have := card_le_card_of_injOn (s := c) (t := Icc 1 n) card
      (fun s hs => mem_coe.2 (mem_Icc.2 ⟨card_pos.2 (ih s (hK s hs)).1, (ih s (hK s hs)).2⟩))
      (fun s hs t ht h => chain_eq hc hs ht h)
    simpa using this

/-- The vertices of a simplex lie in one face of `◇` with constant signs. -/
lemma exists_signs (k : ℕ) : ∀ s ∈ division n k, ∃ ε : Fin n → ℝ, (∀ i, ε i = 1 ∨ ε i = -1) ∧
    ∀ x ∈ s, (∀ i, 0 ≤ ε i * x i) ∧ ∑ i, ε i * x i = 1 := by
  induction k with
  | zero =>
    rintro s ⟨-, ε, hε, h⟩
    have sq : ∀ i, ε i * ε i = 1 := fun i => by rcases hε i with e | e <;> rw [e] <;> norm_num
    refine ⟨ε, hε, fun x hx => ?_⟩
    obtain ⟨j, rfl⟩ := h x hx
    constructor
    · intro i
      by_cases e : i = j
      · subst e; rw [Pi.single_eq_same, sq]; exact zero_le_one
      · rw [Pi.single_eq_of_ne e, mul_zero]
    · rw [sum_eq_single j, Pi.single_eq_same, sq]
      · intro i _ e; rw [Pi.single_eq_of_ne e, mul_zero]
      · simp
  | succ k ih =>
    intro s hs
    rw [division_succ] at hs
    obtain ⟨c, hne, hK, hc, rfl⟩ := hs
    obtain ⟨m, hm, hmax⟩ := exists_max_image c card hne
    obtain ⟨ε, hε, h⟩ := ih m (hK m hm)
    refine ⟨ε, hε, fun x hx => ?_⟩
    obtain ⟨t, ht, rfl⟩ := mem_image.1 hx
    have htm : t ⊆ m := chain_sub hc ht hm (hmax t ht)
    have hpos : (0 : ℝ) < #t := by exact_mod_cast card_pos.2 (card_le k t (hK t ht)).1
    have e : ∀ i, ε i * barycentre t i = (#t : ℝ)⁻¹ * ∑ x ∈ t, ε i * x i := fun i => by
      simp only [barycentre, Pi.smul_apply, smul_eq_mul, Finset.sum_apply, ← mul_sum]; ring
    constructor
    · intro i
      rw [e]
      exact mul_nonneg (inv_nonneg.2 hpos.le) (sum_nonneg fun x hx => (h x (htm hx)).1 i)
    · simp only [e]
      rw [← mul_sum, sum_comm, sum_congr rfl fun x hx => (h x (htm hx)).2]
      simp only [sum_const, nsmul_eq_mul, mul_one]
      exact inv_mul_cancel₀ hpos.ne'

/-- The vertices of all the divisions lie on `◇`. -/
lemma vertex_mem {k : ℕ} {s : Finset (Fin n → ℝ)} (hs : s ∈ division n k) {x : Fin n → ℝ}
    (hx : x ∈ s) : ∑ i, |x i| = 1 := by
  obtain ⟨ε, hε, h⟩ := exists_signs k s hs
  rw [← (h x hx).2]
  refine sum_congr rfl fun i _ => ?_
  rw [← abs_of_nonneg ((h x hx).1 i), abs_mul]
  rcases hε i with e | e <;> rw [e] <;> norm_num

/-- The barycentres of a simplex and of one of its faces are closer than its vertices may be, by
the factor `1 - 1/n`. -/
lemma dist_barycentre {t u : Finset (Fin n → ℝ)} (ht : t.Nonempty) (htu : t ⊆ u) (hu : #u ≤ n)
    {D : ℝ} (hD : ∀ x ∈ u, ∀ y ∈ u, ‖x - y‖ ≤ D) :
    ‖barycentre t - barycentre u‖ ≤ (1 - (n : ℝ)⁻¹) * D := by
  have htpos : (0 : ℝ) < #t := by exact_mod_cast card_pos.2 ht
  have hupos : (0 : ℝ) < #u := by exact_mod_cast card_pos.2 (ht.mono htu)
  have hun : (#u : ℝ) ≤ n := by exact_mod_cast hu
  have hD0 : 0 ≤ D := by
    obtain ⟨x, hx⟩ := ht
    simpa using hD x (htu hx) x (htu hx)
  have one : ∀ x ∈ u, ‖x - barycentre u‖ ≤ (1 - (n : ℝ)⁻¹) * D := by
    intro x hx
    have e : x - barycentre u = (#u : ℝ)⁻¹ • ∑ y ∈ u.erase x, (x - y) := by
      rw [sum_erase _ (sub_self x), sum_sub_distrib, sum_const, smul_sub, barycentre,
        ← Nat.cast_smul_eq_nsmul ℝ, smul_smul, inv_mul_cancel₀ hupos.ne', one_smul]
    have hle : ‖∑ y ∈ u.erase x, (x - y)‖ ≤ (#u - 1) * D := by
      refine (norm_sum_le_of_le _ fun y hy => hD x hx y (mem_of_mem_erase hy)).trans ?_
      rw [sum_const, card_erase_of_mem hx, nsmul_eq_mul,
        Nat.cast_sub (card_pos.2 ⟨x, hx⟩), Nat.cast_one]
    rw [e, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hupos.le)]
    calc (#u : ℝ)⁻¹ * ‖∑ y ∈ u.erase x, (x - y)‖
        ≤ (#u : ℝ)⁻¹ * ((#u - 1) * D) := by gcongr
      _ = (1 - (#u : ℝ)⁻¹) * D := by field_simp
      _ ≤ (1 - (n : ℝ)⁻¹) * D := by gcongr
  have e : barycentre t - barycentre u = (#t : ℝ)⁻¹ • ∑ x ∈ t, (x - barycentre u) := by
    rw [sum_sub_distrib, sum_const, smul_sub, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul,
      inv_mul_cancel₀ htpos.ne', one_smul]; rfl
  rw [e, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 htpos.le)]
  calc (#t : ℝ)⁻¹ * ‖∑ x ∈ t, (x - barycentre u)‖
      ≤ (#t : ℝ)⁻¹ * (#t * ((1 - (n : ℝ)⁻¹) * D)) := by
        gcongr
        refine (norm_sum_le_of_le _ fun x hx => one x (htu hx)).trans ?_
        rw [sum_const, nsmul_eq_mul]
    _ = _ := by field_simp

/-- The mesh of the `k`-fold subdivision, for the largest absolute value of a coordinate. -/
theorem mesh (k : ℕ) : ∀ s ∈ division n k, ∀ x ∈ s, ∀ y ∈ s,
    ‖x - y‖ ≤ (1 - (n : ℝ)⁻¹) ^ k * 2 := by
  induction k with
  | zero =>
    rintro s ⟨-, ε, hε, h⟩ x hx y hy
    have one : ∀ x ∈ s, ‖x‖ ≤ 1 := fun x hx => by
      obtain ⟨i, rfl⟩ := h x hx
      rw [pi_norm_le_iff_of_nonneg zero_le_one]
      intro j
      by_cases e : j = i
      · subst e; rw [Pi.single_eq_same]; rcases hε j with e | e <;> rw [e] <;> simp
      · rw [Pi.single_eq_of_ne e]; simp
    have := norm_sub_le x y
    have := one x hx
    have := one y hy
    rw [pow_zero]; linarith
  | succ k ih =>
    intro s hs x hx y hy
    rw [division_succ] at hs
    obtain ⟨c, hne, hK, hc, rfl⟩ := hs
    obtain ⟨t, ht, rfl⟩ := mem_image.1 hx
    obtain ⟨u, hu, rfl⟩ := mem_image.1 hy
    rw [pow_succ', mul_assoc]
    rcases hc t ht u hu with h | h
    · exact dist_barycentre (card_le k t (hK t ht)).1 h (card_le k u (hK u hu)).2 (ih u (hK u hu))
    · rw [norm_sub_rev]
      exact dist_barycentre (card_le k u (hK u hu)).1 h (card_le k t (hK t ht)).2 (ih t (hK t ht))

end Arche.Lessons.DiscreteGeometry.Mesh
