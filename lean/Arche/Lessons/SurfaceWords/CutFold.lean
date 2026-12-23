import Arche.Lessons.SurfaceWords.HalfDiscs

/-! The geometry behind the moves of top.surfaces.moves.

* `exists_cut`: a disc is the union of two discs that have one side in common, the diagonal of a cut.
* `exists_fold`: the map of a disc onto a disc that glues two neighbouring sides, `z ↦ z ^ 2` on the
  upper half of the disc.


The two parts and the half disc come from HalfDiscs.lean. -/

open Set Topology Complex
open Arche.Lessons.SurfaceWords.Discs Arche.Lessons.SurfaceWords.HalfDiscs
namespace Arche.Lessons.SurfaceWords.CutFold
noncomputable section

/-- Cut a disc with `m + n` sides along the diagonal from the corner `0` to the corner `m`. The parts are
two discs. The first one has the `m` sides and then the diagonal, the second one has the `n` sides and
then the diagonal, passed backwards. Different points have the same image only if they are the two
copies of a point of the diagonal. -/
theorem exists_cut {m n : ℕ} (hm : 0 < m) (hn : 0 < n) :
    ∃ f : Disc ⊕ Disc → Disc, Continuous f ∧ Function.Surjective f ∧
      (∀ x ∈ Icc 0 (m : ℝ), f (Sum.inl (circ (m + 1) x)) = circ (m + n) x) ∧
      (∀ x ∈ Icc 0 (n : ℝ), f (Sum.inr (circ (n + 1) x)) = circ (m + n) (m + x)) ∧
      (∀ t ∈ Icc (0 : ℝ) 1,
        f (Sum.inl (circ (m + 1) (m + t))) = f (Sum.inr (circ (n + 1) (n + (1 - t))))) ∧
      ∀ p q, f p = f q → p = q ∨ ∃ t ∈ Icc (0 : ℝ) 1,
        (p = Sum.inl (circ (m + 1) (m + t)) ∧ q = Sum.inr (circ (n + 1) (n + (1 - t)))) ∨
        (q = Sum.inl (circ (m + 1) (m + t)) ∧ p = Sum.inr (circ (n + 1) (n + (1 - t)))) := by
  obtain ⟨u, u1, u2⟩ := half_homeo hm one_pos
  obtain ⟨v, v1, v2⟩ := half_homeo hn one_pos
  obtain ⟨w, w1, w2⟩ := whole_homeo hm hn
  -- The second part is the lower half disc.
  let lower : Disc → Disc := fun z => ⟨-(v z : ℂ), by
    rw [mem_closedBall_zero_iff, norm_neg]; exact (mem_half.mp (v z).2).1⟩
  let upper : Disc → Disc := fun z => ⟨(u z : ℂ), (u z).2.1⟩
  have u2' (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : (u (circ (m + 1) (m + t)) : ℂ) = ((2 * t - 1 : ℝ) : ℂ) := by
    rw [u2 _ ⟨by linarith [ht.1], by push_cast; linarith [ht.2]⟩]; push_cast; ring
  have v2' (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
      -(v (circ (n + 1) (n + (1 - t))) : ℂ) = ((2 * t - 1 : ℝ) : ℂ) := by
    rw [v2 _ ⟨by linarith [ht.2], by push_cast; linarith [ht.1]⟩]; push_cast; ring
  have meet (a b : Disc) (e : (u a : ℂ) = -(v b : ℂ)) : ∃ t ∈ Icc (0 : ℝ) 1,
      a = circ (m + 1) (m + t) ∧ b = circ (n + 1) (n + (1 - t)) := by
    obtain ⟨h1, h2⟩ := mem_half.mp (u a).2
    obtain ⟨-, h3⟩ := mem_half.mp (v b).2
    have im : (u a : ℂ).im = 0 := by
      apply le_antisymm _ h2
      rw [e, neg_im]; linarith
    have re : (u a : ℂ) = ((u a : ℂ).re : ℂ) := Complex.ext rfl (by simp [im])
    rw [re, Complex.norm_real, Real.norm_eq_abs, abs_le] at h1
    have ht : ((u a : ℂ).re + 1) / 2 ∈ Icc (0 : ℝ) 1 := ⟨by linarith [h1.1], by linarith [h1.2]⟩
    refine ⟨_, ht, u.injective (Subtype.ext ?_), v.injective (Subtype.ext (neg_injective ?_))⟩
    · rw [u2' _ ht]; conv_lhs => rw [re]
      congr 1; ring
    · rw [v2' _ ht, ← e]; conv_lhs => rw [re]
      congr 1; ring
  refine ⟨fun p => w.symm (Sum.elim upper lower p), ?_, ?_, ?_, ?_, ?_, ?_⟩
  · refine w.symm.continuous.comp (Continuous.sumElim ?_ ?_)
    · exact Continuous.subtype_mk (by fun_prop) _
    · exact Continuous.subtype_mk (by fun_prop) _
  · intro z
    have hz := (w z).2
    rw [mem_closedBall_zero_iff] at hz
    rcases le_total 0 (w z : ℂ).im with h | h
    · refine ⟨Sum.inl (u.symm ⟨w z, mem_half.mpr ⟨hz, h⟩⟩), ?_⟩
      rw [w.symm_apply_eq]
      apply Subtype.ext
      change ((u (u.symm _) : Half) : ℂ) = _
      rw [u.apply_symm_apply]
    · refine ⟨Sum.inr (v.symm ⟨-(w z), mem_half.mpr ⟨by rwa [norm_neg], by simpa using h⟩⟩), ?_⟩
      rw [w.symm_apply_eq]
      apply Subtype.ext
      change -((v (v.symm _) : Half) : ℂ) = _
      rw [v.apply_symm_apply, neg_neg]
  · intro x hx
    rw [w.symm_apply_eq]
    exact Subtype.ext ((u1 x hx).trans (w1 x hx).symm)
  · intro x hx
    rw [w.symm_apply_eq]
    exact Subtype.ext ((congrArg Neg.neg (v1 x hx)).trans (w2 x hx).symm)
  · intro t ht
    exact congrArg w.symm (Subtype.ext ((u2' t ht).trans (v2' t ht).symm))
  · intro p q e
    have e := congrArg Subtype.val (w.symm.injective e)
    rcases p with a | a <;> rcases q with b | b
    · exact Or.inl (congrArg _ (u.injective (Subtype.ext e)))
    · obtain ⟨t, ht, rfl, rfl⟩ := meet a b e
      exact Or.inr ⟨t, ht, Or.inl ⟨rfl, rfl⟩⟩
    · obtain ⟨t, ht, rfl, rfl⟩ := meet b a e.symm
      exact Or.inr ⟨t, ht, Or.inr ⟨rfl, rfl⟩⟩
    · exact Or.inl (congrArg _ (v.injective (Subtype.ext (neg_injective e))))

/-- Glue the last two sides of a disc with `m + 2` sides, where the last one is passed backwards. The
result is a disc with `m` sides. -/
theorem exists_fold {m : ℕ} (hm : 0 < m) :
    ∃ f : Disc → Disc, Continuous f ∧ Function.Surjective f ∧
      (∀ x ∈ Icc 0 (m : ℝ), f (circ (m + 2) x) = circ m x) ∧
      (∀ t ∈ Icc (0 : ℝ) 1, f (circ (m + 2) (m + t)) = f (circ (m + 2) (m + 1 + (1 - t)))) ∧
      ∀ p q, f p = f q → p = q ∨ ∃ t ∈ Icc (0 : ℝ) 1,
        (p = circ (m + 2) (m + t) ∧ q = circ (m + 2) (m + 1 + (1 - t))) ∨
        (q = circ (m + 2) (m + t) ∧ p = circ (m + 2) (m + 1 + (1 - t))) := by
  obtain ⟨u, u1, u2⟩ := half_homeo hm two_pos
  let f : Disc → Disc := fun z => ⟨(u z : ℂ) ^ 2, by
    rw [mem_closedBall_zero_iff, norm_pow]
    exact pow_le_one₀ (norm_nonneg _) (mem_half.mp (u z).2).1⟩
  have a1 (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : (u (circ (m + 2) (m + t)) : ℂ) = ((t - 1 : ℝ) : ℂ) := by
    rw [u2 _ ⟨by linarith [ht.1], by push_cast; linarith [ht.2]⟩]; push_cast; ring
  have a2 (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
      (u (circ (m + 2) (m + 1 + (1 - t))) : ℂ) = -((t - 1 : ℝ) : ℂ) := by
    rw [u2 _ ⟨by linarith [ht.2], by push_cast; linarith [ht.1]⟩]; push_cast; ring
  -- Two points with the same square are equal or opposite, and then both are real.
  have meet (a b : Disc) (e : (u a : ℂ) = -(u b : ℂ)) (h : (u a : ℂ).re ≤ 0) : ∃ t ∈ Icc (0 : ℝ) 1,
      a = circ (m + 2) (m + t) ∧ b = circ (m + 2) (m + 1 + (1 - t)) := by
    obtain ⟨h1, h2⟩ := mem_half.mp (u a).2
    obtain ⟨-, h3⟩ := mem_half.mp (u b).2
    have im : (u a : ℂ).im = 0 := by
      apply le_antisymm _ h2
      rw [e, neg_im]; linarith
    have re : (u a : ℂ) = ((u a : ℂ).re : ℂ) := Complex.ext rfl (by simp [im])
    rw [re, Complex.norm_real, Real.norm_eq_abs, abs_le] at h1
    have ht : (u a : ℂ).re + 1 ∈ Icc (0 : ℝ) 1 := ⟨by linarith [h1.1], by linarith⟩
    refine ⟨_, ht, u.injective (Subtype.ext ?_), u.injective (Subtype.ext (neg_injective ?_))⟩
    · rw [a1 _ ht]; conv_lhs => rw [re]
      congr 1; ring
    · rw [a2 _ ht, ← e, neg_neg]; conv_lhs => rw [re]
      congr 1; ring
  refine ⟨f, Continuous.subtype_mk (by fun_prop) _, ?_, ?_, ?_, ?_⟩
  · rintro ⟨z, hz⟩
    rw [mem_closedBall_zero_iff] at hz
    obtain ⟨s, hs⟩ := IsAlgClosed.exists_pow_nat_eq z two_pos
    have n1 : ‖s‖ ≤ 1 := by
      rw [← hs, norm_pow] at hz
      exact (pow_le_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).mp hz
    obtain ⟨r, hr, hr2⟩ : ∃ r ∈ Half, r ^ 2 = z := by
      rcases le_total 0 s.im with h | h
      · exact ⟨s, mem_half.mpr ⟨n1, h⟩, hs⟩
      · exact ⟨-s, mem_half.mpr ⟨by rwa [norm_neg], by simpa using h⟩, by rw [neg_sq, hs]⟩
    refine ⟨u.symm ⟨r, hr⟩, Subtype.ext ?_⟩
    change ((u (u.symm _) : Half) : ℂ) ^ 2 = z
    rw [u.apply_symm_apply, hr2]
  · intro x hx
    apply Subtype.ext
    change (u (circ (m + 2) x) : ℂ) ^ 2 = _
    rw [u1 x hx, circ_val, arc, ← exp_natCast_mul]
    congr 1; push_cast; ring
  · intro t ht
    apply Subtype.ext
    change (u _ : ℂ) ^ 2 = (u _ : ℂ) ^ 2
    rw [a1 t ht, a2 t ht, neg_sq]
  · intro p q e
    have e : (u p : ℂ) ^ 2 = (u q : ℂ) ^ 2 := congrArg Subtype.val e
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp e with e | e
    · exact Or.inl (u.injective (Subtype.ext e))
    · right
      rcases le_total (u p : ℂ).re 0 with h | h
      · obtain ⟨t, ht, h1, h2⟩ := meet p q e h
        exact ⟨t, ht, Or.inl ⟨h1, h2⟩⟩
      · obtain ⟨t, ht, h1, h2⟩ := meet q p (by rw [e, neg_neg]) (by
          rw [e, neg_re] at h; linarith)
        exact ⟨t, ht, Or.inr ⟨h1, h2⟩⟩

end
end Arche.Lessons.SurfaceWords.CutFold
