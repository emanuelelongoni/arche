import Arche.Lessons.Astra.ClaimsDevAnaFractalsRoofLengthShorterSteps1.Shared

/-! The exact self-similarity on a cell and the order of its two children. -/
namespace Arche.Lessons.Astra.ClaimsDevAnaFractalsRoofLengthShorterSteps1.Slopes
noncomputable section
open Finset Filter Topology
open Arche.Lessons.Astra.ClaimsDevAnaFractalsRoofLengthShorterSteps1.Shared

variable {r : ℝ} (hr : 0 < r) (h1 : r < 1)
include hr h1

lemma affine (m j : ℕ) :
    ∃ a b : ℝ, ∀ t ∈ Set.Icc (0:ℝ) 1, f r (cell m j t) = a + b*t + r^m*f r t := by
  induction m generalizing j with
  | zero =>
    refine ⟨0,0,fun t _ => ?_⟩
    simpa [cell,add_comm] using periodic r t (j:ℤ)
  | succ m ih =>
    obtain ⟨j,rfl|rfl⟩ := Nat.even_or_odd' j
    · obtain ⟨a,b,k⟩ := ih j
      refine ⟨a,(b+r^m)/2,fun t ht => ?_⟩
      obtain ⟨l,u⟩ := ht
      rw [show cell (m+1) (2*j) t = cell m j (t/2) by simpa using child m j 0 t,
        k _ ⟨by linarith, by linarith⟩,twice hr h1 (t/2),up (by linarith) (by linarith),
        show 2*(t/2) = t by ring,pow_succ]
      ring
    · obtain ⟨a,b,k⟩ := ih j
      refine ⟨a+(b+r^m)/2,(b-r^m)/2,fun t ht => ?_⟩
      obtain ⟨l,u⟩ := ht
      rw [child, Nat.cast_one, k _ ⟨by linarith, by linarith⟩,twice hr h1 ((1+t)/2),
        down (by linarith) (by linarith),show 2*((1+t)/2) = t+(↑(1:ℤ):ℝ) by push_cast; ring,
        periodic,pow_succ]
      ring

lemma chord (m j : ℕ) (t : ℝ) (ht : t ∈ Set.Icc (0:ℝ) 1) :
    f r (cell m j t) = f r (cell m j 0) +
      (f r (cell m j 1)-f r (cell m j 0))*t + r^m*f r t := by
  obtain ⟨a,b,k⟩ := affine hr h1 m j
  rw [k _ ht,k 0 (by simp), k 1 (by simp),zero,one]
  ring

lemma middle (m j : ℕ) :
    f r (cell m j (1/2)) =
      (f r (cell m j 0)+f r (cell m j 1))/2 + r^m/2 := by
  rw [chord hr h1 _ _ _ (by norm_num),half hr h1]
  ring

lemma split (m j : ℕ) (b : Coin) :
    slope r (m+1) (2*j+b.val) = slope r m j + sign b*weights r m := by
  unfold Shared.slope weights
  rw [child,child,pow_succ,mul_pow]
  fin_cases b <;> norm_num <;> rw [middle hr h1] <;> ring

omit hr h1 in
def branch {m : ℕ} (e : Toss m ≃ Fin (2^m)) :
    Toss (m+1) ≃ Fin (2^(m+1)) :=
  (last m).symm.trans ((Equiv.prodComm _ _).trans
    ((Equiv.prodCongr e (Equiv.refl Coin)).trans
      (finProdFinEquiv.trans (finCongr (pow_succ 2 m).symm))))

lemma cells (m : ℕ) :
    ∃ e : Toss m ≃ Fin (2^m), ∀ v, slope r m (e v).val = total (weights r) v := by
  induction m with
  | zero =>
    let e : Toss 0 ≃ Fin (2^0) := Fintype.equivOfCardEq (by simp)
    refine ⟨e,fun v => ?_⟩
    have e0 : (e v).val = 0 := by have := (e v).isLt; omega
    rw [e0]
    simp [Shared.slope,cell,total]
  | succ m ih =>
    obtain ⟨e,h⟩ := ih
    refine ⟨branch e,fun v => ?_⟩
    obtain ⟨⟨b,w⟩,rfl⟩ := (last m).surjective v
    have index : (branch e (last m (b,w))).val = 2*(e w).val+b.val := by
      simp only [branch,Equiv.trans_apply,Equiv.symm_apply_apply]
      change (finProdFinEquiv (e w,b)).val = _
      rw [finProdFinEquiv_apply_val,add_comm]
    rw [index,split hr h1,h,total_last]

omit hr h1 in
lemma length (r : ℝ) (m : ℕ) :
    C r m = (∑ j : Fin (2^m), |slope r m j.val|)/2^m := by
  rw [C,← Fin.sum_univ_eq_sum_range]
  simp only [Shared.slope,abs_mul,abs_pow,abs_of_pos (by norm_num : (0:ℝ) < 2),← mul_sum]
  field_simp

/-- All sign choices occur once, counting coincident numbers with their
multiplicities. At m = 0 the only choice is the empty string. -/
theorem slopes (m : ℕ) :
    (∃ e : Toss m ≃ Fin (2^m), ∀ v, slope r m (e v).val = total (weights r) v) ∧
    C r m = avg (fun v : Toss m => |total (weights r) v|) := by
  obtain ⟨e,h⟩ := cells hr h1 m
  refine ⟨⟨e,h⟩,?_⟩
  rw [length,← Equiv.sum_comp e,avg]
  simp only [h]

end
end Arche.Lessons.Astra.ClaimsDevAnaFractalsRoofLengthShorterSteps1.Slopes

