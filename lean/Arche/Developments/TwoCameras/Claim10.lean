import Arche.Lessons.Derivatives.Exponential
import Arche.Lessons.Derivatives.MeanValue

set_option autoImplicit false

open Set Filter Topology

namespace Arche.Developments.TwoCameras.Claim10

/-!
Certificate for the claim `m10` of `dev.ana.deriv.mean-value.two-cameras`, stated in
the problem "How often do they meet?".
-/

/-- The claim `m10`. -/
theorem certificate :
    -- zeros of a function on the line and of its slope: `m + 1` zeros in increasing order, and a
    -- zero of the slope between each two neighbours
    (∀ f f' : ℝ → ℝ, (∀ x, HasDerivAt f (f' x) x) → ∀ m : ℕ,
      (∀ z : Fin (m + 1) → ℝ, StrictMono z → (∀ i, f (z i) = 0) →
        ∃ w : Fin m → ℝ, StrictMono w ∧
          ∀ i, z i.castSucc < w i ∧ w i < z i.succ ∧ f' (w i) = 0) ∧
      -- the same as a count
      ∀ Z : Finset ℝ, Z.card = m + 1 → (∀ x ∈ Z, f x = 0) →
        ∃ W : Finset ℝ, W.card = m ∧ ∀ x ∈ W, f' x = 0) ∧
    -- at most `n + 1` solutions
    (∀ (n : ℕ) (p : Polynomial ℝ), p.natDegree ≤ n →
      {x : ℝ | Real.exp x = p.eval x}.Finite ∧
      {x : ℝ | Real.exp x = p.eval x}.ncard ≤ n + 1) ∧
    -- one and two solutions
    {x : ℝ | Real.exp x = 1}.ncard = 1 ∧ {x : ℝ | Real.exp x = 1 + 2 * x}.ncard = 2 := by
  have zeros : ∀ f f' : ℝ → ℝ, (∀ x, HasDerivAt f (f' x) x) → ∀ m : ℕ,
      ∀ z : Fin (m + 1) → ℝ, StrictMono z → (∀ i, f (z i) = 0) →
        ∃ w : Fin m → ℝ, StrictMono w ∧
          ∀ i, z i.castSucc < w i ∧ w i < z i.succ ∧ f' (w i) = 0 := by
    intro f f' hd m z hz h
    have pair (i : Fin m) : ∃ t, z i.castSucc < t ∧ t < z i.succ ∧ f' t = 0 := by
      obtain ⟨t, ht, e⟩ := Arche.Lessons.Derivatives.MeanValue.rolle (f := f)
        (hz (Fin.castSucc_lt_succ (i := i)))
        (fun x _ => (hd x).continuousAt.continuousWithinAt)
        (fun x _ => (hd x).differentiableAt) ((h _).trans (h _).symm)
      exact ⟨t, ht.1, ht.2, (hd t).deriv ▸ e⟩
    choose w hw using pair
    refine ⟨w, fun i j hij => ?_, hw⟩
    exact (hw i).2.1.trans_le ((hz.monotone (show i.succ ≤ j.castSucc from hij)).trans
      (hw j).1.le)
  have most : ∀ (n : ℕ) (p : Polynomial ℝ), p.natDegree ≤ n →
      {x : ℝ | Real.exp x = p.eval x}.Finite ∧
      {x : ℝ | Real.exp x = p.eval x}.ncard ≤ n + 1 := by
    intro n p hp
    have bound := Arche.Lessons.Derivatives.Exponential.atMost n p hp
    have fin : {x : ℝ | Real.exp x = p.eval x}.Finite := by
      by_contra inf
      obtain ⟨t, ht, c⟩ := Set.Infinite.exists_subset_card_eq inf (n + 2)
      have := bound t (fun x hx => ht hx)
      omega
    refine ⟨fin, ?_⟩
    rw [Set.ncard_eq_toFinset_card _ fin]
    exact bound _ (fun x hx => by simpa using hx)
  refine ⟨fun f f' hd m => ⟨zeros f f' hd m, fun Z hZ h => ?_⟩, most, ?_, ?_⟩
  · obtain ⟨w, hw, hz⟩ := zeros f f' hd m (Z.orderEmbOfFin hZ) (Z.orderEmbOfFin hZ).strictMono
      (fun i => h _ (Z.orderEmbOfFin_mem hZ i))
    refine ⟨Finset.univ.map ⟨w, hw.injective⟩, by simp, fun x hx => ?_⟩
    obtain ⟨i, -, rfl⟩ := Finset.mem_map.1 hx
    exact (hz i).2.2
  · rw [show {x : ℝ | Real.exp x = 1} = {0} by ext x; simp, Set.ncard_singleton]
  · -- the second solution lies between 1 and 2
    have e1 : Real.exp 1 < 3 := Real.exp_one_lt_d9.trans (by norm_num)
    have e2 : 5 < Real.exp 2 := by
      have := Real.exp_one_gt_d9
      rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]
      nlinarith
    obtain ⟨t, ht, e⟩ := intermediate_value_Icc (show (1 : ℝ) ≤ 2 by norm_num)
      (f := fun x => Real.exp x - (1 + 2 * x)) (by fun_prop)
      (show (0 : ℝ) ∈ Icc _ _ from ⟨by norm_num; linarith, by norm_num; linarith⟩)
    have sol : Real.exp t = 1 + 2 * t := sub_eq_zero.1 e
    have line : ∀ x : ℝ, (Polynomial.C 1 + Polynomial.C 2 * Polynomial.X : Polynomial ℝ).eval x = 1 + 2 * x := by
      intro x; simp
    obtain ⟨fin, le⟩ := most 1 (Polynomial.C 1 + Polynomial.C 2 * Polynomial.X) (by compute_degree)
    simp only [line] at fin le
    have two : ({0, t} : Set ℝ).ncard = 2 := Set.ncard_pair (by linarith [ht.1])
    have sub : ({0, t} : Set ℝ) ⊆ {x : ℝ | Real.exp x = 1 + 2 * x} := by
      rintro x (rfl | rfl)
      · simp
      · exact sol
    exact le_antisymm le (two ▸ Set.ncard_le_ncard sub fin)

end Arche.Developments.TwoCameras.Claim10
