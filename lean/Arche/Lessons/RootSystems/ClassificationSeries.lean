import Arche.Lessons.RootSystems.ClassificationModels

/-!
Step 7 of `grp.root-systems.classification.proof`: the four series.
-/

noncomputable section
open Arche.Lessons.RootSystems.Shared Arche.Lessons.RootSystems.Simple
open Arche.Lessons.RootSystems.CartanMatrix
namespace Arche.Lessons.RootSystems.ClassificationSeries
open Dynkin ClassificationGraph ClassificationDiagram ClassificationModels

/-! ### Step 7: the four series -/

/-- The coordinate number `x` of `e_i - e_{i+1}`. -/
def g (i x : ℕ) : ℤ := (if x = i then 1 else 0) - (if x = i + 1 then 1 else 0)

/-- The vector `e_i - e_{i+1}` in `ℤ^N`, with the coordinates `0, …, N - 1`. For `i = N - 1` it is
`e_i`. -/
def P (N i : ℕ) : Fin N → ℤ := fun x => g i x.val

lemma dot_P {N : ℕ} (b : ℕ → ℤ) (i : ℕ) (hi : i < N) :
    dot (fun x : Fin N => b x.val) (P N i) = b i - if i + 1 < N then b (i+1) else 0 := by
  have h1 : ∀ x : Fin N, b x.val * P N i x = (if x = ⟨i, hi⟩ then b i else 0) -
      (if x.val = i+1 then b (i+1) else 0) := by
    intro x
    unfold P g
    by_cases h1 : x.val = i
    · have : x = ⟨i, hi⟩ := Fin.ext h1
      subst this; simp
    · have h2 : x ≠ ⟨i, hi⟩ := fun q => h1 (congrArg Fin.val q)
      by_cases h3 : x.val = i+1
      · simp [h2, h3]
      · simp [h1, h2, h3]
  unfold dot
  rw [Finset.sum_congr rfl fun x _ => h1 x, Finset.sum_sub_distrib]
  congr 1
  · simp
  · split_ifs with h
    · rw [Finset.sum_eq_single ⟨i+1, h⟩]
      · simp
      · intro x _ hx; exact ite_eq_right fun q => hx (Fin.ext q)
      · simp
    · exact Finset.sum_eq_zero fun x _ => ite_eq_right (by omega)

lemma dot_PP {N : ℕ} (i j : ℕ) (hj : j < N) :
    dot (P N i) (P N j) = g i j - if j + 1 < N then g i (j+1) else 0 := dot_P (g i) j hj

/-- The vector with all coordinates `1`. -/
def ones (N : ℕ) : Fin N → ℤ := fun x => (fun _ => 1 : ℕ → ℤ) x.val

/-- The diagram `A_{k+1}`: all `e_i - e_j`. These are the integer vectors with the squared length
`2` and the sum `0`. -/
theorem occurs_A (k : ℕ) : Occurs (Name.A k).diagram := by
  have dd : ∀ i j : Fin (k+1), dot (P (k+2) i) (P (k+2) j) = g i j - g i (j+1) := fun i j => by
    rw [dot_PP _ _ (by omega), ite_eq_left (by omega)]
  refine occurs_int (V := Fin (k+1)) (N := k+2) (c := 1) one_pos
    {a | dot a a = 2 ∧ dot (ones _) a = 0} (K := 2) (fun a ha => ha.1.le) (fun a ha => ?_)
    (fun a ha b hb => ⟨dot b a, by rw [ha.1]; ring, ?_, ?_⟩) (fun a ha b hb => ?_)
    (fun i => P (k+2) i) (fun i => ⟨?_, ?_⟩) (fun x => (fun x : ℕ => (k+1 : ℤ) - x) x.val) one_pos
    (fun i => ?_) (fun a ha => ⟨dot_ne ?_ ?_ ha.1, one_dvd _⟩) (fun i j hij => ?_) (fun i => ?_)
    (fun i j hij => ?_) (fun i j => ?_) ?_
  · rw [ha.1]; norm_num
  · rw [dot_refl (by rw [ha.1]; ring)]; exact hb.1
  · rw [dot_sub, dot_smul, ha.2, hb.2]; ring
  · rw [ha.1, hb.1]; norm_num
  · rw [dd]; simp [g]
  · unfold ones; rw [dot_P (fun _ => 1) _ (by omega), ite_eq_left (by omega)]; norm_num
  · rw [dot_P (fun x : ℕ => (k+1 : ℤ) - x) _ (by omega), ite_eq_left (by omega)]; push_cast; ring
  · intro x y hxy; simp only at hxy; exact Fin.ext (by omega)
  · intro x; simp only; omega
  · have : i.val ≠ j.val := fun q => hij (Fin.ext q)
    rw [dd]; unfold g; split_ifs <;> omega
  · simp [Name.diagram, path]
  · have : i.val ≠ j.val := fun q => hij (Fin.ext q)
    rw [dd, dd, dd]
    simp only [Name.diagram, path, g]
    split_ifs <;> omega
  · simp only [Name.diagram, path, false_iff, not_and]
    split_ifs <;> omega
  · exact Ext.conn_of_root path_symm (0 : Fin (k+1)) fun i => Ext.path_reach i.val i.2

/-- The path with a multiple edge is connected. -/
lemma wp_conn (N c w : ℕ) (hw : w ≠ 0) : Conn (wp (N+1) c w) := by
  refine Ext.conn_of_root (fun i j => ?_) (0 : Fin (N+1)) ?_
  · unfold wp; split_ifs <;> omega
  · rintro ⟨i, hi⟩
    induction i with
    | zero => exact .refl
    | succ i ih => exact (ih (by omega)).tail (by simp only [wp]; split_ifs <;> omega)

/-- The diagram `B_{k+2}`: all `±e_i` and `±e_i ± e_j`, the integer vectors with the squared length
`1` or `2`. -/
theorem occurs_B (k : ℕ) : Occurs (Name.B k).diagram := by
  have dd : ∀ i j : Fin (k+2), dot (P (k+2) i) (P (k+2) j) =
      g i j - if j.val + 1 < k+2 then g i (j+1) else 0 := fun i j => dot_PP _ _ j.2
  have dn : ∀ i : Fin (k+2), dot (P (k+2) i) (P (k+2) i) = if i.val = k+1 then 1 else 2 := by
    intro i; rw [dd]; unfold g; split_ifs <;> omega
  refine occurs_int (V := Fin (k+2)) (N := k+2) (c := 1) one_pos
    {a | dot a a = 1 ∨ dot a a = 2} (K := 2) (fun a ha => ?_) (fun a ha => ?_)
    (fun a ha b hb => ?_) (fun a ha b hb => ?_)
    (fun i => P (k+2) i) (fun i => ?_) (fun x => (fun x : ℕ => (k+2 : ℤ) - x) x.val) one_pos
    (fun i => ?_) (fun a ha => ⟨?_, one_dvd _⟩) (fun i j hij => ?_) (fun i => ?_)
    (fun i j hij => ?_) (fun i j => ?_) (wp_conn (k+1) k 2 (by norm_num))
  · rcases ha with ha | ha <;> rw [ha]; norm_num
  · rcases ha with ha | ha <;> rw [ha] <;> norm_num
  · rcases ha with ha | ha
    · refine ⟨2 * dot b a, by rw [ha]; ring, ?_⟩
      change dot _ _ = 1 ∨ dot _ _ = 2
      rw [dot_refl (by rw [ha]; ring)]; exact hb
    · refine ⟨dot b a, by rw [ha]; ring, ?_⟩
      change dot _ _ = 1 ∨ dot _ _ = 2
      rw [dot_refl (by rw [ha]; ring)]; exact hb
  · rcases ha with ha | ha <;> rcases hb with hb | hb <;> rw [ha, hb] <;> norm_num
  · change dot _ _ = 1 ∨ dot _ _ = 2
    rw [dn]; split_ifs <;> simp
  · rw [dot_P (fun x : ℕ => (k+2 : ℤ) - x) _ i.2]; split_ifs <;> push_cast <;> omega
  · rcases ha with ha | ha
    · obtain ⟨i, rfl | rfl⟩ := norm_one ha
      · rw [dot_sg]; simp only; omega
      · rw [← neg_one_smul ℤ (sg i), dot_smul, dot_sg]; simp only; omega
    · refine dot_ne ?_ ?_ ha
      · intro x y hxy; simp only at hxy; exact Fin.ext (by omega)
      · intro x; simp only; omega
  · have : i.val ≠ j.val := fun q => hij (Fin.ext q)
    rw [dd]; unfold g; split_ifs <;> omega
  · simp [Name.diagram, wdiag, wp]
  · have : i.val ≠ j.val := fun q => hij (Fin.ext q)
    rw [dn, dn, dd]
    simp only [Name.diagram, wdiag, wp, g]
    split_ifs <;> omega
  · rw [dn, dn]
    simp only [Name.diagram, wdiag, wp, ite_true]
    split_ifs <;> omega

/-- The diagram `C_{k+3}`: all `±2e_i` and `±e_i ± e_j`. -/
theorem occurs_C (k : ℕ) : Occurs (Name.C k).diagram := by
  let f : ℕ → ℤ := fun i => if i = k+2 then 2 else 1
  have dd : ∀ i j : Fin (k+3), dot (f i • P (k+3) i) (f j • P (k+3) j) =
      f j * (f i * (g i j - if j.val + 1 < k+3 then g i (j+1) else 0)) := fun i j => by
    rw [dot_smul, smul_dot, dot_PP _ _ j.2]
  have dn : ∀ i : Fin (k+3), dot (f i • P (k+3) i) (f i • P (k+3) i) =
      if i.val = k+2 then 4 else 2 := by
    intro i; rw [dd]; simp only [f, g]; split_ifs <;> omega
  have dl : ∀ b : Fin (k+3) → ℤ, dot b b = 1 → dot ((2:ℤ) • b) ((2:ℤ) • b) = 4 := fun b hb => by
    rw [dot_smul, smul_dot, hb]; norm_num
  refine occurs_int (V := Fin (k+3)) (N := k+3) (c := 1) one_pos
    {a | dot a a = 2 ∨ ∃ b, dot b b = 1 ∧ a = (2:ℤ) • b} (K := 4) (fun a ha => ?_) (fun a ha => ?_)
    (fun a ha b hb => ?_) (fun a ha b hb => ?_)
    (fun i => f i • P (k+3) i) (fun i => ?_) (fun x => (fun x : ℕ => (2*k+5 : ℤ) - 2*x) x.val)
    (d := 2) (by norm_num)
    (fun i => ?_) (fun a ha => ?_) (fun i j hij => ?_) (fun i => ?_)
    (fun i j hij => ?_) (fun i j => ?_) (wp_conn (k+2) (k+1) 2 (by norm_num))
  · rcases ha with ha | ⟨b, hb, rfl⟩
    · rw [ha]; norm_num
    · rw [dl b hb]
  · rcases ha with ha | ⟨b, hb, rfl⟩
    · rw [ha]; norm_num
    · rw [dl b hb]; norm_num
  · rcases ha with ha | ⟨a, ha, rfl⟩
    · refine ⟨dot b a, by rw [ha]; ring, ?_⟩
      rcases hb with hb | ⟨b, hb, rfl⟩
      · left; rw [dot_refl (by rw [ha]; ring)]; exact hb
      · right
        refine ⟨b - dot b a • a, ?_, ?_⟩
        · rw [dot_refl (by rw [ha]; ring)]; exact hb
        · rw [smul_dot, smul_sub, smul_smul]
    · refine ⟨dot b a, by rw [dl a ha, dot_smul]; ring, ?_⟩
      have e : dot b a • (2:ℤ) • a = (2 * dot b a) • a := by rw [smul_smul, mul_comm]
      rcases hb with hb | ⟨b, hb, rfl⟩
      · left; rw [e, dot_refl (by rw [ha]; ring)]; exact hb
      · right
        refine ⟨b - (2 * dot b a) • a, ?_, ?_⟩
        · rw [dot_refl (by rw [ha]; ring)]; exact hb
        · rw [e, smul_dot, smul_sub, smul_smul]
  · rcases ha with ha | ⟨a, ha, rfl⟩ <;> rcases hb with hb | ⟨b, hb, rfl⟩ <;>
      (try rw [ha]) <;> (try rw [hb]) <;> (try rw [dl a ha]) <;> (try rw [dl b hb]) <;> norm_num
  · by_cases hi : i.val = k+2
    · right
      refine ⟨P (k+3) i, ?_, by simp [f, hi]⟩
      rw [dot_PP _ _ i.2]; simp only [g]; split_ifs <;> omega
    · left; rw [dn, ite_eq_right hi]
  · rw [dot_smul, dot_P (fun x : ℕ => (2*k+5 : ℤ) - 2*x) _ i.2]; simp only [f]; split_ifs <;> push_cast <;> omega
  · rcases ha with ha | ⟨b, hb, rfl⟩
    · refine ⟨dot_ne ?_ ?_ ha, ?_⟩
      · intro x y hxy; simp only at hxy; exact Fin.ext (by omega)
      · intro x; simp only; omega
      · obtain ⟨i, j, -, rfl | rfl | rfl⟩ := norm_two ha
        · rw [dot_sub, dot_sg, dot_sg]; simp only; omega
        · rw [dot_add, dot_sg, dot_sg]; simp only; omega
        · rw [← neg_one_smul ℤ (sg i + sg j), dot_smul, dot_add, dot_sg, dot_sg]; simp only; omega
    · obtain ⟨i, rfl | rfl⟩ := norm_one hb
      · rw [dot_smul, dot_sg]; simp only; omega
      · rw [← neg_one_smul ℤ (sg i), dot_smul, dot_smul, dot_sg]; simp only; omega
  · have : i.val ≠ j.val := fun q => hij (Fin.ext q)
    rw [dd]; simp only [f, g]; split_ifs <;> omega
  · simp [Name.diagram, wdiag, wp]
  · have : i.val ≠ j.val := fun q => hij (Fin.ext q)
    rw [dn, dn, dd]
    simp only [Name.diagram, wdiag, wp, f, g]
    split_ifs <;> omega
  · rw [dn, dn]
    simp only [Name.diagram, wdiag, wp, Bool.false_eq_true, ite_false]
    split_ifs <;> omega

/-- The simple roots of `D_{k+4}`: `e_{N-3} - e_{N-2}` at the common end of the three paths, then
`e_{N-2} - e_{N-1}` and `e_{N-2} + e_{N-1}`, and the others on the third path. Here `N = k + 4`, and
the coordinates are numbered from `0`. -/
def rootD (k : ℕ) : S ![1,1,k+1] → ℕ → ℤ
  | none => g (k+1)
  | some p => if p.1 = 0 then g (k+2) else
      if p.1 = 1 then fun x => (if x = k+2 then 1 else 0) + (if x = k+3 then 1 else 0)
      else g (k - p.2.val)

/-- The diagram `D_{k+4}`: all `±e_i ± e_j`, the integer vectors with the squared length `2`. -/
theorem occurs_D (k : ℕ) : Occurs (Name.D k).diagram := by
  let α : S ![1,1,k+1] → Fin (k+4) → ℤ := fun i x => rootD k i x.val
  -- products with the simple roots
  have dg : ∀ (b : ℕ → ℤ) (i : ℕ), i + 1 < k+4 →
      dot (fun x : Fin (k+4) => b x.val) (fun x => g i x.val) = b i - b (i+1) := fun b i hi => by
    have := dot_P b i (N := k+4) (by omega)
    rwa [ite_eq_left hi] at this
  have dq : ∀ b : ℕ → ℤ, dot (fun x : Fin (k+4) => b x.val)
      (fun x => (if x.val = k+2 then 1 else 0) + (if x.val = k+3 then 1 else 0)) =
      b (k+2) + b (k+3) := fun b => by
    have : (fun x : Fin (k+4) => ((if x.val = k+2 then 1 else 0) + (if x.val = k+3 then 1 else 0) : ℤ))
        = sg ⟨k+2, by omega⟩ + sg ⟨k+3, by omega⟩ := by
      funext x; simp [sg, Pi.single_apply, Fin.ext_iff]
    rw [this, dot_add, dot_sg, dot_sg]
  have t2 : ∀ t : Fin (![1,1,k+1] 2), t.val < k+1 := fun t => t.2
  have t0 : ∀ t : Fin (![1,1,k+1] 0), t.val = 0 := fun t => Nat.lt_one_iff.mp t.2
  have t1 : ∀ t : Fin (![1,1,k+1] 1), t.val = 0 := fun t => Nat.lt_one_iff.mp t.2
  have val : ∀ (b : ℕ → ℤ) (i : S ![1,1,k+1]), dot (fun x : Fin (k+4) => b x.val) (α i) =
      match i with
      | none => b (k+1) - b (k+2)
      | some p => if p.1 = 0 then b (k+2) - b (k+3) else if p.1 = 1 then b (k+2) + b (k+3)
          else b (k - p.2.val) - b (k - p.2.val + 1) := by
    rintro b (_ | ⟨i, t⟩)
    · exact dg b (k+1) (by omega)
    · fin_cases i
      · exact dg b (k+2) (by omega)
      · exact dq b
      · exact dg b (k - t.val) (by omega)
  have dn : ∀ i, dot (α i) (α i) = 2 := by
    intro i
    refine (val (rootD k i) i).trans ?_
    rcases i with _ | ⟨i, t⟩
    · simp [rootD, g]
    · fin_cases i <;> simp [rootD, g]
  -- the products of two different simple roots
  have de : ∀ i j, i ≠ j → dot (α i) (α j) = -(arms ![1,1,k+1] i j : ℤ) := by
    intro i j hij
    refine (val (rootD k i) j).trans ?_
    rcases i with _ | ⟨i, t⟩ <;> rcases j with _ | ⟨j, u⟩
    · exact absurd rfl hij
    · fin_cases j
      · have := t0 u
        simp [rootD, g, arms, this]
      · have := t1 u
        simp [rootD, g, arms, this]
      · have := t2 u
        simp only [rootD, g, arms, Fin.reduceFinMk, Fin.isValue, Fin.reduceEq, ite_false]
        split_ifs <;> omega
    · fin_cases i
      · have := t0 t
        simp [rootD, g, arms, this]
      · have := t1 t
        simp [rootD, arms, this]
      · have := t2 t
        simp only [rootD, g, arms, Fin.reduceFinMk, Fin.isValue, Fin.reduceEq, ite_false]
        split_ifs <;> omega
    · fin_cases i <;> fin_cases j
      · exact absurd (by have := t0 t; have := t0 u; congr 2; exact Fin.ext (by simp only at *; omega)) hij
      · simp [rootD, g, arms]
      · have := t2 u
        simp only [rootD, g, arms, Fin.zero_eta, Fin.reduceFinMk, Fin.isValue, Fin.reduceEq,
          ite_false, ite_true, false_and]
        split_ifs <;> omega
      · simp [rootD, arms]
      · exact absurd (by have := t1 t; have := t1 u; congr 2; exact Fin.ext (by simp only at *; omega)) hij
      · have := t2 u
        simp only [rootD, arms, Fin.mk_one, Fin.reduceFinMk, Fin.isValue, Fin.reduceEq,
          ite_false, ite_true, false_and]
        split_ifs <;> omega
      · have := t2 t
        simp only [rootD, g, arms, Fin.zero_eta, Fin.reduceFinMk, Fin.isValue, Fin.reduceEq,
          ite_false, ite_true, false_and]
        split_ifs <;> omega
      · have := t2 t
        simp only [rootD, g, arms, Fin.mk_one, Fin.reduceFinMk, Fin.isValue, Fin.reduceEq,
          ite_false, ite_true, false_and]
        split_ifs <;> omega
      · have := t2 t
        have := t2 u
        have hne : t.val ≠ u.val := fun q => hij (by congr 2; exact Fin.ext q)
        simp only [rootD, g, arms, Fin.reduceFinMk, Fin.isValue, Fin.reduceEq, ite_false, true_and]
        split_ifs <;> omega
  have a1 : ∀ i j, arms ![1,1,k+1] i j ≤ 1 := by
    rintro (_ | i) (_ | j) <;> simp only [arms] <;> (try split_ifs) <;> omega
  refine occurs_int (V := S ![1,1,k+1]) (N := k+4) (c := 1) one_pos
    {a | dot a a = 2} (K := 2) (fun a ha => ha.le) (fun a ha => ?_)
    (fun a ha b hb => ⟨dot b a, by rw [show dot a a = 2 from ha]; ring, ?_⟩) (fun a ha b hb => ?_)
    α dn (fun x => (fun x : ℕ => (k+3 : ℤ) - x) x.val) one_pos
    (fun i => ?_) (fun a ha => ⟨dot_ne ?_ ?_ ha, one_dvd _⟩) (fun i j hij => ?_) (fun i => ?_)
    (fun i j hij => ?_) (fun i j => ?_) (Ext.star_conn _)
  · rw [show dot a a = 2 from ha]; norm_num
  · exact (dot_refl (by rw [show dot a a = 2 from ha]; ring)).trans hb
  · rw [show dot a a = 2 from ha, show dot b b = 2 from hb]; norm_num
  · refine (val (fun x : ℕ => (k+3 : ℤ) - x) i).trans ?_
    rcases i with _ | ⟨i, t⟩
    · simp only; push_cast; ring
    · fin_cases i
      · simp only [Fin.zero_eta, ite_true]; push_cast; ring
      · simp
      · simp only [Fin.reduceFinMk, Fin.isValue, Fin.reduceEq, ite_false]; push_cast; ring
  · intro x y hxy; simp only at hxy; exact Fin.ext (by omega)
  · intro x; simp only; omega
  · rw [de i j hij]; omega
  · rcases i with _ | i <;> simp [Name.diagram, arms]
  · rw [dn, dn, de i j hij]
    have := a1 i j
    change ((arms ![1,1,k+1] i j : ℕ) : ℤ) * _ = _
    generalize arms ![1,1,k+1] i j = x at *
    interval_cases x <;> norm_num
  · have := a1 i j
    simp only [Name.diagram, false_iff, not_and]
    omega

end Arche.Lessons.RootSystems.ClassificationSeries
