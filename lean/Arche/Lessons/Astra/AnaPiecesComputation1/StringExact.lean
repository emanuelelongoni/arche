import Mathlib

namespace Arche.Lessons.Astra.AnaPiecesComputation1.StringExact
noncomputable section
open Set

structure Solution (u p f : ℝ → ℝ) : Prop where
  cf : ContinuousOn f (Icc 0 1)
  du : ∀ x ∈ Icc (0:ℝ) 1, HasDerivWithinAt u (p x) (Icc 0 1) x
  dp : ∀ x ∈ Icc (0:ℝ) 1, HasDerivWithinAt p (-f x) (Icc 0 1) x
  left : u 0 = 0
  right : u 1 = 0

variable {u p f : ℝ → ℝ} {a b M : ℝ} {m : ℕ}

lemma interior (ha : 0 ≤ a) (hb : b ≤ 1) {x : ℝ} (hx : x ∈ Ioo a b) :
    Icc (0:ℝ) 1 ∈ nhds x :=
  Icc_mem_nhds (ha.trans_lt hx.1) (hx.2.trans_le hb)

lemma taylor (s : Solution u p f) (hf : ∀ x ∈ Icc (0:ℝ) 1, |f x| ≤ M)
    {x y : ℝ} (hx : x ∈ Icc (0:ℝ) 1) (hy : y ∈ Icc (0:ℝ) 1) :
    |u y - u x - p x * (y-x)| ≤ M * (y-x)^2 / 2 := by
  let g (z : ℝ) := u z + p z * (y-z)
  let w (z : ℝ) := (y-z)^2
  have cu : ContinuousOn u (Icc 0 1) := fun z hz => (s.du z hz).continuousWithinAt
  have cp : ContinuousOn p (Icc 0 1) := fun z hz => (s.dp z hz).continuousWithinAt
  have aux (a b : ℝ) (hab : a < b) (ha : 0 ≤ a) (hb : b ≤ 1) :
      ∃ c ∈ Ioo a b, (w b - w a) * (-f c * (y-c)) = (g b - g a) * (-2 * (y-c)) := by
    have h := Icc_subset_Icc ha hb
    apply exists_ratio_hasDerivAt_eq_ratio_slope g (fun z => -f z * (y-z)) hab
      ((cu.add (cp.mul (continuousOn_const.sub continuousOn_id))).mono h) _ w
      (fun z => -2 * (y-z)) (by unfold w; fun_prop)
    · intro z hz
      convert (((hasDerivAt_id' z).const_sub y).pow 2) using 1
      norm_num
    · intro z hz
      have hz' := h (Ioo_subset_Icc_self hz)
      have h1 := (s.du z hz').hasDerivAt (interior ha hb hz)
      have h2 := (s.dp z hz').hasDerivAt (interior ha hb hz)
      convert h1.add (h2.mul ((hasDerivAt_id' z).const_sub y)) using 1
      ring
  have H : ∃ c ∈ Icc (0:ℝ) 1, y ≠ c ∧
      (w y - w x) * (-f c * (y-c)) = (g y - g x) * (-2 * (y-c)) := by
    by_cases hxy : x = y
    · subst x
      by_cases he : y = 0
      · exact ⟨1, by simp, by simp [he], by ring⟩
      · exact ⟨0, by simp, he, by ring⟩
    rcases lt_or_gt_of_ne hxy with h | h
    · obtain ⟨c,hc,e⟩ := aux x y h hx.1 hy.2
      exact ⟨c, Icc_subset_Icc hx.1 hy.2 (Ioo_subset_Icc_self hc), hc.2.ne', e⟩
    · obtain ⟨c,hc,e⟩ := aux y x h hy.1 hx.2
      exact ⟨c, Icc_subset_Icc hy.1 hx.2 (Ioo_subset_Icc_self hc), hc.1.ne, by linarith⟩
  obtain ⟨c,hc,hne,e⟩ := H
  dsimp [w,g] at e
  have he : u y - u x - p x * (y-x) = -f c * (y-x)^2 / 2 := by
    apply mul_right_cancel₀ (sub_ne_zero.mpr hne)
    linarith
  rw [he, abs_div, abs_mul, abs_neg, abs_of_nonneg (sq_nonneg (y-x)), abs_of_pos (by norm_num : (0:ℝ)<2)]
  gcongr
  exact hf c hc

structure Mesh (m : ℕ) where
  x : Fin (m+1) → ℝ
  inc : StrictMono x
  left : x 0 = 0
  right : x (Fin.last m) = 1

abbrev Nodes (m : ℕ) := Fin (m+1) → ℝ
def ZeroEnds (v : Nodes m) := v 0 = 0 ∧ v (Fin.last m) = 0

variable (X : Mesh m)

def slope (v : Nodes m) (i : Fin m) :=
  (v i.succ - v i.castSucc) / (X.x i.succ - X.x i.castSucc)

def piece (v : Nodes m) (i : Fin m) (t : ℝ) :=
  v i.castSucc + slope X v i * (t - X.x i.castSucc)

lemma lt (i : Fin m) : X.x i.castSucc < X.x i.succ := X.inc Fin.castSucc_lt_succ

lemma unit (i : Fin (m+1)) : X.x i ∈ Icc (0:ℝ) 1 := by
  constructor
  · rw [← X.left]
    exact X.inc.monotone (Fin.zero_le i)
  · rw [← X.right]
    exact X.inc.monotone (Fin.le_last i)

lemma endpoints (v : Nodes m) (i : Fin m) :
    piece X v i (X.x i.castSucc) = v i.castSucc ∧ piece X v i (X.x i.succ) = v i.succ := by
  simp [piece, slope, div_mul_cancel₀ _ (sub_ne_zero.mpr (lt X i).ne')]

lemma straight (v : Nodes m) (i : Fin m) (t : ℝ) :
    HasDerivAt (piece X v i) (slope X v i) t := by
  simpa only [mul_one] using! (((hasDerivAt_id' t).sub_const (X.x i.castSucc)).const_mul
    (slope X v i)).const_add (v i.castSucc)

def energy (w v : Nodes m) := ∑ i : Fin m,
  ∫ _t in X.x i.castSucc..X.x i.succ, slope X w i * slope X v i

def passes (f : ℝ → ℝ) (w : Nodes m) := ZeroEnds w ∧ ∀ v : Nodes m, ZeroEnds v →
  energy X w v = ∑ i : Fin m, ∫ t in X.x i.castSucc..X.x i.succ, f t * piece X v i t

lemma solve (s : Solution u p f) : passes X f (u ∘ X.x) := by
  refine ⟨⟨by simp [X.left, s.left], by simp [X.right, s.right]⟩, fun v hv => ?_⟩
  let r (i : Fin (m+1)) := p (X.x i) * v i
  have tele : (∑ i : Fin m, (r i.succ - r i.castSucc)) = 0 := by
    have hh : r 0 + (∑ i : Fin m, r i.succ) = (∑ i : Fin m, r i.castSucc) + r (Fin.last m) :=
      (Fin.sum_univ_succ r).symm.trans (Fin.sum_univ_castSucc r)
    rw [Finset.sum_sub_distrib]
    simpa [r, hv.1, hv.2, sub_eq_zero] using hh
  rw [← sub_eq_zero, energy, ← Finset.sum_sub_distrib, ← tele]
  apply Finset.sum_congr rfl
  intro i _
  have hi := (lt X i).le
  have ha := (unit X i.castSucc).1
  have hb := (unit X i.succ).2
  have h := Icc_subset_Icc ha hb
  let G (t : ℝ) := u t * slope X v i - p t * piece X v i t
  have cv : Continuous (piece X v i) := continuous_iff_continuousAt.mpr
    fun t => (straight X v i t).continuousAt
  have cu : ContinuousOn u (Icc 0 1) := fun z hz => (s.du z hz).continuousWithinAt
  have cp : ContinuousOn p (Icc 0 1) := fun z hz => (s.dp z hz).continuousWithinAt
  have e : (∫ t in X.x i.castSucc..X.x i.succ, f t * piece X v i t) =
      G (X.x i.succ) - G (X.x i.castSucc) := by
    apply intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le (f' := fun t => f t * piece X v i t) hi
      (((cu.mul continuousOn_const).sub (cp.mul cv.continuousOn)).mono h) _
      ((s.cf.mul cv.continuousOn).mono h |>.intervalIntegrable_of_Icc hi)
    intro z hz
    have hz' := h (Ioo_subset_Icc_self hz)
    have h1 := (s.du z hz').hasDerivAt (interior ha hb hz)
    have h2 := (s.dp z hz').hasDerivAt (interior ha hb hz)
    convert (h1.mul_const (slope X v i)).sub (h2.mul (straight X v i z)) using 1
    ring
  rw [e, intervalIntegral.integral_const, smul_eq_mul]
  dsimp [G, r]
  rw [(endpoints X v i).1, (endpoints X v i).2]
  unfold slope
  simp only [Function.comp_apply]
  have ne := sub_ne_zero.mpr (lt X i).ne'
  field_simp
  ring

lemma unique {w z : Nodes m} (hw : passes X f w) (hz : passes X f z) : w = z := by
  let d := w - z
  have hd : ZeroEnds d := ⟨by simp [d, hw.1.1, hz.1.1], by simp [d, hw.1.2, hz.1.2]⟩
  have H := (hw.2 d hd).trans (hz.2 d hd).symm
  rw [energy, energy, ← sub_eq_zero, ← Finset.sum_sub_distrib] at H
  have he : (∑ i : Fin m, (X.x i.succ - X.x i.castSucc) * slope X d i ^ 2) = 0 := by
    refine Eq.trans (Finset.sum_congr rfl fun i _ => ?_) H
    rw [intervalIntegral.integral_const, intervalIntegral.integral_const, smul_eq_mul, smul_eq_mul]
    simp only [slope, d, Pi.sub_apply]
    ring
  have h0 := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ =>
    mul_nonneg (sub_nonneg.mpr (lt X i).le) (sq_nonneg (slope X d i)))).mp he
  apply sub_eq_zero.mp
  funext i
  change d i = 0
  induction i using Fin.induction with
  | zero => exact hd.1
  | succ i ih =>
    have hi := h0 i (Finset.mem_univ i)
    have ne := sub_ne_zero.mpr (lt X i).ne'
    simpa [ne, slope, ih, div_eq_zero_iff] using hi

lemma bounds (s : Solution u p f) (hf : ∀ x ∈ Icc (0:ℝ) 1, |f x| ≤ M)
    {h : ℝ} (hh : ∀ i : Fin m, X.x i.succ - X.x i.castSucc ≤ h)
    (i : Fin m) (t : ℝ) (ht : t ∈ Icc (X.x i.castSucc) (X.x i.succ)) :
    |u t - piece X (u ∘ X.x) i t| ≤ M * h^2 / 8 ∧
    |p t - slope X (u ∘ X.x) i| ≤ M * h / 2 := by
  have ht' := Icc_subset_Icc (unit X i.castSucc).1 (unit X i.succ).2 ht
  have ha := taylor s hf ht' (unit X i.castSucc)
  have hb := taylor s hf ht' (unit X i.succ)
  let a := X.x i.castSucc
  let b := X.x i.succ
  let A := u a - u t - p t * (a-t)
  let B := u b - u t - p t * (b-t)
  change |A| ≤ M * (a-t)^2 / 2 at ha
  change |B| ≤ M * (b-t)^2 / 2 at hb
  have hm : 0 ≤ M := (abs_nonneg _).trans (hf t ht')
  have hl : 0 < b-a := sub_pos.mpr (lt X i)
  have hlh : b-a ≤ h := hh i
  have h1 : 0 ≤ t-a := sub_nonneg.mpr ht.1
  have h2 : 0 ≤ b-t := sub_nonneg.mpr ht.2
  constructor
  · have eq : (piece X (u ∘ X.x) i t - u t) * (b-a) = (b-t)*A + (t-a)*B := by
      change (u a + ((u b - u a)/(b-a)) * (t-a) - u t) * (b-a) = _
      dsimp [A,B]
      field_simp
      ring
    rw [abs_sub_comm]
    apply le_of_mul_le_mul_right _ hl
    rw [← abs_of_pos hl, ← abs_mul, eq]
    calc
      _ ≤ |(b-t)*A| + |(t-a)*B| := abs_add_le _ _
      _ ≤ (b-t)*(M*(a-t)^2/2) + (t-a)*(M*(b-t)^2/2) := by
        rw [abs_mul, abs_mul, abs_of_nonneg h1, abs_of_nonneg h2]
        exact add_le_add (mul_le_mul_of_nonneg_left ha h2) (mul_le_mul_of_nonneg_left hb h1)
      _ = M * (4*(b-t)*(t-a)) / 8 * (b-a) := by ring
      _ ≤ _ := by
        rw [abs_of_pos hl]
        have hsq : 4*(b-t)*(t-a) ≤ h^2 := by
          nlinarith [sq_nonneg ((b-t)-(t-a))]
        gcongr
  · have eq : (p t - slope X (u ∘ X.x) i) * (b-a) = A - B := by
      change (p t - (u b - u a)/(b-a)) * (b-a) = _
      dsimp [A,B]
      field_simp
      ring
    apply le_of_mul_le_mul_right _ hl
    rw [← abs_of_pos hl, ← abs_mul, eq, abs_of_pos hl]
    calc
      _ ≤ |A| + |B| := abs_sub _ _
      _ ≤ M * (a-t)^2 / 2 + M * (b-t)^2 / 2 := add_le_add ha hb
      _ = M * ((a-t)^2 + (b-t)^2) / 2 := by ring
      _ ≤ M * (h*(b-a)) / 2 := by
        have hsq : (a-t)^2 + (b-t)^2 ≤ h*(b-a) := by
          nlinarith [mul_nonneg h1 h2, mul_le_mul_of_nonneg_right hlh hl.le]
        gcongr
      _ = _ := by ring

lemma covers (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) :
    ∃ i : Fin m, t ∈ Icc (X.x i.castSucc) (X.x i.succ) := by
  by_contra! h
  have hlt (k : Fin (m+1)) : X.x k ≤ t := by
    induction k using Fin.induction with
    | zero => rw [X.left]; exact ht.1
    | succ i ih => exact (lt_of_not_ge fun e => h i ⟨ih,e⟩).le
  cases m with
  | zero =>
    have hu : X.x 0 = 1 := X.right
    linarith [X.left]
  | succ n =>
    apply h (Fin.last n)
    exact ⟨hlt _, by rw [Fin.succ_last, X.right]; exact ht.2⟩

/-- Nodal coordinates with the affine pieces defined by their two endpoints.
The two estimates hold for every upper bound on the mesh widths. -/
theorem certificate (s : Solution u p f) :
    (∃! w : Nodes m, passes X f w) ∧
    (∀ t ∈ Icc (0:ℝ) 1, ∃ i : Fin m, t ∈ Icc (X.x i.castSucc) (X.x i.succ)) ∧
    ∀ w : Nodes m, passes X f w →
      (∀ k, w k = u (X.x k)) ∧
      (∀ i, piece X w i (X.x i.castSucc) = w i.castSucc ∧
        piece X w i (X.x i.succ) = w i.succ) ∧
      ∀ M h : ℝ, (∀ t ∈ Icc (0:ℝ) 1, |f t| ≤ M) →
        (∀ i : Fin m, X.x i.succ - X.x i.castSucc ≤ h) →
        ∀ i : Fin m, ∀ t ∈ Icc (X.x i.castSucc) (X.x i.succ),
          |u t - piece X w i t| ≤ M * h^2 / 8 ∧
          HasDerivAt (piece X w i) (slope X w i) t ∧
          |p t - slope X w i| ≤ M * h / 2 := by
  refine ⟨⟨_, solve X s, fun _ hw => unique X hw (solve X s)⟩,
    covers X, fun w hw => ?_⟩
  rw [unique X hw (solve X s)]
  refine ⟨fun _ => rfl, endpoints X _, fun M h hf hh i t ht => ?_⟩
  obtain ⟨h₁, h₂⟩ := bounds X s hf hh i t ht
  exact ⟨h₁, straight X _ i t, h₂⟩

end
end Arche.Lessons.Astra.AnaPiecesComputation1.StringExact
