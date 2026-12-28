import Arche.Lessons.Astra.ClaimsDevAnaGridWavesBackwardWheel1.GridTest

set_option autoImplicit false
namespace Arche.Lessons.Astra.ClaimsDevAnaGridWavesBackwardWheel1.Grid
open Ball Slope Real

noncomputable section

def C (n i : ℕ) :=
  |(target (i*h n+h n) - target (i*h n-h n))/(2*h n) - deriv target (i*h n)|

def W (n i : ℕ) :=
  |deriv (wave n target) (i*h n) - deriv target (i*h n)|

lemma pos (n : ℕ) : 0 < N n := by unfold N; omega

lemma angle_sample {n i : ℕ} (hi : i ≤ N n) :
    (angle (N n) i).Holds (i*h n) ∧ |i*h n| ≤ 7 := by
  rw [show i*h n = 2*π*i/N n by unfold h; ring]
  exact ⟨angle_ok (pos n) i, angle_le hi (pos n)⟩

lemma sample_ok {n i : ℕ} (hi : i ≤ N n) : (sample n i).Holds (target (i*h n)) :=
  ((angle_sample hi).1.sin (angle_sample hi).2).exp ((abs_sin_le_one _).trans (by norm_num))

lemma tangent_ok {n i : ℕ} (hi : i ≤ N n) : (tangent n i).Holds (deriv target (i*h n)) := by
  rw [(target_slope _).deriv]
  exact (sample_ok hi).mul ((angle_sample hi).1.cos (angle_sample hi).2)

lemma weight_ok (n r : ℕ) : (weight n r).Holds (w n r) := by
  unfold weight w
  simp only [Check.sine,Check.memo_eq]
  apply Holds.mul
  · simpa using (int_ok (-2)).divNat (pos n)
  · apply sum_ok
    intro j _
    apply Holds.mul
    · simpa using nat_ok (j+1)
    · exact (angle_ok (pos n) _).sin (angle_le (Nat.mod_lt _ (pos n)).le (pos n))

lemma spectral_ok {n i : ℕ} (hi : i < N n) : (spectral n i).Holds (W n i) := by
  unfold spectral W
  simp only [Check.memo_eq]
  rw [(slope n target i).deriv, sub_eq_add_neg]
  apply Holds.mag
  refine Holds.add (sum_ok ?_) (tangent_ok hi.le).neg
  exact fun l hl => (sample_ok hl.le).mul (weight_ok _ _)

lemma width_ok (n : ℕ) : (width n).Holds (2*h n) := by
  have hp : 1 ≤ N n := pos n
  have hh := (angle_sample hp).1
  simpa [width] using (int_ok 2).mul hh

lemma hpos (n : ℕ) : 0 < 2*h n := by
  have := Slope.positive n
  unfold h
  positivity

lemma backward {n i : ℕ} (hi : i < N n) :
    (sample n (if i = 0 then N n-1 else i-1)).Holds (target (i*h n-h n)) := by
  split
  · subst i
    have e : ((N n-1:ℕ):ℝ)*h n = -h n + 2*π := by
      rw [Nat.cast_sub (pos n),Nat.cast_one,sub_mul, one_mul]
      unfold h
      rw [mul_div_cancel₀ _ (Slope.positive n).ne']
      ring
    simpa [target, e] using sample_ok (n := n) (Nat.sub_le (N n) 1)
  · rename_i ne
    rw [show (i:ℝ)*h n-h n = ((i-1:ℕ):ℝ)*h n by
      rw [Nat.cast_sub (by omega : 1 ≤ i),Nat.cast_one];ring]
    exact sample_ok (by omega)

lemma centered_ok {n i : ℕ} (hi : i < N n) : (centered n i).Holds (2*h n*C n i) := by
  have e : (sample n (i+1)).Holds (target (i*h n+h n)) := by
    simpa [add_mul] using sample_ok (n := n) (i := i+1) hi
  unfold C
  rw [← abs_of_pos (hpos n), ← abs_mul, abs_of_pos (hpos n), mul_sub,
    mul_div_cancel₀ _ (hpos n).ne',sub_eq_add_neg,sub_eq_add_neg]
  exact ((e.add (backward hi).neg).add ((width_ok n).mul (tangent_ok hi.le)).neg).mag

lemma threshold_ok (n : ℕ) (k : ℤ) : (threshold n k).Holds (2*h n*(k/S)) := by
  refine (width_ok n).mul ?_
  unfold Ball.Holds
  rw [div_mul_cancel₀ _ sp.ne']
  simp

lemma compare {a b : Ball} {x y : ℝ} (ha : a.Holds x) (hb : b.Holds y)
    (h : a.m+a.r < b.m-b.r) : x < y := by
  apply lt_of_mul_lt_mul_right _ sp.le
  have e : (a.m:ℝ)+a.r < b.m-b.r := by exact_mod_cast h
  linarith [(abs_le.mp ha).2,(abs_le.mp hb).1]

lemma tested {n i : ℕ} {cl ch wl wh : ℤ} (hi : i < N n)
    (ok : test n i cl ch wl wh = true) :
    (cl ≠ 0 → cl/(S:ℝ) < C n i) ∧ C n i < ch/(S:ℝ) ∧
    (wl ≠ 0 → wl/(S:ℝ) < W n i) ∧ W n i < wh/(S:ℝ) := by
  unfold test at ok
  dsimp only at ok
  rw [decide_eq_true_eq] at ok
  obtain ⟨hl,hc,hw,hu⟩ := ok
  refine ⟨fun h => ?_,?_,fun h => (spectral_ok hi).gt (hw.resolve_left h),(spectral_ok hi).lt hu⟩
  · exact lt_of_mul_lt_mul_left
      (compare (threshold_ok n cl) (centered_ok hi) (hl.resolve_left h)) (hpos n).le
  · exact lt_of_mul_lt_mul_left
      (compare (centered_ok hi) (threshold_ok n ch) hc) (hpos n).le

def Bracket (n : ℕ) (F : ℕ → ℝ) (lo hi : ℤ) : Prop :=
  ∃ m : ℝ, IsGreatest (F '' Set.Iio (N n)) m ∧ (lo:ℝ)/S < m ∧ m < (hi:ℝ)/S

lemma bracket {n i : ℕ} {lo hi : ℤ} {F : ℕ → ℝ} (hi' : i < N n)
    (hl : (lo:ℝ)/S < F i) (hu : ∀ j < N n, F j < (hi:ℝ)/S) : Bracket n F lo hi := by
  obtain ⟨j,hj,e⟩ := Finset.exists_max_image (Finset.range (N n)) F
    ⟨i, Finset.mem_range.mpr hi'⟩
  refine ⟨F j,⟨⟨j,Finset.mem_range.mp hj,rfl⟩,?_⟩,
    hl.trans_le (e _ (Finset.mem_range.mpr hi')),hu _ (Finset.mem_range.mp hj)⟩
  rintro _ ⟨k,hk,rfl⟩
  exact e k (Finset.mem_range.mpr hk)

theorem row (n u v : ℕ) (cl ch wl wh : ℤ) (hu : u < N n) (hv : v < N n)
    (hc : cl ≠ 0) (hw : wl ≠ 0)
    (chk : ∀ i < N n, test n i (if i = u then cl else 0) ch
      (if i = v then wl else 0) wh = true) :
    Bracket n (C n) cl ch ∧ Bracket n (W n) wl wh := by
  have c := (tested hu (chk u hu)).1
  have w := (tested hv (chk v hv)).2.2.1
  rw [ite_eq_left rfl] at c w
  exact ⟨bracket hu (c hc) (fun j hj => (tested hj (chk j hj)).2.1),
    bracket hv (w hw) (fun j hj => (tested hj (chk j hj)).2.2.2)⟩

end
end Arche.Lessons.Astra.ClaimsDevAnaGridWavesBackwardWheel1.Grid
