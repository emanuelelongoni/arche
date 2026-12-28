import Mathlib

set_option autoImplicit false
namespace Arche.Lessons.Astra.ClaimsDevGeoPackingTouchingAThirteenthBall2.Coins
noncomputable section

open Real Metric

/-- Centres in the Euclidean plane relative to the centre of the unit coin.
The two distance conditions express tangency to that coin and nonoverlap. -/
def Packing (r : ℝ) (S : Set ℂ) : Prop :=
  (∀ z ∈ S, ‖z‖ = 1+r) ∧ ∀ z ∈ S, ∀ w ∈ S, z ≠ w → 2*r ≤ dist z w

def point (r a : ℝ) : ℂ := ⟨(1+r)*cos a, (1+r)*sin a⟩

def θ (r : ℝ) := 2 * arcsin (r/(1+r))

variable {r : ℝ}

private lemma radius (hr : 0 < r) (a : ℝ) : ‖point r a‖ = 1+r := by
  have he : ‖point r a‖^2 = (1+r)^2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    unfold point
    nlinarith only [congrArg (fun s => (1+r)^2 * s) (sin_sq_add_cos_sq a)]
  nlinarith [norm_nonneg (point r a)]

private lemma recover {z : ℂ} (hz : ‖z‖ = 1+r) : point r z.arg = z := by
  apply Complex.ext
  · simpa only [hz] using Complex.norm_mul_cos_arg z
  · simpa only [hz] using Complex.norm_mul_sin_arg z

lemma angle_bounds (hr : 0 < r) :
    0 < θ r ∧ θ r < π ∧ sin (θ r / 2) = r/(1+r) := by
  have p : 0 < r/(1+r) := by positivity
  have q : r/(1+r) < 1 := (div_lt_one (by positivity)).mpr (by linarith)
  unfold θ
  refine ⟨mul_pos (by norm_num) (arcsin_pos.mpr p),
    by linarith [arcsin_lt_pi_div_two.mpr q], ?_⟩
  rw [mul_div_cancel_left₀ _ (by norm_num : (2:ℝ) ≠ 0)]
  exact sin_arcsin (by linarith) q.le

private lemma chord (a b : ℝ) :
    dist (point r a) (point r b) ^ 2 = 2*(1+r)^2*(1-cos (a-b)) := by
  rw [dist_eq_norm, Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.sub_im, cos_sub]
  unfold point
  nlinarith only [congrArg (fun s => (1+r)^2 * s) (sin_sq_add_cos_sq a),
    congrArg (fun s => (1+r)^2 * s) (sin_sq_add_cos_sq b)]

private lemma chord_angle (hr : 0 < r) : 2*(1+r)^2*(1-cos (θ r)) = (2*r)^2 := by
  have h := (angle_bounds hr).2.2
  have e := sin_sq_add_cos_sq (θ r / 2)
  have hc := cos_two_mul (θ r / 2)
  rw [mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0)] at hc
  rw [h] at e
  have u : cos (θ r) = 1 - 2*(r/(1+r))^2 := by linarith
  rw [u]
  field_simp
  ring

lemma separated (hr : 0 < r) (a b : ℝ) :
    2*r ≤ dist (point r a) (point r b) ↔ cos (a-b) ≤ cos (θ r) := by
  rw [← sq_le_sq₀ (by positivity : 0 ≤ 2*r) dist_nonneg, chord, ← chord_angle hr,
    mul_le_mul_iff_right₀ (by positivity : 0 < 2*(1+r)^2), sub_le_sub_iff_left]

private lemma gap (hr : 0 < r) {a : ℝ} (ha : 0 ≤ a)
    (hc : cos a ≤ cos (θ r)) : θ r ≤ a := by
  by_contra! h
  exact hc.not_gt (cos_lt_cos_of_nonneg_of_le_pi ha (angle_bounds hr).2.1.le h)

private lemma far (hr : 0 < r) {a : ℝ} (ha : θ r ≤ a) (hb : a ≤ 2*π-θ r) :
    cos a ≤ cos (θ r) := by
  rcases le_total a π with h|h
  · exact cos_le_cos_of_nonneg_of_le_pi (angle_bounds hr).1.le h ha
  · rw [← cos_two_pi_sub a]
    exact cos_le_cos_of_nonneg_of_le_pi (angle_bounds hr).1.le (by linarith) (by linarith)

def polygon (r : ℝ) (n : ℕ) (i : Fin n) : ℂ :=
  point r ((i.val : ℝ) * (2*π/n) - π)

private lemma attain (hr : 0 < r) {n : ℕ} (hn : 0 < n) (h : n * θ r ≤ 2*π) :
    Packing r (Set.range (polygon r n)) ∧ (Set.range (polygon r n)).ncard = n := by
  have pn : (0:ℝ) < n := by exact_mod_cast hn
  let d := 2*π/n
  have pd : 0 < d := by unfold d; positivity
  have step : θ r ≤ d := (le_div_iff₀ pn).mpr (by linarith)
  have tot : (n:ℝ)*d = 2*π := by unfold d; field_simp
  have bound (i j : Fin n) (lt : i < j) : 2*r ≤ dist (polygon r n j) (polygon r n i) := by
    have low : (i.val:ℝ) + 1 ≤ j.val := by exact_mod_cast (show i.val + 1 ≤ j.val from lt)
    have hi : (j.val:ℝ) + 1 ≤ n := by exact_mod_cast j.isLt
    have nn : (0:ℝ) ≤ i.val := by positivity
    apply (separated hr _ _).mpr
    apply far hr
    · change θ r ≤ j.val * d - π - (i.val * d - π)
      nlinarith
    · change j.val * d - π - (i.val * d - π) ≤ 2*π - θ r
      nlinarith
  have sep (i j : Fin n) (ne : i ≠ j) : 2*r ≤ dist (polygon r n i) (polygon r n j) := by
    rcases lt_or_gt_of_ne ne with lt|lt
    · rw [dist_comm]; exact bound _ _ lt
    · exact bound _ _ lt
  have inj : Function.Injective (polygon r n) := by
    intro i j e
    by_contra ne
    have h' := sep i j ne
    rw [e, dist_self] at h'
    linarith
  refine ⟨⟨?_,?_⟩, (Set.ncard_range_of_injective inj).trans (Nat.card_fin n)⟩
  · rintro _ ⟨i,rfl⟩
    exact radius hr _
  · rintro _ ⟨i,rfl⟩ _ ⟨j,rfl⟩ ne
    exact sep i j (fun e => ne (congrArg _ e))

/-- Place the arguments in increasing order and include the gap from the
last back to the first. This also handles a putative infinite packing. -/
private lemma upper (hr : 0 < r) {n : ℕ} (hn : 0 < n) (h : 2*π < (n+1 : ℝ) * θ r)
    {S : Set ℂ} (pack : Packing r S) : S.Finite ∧ S.ncard ≤ n := by
  classical
  have bound (T : Set ℂ) (sub : T ⊆ S) (ht : T.Finite) : T.ncard ≤ n := by
    let A := ht.toFinset.image Complex.arg
    have card : A.card = T.ncard := by
      rw [Set.ncard_eq_toFinset_card T ht]
      apply Finset.card_image_of_injOn
      intro z hz w hw eq
      have ez := recover (pack.1 z (sub (ht.mem_toFinset.mp hz)))
      have ew := recover (pack.1 w (sub (ht.mem_toFinset.mp hw)))
      rw [eq] at ez
      exact ez.symm.trans ew
    by_contra! hbig
    have big : n < A.card := by rwa [card]
    let f := A.orderEmbOfFin (show A.card = A.card from rfl)
    have rep (i : Fin A.card) : point r (f i) ∈ S ∧ -π < f i ∧ f i ≤ π := by
      obtain ⟨z,hz,he⟩ := Finset.mem_image.mp (A.orderEmbOfFin_mem rfl i)
      change z.arg = f i at he
      have hz' := sub (ht.mem_toFinset.mp hz)
      rw [← he,recover (pack.1 _ hz')]
      exact ⟨hz',z.neg_pi_lt_arg,z.arg_le_pi⟩
    have sep (i j : Fin A.card) (lt : i < j) : cos (f j - f i) ≤ cos (θ r) := by
      have arg (l : Fin A.card) : (point r (f l)).arg = f l := by
        obtain ⟨z,hz,he⟩ := Finset.mem_image.mp (A.orderEmbOfFin_mem rfl l)
        change z.arg = f l at he
        rw [← he,recover (pack.1 _ (sub (ht.mem_toFinset.mp hz)))]
      refine (separated hr _ _).mp (pack.2 _ (rep j).1 _ (rep i).1 ?_)
      intro e
      exact (f.strictMono lt).ne' (by rw [← arg j,e,arg i])
    let a : Fin A.card := ⟨0, by omega⟩
    let b : Fin A.card := ⟨n,big⟩
    have arc (i : Fin A.card) : i.val * θ r ≤ f i - f a := by
      obtain ⟨k,hk⟩ := i
      induction k with
      | zero => simp [a]
      | succ k ih =>
        have ih' := ih (by omega)
        have lt : (⟨k,by omega⟩ : Fin A.card) < ⟨k+1,hk⟩ := by simp
        have g := gap hr (sub_nonneg.mpr (f.strictMono lt).le) (sep _ _ lt)
        simp only [Nat.cast_succ] at *
        linarith
    have wrap : θ r ≤ 2*π - (f b - f a) := by
      apply gap hr
      · linarith [(rep b).2.2,(rep a).2.1]
      · rw [cos_two_pi_sub]
        exact sep a b hn
    have span : n * θ r ≤ f b - f a := arc b
    linarith
  have fin : S.Finite := by
    by_contra hi
    obtain ⟨T,sub,card⟩ := Set.Infinite.exists_subset_ncard_eq hi (n+1)
    have ht : T.Finite := Set.finite_of_ncard_ne_zero (by omega)
    have := bound T sub ht
    omega
  exact ⟨fin,bound S (Set.Subset.refl S) fin⟩

/-- Degree estimates are bracketed by rational radian values. -/
private lemma bracket {x a b : ℝ} (hx : 0 < x) (hx' : x < 1)
    (ha : 0 ≤ a) (hb : b ≤ 1) (hab : a ≤ b)
    (lower : sin a < x) (higher : x < sin b) :
    a < arcsin x ∧ arcsin x < b := by
  have pm : 1 < π/2 := by linarith [pi_gt_d6]
  have hi := arcsin_lt_pi_div_two.mpr hx'
  have lo := arcsin_pos.mpr hx
  have eq := sin_arcsin (by linarith : -1 ≤ x) hx'.le
  constructor
  · by_contra! h
    have := strictMonoOn_sin.monotoneOn ⟨by linarith, hi.le⟩ ⟨by linarith,by linarith⟩ h
    linarith
  · by_contra! h
    have := strictMonoOn_sin.monotoneOn ⟨by linarith,by linarith⟩ ⟨by linarith, hi.le⟩ h
    linarith

private lemma half :
    38.85*π < 180*θ (1/2) ∧ 180*θ (1/2) < 38.95*π := by
  have b := bracket (x := 1/3) (a := 0.3391) (b := 0.3399) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by
      have u := abs_le.mp (abs_sin_sub_sum_range_le (r := 0.3391) (by norm_num) 4)
      norm_num [Finset.sum_range_succ, Nat.factorial] at u
      linarith)
    (by
      have u := abs_le.mp (abs_sin_sub_sum_range_le (r := 0.3399) (by norm_num) 4)
      norm_num [Finset.sum_range_succ, Nat.factorial] at u
      linarith)
  unfold θ
  rw [show (1/2:ℝ)/(1+1/2)=1/3 by norm_num]
  constructor <;> linarith [pi_lt_d6,pi_gt_d6]

private lemma double :
    83.55*π < 180*θ 2 ∧ 180*θ 2 < 83.65*π := by
  have b := bracket (x := 2/3) (a := 0.7292) (b := 0.7299) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by
      have u := abs_le.mp (abs_sin_sub_sum_range_le (r := 0.7292) (by norm_num) 4)
      norm_num [Finset.sum_range_succ, Nat.factorial] at u
      linarith)
    (by
      have u := abs_le.mp (abs_sin_sub_sum_range_le (r := 0.7299) (by norm_num) 4)
      norm_num [Finset.sum_range_succ, Nat.factorial] at u
      linarith)
  unfold θ
  rw [show (2:ℝ)/(1+2)=2/3 by norm_num]
  constructor <;> linarith [pi_lt_d6,pi_gt_d6]

private lemma unit_angle : θ 1 = π/3 := by
  unfold θ
  rw [show (1:ℝ)/(1+1) = sin (π/6) by rw [sin_pi_div_six]; norm_num,
    arcsin_sin (by linarith [pi_pos]) (by linarith [pi_pos])]
  ring
