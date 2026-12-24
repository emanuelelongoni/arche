import Mathlib
namespace Arche.Lessons.Dynamics.Tent
open Set Real Function
noncomputable section
def T (x : ℝ) := 1 - |1 - 2*x|
def L (x : ℝ) := 4*x*(1-x)
def H (x : ℝ) := sin (π*x/2)^2
def I := Icc (0 : ℝ) 1
lemma left {x : ℝ} (h : x ≤ 1/2) : T x = 2*x := by
  unfold T
  rw [abs_of_nonneg (by linarith)]
  ring
lemma right {x : ℝ} (h : 1/2 ≤ x) : T x = 2-2*x := by
  unfold T
  rw [abs_of_nonpos (by linarith)]
  ring
lemma maps : MapsTo T I I := by
  rintro x ⟨a,b⟩
  rcases le_total x (1/2) with h|h
  · rw [left h]; constructor <;> linarith
  · rw [right h]; constructor <;> linarith
lemma mono : StrictMonoOn H I := by
  have P := pi_pos
  rintro x ⟨a,b⟩ y ⟨c,d⟩ h
  have hx : π*x/2 ∈ Icc (-(π/2)) (π/2) := by constructor <;> nlinarith
  have hy : π*y/2 ∈ Icc (-(π/2)) (π/2) := by constructor <;> nlinarith
  have hs := strictMonoOn_sin hx hy (by nlinarith)
  have hn := sin_nonneg_of_nonneg_of_le_pi (show 0 ≤ π*x/2 by nlinarith) (by nlinarith)
  unfold H
  nlinarith
lemma cont : Continuous H := by unfold H; fun_prop
lemma onto : H '' I = I := by
  have h0 : H 0 = 0 := by simp [H]
  have h1 : H 1 = 1 := by simp [H]
  apply Subset.antisymm
  · rintro _ ⟨x,hx,rfl⟩
    exact ⟨h0 ▸ mono.monotoneOn (left_mem_Icc.mpr zero_le_one) hx hx.1,
      h1 ▸ mono.monotoneOn hx (right_mem_Icc.mpr zero_le_one) hx.2⟩
  · simpa only [h0,h1,I] using intermediate_value_Icc zero_le_one cont.continuousOn
lemma conj (x : ℝ) : H (T x) = L (H x) := by
  have h : L (H x) = sin (π*x)^2 := by
    unfold L H
    conv_rhs => rw [show π*x = 2*(π*x/2) by ring, sin_two_mul]
    rw [show 1 - sin (π*x/2)^2 = cos (π*x/2)^2 by linarith [sin_sq_add_cos_sq (π*x/2)]]
    ring
  rw [h]
  unfold H
  rcases le_total x (1/2) with a|a
  · rw [left a, show π*(2*x)/2 = π*x by ring]
  · rw [right a, show π*(2-2*x)/2 = π-π*x by ring, sin_pi_sub]

/-- top.dynamics.tent.proof, step 1. -/
theorem homeo : ∃ e : I ≃ₜ I, (∀ x : I, (e x : ℝ) = H x) ∧ ∀ x, H (T x) = L (H x) := by
  let f : I → I := fun x => ⟨H x, onto.subset (mem_image_of_mem H x.property)⟩
  have bij : Bijective f := by
    constructor
    · exact fun x y h => Subtype.ext (mono.injOn x.property y.property (congrArg Subtype.val h))
    · intro y
      obtain ⟨x,hx,h⟩ := show y.val ∈ H '' I by rw [onto]; exact y.property
      exact ⟨⟨x,hx⟩, Subtype.ext h⟩
  have : CompactSpace I := isCompact_iff_compactSpace.mp isCompact_Icc
  have hc : Continuous (Equiv.ofBijective f bij) :=
    (cont.comp continuous_subtypeVal).subtype_mk _
  exact ⟨hc.homeoOfEquivCompactToT2, fun _ => rfl, conj⟩

lemma branch (n j : ℕ) (hj : j < 2^n) (x : ℝ)
    (lo : j ≤ (2:ℝ)^n*x) (hi : (2:ℝ)^n*x ≤ j+1) :
    T^[n] x = if j%2 = 0 then (2:ℝ)^n*x-j else j+1-(2:ℝ)^n*x := by
  induction n generalizing j with
  | zero =>
    have : j = 0 := by simp at hj; omega
    simp [this]
  | succ n ih =>
    rw [pow_succ] at hj lo hi ⊢
    let k := j/2
    have hk : k < 2^n := by unfold k; omega
    have a : (k : ℝ)*2 ≤ j := by exact_mod_cast (show k*2 ≤ j by unfold k; omega)
    have b : (j : ℝ)+1 ≤ (k+1:ℝ)*2 := by
      exact_mod_cast (show j+1 ≤ (k+1)*2 by unfold k; omega)
    rw [iterate_succ_apply', ih k hk (by linarith) (by linarith)]
    by_cases h : j%2 = 0
    · have e : (j : ℝ) = k*2 := by exact_mod_cast (show j = k*2 by unfold k; omega)
      rw [ite_eq_left h]
      split
      · rw [left (by linarith)]; linarith
      · rw [right (by linarith)]; linarith
    · have e : (j : ℝ) = k*2+1 := by exact_mod_cast (show j = k*2+1 by unfold k; omega)
      rw [ite_eq_right h]
      split
      · rw [right (by linarith)]; linarith
      · rw [left (by linarith)]; linarith

def pts (f : ℝ → ℝ) (n : ℕ) := {x | x ∈ I ∧ f^[n] x = x}
lemma oneOut (n : ℕ) (hn : 0 < n) : T^[n] 1 = 0 := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [iterate_succ_apply']
    by_cases h : n = 0
    · simp [h,T]; norm_num
    · rw [ih (by omega)]; norm_num [T]


/-- top.dynamics.tent.proof, step 2. Half-open cells assign shared ends just once. -/
theorem countT (n : ℕ) (hn : 0 < n) : (pts T n).ncard = 2^n := by
  let N := (2:ℝ)^n
  have P : 1 < N := one_lt_pow₀ (by norm_num) hn.ne'
  have Q : 0 < N := by linarith
  have cell (x : ℝ) (hx : x ∈ pts T n) : ⌊N*x⌋₊ ∈ Iio (2^n : ℕ) := by
    have h : x < 1 := lt_of_le_of_ne hx.1.2 (by
      intro e
      have := hx.2
      rw [e, oneOut n hn] at this
      norm_num at this)
    apply (Nat.floor_lt (mul_nonneg Q.le hx.1.1)).mpr
    push_cast
    exact (mul_lt_mul_of_pos_left h Q).trans_eq (mul_one N)
  have form (x : ℝ) (hx : x ∈ pts T n) :
      x = if ⌊N*x⌋₊%2 = 0 then N*x-⌊N*x⌋₊ else ⌊N*x⌋₊+1-N*x :=
    hx.2.symm.trans (branch n _ (cell x hx) x (Nat.floor_le (mul_nonneg Q.le hx.1.1))
      (Nat.lt_floor_add_one _).le)
  suffices (pts T n).ncard = (Iio (2^n : ℕ)).ncard by simpa using this
  apply ncard_congr (fun x _ => ⌊N*x⌋₊) cell
  · intro x y hx hy e
    have a := form x hx
    have b := form y hy
    rw [e] at a
    split at a <;> rename_i h <;> simp only [h, ↓reduceIte] at b
    · apply mul_left_cancel₀ (show N-1 ≠ 0 by linarith)
      linarith
    · apply mul_left_cancel₀ (show N+1 ≠ 0 by linarith)
      linarith
  intro j hj
  have J : (j:ℝ)+1 ≤ N := by
    unfold N
    exact_mod_cast (show j+1 ≤ 2^n from hj)
  have Z : 0 ≤ (j:ℝ) := by positivity
  have root : ∃ x : ℝ, 0 ≤ x ∧ x ≤ 1 ∧ (if j%2 = 0 then N*x-j else j+1-N*x) = x := by
    split
    · refine ⟨j/(N-1), div_nonneg Z (by linarith), (div_le_iff₀ (by linarith : 0 < N-1)).mpr (by linarith), ?_⟩
      field_simp
      ring
    · refine ⟨(j+1)/(N+1), by positivity, (div_le_iff₀ (by linarith : 0 < N+1)).mpr (by linarith), ?_⟩
      field_simp
      ring
  obtain ⟨x,a,b,h⟩ := root
  have bounds : j ≤ N*x ∧ N*x ≤ j+1 := by split at h <;> constructor <;> linarith
  have fix := (branch n j hj x bounds.1 bounds.2).trans h
  have lt : N*x < j+1 := by
    apply lt_of_le_of_ne bounds.2
    intro e
    split at h
    · have ex : x = 1 := by linarith
      rw [ex, oneOut n hn] at fix
      norm_num at fix
    · have ex : x = 0 := by linarith
      rw [ex, mul_zero] at e
      linarith
  exact ⟨x, ⟨⟨a,b⟩,fix⟩, Nat.floor_eq_iff (mul_nonneg Q.le a) |>.mpr ⟨bounds.1,lt⟩⟩

/-- top.dynamics.tent.proof, logistic fixed-point count by conjugacy. -/
theorem countL (n : ℕ) (hn : 0 < n) : (pts L n).ncard = 2^n := by
  have eq := (show Semiconj H T L from conj).iterate_right n
  rw [← countT n hn]
  symm
  apply ncard_congr (fun x _ => H x)
  · intro x hx
    exact ⟨by rw [← onto]; exact mem_image_of_mem H hx.1, (eq x).symm.trans (congrArg H hx.2)⟩
  · exact fun _ _ a b => mono.injOn a.1 b.1
  · intro y hy
    obtain ⟨x,hx,rfl⟩ := show y ∈ H '' I by rw [onto]; exact hy.1
    exact ⟨x, ⟨hx,mono.injOn (maps.iterate n hx) hx ((eq x).trans hy.2)⟩,rfl⟩

/-- top.dynamics.tent.proof, conjugacy and logistic count. -/
theorem tent :
    (∃ e : I ≃ₜ I, (∀ x : I, (e x : ℝ) = H x) ∧ ∀ x, H (T x) = L (H x)) ∧
    ∀ n : ℕ, 0 < n → (pts L n).ncard = 2^n :=
  ⟨homeo,countL⟩
