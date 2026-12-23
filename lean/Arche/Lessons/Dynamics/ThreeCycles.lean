import Mathlib
namespace Arche.Lessons.Dynamics.ThreeCycles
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


def six : Set ℝ := {2/7,4/7,6/7,2/9,4/9,8/9}
def eight : Set ℝ := insert 0 (insert (2/3) six)
def cycles (f : ℝ → ℝ) (a b c d e g : ℝ) :=
  f a = b ∧ f b = c ∧ f c = a ∧ f d = e ∧ f e = g ∧ f g = d
lemma orbitT : cycles T (2/7) (4/7) (6/7) (2/9) (4/9) (8/9) := by
  norm_num [cycles,T,abs_of_neg,abs_of_pos]
lemma allEight : eight = pts T 3 := by
  have hc : (pts T 3).ncard = 8 := by simpa using countT 3 (by decide)
  have he : eight.ncard = 8 := by
    norm_num [eight,six,ncard_insert_of_notMem]
  apply eq_of_subset_of_ncard_le _ (by omega) (by
    by_contra h
    rw [Set.not_finite] at h
    rw [h.ncard] at hc
    omega)
  intro x hx
  simp only [eight,six,mem_insert_iff,mem_singleton_iff] at hx
  rcases hx with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    norm_num [pts,I,iterate_succ_apply,T,abs_of_neg,abs_of_pos]
lemma exactT (x : ℝ) (hx : x ∈ I) : minimalPeriod T x = 3 ↔ x ∈ six := by
  have : Fact (Nat.Prime 3) := ⟨by decide⟩
  rw [minimalPeriod_eq_prime_iff]
  have h : IsPeriodicPt T 3 x ↔ x ∈ eight := by
    rw [allEight]
    exact ⟨fun a => ⟨hx,a⟩,fun a => a.2⟩
  rw [h]
  constructor
  · rintro ⟨h,nf⟩
    rcases h with (rfl|rfl|h)
    · exact False.elim (nf (by norm_num [IsFixedPt,T]))
    · exact False.elim (nf (by norm_num [IsFixedPt,T,abs_of_neg]))
    · exact h
  · intro a
    refine ⟨Or.inr (Or.inr a),?_⟩
    simp only [six,mem_insert_iff,mem_singleton_iff] at a
    rcases a with rfl|rfl|rfl|rfl|rfl|rfl <;> norm_num [IsFixedPt,T,abs_of_neg,abs_of_pos]

/-- x.top.dynamics.three-cycles.solution, exact set and both cyclic orders. -/
theorem answer :
    {y | y ∈ I ∧ minimalPeriod L y = 3} = H '' six ∧
    (H '' six).ncard = 6 ∧
    cycles L (sin (π/7)^2) (sin (2*π/7)^2) (sin (3*π/7)^2)
      (sin (π/9)^2) (sin (2*π/9)^2) (sin (4*π/9)^2) := by
  have sub : six ⊆ I := fun _ h => (show _ ∈ pts T 3 by
    rw [← allEight]; exact Or.inr (Or.inr h)).1
  have : Fact (Nat.Prime 3) := ⟨by decide⟩
  have transfer (x : ℝ) (hx : x ∈ I) : minimalPeriod L (H x) = 3 ↔ x ∈ six := by
    rw [← exactT x hx, minimalPeriod_eq_prime_iff, minimalPeriod_eq_prime_iff]
    change L^[3] (H x) = H x ∧ L (H x) ≠ H x ↔ T^[3] x = x ∧ T x ≠ x
    rw [← (show Semiconj H T L from conj).iterate_right 3 x, ← conj,
      mono.injOn.eq_iff (maps.iterate 3 hx) hx, ne_eq, mono.injOn.eq_iff (maps hx) hx]
  refine ⟨?_,?_,?_⟩
  · ext y
    constructor
    · rintro ⟨hy,h⟩
      obtain ⟨x,hx,rfl⟩ := onto.symm.subset hy
      exact ⟨x,(transfer x hx).mp h,rfl⟩
    · rintro ⟨x,hx,rfl⟩
      exact ⟨onto.subset (mem_image_of_mem H (sub hx)), (transfer x (sub hx)).mpr hx⟩
  · rw [(mono.injOn.mono sub).ncard_image]
    norm_num [six,ncard_insert_of_notMem]
  · have h : cycles L (H (2/7)) (H (4/7)) (H (6/7)) (H (2/9)) (H (4/9)) (H (8/9)) := by
      obtain ⟨a,b,c,d,e,g⟩ := orbitT
      simp only [cycles, ← conj,a,b,c,d,e,g,and_self]
    unfold H at h
    convert h using 1 <;> ring_nf
