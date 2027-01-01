import Arche.Lessons.Astra.ClaimsDevCombLozengesTriangleNoOneArranged2.Distribution

/-! Local moments of a tridiagonal matrix, in an arbitrary orthonormal eigenbasis. -/

namespace Arche.Lessons.Astra.ClaimsDevCombLozengesTriangleNoOneArranged2.Spectral

open Filter Finset Real Matrix
open scoped Topology
noncomputable section

variable {N : ℕ}

/-- The rows are the eigenvectors. -/
def ortho (v : Fin N → Fin N → ℝ) : Prop :=
  ∀ i j, ∑ y, v i y * v j y = if i = j then 1 else 0

def eigen (J : Matrix (Fin N) (Fin N) ℝ) (a : Fin N → ℝ)
    (v : Fin N → Fin N → ℝ) : Prop :=
  ∀ k y, ∑ z, J y z * v k z = a k * v k y

/-- Zero extension is only used to make coordinates total, including at a boundary. -/
def coord (v : Fin N → ℝ) (x : ℤ) : ℝ :=
  if h : 0 ≤ x ∧ x.toNat < N then v ⟨x.toNat,h.2⟩ else 0

def share (a : Fin N → ℝ) (v : Fin N → Fin N → ℝ) (x : ℤ) (b : ℝ) : ℝ :=
  ∑ k, if a k ≤ b then coord (v k) x ^ 2 else 0

theorem columns {v : Fin N → Fin N → ℝ} (ho : ortho v) (i j : Fin N) :
    ∑ k, v k i * v k j = if i = j then 1 else 0 := by
  let V : Matrix (Fin N) (Fin N) ℝ := of v
  have h : V * Vᵀ = 1 := by
    ext a b
    simpa only [V, Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply, Matrix.one_apply] using ho a b
  have e := congrArg (fun M : Matrix (Fin N) (Fin N) ℝ => M i j) (mul_eq_one_comm.mp h)
  simpa only [V, Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply, Matrix.one_apply] using e

@[simp] theorem coord_fin (v : Fin N → ℝ) (i : Fin N) : coord v i.val = v i := by
  simp [coord,i.isLt]

theorem coord_at {x : ℤ} (v : Fin N → ℝ) (i : Fin N) (hx : x = i.val) :
    coord v x = v i := hx.symm ▸ coord_fin v i

theorem coordinates {v : Fin N → Fin N → ℝ} (ho : ortho v) {x y : ℤ}
    (hx : 0 ≤ x ∧ x < N) (hy : 0 ≤ y ∧ y < N) :
    ∑ k, coord (v k) x * coord (v k) y = if x=y then 1 else 0 := by
  let i : Fin N := ⟨x.toNat,by omega⟩
  let j : Fin N := ⟨y.toNat,by omega⟩
  have ei : x = i.val := by simp [i,hx.1]
  have ej : y = j.val := by simp [j,hy.1]
  rw [ei,ej]
  simpa only [coord_fin,Int.natCast_inj,Fin.val_inj] using columns ho i j

theorem total {v : Fin N → Fin N → ℝ} (ho : ortho v) {x : ℤ} (hx : 0 ≤ x ∧ x < N) :
    ∑ k, coord (v k) x ^ 2 = 1 := by
  simpa only [sq,ite_true] using coordinates ho hx hx

/-- On a row supported at three adjacent coordinates, compute the matrix action
with a zero extension at either end. -/
theorem step (J : Matrix (Fin N) (Fin N) ℝ) (i : Fin N) (d r l : ℝ)
    (hj : ∀ j, J i j = if i = j then d else if i.val+1 = j.val then r
      else if j.val+1 = i.val then l else 0) (v : Fin N → ℝ) :
    ∑ j, J i j * v j =
      d * v i + r * coord v (i.val + 1) + l * coord v (i.val - 1) := by
  have aux (x : ℤ) (c : ℝ) : ∑ j : Fin N, (if x = j.val then c * v j else 0) =
      c * coord v x := by
    by_cases h : 0 ≤ x ∧ x.toNat < N
    · let j : Fin N := ⟨x.toNat,h.2⟩
      have hj' : x = j.val := by simp [j,h.1]
      rw [hj']
      simp [Fin.val_inj]
    · have he (j : Fin N) : x ≠ j.val := by omega
      simp [he,coord,h]
  rw [← coord_fin v i,← aux,← aux,← aux,← sum_add_distrib,← sum_add_distrib]
  refine sum_congr rfl fun j _ => ?_
  rw [hj]
  simp only [Int.natCast_inj,Fin.val_inj,
    show ((i.val : ℤ)+1 = j.val) ↔ i.val+1 = j.val by omega,
    show ((i.val : ℤ)-1 = j.val) ↔ j.val+1 = i.val by omega]
  split_ifs <;> first | omega | ring1

/-- The angular averages, with an extra cosine for the displacement j. -/
def mode (d h : ℝ) (m : ℕ) (j : ℤ) : ℝ :=
  (∫ θ in (0:ℝ)..π, (d - 2*h*cos θ)^m * cos (j * θ)) / π

theorem mode_zero (d h : ℝ) (j : ℤ) :
    mode d h 0 j = if j = 0 then 1 else 0 := by
  by_cases hj : j = 0
  · simp [mode,hj,pi_ne_zero]
  · simp only [mode,pow_zero,one_mul,ite_eq_right hj]
    rw [intervalIntegral.integral_comp_mul_left cos (Int.cast_ne_zero.mpr hj),
      integral_cos,sin_int_mul_pi,mul_zero,sin_zero,sub_zero,smul_zero,zero_div]

theorem mode_step (d h : ℝ) (m : ℕ) (j : ℤ) :
    mode d h (m+1) j = d * mode d h m j +
      -h * mode d h m (j+1) + -h * mode d h m (j-1) := by
  have he (θ : ℝ) : (d - 2*h*cos θ)^(m+1) * cos (j * θ) =
      d * ((d - 2*h*cos θ)^m * cos (j * θ)) +
      -h * ((d - 2*h*cos θ)^m * cos (((j+1 : ℤ) : ℝ) * θ)) +
      -h * ((d - 2*h*cos θ)^m * cos (((j-1 : ℤ) : ℝ) * θ)) := by
    push_cast
    rw [pow_succ,add_mul,sub_mul (j : ℝ),one_mul,cos_add,cos_sub]
    ring
  unfold mode
  simp_rw [he]
  rw [intervalIntegral.integral_add, intervalIntegral.integral_add,
    intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul]
  · ring
  all_goals exact Continuous.intervalIntegrable (by fun_prop) _ _

variable {I : Type} {L : Filter I} {M : I → ℕ}
    {a : (i : I) → Fin (M i) → ℝ} {v : (i : I) → Fin (M i) → Fin (M i) → ℝ}
    {x : I → ℤ} {d h : ℝ}

def interior (L : Filter I) (M : I → ℕ) (x : I → ℤ) : Prop :=
  ∀ j : ℤ, ∀ᶠ i in L, 0 ≤ x i + j ∧ x i + j < M i

/-- At each fixed displacement the eigenvector recurrence has three coefficients,
converging to d at the centre and -h on either side. -/
def localRows (L : Filter I) (M : I → ℕ) (a : (i : I) → Fin (M i) → ℝ)
    (v : (i : I) → Fin (M i) → Fin (M i) → ℝ) (x : I → ℤ) (d h : ℝ) : Prop :=
  ∀ j : ℤ, ∃ D R S : I → ℝ,
    Tendsto D L (𝓝 d) ∧ Tendsto R L (𝓝 (-h)) ∧ Tendsto S L (𝓝 (-h)) ∧
    ∀ᶠ i in L, ∀ k, a i k * coord (v i k) (x i + j) =
      D i * coord (v i k) (x i + j) + R i * coord (v i k) (x i + (j+1)) +
      S i * coord (v i k) (x i + (j-1))

/-- The extra cosine keeps track of walks ending at displacement j.
One step of the recurrence has the same three terms on both sides. -/
theorem mixed (ho : ∀ᶠ i in L, ortho (v i)) (hx : interior L M x)
    (hc : localRows L M a v x d h) (m : ℕ) (j : ℤ) :
    Tendsto (fun i => ∑ k, (a i k)^m * (coord (v i k) (x i + j) * coord (v i k) (x i)))
      L (𝓝 (mode d h m j)) := by
  induction m generalizing j with
  | zero =>
    rw [mode_zero]
    apply tendsto_const_nhds.congr'
    filter_upwards [ho,hx j,hx 0] with i hi h₁ h₂
    simp only [add_zero] at h₂
    simp only [pow_zero,one_mul,coordinates hi h₁ h₂,add_eq_left]
  | succ m ih =>
    obtain ⟨D,R,S,hd,hr,hs,eq⟩ := hc j
    rw [mode_step]
    apply (((hd.mul (ih j)).add (hr.mul (ih (j+1)))).add (hs.mul (ih (j-1)))).congr'
    filter_upwards [eq] with i he
    simp only [mul_sum,← sum_add_distrib]
    refine sum_congr rfl fun k _ => ?_
    rw [pow_succ]
    linear_combination -(a i k)^m * coord (v i k) (x i) * he k

theorem moments (ho : ∀ᶠ i in L, ortho (v i)) (hx : interior L M x)
    (hc : localRows L M a v x d h) (m : ℕ) :
    Tendsto (fun i => ∑ k, (a i k)^m * (coord (v i k) (x i))^2) L
      (𝓝 ((∫ θ in (0:ℝ)..π, (d - 2*h*cos θ)^m) / π)) := by
  simpa only [mode,add_zero,Int.cast_zero,zero_mul,cos_zero,mul_one,sq] using
    mixed ho hx hc m 0

/-- Local spectral mass below a moving threshold. -/
theorem limit [L.NeBot] (ho : ∀ᶠ i in L, ortho (v i)) (hx : interior L M x)
    (hc : localRows L M a v x d h) (hh : 0 < h)
    (ha : ∃ K : ℝ, ∀ᶠ i in L, ∀ k, |a i k| ≤ K)
    {lev : I → ℝ} {b : ℝ} (hl : Tendsto lev L (𝓝 b)) :
    Tendsto (fun i => share (a i) (v i) (x i) (lev i)) L
      (𝓝 (arccos ((d-b)/(2*h)) / π)) := by
  refine Distribution.cut M a (fun i k => coord (v i k) (x i) ^ 2)
    d h hh lev b hl (.of_forall fun _ _ => sq_nonneg _) ?_ ha (moments ho hx hc)
  filter_upwards [ho,hx 0] with i hi hxi
  exact total hi (by simpa using hxi)

end

end Arche.Lessons.Astra.ClaimsDevCombLozengesTriangleNoOneArranged2.Spectral
