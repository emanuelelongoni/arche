import Mathlib

set_option maxHeartbeats 800000

namespace Trial

open Real

/- Moser spindle: seven points in the Euclidean plane. -/

noncomputable section

def A : ℝ × ℝ := (0, 0)
def B : ℝ × ℝ := (√3 / 2, 1 / 2)
def C : ℝ × ℝ := (√3 / 2, -1 / 2)
def D : ℝ × ℝ := (√3, 0)

def cθ : ℝ := 5 / 6
def sθ : ℝ := √11 / 6

def rot (p : ℝ × ℝ) : ℝ × ℝ := (cθ * p.1 - sθ * p.2, sθ * p.1 + cθ * p.2)
def rotInv (p : ℝ × ℝ) : ℝ × ℝ := (cθ * p.1 + sθ * p.2, -sθ * p.1 + cθ * p.2)

def B'' : ℝ × ℝ := rot B
def C'' : ℝ × ℝ := rot C
def D'' : ℝ × ℝ := rot D

def dsq (p q : ℝ × ℝ) : ℝ := (p.1 - q.1) ^ 2 + (p.2 - q.2) ^ 2
def edist (p q : ℝ × ℝ) : ℝ := √(dsq p q)
def ip (p q : ℝ × ℝ) : ℝ := p.1 * q.1 + p.2 * q.2

lemma sq_sqrt3 : √3 ^ 2 = 3 := sq_sqrt (by positivity)
lemma sq_sqrt11 : √11 ^ 2 = 11 := sq_sqrt (by positivity)
lemma sq_sqrt33 : √33 ^ 2 = 33 := sq_sqrt (by positivity)

lemma sqrt3_mul_sqrt11 : √3 * √11 = √33 := by
  rw [← Real.sqrt_mul (by positivity : (0 : ℝ) ≤ 3)]
  norm_num

lemma sqrt11_mul_sqrt3 : √11 * √3 = √33 := by
  rw [mul_comm, sqrt3_mul_sqrt11]

lemma cθ_sq_add_sθ_sq : cθ ^ 2 + sθ ^ 2 = 1 := by
  simp only [cθ, sθ]
  field_simp [sq_sqrt11]
  norm_num

lemma dsq_nonneg (p q : ℝ × ℝ) : 0 ≤ dsq p q := by
  unfold dsq
  positivity

lemma edist_eq_one_iff (p q : ℝ × ℝ) : edist p q = 1 ↔ dsq p q = 1 := by
  unfold edist
  rw [Real.sqrt_eq_one]

lemma edist_eq_sqrt3_iff (p q : ℝ × ℝ) : edist p q = √3 ↔ dsq p q = 3 := by
  unfold edist
  constructor
  · intro h
    have := congrArg (fun t : ℝ => t ^ 2) h
    rw [sq_sqrt (dsq_nonneg p q), sq_sqrt3] at this
    exact this
  · intro h
    rw [sqrt_eq_iff_eq_sq (dsq_nonneg p q) (by positivity), h, sq_sqrt3]

lemma edist_symm (p q : ℝ × ℝ) : edist p q = edist q p := by
  unfold edist dsq
  congr 1
  ring

lemma dsq_self (p : ℝ × ℝ) : dsq p p = 0 := by simp [dsq]

lemma edist_self (p : ℝ × ℝ) : edist p p = 0 := by simp [edist, dsq_self]

lemma dsq_A (p : ℝ × ℝ) : dsq p A = p.1 ^ 2 + p.2 ^ 2 := by simp [dsq, A]

lemma dsq_symm (p q : ℝ × ℝ) : dsq p q = dsq q p := by simp [dsq]; ring

lemma ip_self (p : ℝ × ℝ) : ip p p = dsq p A := by simp [ip, dsq, A]; ring

lemma dsq_from_ip (p q : ℝ × ℝ) : dsq p q = dsq p A + dsq q A - 2 * ip p q := by
  simp [dsq, ip, A]
  ring

lemma dsq_rot (p q : ℝ × ℝ) : dsq (rot p) (rot q) = dsq p q := by
  have h1 : (rot p).1 - (rot q).1 = cθ * (p.1 - q.1) - sθ * (p.2 - q.2) := by
    simp [rot]; ring
  have h2 : (rot p).2 - (rot q).2 = sθ * (p.1 - q.1) + cθ * (p.2 - q.2) := by
    simp [rot]; ring
  unfold dsq
  rw [h1, h2]
  calc
    (cθ * (p.1 - q.1) - sθ * (p.2 - q.2)) ^ 2 + (sθ * (p.1 - q.1) + cθ * (p.2 - q.2)) ^ 2
        = (cθ ^ 2 + sθ ^ 2) * ((p.1 - q.1) ^ 2 + (p.2 - q.2) ^ 2) := by ring
    _ = (p.1 - q.1) ^ 2 + (p.2 - q.2) ^ 2 := by rw [cθ_sq_add_sθ_sq, one_mul]

lemma edist_rot (p q : ℝ × ℝ) : edist (rot p) (rot q) = edist p q := by
  unfold edist
  rw [dsq_rot]

lemma rot_A : rot A = A := by simp [rot, A]

lemma rotInv_A : rotInv A = A := by simp [rotInv, A]

lemma rot_rotInv (p : ℝ × ℝ) : rot (rotInv p) = p := by
  ext
  · calc (rot (rotInv p)).1
        = cθ * (cθ * p.1 + sθ * p.2) - sθ * (-sθ * p.1 + cθ * p.2) := rfl
      _ = (cθ ^ 2 + sθ ^ 2) * p.1 := by ring
      _ = p.1 := by rw [cθ_sq_add_sθ_sq, one_mul]
  · calc (rot (rotInv p)).2
        = sθ * (cθ * p.1 + sθ * p.2) + cθ * (-sθ * p.1 + cθ * p.2) := rfl
      _ = (cθ ^ 2 + sθ ^ 2) * p.2 := by ring
      _ = p.2 := by rw [cθ_sq_add_sθ_sq, one_mul]

lemma rotInv_rot (p : ℝ × ℝ) : rotInv (rot p) = p := by
  ext
  · calc (rotInv (rot p)).1
        = cθ * (cθ * p.1 - sθ * p.2) + sθ * (sθ * p.1 + cθ * p.2) := rfl
      _ = (cθ ^ 2 + sθ ^ 2) * p.1 := by ring
      _ = p.1 := by rw [cθ_sq_add_sθ_sq, one_mul]
  · calc (rotInv (rot p)).2
        = -sθ * (cθ * p.1 - sθ * p.2) + cθ * (sθ * p.1 + cθ * p.2) := rfl
      _ = (cθ ^ 2 + sθ ^ 2) * p.2 := by ring
      _ = p.2 := by rw [cθ_sq_add_sθ_sq, one_mul]

lemma dsq_rotInv (p q : ℝ × ℝ) : dsq (rotInv p) (rotInv q) = dsq p q := by
  have := dsq_rot (rotInv p) (rotInv q)
  simpa [rot_rotInv] using this.symm

lemma edist_rotInv (p q : ℝ × ℝ) : edist (rotInv p) (rotInv q) = edist p q := by
  unfold edist
  rw [dsq_rotInv]

lemma rotInv_Dpp : rotInv D'' = D := by
  simp [D'', rotInv_rot]

lemma ip_rot_self (p : ℝ × ℝ) : ip p (rot p) = cθ * ip p p := by
  simp only [ip, rot]
  ring

lemma ip_p_rot_q (p q : ℝ × ℝ) :
    ip p (rot q) = cθ * ip p q + sθ * (p.2 * q.1 - p.1 * q.2) := by
  simp only [ip, rot]
  ring

/- First rhombus: two equilateral triangles ABC and BCD. -/

lemma dsq_A_B : dsq A B = 1 := by
  simp [dsq, A, B]
  field_simp [sq_sqrt3]
  norm_num

lemma dsq_A_C : dsq A C = 1 := by
  simp [dsq, A, C]
  field_simp [sq_sqrt3]
  norm_num

lemma dsq_B_C : dsq B C = 1 := by
  unfold dsq B C
  norm_num

lemma dsq_B_D : dsq B D = 1 := by
  unfold dsq B D
  have : √3 / 2 - √3 = -√3 / 2 := by ring
  rw [this]
  field_simp
  rw [sq_sqrt3]
  norm_num

lemma dsq_C_D : dsq C D = 1 := by
  unfold dsq C D
  have : √3 / 2 - √3 = -√3 / 2 := by ring
  rw [this]
  field_simp
  rw [sq_sqrt3]
  norm_num

lemma dsq_A_D : dsq A D = 3 := by
  simp [dsq, A, D]

lemma edist_A_B : edist A B = 1 := (edist_eq_one_iff _ _).mpr dsq_A_B
lemma edist_A_C : edist A C = 1 := (edist_eq_one_iff _ _).mpr dsq_A_C
lemma edist_B_C : edist B C = 1 := (edist_eq_one_iff _ _).mpr dsq_B_C
lemma edist_B_D : edist B D = 1 := (edist_eq_one_iff _ _).mpr dsq_B_D
lemma edist_C_D : edist C D = 1 := (edist_eq_one_iff _ _).mpr dsq_C_D
lemma edist_A_D : edist A D = √3 := (edist_eq_sqrt3_iff _ _).mpr dsq_A_D

lemma sqrt3_ne_one : √3 ≠ 1 := by
  intro h
  have : √3 ^ 2 = (1 : ℝ) ^ 2 := congrArg (fun t : ℝ => t ^ 2) h
  rw [sq_sqrt3] at this
  norm_num at this

lemma edist_A_D_ne_one : edist A D ≠ 1 := by
  rw [edist_A_D]
  exact sqrt3_ne_one

/- Second rhombus by rotation. -/

lemma edist_A_Bpp : edist A B'' = 1 := by
  calc edist A B'' = edist (rot A) (rot B) := by simp [B'', rot_A]
    _ = edist A B := edist_rot A B
    _ = 1 := edist_A_B

lemma edist_A_Cpp : edist A C'' = 1 := by
  calc edist A C'' = edist (rot A) (rot C) := by simp [C'', rot_A]
    _ = edist A C := edist_rot A C
    _ = 1 := edist_A_C

lemma edist_Bpp_Cpp : edist B'' C'' = 1 := by
  calc edist B'' C'' = edist (rot B) (rot C) := rfl
    _ = edist B C := edist_rot B C
    _ = 1 := edist_B_C

lemma edist_Bpp_Dpp : edist B'' D'' = 1 := by
  calc edist B'' D'' = edist (rot B) (rot D) := rfl
    _ = edist B D := edist_rot B D
    _ = 1 := edist_B_D

lemma edist_Cpp_Dpp : edist C'' D'' = 1 := by
  calc edist C'' D'' = edist (rot C) (rot D) := rfl
    _ = edist C D := edist_rot C D
    _ = 1 := edist_C_D

lemma Dpp_coord : D'' = (5 * √3 / 6, √33 / 6) := by
  unfold D'' rot D cθ sθ
  apply Prod.ext
  · ring
  · calc √11 / 6 * √3 + 5 / 6 * 0
        = √11 * √3 / 6 := by ring
      _ = √33 / 6 := by rw [sqrt11_mul_sqrt3]

lemma dsq_A_Dpp : dsq A D'' = 3 := by
  calc dsq A D'' = dsq (rot A) (rot D) := by simp [D'', rot_A]
    _ = dsq A D := dsq_rot A D
    _ = 3 := dsq_A_D

lemma edist_A_Dpp : edist A D'' = √3 := (edist_eq_sqrt3_iff _ _).mpr dsq_A_Dpp

lemma edist_A_Dpp_ne_one : edist A D'' ≠ 1 := by
  rw [edist_A_Dpp]
  exact sqrt3_ne_one

lemma dsq_D_Dpp : dsq D D'' = 1 := by
  have hD := Dpp_coord
  simp only [dsq, D]
  rw [hD]
  have hx : √3 - 5 * √3 / 6 = √3 / 6 := by ring
  rw [hx]
  field_simp [sq_sqrt3, sq_sqrt33]
  norm_num

lemma edist_D_Dpp : edist D D'' = 1 := (edist_eq_one_iff _ _).mpr dsq_D_Dpp

/- Uniqueness: the only points at distance 1 from both A and D are B and C. -/

lemma unique_unit_from_A_D (P : ℝ × ℝ) (hA : edist P A = 1) (hD : edist P D = 1) :
    P = B ∨ P = C := by
  have hA' : P.1 ^ 2 + P.2 ^ 2 = 1 := by
    have := (edist_eq_one_iff P A).mp hA
    simpa [dsq_A] using this
  have hD' : (P.1 - √3) ^ 2 + P.2 ^ 2 = 1 := by
    have := (edist_eq_one_iff P D).mp hD
    simpa [dsq, D] using this
  have hexp : P.1 ^ 2 - 2 * P.1 * √3 + √3 ^ 2 + P.2 ^ 2 = 1 := by
    have : (P.1 - √3) ^ 2 = P.1 ^ 2 - 2 * P.1 * √3 + √3 ^ 2 := by ring
    rwa [this] at hD'
  rw [sq_sqrt3] at hexp
  have hmul : P.1 * √3 = 3 / 2 := by linarith
  have hx : P.1 = √3 / 2 := by
    have hne : (√3 : ℝ) ≠ 0 := by positivity
    calc P.1 = P.1 * √3 / √3 := (mul_div_cancel_right₀ P.1 hne).symm
      _ = (3 / 2) / √3 := by rw [hmul]
      _ = √3 / 2 := by
          field_simp
          rw [sq_sqrt3]
  have hy : P.2 ^ 2 = (1 / 2 : ℝ) ^ 2 := by
    have hsub : (√3 / 2) ^ 2 + P.2 ^ 2 = 1 := by simpa [hx] using hA'
    have hsq : (√3 / 2) ^ 2 = (3 : ℝ) / 4 := by
      rw [div_pow, sq_sqrt3]
      norm_num
    rw [hsq] at hsub
    linarith
  rcases (eq_or_eq_neg_of_sq_eq_sq P.2 (1 / 2 : ℝ) hy) with hy' | hy'
  · left; ext <;> simp [B, hx, hy']
  · right
    ext
    · simp [C, hx]
    · simp [C, hy']
      ring

lemma unique_unit_from_A_Dpp (P : ℝ × ℝ) (hA : edist P A = 1) (hD : edist P D'' = 1) :
    P = B'' ∨ P = C'' := by
  have hA' : edist (rotInv P) A = 1 := by
    calc edist (rotInv P) A = edist (rotInv P) (rotInv A) := by rw [rotInv_A]
      _ = edist P A := edist_rotInv P A
      _ = 1 := hA
  have hD' : edist (rotInv P) D = 1 := by
    calc edist (rotInv P) D = edist (rotInv P) (rotInv D'') := by rw [rotInv_Dpp]
      _ = edist P D'' := edist_rotInv P D''
      _ = 1 := hD
  rcases unique_unit_from_A_D (rotInv P) hA' hD' with h | h
  · left
    calc P = rot (rotInv P) := (rot_rotInv P).symm
      _ = rot B := by rw [h]
      _ = B'' := rfl
  · right
    calc P = rot (rotInv P) := (rot_rotInv P).symm
      _ = rot C := by rw [h]
      _ = C'' := rfl

lemma sqrt33_ne_one : √33 ≠ 1 := by
  intro h
  have : √33 ^ 2 = (1 : ℝ) ^ 2 := congrArg (fun t : ℝ => t ^ 2) h
  rw [sq_sqrt33] at this
  norm_num at this

lemma sqrt33_ne_three : √33 ≠ 3 := by
  intro h
  have : √33 ^ 2 = (3 : ℝ) ^ 2 := congrArg (fun t : ℝ => t ^ 2) h
  rw [sq_sqrt33] at this
  norm_num at this

lemma Bpp_snd : B''.2 = (5 + √33) / 12 := by
  unfold B'' rot B cθ sθ
  calc √11 / 6 * (√3 / 2) + 5 / 6 * (1 / 2)
      = √11 * √3 / 12 + 5 / 12 := by ring
    _ = √33 / 12 + 5 / 12 := by rw [sqrt11_mul_sqrt3]
    _ = (5 + √33) / 12 := by ring

lemma Cpp_snd : C''.2 = (√33 - 5) / 12 := by
  unfold C'' rot C cθ sθ
  calc √11 / 6 * (√3 / 2) + 5 / 6 * (-1 / 2)
      = √11 * √3 / 12 - 5 / 12 := by ring
    _ = √33 / 12 - 5 / 12 := by rw [sqrt11_mul_sqrt3]
    _ = (√33 - 5) / 12 := by ring

lemma B_ne_C : B ≠ C := by
  intro h
  have : (1 / 2 : ℝ) = -1 / 2 := congrArg Prod.snd h
  norm_num at this

lemma B_ne_Bpp : B ≠ B'' := by
  intro h
  have hs : B.2 = B''.2 := congrArg Prod.snd h
  have : (1 / 2 : ℝ) = (5 + √33) / 12 := by
    simpa [B, Bpp_snd] using hs
  have : (6 : ℝ) = 5 + √33 := by
    field_simp at this
    linarith
  have : √33 = 1 := by linarith
  exact sqrt33_ne_one this

lemma B_ne_Cpp : B ≠ C'' := by
  intro h
  have hs : B.2 = C''.2 := congrArg Prod.snd h
  have : (1 / 2 : ℝ) = (√33 - 5) / 12 := by
    simpa [B, Cpp_snd] using hs
  have : (6 : ℝ) = √33 - 5 := by
    field_simp at this
    linarith
  have : √33 = 11 := by linarith
  have hsq : √33 ^ 2 = (11 : ℝ) ^ 2 := by rw [this]
  rw [sq_sqrt33] at hsq
  norm_num at hsq

lemma C_ne_Bpp : C ≠ B'' := by
  intro h
  have hs : C.2 = B''.2 := congrArg Prod.snd h
  have : (-1 / 2 : ℝ) = (5 + √33) / 12 := by
    simpa [C, Bpp_snd] using hs
  have : (-6 : ℝ) = 5 + √33 := by
    field_simp at this
    linarith
  have hneg : √33 = -11 := by linarith
  have hnn : 0 ≤ √33 := Real.sqrt_nonneg _
  linarith

lemma C_ne_Cpp : C ≠ C'' := by
  intro h
  have hs : C.2 = C''.2 := congrArg Prod.snd h
  have : (-1 / 2 : ℝ) = (√33 - 5) / 12 := by
    simpa [C, Cpp_snd] using hs
  have : (-6 : ℝ) = √33 - 5 := by
    field_simp at this
    linarith
  have : √33 = -1 := by linarith
  have hnn : 0 ≤ √33 := Real.sqrt_nonneg _
  linarith

lemma D_ne_unit_Bpp : edist D B'' ≠ 1 := by
  intro h
  have hA : edist B'' A = 1 := by rw [edist_symm]; exact edist_A_Bpp
  have hD : edist B'' D = 1 := by rwa [edist_symm] at h
  rcases unique_unit_from_A_D B'' hA hD with h' | h'
  · exact B_ne_Bpp h'.symm
  · exact C_ne_Bpp h'.symm

lemma D_ne_unit_Cpp : edist D C'' ≠ 1 := by
  intro h
  have hA : edist C'' A = 1 := by rw [edist_symm]; exact edist_A_Cpp
  have hD : edist C'' D = 1 := by rwa [edist_symm] at h
  rcases unique_unit_from_A_D C'' hA hD with h' | h'
  · exact B_ne_Cpp h'.symm
  · exact C_ne_Cpp h'.symm

lemma Dpp_ne_unit_B : edist D'' B ≠ 1 := by
  intro h
  have hA : edist B A = 1 := by rw [edist_symm]; exact edist_A_B
  have h' : edist B D'' = 1 := by rwa [edist_symm] at h
  rcases unique_unit_from_A_Dpp B hA h' with h'' | h''
  · exact B_ne_Bpp h''
  · exact B_ne_Cpp h''

lemma Dpp_ne_unit_C : edist D'' C ≠ 1 := by
  intro h
  have hA : edist C A = 1 := by rw [edist_symm]; exact edist_A_C
  have h' : edist C D'' = 1 := by rwa [edist_symm] at h
  rcases unique_unit_from_A_Dpp C hA h' with h'' | h''
  · exact C_ne_Bpp h''
  · exact C_ne_Cpp h''

/- Mixed pairs among B, C, B'', C'': visual angles from A are θ, 60°-θ or 60°+θ, never 60°. -/

lemma ip_B_C : ip B C = 1 / 2 := by
  simp [ip, B, C]
  field_simp [sq_sqrt3]
  norm_num

lemma ip_B_B : ip B B = 1 := by
  rw [ip_self, dsq_symm]
  exact dsq_A_B

lemma ip_C_C : ip C C = 1 := by
  rw [ip_self, dsq_symm]
  exact dsq_A_C

lemma ip_B_Bpp : ip B B'' = 5 / 6 := by
  simp only [B'']
  rw [ip_rot_self, ip_B_B, cθ]
  ring

lemma ip_C_Cpp : ip C C'' = 5 / 6 := by
  simp only [C'']
  rw [ip_rot_self, ip_C_C, cθ]
  ring

lemma cross_B_C : B.2 * C.1 - B.1 * C.2 = √3 / 2 := by
  simp [B, C]
  field_simp [sq_sqrt3]
  ring

lemma cross_C_B : C.2 * B.1 - C.1 * B.2 = -√3 / 2 := by
  simp [B, C]
  field_simp [sq_sqrt3]
  ring

lemma ip_B_Cpp : ip B C'' = (5 + √33) / 12 := by
  simp only [C'']
  rw [ip_p_rot_q, ip_B_C, cross_B_C, cθ, sθ]
  calc 5 / 6 * (1 / 2) + √11 / 6 * (√3 / 2)
      = 5 / 12 + √11 * √3 / 12 := by ring
    _ = 5 / 12 + √33 / 12 := by rw [sqrt11_mul_sqrt3]
    _ = (5 + √33) / 12 := by ring

lemma ip_C_B : ip C B = 1 / 2 := by
  simp [ip, B, C]
  field_simp [sq_sqrt3]
  norm_num

lemma ip_C_Bpp : ip C B'' = (5 - √33) / 12 := by
  simp only [B'']
  rw [ip_p_rot_q, ip_C_B, cross_C_B, cθ, sθ]
  calc 5 / 6 * (1 / 2) + √11 / 6 * (-√3 / 2)
      = 5 / 12 - √11 * √3 / 12 := by ring
    _ = 5 / 12 - √33 / 12 := by rw [sqrt11_mul_sqrt3]
    _ = (5 - √33) / 12 := by ring

lemma unit_iff_ip_half {p q : ℝ × ℝ} (hp : dsq p A = 1) (hq : dsq q A = 1) :
    dsq p q = 1 ↔ ip p q = 1 / 2 := by
  have : dsq p q = 2 - 2 * ip p q := by
    rw [dsq_from_ip, hp, hq]
    ring
  constructor <;> intro h <;> linarith

lemma five_six_ne_half : (5 / 6 : ℝ) ≠ 1 / 2 := by norm_num

lemma ip_B_Cpp_ne_half : ip B C'' ≠ 1 / 2 := by
  rw [ip_B_Cpp]
  intro h
  have : 5 + √33 = 6 := by
    field_simp at h
    linarith
  exact sqrt33_ne_one (by linarith)

lemma ip_C_Bpp_ne_half : ip C B'' ≠ 1 / 2 := by
  rw [ip_C_Bpp]
  intro h
  have : 5 - √33 = 6 := by
    field_simp at h
    linarith
  have : √33 = -1 := by linarith
  have hnn : 0 ≤ √33 := Real.sqrt_nonneg _
  linarith

lemma dsq_B_A : dsq B A = 1 := (dsq_symm B A).trans dsq_A_B
lemma dsq_C_A : dsq C A = 1 := (dsq_symm C A).trans dsq_A_C
lemma dsq_Bpp_A : dsq B'' A = 1 := by
  rw [dsq_symm]
  exact (edist_eq_one_iff _ _).mp edist_A_Bpp
lemma dsq_Cpp_A : dsq C'' A = 1 := by
  rw [dsq_symm]
  exact (edist_eq_one_iff _ _).mp edist_A_Cpp

lemma edist_B_Bpp_ne_one : edist B B'' ≠ 1 := by
  intro h
  have hdsq := (edist_eq_one_iff B B'').mp h
  have hip := (unit_iff_ip_half dsq_B_A dsq_Bpp_A).mp hdsq
  rw [ip_B_Bpp] at hip
  exact five_six_ne_half hip

lemma edist_C_Cpp_ne_one : edist C C'' ≠ 1 := by
  intro h
  have hdsq := (edist_eq_one_iff C C'').mp h
  have hip := (unit_iff_ip_half dsq_C_A dsq_Cpp_A).mp hdsq
  rw [ip_C_Cpp] at hip
  exact five_six_ne_half hip

lemma edist_B_Cpp_ne_one : edist B C'' ≠ 1 := by
  intro h
  have hdsq := (edist_eq_one_iff B C'').mp h
  have hip := (unit_iff_ip_half dsq_B_A dsq_Cpp_A).mp hdsq
  exact ip_B_Cpp_ne_half hip

lemma edist_C_Bpp_ne_one : edist C B'' ≠ 1 := by
  intro h
  have hdsq := (edist_eq_one_iff C B'').mp h
  have hip := (unit_iff_ip_half dsq_C_A dsq_Bpp_A).mp hdsq
  exact ip_C_Bpp_ne_half hip

lemma edist_B_Dpp_ne_one : edist B D'' ≠ 1 := by
  rw [edist_symm]
  exact Dpp_ne_unit_B

lemma edist_C_Dpp_ne_one : edist C D'' ≠ 1 := by
  rw [edist_symm]
  exact Dpp_ne_unit_C

lemma edist_B_A : edist B A = 1 := by rw [edist_symm]; exact edist_A_B
lemma edist_C_A : edist C A = 1 := by rw [edist_symm]; exact edist_A_C
lemma edist_C_B : edist C B = 1 := by rw [edist_symm]; exact edist_B_C
lemma edist_D_B : edist D B = 1 := by rw [edist_symm]; exact edist_B_D
lemma edist_D_C : edist D C = 1 := by rw [edist_symm]; exact edist_C_D
lemma edist_Dpp_D : edist D'' D = 1 := by rw [edist_symm]; exact edist_D_Dpp
lemma edist_Bpp_A : edist B'' A = 1 := by rw [edist_symm]; exact edist_A_Bpp
lemma edist_Cpp_A : edist C'' A = 1 := by rw [edist_symm]; exact edist_A_Cpp
lemma edist_Cpp_Bpp : edist C'' B'' = 1 := by rw [edist_symm]; exact edist_Bpp_Cpp
lemma edist_Dpp_Bpp : edist D'' B'' = 1 := by rw [edist_symm]; exact edist_Bpp_Dpp
lemma edist_Dpp_Cpp : edist D'' C'' = 1 := by rw [edist_symm]; exact edist_Cpp_Dpp
lemma edist_D_A_ne : edist D A ≠ 1 := by rw [edist_symm]; exact edist_A_D_ne_one
lemma edist_Dpp_A_ne : edist D'' A ≠ 1 := by rw [edist_symm]; exact edist_A_Dpp_ne_one
lemma edist_Bpp_D_ne : edist B'' D ≠ 1 := by rw [edist_symm]; exact D_ne_unit_Bpp
lemma edist_Cpp_D_ne : edist C'' D ≠ 1 := by rw [edist_symm]; exact D_ne_unit_Cpp
lemma edist_Bpp_B_ne : edist B'' B ≠ 1 := by rw [edist_symm]; exact edist_B_Bpp_ne_one
lemma edist_Cpp_C_ne : edist C'' C ≠ 1 := by rw [edist_symm]; exact edist_C_Cpp_ne_one
lemma edist_Cpp_B_ne : edist C'' B ≠ 1 := by rw [edist_symm]; exact edist_B_Cpp_ne_one
lemma edist_Bpp_C_ne : edist B'' C ≠ 1 := by rw [edist_symm]; exact edist_C_Bpp_ne_one

/- The seven labelled vertices of the spindle. -/

inductive Pt | A | B | C | D | Bpp | Cpp | Dpp
  deriving DecidableEq, Fintype

def coord : Pt → ℝ × ℝ
  | .A => A
  | .B => B
  | .C => C
  | .D => D
  | .Bpp => B''
  | .Cpp => C''
  | .Dpp => D''

def G : SimpleGraph Pt :=
  SimpleGraph.fromRel fun p q => edist (coord p) (coord q) = 1

lemma G_adj (v w : Pt) : G.Adj v w ↔ v ≠ w ∧ edist (coord v) (coord w) = 1 := by
  simp only [G, SimpleGraph.fromRel_adj]
  constructor
  · rintro ⟨hne, h | h⟩
    · exact ⟨hne, h⟩
    · exact ⟨hne, (edist_symm _ _).trans h⟩
  · rintro ⟨hne, h⟩
    exact ⟨hne, Or.inl h⟩

def unitEdges : Finset (Sym2 Pt) :=
  {s(.A, .B), s(.A, .C), s(.B, .C), s(.B, .D), s(.C, .D),
   s(.A, .Bpp), s(.A, .Cpp), s(.Bpp, .Cpp), s(.Bpp, .Dpp), s(.Cpp, .Dpp),
   s(.D, .Dpp)}

lemma unitEdges_card : unitEdges.card = 11 := by decide

lemma edist_coord (v w : Pt) :
    edist (coord v) (coord w) = 1 ↔ s(v, w) ∈ unitEdges := by
  cases v <;> cases w <;>
    simp [coord, unitEdges, edist_self,
      edist_A_B, edist_B_A, edist_A_C, edist_C_A, edist_B_C, edist_C_B,
      edist_B_D, edist_D_B, edist_C_D, edist_D_C, edist_D_Dpp, edist_Dpp_D,
      edist_A_Bpp, edist_Bpp_A, edist_A_Cpp, edist_Cpp_A,
      edist_Bpp_Cpp, edist_Cpp_Bpp, edist_Bpp_Dpp, edist_Dpp_Bpp,
      edist_Cpp_Dpp, edist_Dpp_Cpp,
      edist_A_D_ne_one, edist_D_A_ne, edist_A_Dpp_ne_one, edist_Dpp_A_ne,
      D_ne_unit_Bpp, edist_Bpp_D_ne, D_ne_unit_Cpp, edist_Cpp_D_ne,
      Dpp_ne_unit_B, Dpp_ne_unit_C,
      edist_B_Bpp_ne_one, edist_Bpp_B_ne, edist_C_Cpp_ne_one, edist_Cpp_C_ne,
      edist_B_Cpp_ne_one, edist_Cpp_B_ne, edist_C_Bpp_ne_one, edist_Bpp_C_ne,
      edist_B_Dpp_ne_one, edist_C_Dpp_ne_one]

lemma mem_unitEdges_ne {v w : Pt} (h : s(v, w) ∈ unitEdges) : v ≠ w := by
  rintro rfl
  cases v <;> simp [unitEdges] at h

lemma adj_iff (v w : Pt) : G.Adj v w ↔ s(v, w) ∈ unitEdges := by
  rw [G_adj, edist_coord]
  constructor
  · exact And.right
  · intro h
    exact ⟨mem_unitEdges_ne h, h⟩

lemma edgeSet_eq : G.edgeSet = (unitEdges : Set (Sym2 Pt)) := by
  ext e
  induction e using Sym2.inductionOn with
  | _ v w =>
    simp [SimpleGraph.mem_edgeSet, adj_iff]

noncomputable instance : Fintype G.edgeSet :=
  Fintype.ofFinset unitEdges fun e => by
    constructor
    · intro he
      rw [edgeSet_eq]
      exact he
    · intro he
      rw [edgeSet_eq] at he
      exact he

lemma card_unit_pairs : G.edgeFinset.card = 11 := by
  have h : G.edgeFinset = unitEdges := by
    ext e
    rw [SimpleGraph.mem_edgeFinset, edgeSet_eq]
    simp
  rw [h, unitEdges_card]

def spindleColor : Pt → Fin 4
  | .A | .D => 0
  | .B | .Bpp => 1
  | .C | .Cpp => 2
  | .Dpp => 3

lemma spindleColor_valid {v w : Pt} (h : G.Adj v w) : spindleColor v ≠ spindleColor w := by
  have mem := (adj_iff v w).mp h
  simp only [unitEdges, Finset.mem_insert, Finset.mem_singleton] at mem
  rcases mem with h | h | h | h | h | h | h | h | h | h | h
  all_goals
    (rcases (Sym2.eq_iff.mp h) with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [spindleColor])

def spindleColoring : G.Coloring (Fin 4) :=
  SimpleGraph.Coloring.mk spindleColor fun {_ _} => spindleColor_valid

lemma colorable_four : G.Colorable 4 := ⟨spindleColoring⟩

lemma fin3_cover {a b c : Fin 3} (hab : a ≠ b) (hbc : b ≠ c) (hca : c ≠ a) :
    ({a, b, c} : Finset (Fin 3)) = Finset.univ := by
  apply Finset.eq_univ_iff_forall.mpr
  intro x
  fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases x <;> simp_all

lemma adj_A_B : G.Adj .A .B := (adj_iff _ _).mpr (by simp [unitEdges])
lemma adj_A_C : G.Adj .A .C := (adj_iff _ _).mpr (by simp [unitEdges])
lemma adj_B_C : G.Adj .B .C := (adj_iff _ _).mpr (by simp [unitEdges])
lemma adj_B_D : G.Adj .B .D := (adj_iff _ _).mpr (by simp [unitEdges])
lemma adj_C_D : G.Adj .C .D := (adj_iff _ _).mpr (by simp [unitEdges])
lemma adj_A_Bpp : G.Adj .A .Bpp := (adj_iff _ _).mpr (by simp [unitEdges])
lemma adj_A_Cpp : G.Adj .A .Cpp := (adj_iff _ _).mpr (by simp [unitEdges])
lemma adj_Bpp_Cpp : G.Adj .Bpp .Cpp := (adj_iff _ _).mpr (by simp [unitEdges])
lemma adj_Bpp_Dpp : G.Adj .Bpp .Dpp := (adj_iff _ _).mpr (by simp [unitEdges])
lemma adj_Cpp_Dpp : G.Adj .Cpp .Dpp := (adj_iff _ _).mpr (by simp [unitEdges])
lemma adj_D_Dpp : G.Adj .D .Dpp := (adj_iff _ _).mpr (by simp [unitEdges])

lemma not_colorable_three : ¬ G.Colorable 3 := by
  rintro ⟨C⟩
  have hAB := C.valid adj_A_B
  have hBC := C.valid adj_B_C
  have hCA := C.valid adj_A_C.symm
  have hBD := C.valid adj_B_D
  have hCD := C.valid adj_C_D
  have hABpp := C.valid adj_A_Bpp
  have hBppCpp := C.valid adj_Bpp_Cpp
  have hCppA := C.valid adj_A_Cpp.symm
  have hBppDpp := C.valid adj_Bpp_Dpp
  have hCppDpp := C.valid adj_Cpp_Dpp
  have hDDpp := C.valid adj_D_Dpp
  have coverABC := fin3_cover hAB hBC hCA
  have hDA : C .D = C .A := by
    have mem : C .D ∈ ({C .A, C .B, C .C} : Finset (Fin 3)) := by
      rw [coverABC]; exact Finset.mem_univ _
    simp only [Finset.mem_insert, Finset.mem_singleton] at mem
    rcases mem with h | h | h
    · exact h
    · exact (hBD h.symm).elim
    · exact (hCD h.symm).elim
  have coverABppCpp := fin3_cover hABpp hBppCpp hCppA
  have hDppA : C .Dpp = C .A := by
    have mem : C .Dpp ∈ ({C .A, C .Bpp, C .Cpp} : Finset (Fin 3)) := by
      rw [coverABppCpp]; exact Finset.mem_univ _
    simp only [Finset.mem_insert, Finset.mem_singleton] at mem
    rcases mem with h | h | h
    · exact h
    · exact (hBppDpp h.symm).elim
    · exact (hCppDpp h.symm).elim
  exact hDDpp (hDA.trans hDppA.symm)

lemma colors_used (C : G.Coloring (Fin 4)) : (Finset.univ.image C).card = 4 := by
  let α := ↥(Finset.univ.image C)
  let C' : G.Coloring α :=
    SimpleGraph.Coloring.mk (fun v => ⟨C v, Finset.mem_image_of_mem C (Finset.mem_univ v)⟩)
      fun h => by
        intro heq
        exact C.valid h (Subtype.ext_iff.mp heq)
  have hc : G.Colorable (Fintype.card α) := C'.colorable
  have hcard : Fintype.card α = (Finset.univ.image C).card := Fintype.card_coe _
  rw [hcard] at hc
  have hle : (Finset.univ.image C).card ≤ 4 := by
    simpa using (Finset.univ.image C).card_le_univ
  have hn3 : ¬ (Finset.univ.image C).card ≤ 3 := by
    intro h
    exact not_colorable_three (hc.mono h)
  omega

lemma ne_of_snd_ne {p q : ℝ × ℝ} (h : p.2 ≠ q.2) : p ≠ q :=
  fun hp => h (congrArg Prod.snd hp)

lemma ne_of_fst_ne {p q : ℝ × ℝ} (h : p.1 ≠ q.1) : p ≠ q :=
  fun hp => h (congrArg Prod.fst hp)

lemma A_ne_B : A ≠ B := ne_of_snd_ne (by simp [A, B])
lemma A_ne_C : A ≠ C := ne_of_snd_ne (by simp [A, C]; norm_num)
lemma A_ne_D : A ≠ D := ne_of_fst_ne (by simp [A, D]; positivity)
lemma A_ne_Bpp : A ≠ B'' := ne_of_snd_ne <| by
  rw [show A.2 = 0 from rfl, Bpp_snd]
  intro h
  have : (0 : ℝ) = 5 + √33 := by field_simp at h; linarith
  have hnn : 0 ≤ √33 := sqrt_nonneg _
  linarith
lemma A_ne_Cpp : A ≠ C'' := ne_of_snd_ne <| by
  rw [show A.2 = 0 from rfl, Cpp_snd]
  intro h
  have : √33 = 5 := by field_simp at h; linarith
  have : √33 ^ 2 = (5 : ℝ) ^ 2 := by rw [this]
  rw [sq_sqrt33] at this
  norm_num at this
lemma A_ne_Dpp : A ≠ D'' := ne_of_snd_ne <| by
  rw [show A.2 = 0 from rfl, show D''.2 = √33 / 6 from congrArg Prod.snd Dpp_coord]
  intro h
  have hz : √33 = 0 := by field_simp at h; linarith
  have hsq : √33 ^ 2 = (0 : ℝ) ^ 2 := by rw [hz]
  rw [sq_sqrt33] at hsq
  norm_num at hsq
lemma B_ne_D : B ≠ D := ne_of_snd_ne (by simp [B, D])
lemma C_ne_D : C ≠ D := ne_of_snd_ne (by simp [C, D])
lemma B_ne_Dpp : B ≠ D'' := ne_of_snd_ne <| by
  rw [show B.2 = 1 / 2 from rfl, show D''.2 = √33 / 6 from congrArg Prod.snd Dpp_coord]
  intro h
  have : (3 : ℝ) = √33 := by field_simp at h; linarith
  exact sqrt33_ne_three this.symm
lemma C_ne_Dpp : C ≠ D'' := ne_of_snd_ne <| by
  rw [show C.2 = -1 / 2 from rfl, show D''.2 = √33 / 6 from congrArg Prod.snd Dpp_coord]
  intro h
  have : √33 = -3 := by field_simp at h; linarith
  have hnn : 0 ≤ √33 := sqrt_nonneg _
  linarith
lemma D_ne_Bpp : D ≠ B'' := ne_of_snd_ne <| by
  rw [show D.2 = 0 from rfl, Bpp_snd]
  intro h
  have : (0 : ℝ) = 5 + √33 := by field_simp at h; linarith
  have hnn : 0 ≤ √33 := sqrt_nonneg _
  linarith
lemma D_ne_Cpp : D ≠ C'' := ne_of_snd_ne <| by
  rw [show D.2 = 0 from rfl, Cpp_snd]
  intro h
  have : √33 = 5 := by field_simp at h; linarith
  have : √33 ^ 2 = (5 : ℝ) ^ 2 := by rw [this]
  rw [sq_sqrt33] at this
  norm_num at this
lemma D_ne_Dpp : D ≠ D'' := ne_of_snd_ne <| by
  rw [show D.2 = 0 from rfl, show D''.2 = √33 / 6 from congrArg Prod.snd Dpp_coord]
  intro h
  have : √33 = 0 := by field_simp at h; linarith
  have : √33 ^ 2 = (0 : ℝ) ^ 2 := by rw [this]
  rw [sq_sqrt33] at this
  norm_num at this
lemma Bpp_ne_Cpp : B'' ≠ C'' := ne_of_snd_ne <| by
  rw [Bpp_snd, Cpp_snd]
  intro h
  have : (5 : ℝ) + √33 = √33 - 5 := by field_simp at h; linarith
  linarith
lemma Bpp_ne_Dpp : B'' ≠ D'' := ne_of_snd_ne <| by
  rw [Bpp_snd, show D''.2 = √33 / 6 from congrArg Prod.snd Dpp_coord]
  intro h
  have : 5 + √33 = 2 * √33 := by field_simp at h; linarith
  have : √33 = 5 := by linarith
  have hsq : √33 ^ 2 = (5 : ℝ) ^ 2 := by rw [this]
  rw [sq_sqrt33] at hsq
  norm_num at hsq
lemma Cpp_ne_Dpp : C'' ≠ D'' := ne_of_snd_ne <| by
  rw [Cpp_snd, show D''.2 = √33 / 6 from congrArg Prod.snd Dpp_coord]
  intro h
  have : √33 - 5 = 2 * √33 := by field_simp at h; linarith
  have : √33 = -5 := by linarith
  have hnn : 0 ≤ √33 := sqrt_nonneg _
  linarith

lemma coord_injective : Function.Injective coord := by
  intro p q h
  cases p <;> cases q <;> first
    | rfl
    | exact (A_ne_B h).elim
    | exact (A_ne_C h).elim
    | exact (A_ne_D h).elim
    | exact (A_ne_Bpp h).elim
    | exact (A_ne_Cpp h).elim
    | exact (A_ne_Dpp h).elim
    | exact (B_ne_C h).elim
    | exact (B_ne_D h).elim
    | exact (B_ne_Bpp h).elim
    | exact (B_ne_Cpp h).elim
    | exact (B_ne_Dpp h).elim
    | exact (C_ne_D h).elim
    | exact (C_ne_Bpp h).elim
    | exact (C_ne_Cpp h).elim
    | exact (C_ne_Dpp h).elim
    | exact (D_ne_Bpp h).elim
    | exact (D_ne_Cpp h).elim
    | exact (D_ne_Dpp h).elim
    | exact (Bpp_ne_Cpp h).elim
    | exact (Bpp_ne_Dpp h).elim
    | exact (Cpp_ne_Dpp h).elim
    | exact (A_ne_B h.symm).elim
    | exact (A_ne_C h.symm).elim
    | exact (A_ne_D h.symm).elim
    | exact (A_ne_Bpp h.symm).elim
    | exact (A_ne_Cpp h.symm).elim
    | exact (A_ne_Dpp h.symm).elim
    | exact (B_ne_C h.symm).elim
    | exact (B_ne_D h.symm).elim
    | exact (B_ne_Bpp h.symm).elim
    | exact (B_ne_Cpp h.symm).elim
    | exact (B_ne_Dpp h.symm).elim
    | exact (C_ne_D h.symm).elim
    | exact (C_ne_Bpp h.symm).elim
    | exact (C_ne_Cpp h.symm).elim
    | exact (C_ne_Dpp h.symm).elim
    | exact (D_ne_Bpp h.symm).elim
    | exact (D_ne_Cpp h.symm).elim
    | exact (D_ne_Dpp h.symm).elim
    | exact (Bpp_ne_Cpp h.symm).elim
    | exact (Bpp_ne_Dpp h.symm).elim
    | exact (Cpp_ne_Dpp h.symm).elim

theorem main :
    edist A B = 1 ∧ edist A C = 1 ∧ edist B C = 1 ∧ edist B D = 1 ∧ edist C D = 1 ∧
    edist A B'' = 1 ∧ edist A C'' = 1 ∧ edist B'' C'' = 1 ∧ edist B'' D'' = 1 ∧
    edist C'' D'' = 1 ∧ edist D D'' = 1 ∧
    G.edgeFinset.card = 11 ∧
    edist A D = √3 ∧ edist A D'' = √3 ∧
    (∀ P : ℝ × ℝ, edist P A = 1 → edist P D = 1 → P = B ∨ P = C) ∧
    edist D B'' ≠ 1 ∧ edist D C'' ≠ 1 ∧
    edist D'' B ≠ 1 ∧ edist D'' C ≠ 1 ∧
    ¬ G.Colorable 3 ∧
    G.Colorable 4 ∧
    (∃ C : G.Coloring (Fin 4),
      C .A = 0 ∧ C .D = 0 ∧ C .B = 1 ∧ C .Bpp = 1 ∧ C .C = 2 ∧ C .Cpp = 2 ∧ C .Dpp = 3) ∧
    (∀ C : G.Coloring (Fin 4), (Finset.univ.image C).card = 4) ∧
    Function.Injective coord ∧
    edist B B'' ≠ 1 ∧ edist C C'' ≠ 1 ∧ edist B C'' ≠ 1 ∧ edist C B'' ≠ 1 := by
  refine ⟨edist_A_B, edist_A_C, edist_B_C, edist_B_D, edist_C_D,
    edist_A_Bpp, edist_A_Cpp, edist_Bpp_Cpp, edist_Bpp_Dpp, edist_Cpp_Dpp, edist_D_Dpp,
    card_unit_pairs, edist_A_D, edist_A_Dpp, unique_unit_from_A_D,
    D_ne_unit_Bpp, D_ne_unit_Cpp, Dpp_ne_unit_B, Dpp_ne_unit_C,
    not_colorable_three, colorable_four, ?_, colors_used, coord_injective,
    edist_B_Bpp_ne_one, edist_C_Cpp_ne_one, edist_B_Cpp_ne_one, edist_C_Bpp_ne_one⟩
  exact ⟨spindleColoring, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

end
end Trial

