import Arche.Lessons.Diophantine.SquarePlus

namespace Arche.Lessons.Astra.ClaimsDiophantine1.Mordell

open QuadraticAlgebra Arche.Lessons.Diophantine

theorem twenty_five (x y : ℤ) : y ^ 2 + 2 = x ^ 3 ↔ x = 3 ∧ (y = 5 ∨ y = -5) :=
  SquarePlus.partB x y

/-- The generator θ satisfies θ² = θ - 3, so 2θ - 1 is a square root of -11. -/
abbrev O := QuadraticAlgebra ℤ (-3) 1

private lemma norm4 (z : O) :
    4*z.norm = (2*z.re + z.im)^2 + 11*z.im^2 := by
  rw [norm_def]; ring

private lemma nonneg (z : O) : 0 ≤ z.norm := by
  nlinarith [norm4 z, sq_nonneg (2*z.re + z.im), sq_nonneg z.im]

private lemma zero_of {z : O} (hz : z.norm = 0) : z = 0 := by
  have e := norm4 z
  rw [hz] at e
  have hi : z.im = 0 := by nlinarith [sq_nonneg (2*z.re + z.im)]
  rw [hi] at e
  have hr : z.re = 0 := by nlinarith
  ext <;> simp [hi, hr]

local instance : IsDomain O := by
  have : NoZeroDivisors O := ⟨fun {x y} h => by
    have hm : x.norm * y.norm = 0 := by rw [← map_mul, h, QuadraticAlgebra.norm_zero]
    exact (mul_eq_zero.mp hm).imp zero_of zero_of⟩
  exact NoZeroDivisors.to_isDomain _

/-- Round the row first, then the horizontal coordinate within that row. -/
private lemma divide (z w : O) (hw : w ≠ 0) : ∃ q, (z - w*q).norm < w.norm := by
  have hn : 0 < w.norm := lt_of_le_of_ne (nonneg w) fun e => hw (zero_of e.symm)
  set n := w.norm
  let c := z * star w
  obtain ⟨v,hv⟩ := Factor.nearest c.im hn
  obtain ⟨u,hu⟩ := Factor.nearest (2*c.re + (c.im - n*v)) (by omega : 0 < 2*n)
  let q : O := ⟨u,v⟩
  let r : O := c - (n:O)*q
  have hr : r = (z - w*q)*star w := by
    have e : (n:O) = w * star w := by rw [← algebraMap_norm_eq_mul_star]; rfl
    unfold r c
    rw [e]; ring
  have him : 4*r.im^2 ≤ n^2 := by
    have h := sq_le_sq' (abs_le.mp hv).1 (abs_le.mp hv).2
    simp [r,q]; nlinarith
  have hre : (2*r.re + r.im)^2 ≤ n^2 := by
    have h := sq_le_sq' (abs_le.mp hu).1 (abs_le.mp hu).2
    simp [r,q]; nlinarith
  have h : 16*r.norm ≤ 15*n^2 := by linarith [norm4 r]
  rw [hr, map_mul, QuadraticAlgebra.norm_star] at h
  exact ⟨q, by nlinarith⟩

local instance : IsPrincipalIdealRing O := ⟨fun J => by
  classical
  by_cases h : J = ⊥
  · exact ⟨0, by simp [h]⟩
  obtain ⟨w, hw, hw'⟩ := Submodule.exists_mem_ne_zero_of_ne_bot h
  have ex : ∃ n : ℕ, ∃ v ∈ J, v ≠ 0 ∧ v.norm.toNat = n := ⟨_, w, hw, hw', rfl⟩
  obtain ⟨v, hv, hne, hm⟩ := Nat.find_spec ex
  refine ⟨v, le_antisymm (fun z hz => ?_) (by simpa [Submodule.span_le] using hv)⟩
  obtain ⟨q,hq⟩ := divide z v hne
  have mem : z - v*q ∈ J := J.sub_mem hz (J.mul_mem_right q hv)
  have eq : z - v*q = 0 := by
    by_contra ne
    have := Nat.find_min' ex ⟨_, mem, ne, rfl⟩
    have := nonneg (z - v*q)
    omega
  exact Ideal.mem_span_singleton'.mpr ⟨q, (sub_eq_zero.mp eq).symm⟩⟩

private lemma units (u : Oˣ) : (u:O) = 1 ∨ (u:O) = -1 := by
  let z : O := u
  have hu := Int.isUnit_iff.mp (isUnit_iff_norm_isUnit.mp u.isUnit)
  have he : z.norm = 1 := hu.resolve_right (by change z.norm ≠ -1; linarith [nonneg z])
  have hn := norm4 z
  rw [he] at hn
  have hi : z.im = 0 := by
    by_contra ne
    have : 1 ≤ z.im^2 := by have := sq_pos_of_ne_zero ne; omega
    nlinarith [sq_nonneg (2*z.re+z.im)]
  rw [hi] at hn
  have hr : (z.re-1)*(z.re+1) = 0 := by nlinarith
  change z = 1 ∨ z = -1
  rcases mul_eq_zero.mp hr with l|r
  · left; ext <;> simp [hi]; omega
  · right; ext <;> simp [hi]; omega

private lemma coprime (x y : ℤ) (h : y^2 + 11 = x^3) : IsCoprime (44:ℤ) (x^3) := by
  have odd : Odd x := by
    rcases Int.even_or_odd x with ⟨a,rfl⟩|o
    · rcases Int.even_or_odd y with ⟨b,rfl⟩|⟨b,rfl⟩ <;> ring_nf at h <;> omega
    · exact o
  have h₂ : IsCoprime (2:ℤ) x := by
    obtain ⟨m, hm⟩ := odd
    exact ⟨-m, 1, by rw [hm]; ring⟩
  have h₁₁ : IsCoprime (11:ℤ) x := by
    have hp : Prime (11:ℤ) := by norm_num
    apply hp.irreducible.coprime_iff_not_dvd.mpr
    rintro ⟨a,rfl⟩
    have dy : (11:ℤ) ∣ y^2 := ⟨121*a^3-1, by linear_combination h⟩
    obtain ⟨b,rfl⟩ := hp.dvd_of_dvd_pow dy
    ring_nf at h
    omega
  rw [show (44:ℤ) = 2*2*11 by norm_num]
  exact ((h₂.mul_left h₂).mul_left h₁₁).pow_right

#check exists_associated_pow_of_mul_eq_pow'
