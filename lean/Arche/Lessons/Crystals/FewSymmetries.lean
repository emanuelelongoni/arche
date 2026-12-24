import Arche.Lessons.Crystals.Rotations

/-!
Plane crystallographic groups with one reflection, steps 4 to 6 of the proof of
`grp.crystal.rotations-and-one-reflection`, and the whole statement.
-/

noncomputable section

namespace Arche.Lessons.Crystals.FewSymmetries

open Bieberbach Models PlaneGroups Rotations Module
open Arche.Lessons.Reflections.Crystal (allowed)

local notation "conj" => starRingEnd ℂ

/-! ### Step 4 -/

/-- The action `(x, y) ↦ (x, -y)`. -/
def diag : (ℤ × ℤ) ≃+ (ℤ × ℤ) := (AddEquiv.refl ℤ).prodCongr (AddEquiv.neg ℤ)

/-- The action `(x, y) ↦ (y, x)`. -/
def swap : (ℤ × ℤ) ≃+ (ℤ × ℤ) := AddEquiv.prodComm

lemma diag_apply (v : ℤ × ℤ) : diag v = (v.1, -v.2) := rfl
lemma swap_apply (v : ℤ × ℤ) : swap v = (v.2, v.1) := rfl

/-- The lattice meets a line `ℝ w` in `ℤ r w`, if it meets it at all. -/
lemma line {Γ : Subgroup Motion} (hΓ : IsCrystallographic Γ) {w : ℂ} (hw : ‖w‖ = 1)
    (h : ∃ r : ℝ, r ≠ 0 ∧ (r : ℂ) * w ∈ lattice Γ) :
    ∃ r : ℝ, 0 < r ∧ ∀ s : ℝ, (s : ℂ) * w ∈ lattice Γ ↔ ∃ k : ℤ, s = k * r := by
  let H : AddSubgroup ℝ :=
    { carrier := {s | (s : ℂ) * w ∈ lattice Γ}
      zero_mem' := by
        change ((0 : ℝ) : ℂ) * w ∈ lattice Γ
        rw [Complex.ofReal_zero, zero_mul]; exact zero_mem _
      add_mem' := fun {s t} hs ht => by
        change ((s + t : ℝ) : ℂ) * w ∈ lattice Γ
        rw [Complex.ofReal_add, add_mul]; exact add_mem hs ht
      neg_mem' := fun {s} hs => by
        change ((-s : ℝ) : ℂ) * w ∈ lattice Γ
        rw [Complex.ofReal_neg, neg_mul]; exact neg_mem hs }
  have hpos : ∃ r ∈ H, 0 < r := by
    obtain ⟨r, h0, hr⟩ := h
    rcases lt_or_gt_of_ne h0 with h | h
    · exact ⟨-r, H.neg_mem hr, by linarith⟩
    · exact ⟨r, hr, h⟩
  obtain ⟨r₁, hr₁, h₁⟩ := hpos
  obtain ⟨γ, hγ, ⟨hγ1, r, hr0, hr⟩, hmin⟩ := shortest hΓ
    (fun γ => lin γ = 1 ∧ ∃ r : ℝ, 0 < r ∧ γ 0 = r * w)
    ⟨tr (r₁ * w), hr₁, by simp, r₁, h₁, by simp⟩
  have hrH : r ∈ H := by
    change (r : ℂ) * w ∈ lattice Γ
    rw [← hr, mem_lattice, ← eq_tr hγ1]; exact hγ
  have hleast : IsLeast {s | s ∈ H ∧ 0 < s} r := by
    refine ⟨⟨hrH, hr0⟩, fun s hs => ?_⟩
    have := hmin (tr (s * w)) hs.1 ⟨by simp, s, hs.2, by simp⟩
    rw [hr] at this
    simpa [hw, abs_of_pos hr0, abs_of_pos hs.2] using this
  have hH := AddSubgroup.zmultiples_eq_of_isLeast_mem_and_pos hleast
  refine ⟨r, hr0, fun s => ?_⟩
  change s ∈ H ↔ _
  rw [← hH, AddSubgroup.mem_zmultiples_iff]
  simp [eq_comm]

/-- Since `L` spans the plane, a real linear map that is not `0` is not `0` on `L`. -/
lemma exists_ne {Γ : Subgroup Motion} (hΓ : IsCrystallographic Γ) (B : ℂ →ₗ[ℝ] ℂ) {z : ℂ}
    (hz : B z ≠ 0) : ∃ v ∈ lattice Γ, B v ≠ 0 := by
  by_contra! h
  have hle : Submodule.span ℝ (lattice Γ : Set ℂ) ≤ LinearMap.ker B :=
    Submodule.span_le.2 fun v hv => h v hv
  rw [lattice_span hΓ] at hle
  exact hz (hle Submodule.mem_top)

/-- Step 4: the lattice has a basis `a, b` with `σa = a` and `σb = -b`, or a basis `c, d` that `σ`
exchanges. -/
lemma step4 {Γ : Subgroup Motion} (hΓ : IsCrystallographic Γ) {σ : ℂ ≃ₗᵢ[ℝ] ℂ} (hσ : dt σ = -1)
    (hσP : σ ∈ pointGroup Γ) :
    ∃ p q : ℂ, Function.Injective (lc p q) ∧ (∀ z, z ∈ lattice Γ ↔ ∃ v, lc p q v = z) ∧
      ((∀ v, σ (lc p q v) = lc p q (diag v)) ∨ (∀ v, σ (lc p q v) = lc p q (swap v))) := by
  obtain ⟨c, hc⟩ : ∃ c : Circle, ∀ z, σ z = c * conj z := by
    rcases rot_or_refl σ with ⟨h, -⟩ | ⟨-, h⟩
    · rw [h] at hσ; norm_num at hσ
    · exact h
  -- the fixed line `ℝ u` and the line `ℝ iu`
  obtain ⟨u, hu⟩ : ∃ u : Circle, u * u = c := by
    obtain ⟨t, rfl⟩ := Circle.exp_surjective c
    exact ⟨Circle.exp (t / 2), by rw [← Circle.exp_add, add_halves]⟩
  have huu : (u : ℂ) * conj u = 1 := by
    rw [Complex.mul_conj, Circle.normSq_coe, Complex.ofReal_one]
  have s1 (r : ℝ) : σ (r * u) = r * u := by
    rw [hc, ← hu, map_mul, Complex.conj_ofReal, Circle.coe_mul]
    linear_combination (r : ℂ) * u * huu
  have s2 (r : ℝ) : σ (r * (Complex.I * u)) = -(r * (Complex.I * u)) := by
    rw [hc, ← hu, map_mul, map_mul, Complex.conj_ofReal, Complex.conj_I, Circle.coe_mul]
    linear_combination -(r : ℂ) * Complex.I * u * huu
  have hn1 : ‖(u : ℂ)‖ = 1 := Circle.norm_coe u
  have hn2 : ‖Complex.I * u‖ = 1 := by simp
  have coord (z : ℂ) : ∃ x y : ℝ, z = x * u + y * (Complex.I * u) := by
    refine ⟨(z * conj u).re, (z * conj u).im, ?_⟩
    linear_combination (z * -1) * huu + u * (Complex.re_add_im (z * conj (u : ℂ))).symm
  have hplus (v : ℂ) (hv : v ∈ lattice Γ) {x y : ℝ} (h : v = x * u + y * (Complex.I * u)) :
      ((2 * x : ℝ) : ℂ) * u ∈ lattice Γ ∧ ((2 * y : ℝ) : ℂ) * (Complex.I * u) ∈ lattice Γ := by
    have hv' := pointGroup_maps hσP hv
    have e : σ v = x * u - y * (Complex.I * u) := by rw [h, map_add, s1, s2]; ring
    constructor
    · have := add_mem hv hv'
      rw [e, h] at this
      convert this using 1; push_cast; ring
    · have := sub_mem hv hv'
      rw [e, h] at this
      convert this using 1; push_cast; ring
  -- `L⁺` and `L⁻` are not `0`
  obtain ⟨α, hα0, hα⟩ := line hΓ hn1 (by
    obtain ⟨v, hv, hne⟩ := exists_ne hΓ ((σ.toLinearEquiv : ℂ →ₗ[ℝ] ℂ) + LinearMap.id) (z := u) (by
      change σ u + u ≠ 0
      have := s1 1
      rw [Complex.ofReal_one, one_mul] at this
      rw [this, ← two_mul]; exact mul_ne_zero two_ne_zero (Circle.coe_ne_zero u))
    obtain ⟨x, y, h⟩ := coord v
    refine ⟨2 * x, fun h0 => hne ?_, (hplus v hv h).1⟩
    have hx : x = 0 := by linarith
    change σ v + v = 0
    rw [h, map_add, s1, s2, hx, Complex.ofReal_zero]; ring)
  obtain ⟨β, hβ0, hβ⟩ := line hΓ hn2 (by
    obtain ⟨v, hv, hne⟩ := exists_ne hΓ ((σ.toLinearEquiv : ℂ →ₗ[ℝ] ℂ) - LinearMap.id)
      (z := Complex.I * u) (by
      change σ (Complex.I * u) - Complex.I * u ≠ 0
      have := s2 1
      rw [Complex.ofReal_one, one_mul] at this
      rw [this, ← neg_add', ← two_mul, neg_ne_zero]
      exact mul_ne_zero two_ne_zero (mul_ne_zero Complex.I_ne_zero (Circle.coe_ne_zero u)))
    obtain ⟨x, y, h⟩ := coord v
    refine ⟨2 * y, fun h0 => hne ?_, (hplus v hv h).2⟩
    have hy : y = 0 := by linarith
    change σ v - v = 0
    rw [h, map_add, s1, s2, hy, Complex.ofReal_zero]; ring)
  set a : ℂ := α * u with ha
  set b : ℂ := β * (Complex.I * u) with hb
  have haL : a ∈ lattice Γ := (hα α).2 ⟨1, by simp⟩
  have hbL : b ∈ lattice Γ := (hβ β).2 ⟨1, by simp⟩
  have σa : σ a = a := s1 α
  have σb : σ b = -b := s2 β
  have hD : D a b ≠ 0 := by
    have h1 := Circle.normSq_coe u
    rw [Complex.normSq_apply] at h1
    have : D a b = α * β := by
      simp only [D, ha, hb, Complex.ofReal_re, Complex.ofReal_im, Complex.mul_re,
        Complex.mul_im, Complex.I_re, Complex.I_im]
      linear_combination α * β * h1
    rw [this]; positivity
  -- half of `a` and half of `b` are not in `L`
  have ha2 : ((1 / 2 : ℝ) : ℂ) * a ∉ lattice Γ := by
    rw [ha, ← mul_assoc, ← Complex.ofReal_mul, hα]
    rintro ⟨k, hk⟩
    have : (1 : ℝ) / 2 = k := mul_right_cancel₀ hα0.ne' hk
    have : (1 : ℝ) = (2 * k : ℤ) := by push_cast; linarith
    have : (1 : ℤ) = 2 * k := by exact_mod_cast this
    omega
  have hb2 : ((1 / 2 : ℝ) : ℂ) * b ∉ lattice Γ := by
    rw [hb, ← mul_assoc, ← Complex.ofReal_mul, hβ]
    rintro ⟨k, hk⟩
    have : (1 : ℝ) / 2 = k := mul_right_cancel₀ hβ0.ne' hk
    have : (1 : ℝ) = (2 * k : ℤ) := by push_cast; linarith
    have : (1 : ℤ) = 2 * k := by exact_mod_cast this
    omega
  -- every `v ∈ L` is `(k a + l b)/2`, with `k` and `l` both even or both odd
  have half (v : ℂ) (hv : v ∈ lattice Γ) : ∃ k l : ℤ, 2 * v = k * a + l * b ∧
      ((Even k ∧ Even l) ∨ (Odd k ∧ Odd l)) := by
    obtain ⟨x, y, h⟩ := coord v
    obtain ⟨h1, h2⟩ := hplus v hv h
    obtain ⟨k, hk⟩ := (hα _).1 h1
    obtain ⟨l, hl⟩ := (hβ _).1 h2
    have hkc : 2 * (x : ℂ) = k * α := by exact_mod_cast hk
    have hlc : 2 * (y : ℂ) = l * β := by exact_mod_cast hl
    have e : 2 * v = k * a + l * b := by
      rw [h, ha, hb]; linear_combination (u : ℂ) * hkc + Complex.I * u * hlc
    refine ⟨k, l, e, ?_⟩
    rcases Int.even_or_odd k with hk' | hk' <;> rcases Int.even_or_odd l with hl' | hl'
    · exact Or.inl ⟨hk', hl'⟩
    · exfalso
      obtain ⟨i, rfl⟩ := hk'
      obtain ⟨j, rfl⟩ := hl'
      apply hb2
      have := sub_mem hv (add_mem (zsmul_mem haL i) (zsmul_mem hbL j))
      convert this using 1
      simp only [zsmul_eq_mul]; push_cast at e ⊢; linear_combination -e / 2
    · exfalso
      obtain ⟨i, rfl⟩ := hk'
      obtain ⟨j, rfl⟩ := hl'
      apply ha2
      have := sub_mem hv (add_mem (zsmul_mem haL i) (zsmul_mem hbL j))
      convert this using 1
      simp only [zsmul_eq_mul]; push_cast at e ⊢; linear_combination -e / 2
    · exact Or.inr ⟨hk', hl'⟩
  by_cases hall : ∀ v ∈ lattice Γ, ∃ w, lc a b w = v
  · -- first case: `a, b` is a basis
    refine ⟨a, b, lc_injective hD, fun z => ⟨hall z, ?_⟩, Or.inl fun v => ?_⟩
    · rintro ⟨w, rfl⟩
      simpa [lc_apply] using add_mem (zsmul_mem haL w.1) (zsmul_mem hbL w.2)
    · have e1 : lc a b v = v.1 • a + v.2 • b := by simp [lc_apply]
      rw [e1, map_add, map_zsmul, map_zsmul, σa, σb, diag_apply, lc_apply]
      push_cast; simp
  · -- second case: `c = (a + b)/2` and `d = (a - b)/2`
    push Not at hall
    obtain ⟨v, hv, hne⟩ := hall
    set c' := (a + b) / 2 with hc'
    set d' := (a - b) / 2 with hd'
    have hcL : c' ∈ lattice Γ := by
      obtain ⟨k, l, e, ⟨⟨i, rfl⟩, ⟨j, rfl⟩⟩ | ⟨⟨i, rfl⟩, ⟨j, rfl⟩⟩⟩ := half v hv
      · exact absurd (by rw [lc_apply]; push_cast at e ⊢; linear_combination -e / 2) (hne (i, j))
      · have := sub_mem hv (add_mem (zsmul_mem haL i) (zsmul_mem hbL j))
        convert this using 1
        simp only [zsmul_eq_mul]; push_cast at e ⊢; linear_combination -e / 2
    have hdL : d' ∈ lattice Γ := by
      have := sub_mem hcL hbL
      convert this using 1; rw [hc', hd']; ring
    have hσc : σ c' = d' := by
      have e : c' = (1 / 2 : ℝ) • (a + b) := by rw [Complex.real_smul]; push_cast; ring
      rw [e, map_smul, map_add, σa, σb, Complex.real_smul]; push_cast; ring
    have hσd : σ d' = c' := by
      have e : d' = (1 / 2 : ℝ) • (a - b) := by rw [Complex.real_smul]; push_cast; ring
      rw [e, map_smul, map_sub, σa, σb, Complex.real_smul]; push_cast; ring
    refine ⟨c', d', lc_injective ?_, fun z => ⟨fun hz => ?_, ?_⟩, Or.inr fun v => ?_⟩
    · have : D c' d' = -(D a b) / 2 := by
        have r1 : c'.re = (a.re + b.re) / 2 := by simp [hc']
        have r2 : c'.im = (a.im + b.im) / 2 := by simp [hc']
        have r3 : d'.re = (a.re - b.re) / 2 := by simp [hd']
        have r4 : d'.im = (a.im - b.im) / 2 := by simp [hd']
        rw [D, D, r1, r2, r3, r4]; ring
      rw [this]; exact div_ne_zero (neg_ne_zero.2 hD) two_ne_zero
    · obtain ⟨k, l, e, hkl⟩ := half z hz
      obtain ⟨i, hi⟩ : Even (k + l) := by
        rcases hkl with h | h
        · exact h.1.add h.2
        · exact h.1.add_odd h.2
      refine ⟨(i, k - i), ?_⟩
      have hi' : (l : ℂ) = i + i - k := by
        have : l = i + i - k := by omega
        rw [this]; push_cast; ring
      rw [lc_apply]; push_cast
      rw [hi'] at e
      linear_combination -e / 2
    · rintro ⟨w, rfl⟩
      simpa [lc_apply] using add_mem (zsmul_mem hcL w.1) (zsmul_mem hdL w.2)
    · have e1 : lc c' d' v = v.1 • c' + v.2 • d' := by simp [lc_apply]
      rw [e1, map_add, map_zsmul, map_zsmul, hσc, hσd, swap_apply, lc_apply]
      simp [add_comm]

/-! ### Step 5 -/

/-- If `γ` is replaced by `τ_v γ`, then `e` is replaced by `e + v + σv`. -/
lemma change_square {f : ℤ × ℤ →+ ℂ} {γ : Motion} {θ : (ℤ × ℤ) ≃+ (ℤ × ℤ)}
    (h : ∀ v, lin γ (f v) = f (θ v)) {e : ℤ × ℤ} (he : γ ^ 2 = tr (f e)) (v : ℤ × ℤ) :
    (tr (f v) * γ) ^ 2 = tr (f (e + v + θ v)) := by
  have h1 := conj_tr γ (f v)
  have h2 : (tr (f v) * γ) ^ 2 = tr (f v) * (γ * tr (f v) * γ⁻¹) * γ ^ 2 := by
    simp only [pow_two, mul_assoc, inv_mul_cancel_left]
  rw [h2, h1, he, h]
  ext z
  simp only [AffineIsometryEquiv.coe_mul, Function.comp_apply, tr_apply, map_add]; ring

lemma sq_of_reflection {σ : ℂ ≃ₗᵢ[ℝ] ℂ} (hσ : dt σ = -1) : orderOf σ = 2 := by
  rcases rot_or_refl σ with ⟨h, -⟩ | ⟨-, c, hc⟩
  · rw [h] at hσ; norm_num at hσ
  refine orderOf_eq_prime ?_ ?_
  · ext z
    change σ (σ z) = z
    have := Circle.normSq_coe c
    have hcc : (c : ℂ) * conj c = 1 := by
      rw [Complex.mul_conj, Circle.normSq_coe, Complex.ofReal_one]
    rw [hc, hc, map_mul, Complex.conj_conj]; linear_combination z * hcc
  · rintro rfl
    have : dt (1 : ℂ ≃ₗᵢ[ℝ] ℂ) = 1 := LinearMap.det_id
    rw [this] at hσ; norm_num at hσ

/-- Step 5: there are at most two groups with the first lattice and one with the second. -/
lemma step5 {Γ : Subgroup Motion} (hΓ : IsCrystallographic Γ) {σ : ℂ ≃ₗᵢ[ℝ] ℂ} (hσ : dt σ = -1)
    (hP : pointGroup Γ = Subgroup.zpowers σ) :
    Nonempty (Model Γ (AddEquiv.toMultiplicative diag : MulAut Z2) 2 (.ofAdd 0)) ∨
    Nonempty (Model Γ (AddEquiv.toMultiplicative diag : MulAut Z2) 2 (.ofAdd (1, 0))) ∨
    Nonempty (Model Γ (AddEquiv.toMultiplicative swap : MulAut Z2) 2 (.ofAdd 0)) := by
  have hσP : σ ∈ pointGroup Γ := hP ▸ Subgroup.mem_zpowers _
  have hord := sq_of_reflection hσ
  obtain ⟨p, q, hinj, hL, hact⟩ := step4 hΓ hσ hσP
  obtain ⟨γ, hγ, hγσ⟩ := hσP
  -- `γ²` is the translation by a vector `e` with `σe = e`
  have h2 : lin (γ ^ 2) = 1 := by rw [map_pow, hγσ, ← hord, pow_orderOf_eq_one]
  obtain ⟨e, he⟩ : ∃ e, lc p q e = (γ ^ 2) 0 := by
    rw [← hL, mem_lattice, ← eq_tr h2]; exact Γ.pow_mem hγ 2
  have he' : γ ^ 2 = tr (lc p q e) := by rw [he]; exact eq_tr h2
  have hfix : σ (lc p q e) = lc p q e := by
    have h := conj_tr γ (lc p q e)
    rw [← he', ← pow_succ', pow_succ, mul_inv_cancel_right, he', hγσ] at h
    exact (tr_inj h).symm
  -- the model for `τ_v γ`
  have mk (θ : (ℤ × ℤ) ≃+ (ℤ × ℤ)) (h : ∀ v, σ (lc p q v) = lc p q (θ v)) (v : ℤ × ℤ) :
      Nonempty (Model Γ (AddEquiv.toMultiplicative θ : MulAut Z2) 2 (.ofAdd (e + v + θ v))) := by
    have hl : lin (tr (lc p q v) * γ) = σ := by rw [map_mul, lin_tr, one_mul, hγσ]
    exact ⟨mkModel Γ (lc p q) hinj hL (tr (lc p q v) * γ) (Γ.mul_mem ((hL _).2 ⟨v, rfl⟩) hγ)
      (by rw [hP, hl]) 2 (by rw [hl, hord]) θ (by rw [hl]; exact h) _
      (change_square (by rw [hγσ]; exact h) he' v)⟩
  rcases hact with h | h
  · have h3 : e.2 = 0 := by
      have := congrArg Prod.snd (hinj ((h e).symm.trans hfix))
      rw [diag_apply] at this; simp only at this; omega
    have h4 := mk diag h (-(e.1 / 2), 0)
    have h5 : e + (-(e.1 / 2), 0) + diag (-(e.1 / 2), 0) = (e.1 % 2, 0) := by
      rw [diag_apply]; ext
      · simp only [Prod.fst_add]; omega
      · simp [h3]
    rw [h5] at h4
    rcases Int.emod_two_eq_zero_or_one e.1 with h6 | h6
    · rw [h6] at h4; exact Or.inl h4
    · rw [h6] at h4; exact Or.inr (Or.inl h4)
  · have h3 : e.2 = e.1 := by
      have := congrArg Prod.fst (hinj ((h e).symm.trans hfix))
      rw [swap_apply] at this; simpa using this
    have h4 := mk swap h (-e.1, 0)
    have h5 : e + (-e.1, 0) + swap (-e.1, 0) = 0 := by
      rw [swap_apply]; ext <;> simp [h3]
    rw [h5] at h4
    exact Or.inr (Or.inr h4)

/-! ### Step 6: the three groups -/

/-- The reflection `σ(x, y) = (x, -y)`. -/
def σ₀ : ℂ ≃ₗᵢ[ℝ] ℂ := Complex.conjLIE

/-- pm, generated by `τ_(1,0)`, `τ_(0,1)` and `σ`. -/
def pm : Subgroup Motion := Subgroup.closure {tr 1, tr Complex.I, mot σ₀}

/-- pg, generated by `τ_(0,1)` and `τ_(1/2,0) σ`. -/
def pg : Subgroup Motion := Subgroup.closure {tr Complex.I, tr (1 / 2) * mot σ₀}

/-- cm, generated by `τ_(1/2,1/2)`, `τ_(1/2,-1/2)` and `σ`. -/
def cm : Subgroup Motion := Subgroup.closure
  {tr (1 / 2 + 1 / 2 * Complex.I), tr (1 / 2 - 1 / 2 * Complex.I), mot σ₀}

lemma dt_σ₀ : dt σ₀ = -1 := Complex.det_conjLIE

lemma σ₀_apply (z : ℂ) : σ₀ z = conj z := rfl

lemma mot_sq : mot σ₀ ^ 2 = 1 := by
  rw [mot_pow, ← sq_of_reflection dt_σ₀, pow_orderOf_eq_one, mot_one]

lemma act_diag (v : ℤ × ℤ) : σ₀ (lc 1 Complex.I v) = lc 1 Complex.I (diag v) := by
  rw [σ₀_apply, lc_apply, lc_apply, diag_apply]; simp

lemma act_swap (v : ℤ × ℤ) : σ₀ (lc (1 / 2 + 1 / 2 * Complex.I) (1 / 2 - 1 / 2 * Complex.I) v)
    = lc (1 / 2 + 1 / 2 * Complex.I) (1 / 2 - 1 / 2 * Complex.I) (swap v) := by
  rw [σ₀_apply, lc_apply, lc_apply, swap_apply]
  simp only [map_add, map_mul, map_intCast, map_sub, map_div₀, map_one, map_ofNat, Complex.conj_I]
  ring

/-- What the three groups have in common: a lattice `ℤp + ℤq`, the point group `{1, σ}`, and the
form of an extension with given action and given `e`. -/
lemma facts {p q : ℂ} (hD : D p q ≠ 0) {θ : (ℤ × ℤ) ≃+ (ℤ × ℤ)}
    (h : ∀ v, σ₀ (lc p q v) = lc p q (θ v)) {g : Motion} (hg : lin g = σ₀) {e : ℤ × ℤ}
    (he : g ^ 2 = tr (lc p q e)) {Γ : Subgroup Motion}
    (hΓ : Γ = Grp (lc p q) g θ (by rw [hg]; exact h)) :
    IsCrystallographic Γ ∧ pointGroup Γ = Subgroup.zpowers σ₀ ∧
      (∀ z, z ∈ lattice Γ ↔ ∃ v, lc p q v = z) ∧
      Nonempty (Model Γ (AddEquiv.toMultiplicative θ : MulAut Z2) 2 (.ofAdd e)) := by
  subst hΓ
  have hord : orderOf (lin g) = 2 := by rw [hg]; exact sq_of_reflection dt_σ₀
  have hL := lattice_Grp (h := by rw [hg]; exact h) two_pos hord he
  exact ⟨crystallographic hD two_pos he, by rw [pointGroup_Grp, hg], hL,
    ⟨mkModel _ _ (lc_injective hD) hL g g_mem pointGroup_Grp.le 2 hord θ
      (by rw [hg]; exact h) e he⟩⟩

lemma D_one : D 1 Complex.I ≠ 0 := by simp [D]

lemma D_cm : D (1 / 2 + 1 / 2 * Complex.I) (1 / 2 - 1 / 2 * Complex.I) ≠ 0 := by
  norm_num [D]

lemma facts_pm : IsCrystallographic pm ∧ pointGroup pm = Subgroup.zpowers σ₀ ∧
    (∀ z, z ∈ lattice pm ↔ ∃ v, lc 1 Complex.I v = z) ∧
    Nonempty (Model pm (AddEquiv.toMultiplicative diag : MulAut Z2) 2 (.ofAdd 0)) := by
  have hh : ∀ v, lin (mot σ₀) (lc 1 Complex.I v) = lc 1 Complex.I (diag v) := by
    rw [lin_mot]; exact act_diag
  refine facts D_one act_diag (g := mot σ₀) (lin_mot _) ?_ (le_antisymm ?_ ?_)
  · rw [mot_sq, map_zero]; ext; simp
  · rw [pm, Subgroup.closure_le]
    rintro _ (rfl | rfl | rfl)
    · simpa [lc_apply] using tr_mem (h := hh) (1, 0)
    · simpa [lc_apply] using tr_mem (h := hh) (0, 1)
    · exact g_mem
  · refine Grp_le ?_ ?_ ?_ <;> apply Subgroup.subset_closure <;> simp [lc_apply]

lemma pg_sq : (tr (1 / 2) * mot σ₀) ^ 2 = tr (lc 1 Complex.I (1, 0)) := by
  have h := conj_tr (mot σ₀) (1 / 2)
  have h2 : (tr (1 / 2) * mot σ₀) ^ 2
      = tr (1 / 2) * (mot σ₀ * tr (1 / 2) * (mot σ₀)⁻¹) * mot σ₀ ^ 2 := by
    simp only [pow_two, mul_assoc, inv_mul_cancel_left]
  rw [h2, h, mot_sq, mul_one, lin_mot, σ₀_apply]
  ext z
  simp only [AffineIsometryEquiv.coe_mul, Function.comp_apply, tr_apply, lc_apply, map_div₀,
    map_one, map_ofNat]
  push_cast; ring

lemma facts_pg : IsCrystallographic pg ∧ pointGroup pg = Subgroup.zpowers σ₀ ∧
    (∀ z, z ∈ lattice pg ↔ ∃ v, lc 1 Complex.I v = z) ∧
    Nonempty (Model pg (AddEquiv.toMultiplicative diag : MulAut Z2) 2 (.ofAdd (1, 0))) := by
  have hl : lin (tr (1 / 2) * mot σ₀) = σ₀ := by rw [map_mul, lin_tr, one_mul, lin_mot]
  have hh : ∀ v, lin (tr (1 / 2) * mot σ₀) (lc 1 Complex.I v) = lc 1 Complex.I (diag v) := by
    rw [hl]; exact act_diag
  have hgm : tr (1 / 2) * mot σ₀ ∈ pg := Subgroup.subset_closure (by simp)
  refine facts D_one act_diag hl pg_sq (le_antisymm ?_ ?_)
  · rw [pg, Subgroup.closure_le]
    rintro _ (rfl | rfl)
    · simpa [lc_apply] using tr_mem (h := hh) (0, 1)
    · exact g_mem
  · refine Grp_le ?_ ?_ hgm
    · rw [← pg_sq]; exact pow_mem hgm 2
    · apply Subgroup.subset_closure; simp [lc_apply]

lemma facts_cm : IsCrystallographic cm ∧ pointGroup cm = Subgroup.zpowers σ₀ ∧
    (∀ z, z ∈ lattice cm ↔
      ∃ v, lc (1 / 2 + 1 / 2 * Complex.I) (1 / 2 - 1 / 2 * Complex.I) v = z) ∧
    Nonempty (Model cm (AddEquiv.toMultiplicative swap : MulAut Z2) 2 (.ofAdd 0)) := by
  have hh : ∀ v, lin (mot σ₀) (lc (1 / 2 + 1 / 2 * Complex.I) (1 / 2 - 1 / 2 * Complex.I) v)
      = lc (1 / 2 + 1 / 2 * Complex.I) (1 / 2 - 1 / 2 * Complex.I) (swap v) := by
    rw [lin_mot]; exact act_swap
  refine facts D_cm act_swap (g := mot σ₀) (lin_mot _) ?_ (le_antisymm ?_ ?_)
  · rw [mot_sq, map_zero]; ext; simp
  · rw [cm, Subgroup.closure_le]
    rintro _ (rfl | rfl | rfl)
    · simpa [lc_apply] using tr_mem (h := hh) (1, 0)
    · simpa [lc_apply] using tr_mem (h := hh) (0, 1)
    · exact g_mem
  · refine Grp_le ?_ ?_ ?_ <;> apply Subgroup.subset_closure <;> simp [lc_apply]

/-- `L = L⁺ ⊕ L⁻` for the reflection `σ`. -/
def Splits (Γ : Subgroup Motion) : Prop :=
  ∀ v ∈ lattice Γ, ∃ a ∈ lattice Γ, ∃ b ∈ lattice Γ, v = a + b ∧ σ₀ a = a ∧ σ₀ b = -b

lemma lin_cases {Γ : Subgroup Motion} (hP : pointGroup Γ = Subgroup.zpowers σ₀) {γ : Motion}
    (hγ : γ ∈ Γ) : lin γ = 1 ∨ lin γ = σ₀ := by
  obtain ⟨j, hj⟩ : lin γ ∈ Subgroup.zpowers σ₀ := hP ▸ ⟨γ, hγ, rfl⟩
  change σ₀ ^ j = _ at hj
  have h2 : σ₀ ^ 2 = 1 := by rw [← sq_of_reflection dt_σ₀, pow_orderOf_eq_one]
  rcases Int.even_or_odd' j with ⟨k, rfl | rfl⟩
  · left; rw [← hj, zpow_mul]; norm_cast; rw [h2, one_zpow]
  · right; rw [← hj, zpow_add, zpow_mul]; norm_cast; rw [h2, one_zpow, one_mul, pow_one]

lemma σ₀_ne : σ₀ ≠ 1 := by
  intro h
  have := sq_of_reflection dt_σ₀
  rw [h, orderOf_one] at this; norm_num at this

/-- An isomorphism preserves the lattice and the action of `Γ/L` on it. -/
lemma Splits.transport {Γ Δ : Subgroup Motion} (hΓ : IsCrystallographic Γ)
    (hΔ : IsCrystallographic Δ) (hP : pointGroup Γ = Subgroup.zpowers σ₀)
    (hP' : pointGroup Δ = Subgroup.zpowers σ₀) (φ : Γ ≃* Δ) (h : Splits Γ) : Splits Δ := by
  obtain ⟨-, -, -, -, hiso⟩ := bieberbach.{0, 0} Complex.finrank_real_complex hΓ
  have hT := hiso hΔ φ
  have hT' (x : Γ) : lin (φ x : Motion) = 1 ↔ lin (x : Motion) = 1 := by
    rw [← mem_translations, ← mem_translations, ← hT]
    exact Subgroup.mem_map_iff_mem φ.injective
  obtain ⟨g, hg, hgσ⟩ : σ₀ ∈ pointGroup Γ := hP ▸ Subgroup.mem_zpowers _
  have hφg : lin (φ ⟨g, hg⟩ : Motion) = σ₀ := by
    refine (lin_cases hP' (φ ⟨g, hg⟩).2).resolve_left fun h1 => σ₀_ne ?_
    rw [hT'] at h1; rw [← hgσ]; exact h1
  -- the image of a translation, and the action on it
  have him (a : ℂ) (ha : a ∈ lattice Γ) : ∃ a' ∈ lattice Δ, (φ ⟨tr a, ha⟩ : Motion) = tr a' := by
    have h1 := eq_tr ((hT' ⟨tr a, ha⟩).2 (lin_tr a))
    exact ⟨_, by rw [mem_lattice, ← h1]; exact (φ _).2, h1⟩
  have hconj (a : ℂ) (ha : a ∈ lattice Γ) (a' : ℂ) (h1 : (φ ⟨tr a, ha⟩ : Motion) = tr a')
      (hs : σ₀ a ∈ lattice Γ) : (φ ⟨tr (σ₀ a), hs⟩ : Motion) = tr (σ₀ a') := by
    have : (⟨tr (σ₀ a), hs⟩ : Γ) = ⟨g, hg⟩ * ⟨tr a, ha⟩ * ⟨g, hg⟩⁻¹ := by
      apply Subtype.ext
      change _ = g * tr a * g⁻¹
      rw [conj_tr, hgσ]
    rw [this, map_mul, map_mul, map_inv, Subgroup.coe_mul, Subgroup.coe_mul, Subgroup.coe_inv,
      h1, conj_tr, hφg]
  intro v hv
  obtain ⟨x, hx⟩ := φ.surjective ⟨tr v, hv⟩
  have hx1 : lin (x : Motion) = 1 := by rw [← hT', hx]; exact lin_tr v
  have hx2 : (x : Motion) 0 ∈ lattice Γ := by rw [mem_lattice, ← eq_tr hx1]; exact x.2
  obtain ⟨a, ha, b, hb, hab, hσa, hσb⟩ := h _ hx2
  obtain ⟨a', ha', h1⟩ := him a ha
  obtain ⟨b', hb', h2⟩ := him b hb
  refine ⟨a', ha', b', hb', ?_, ?_, ?_⟩
  · have : x = ⟨tr a, ha⟩ * ⟨tr b, hb⟩ := by
      apply Subtype.ext
      change (x : Motion) = tr a * tr b
      rw [eq_tr hx1, hab]; ext; simp [add_assoc]
    rw [this, map_mul] at hx
    have h3 := congrArg (fun y : Δ => (y : Motion) 0) hx
    simp only [Subgroup.coe_mul, h1, h2] at h3
    simpa using h3.symm
  · have h3 := hconj a ha a' h1 (by rw [hσa]; exact ha)
    simp only [hσa] at h3
    exact (tr_inj (h1.symm.trans h3)).symm
  · have h3 := hconj b hb b' h2 (by rw [hσb]; exact neg_mem hb)
    have h4 : (⟨tr (σ₀ b), by rw [hσb]; exact neg_mem hb⟩ : Γ) = ⟨tr b, hb⟩⁻¹ := by
      rw [eq_inv_iff_mul_eq_one]
      apply Subtype.ext
      change tr (σ₀ b) * tr b = 1
      rw [hσb]; ext; simp
    rw [h4, map_inv, Subgroup.coe_inv, h2] at h3
    have h5 := congrArg (fun γ : Motion => γ 0) h3
    simp only [inv_zero', lin_tr, inv_one, tr_apply, add_zero, LinearIsometryEquiv.coe_one,
      id] at h5
    exact h5.symm

lemma splits_of_square {Γ : Subgroup Motion}
    (hL : ∀ z, z ∈ lattice Γ ↔ ∃ v, lc 1 Complex.I v = z) : Splits Γ := by
  intro z hz
  obtain ⟨v, rfl⟩ := (hL z).1 hz
  refine ⟨lc 1 Complex.I (v.1, 0), (hL _).2 ⟨_, rfl⟩, lc 1 Complex.I (0, v.2),
    (hL _).2 ⟨_, rfl⟩, ?_, ?_, ?_⟩
  · simp [lc_apply]
  · rw [act_diag, diag_apply]; simp
  · rw [act_diag, diag_apply, ← map_neg]; simp

lemma cm_not_splits : ¬Splits cm := by
  intro h
  have hL := facts_cm.2.2.1
  obtain ⟨a, ha, b, -, hab, hσa, hσb⟩ := h _ ((hL _).2 ⟨(1, 0), rfl⟩)
  obtain ⟨v, rfl⟩ := (hL a).1 ha
  -- `a` is real and has the real part `1/2`
  have h1 := lc_im (1 / 2 + 1 / 2 * Complex.I) (1 / 2 - 1 / 2 * Complex.I) v
  have h2 := lc_re (1 / 2 + 1 / 2 * Complex.I) (1 / 2 - 1 / 2 * Complex.I) v
  have h3 := congrArg Complex.im hσa
  have h4 := congrArg Complex.re hσb
  have h5 := congrArg Complex.re hab
  rw [σ₀_apply, Complex.conj_im] at h3
  rw [σ₀_apply, Complex.conj_re, Complex.neg_re] at h4
  rw [Complex.add_re, h2, lc_re] at h5
  have h6 : (lc (1 / 2 + 1 / 2 * Complex.I) (1 / 2 - 1 / 2 * Complex.I) v).im = 0 := by linarith
  rw [h6] at h1
  norm_num at h1 h5
  have h7 : ((2 * v.1 : ℤ) : ℝ) = 1 := by push_cast; linarith
  have h8 : 2 * v.1 = 1 := by exact_mod_cast h7
  omega

/-- pg has no element of finite order except `1`. -/
lemma pg_torsionfree (x : pg) (hx : IsOfFinOrder x) : x = 1 := by
  obtain ⟨-, hP, hL, -⟩ := facts_pg
  -- a power of a translation different from `1` is not `1`
  have trans (y : pg) (hy : IsOfFinOrder y) (h1 : lin (y : Motion) = 1) : y = 1 := by
    obtain ⟨n, hn, h2⟩ := isOfFinOrder_iff_pow_eq_one.1 hy
    have h3 : ((y : Motion)) ^ n = 1 := congrArg Subtype.val h2
    have hpow (c : ℂ) (j : ℕ) : (tr c) ^ j = tr (j * c) := by
      induction j with
      | zero => ext; simp
      | succ j ih => rw [pow_succ, ih]; ext; simp; ring
    rw [eq_tr h1, hpow] at h3
    have h4 := congrArg (fun γ : Motion => γ 0) h3
    simp only [tr_apply, add_zero, AffineIsometryEquiv.coe_one, id, mul_eq_zero,
      Nat.cast_eq_zero, hn.ne', false_or] at h4
    apply Subtype.ext
    rw [eq_tr h1, h4]; ext; simp
  rcases lin_cases hP x.2 with h | h
  · exact trans x hx h
  exfalso
  -- otherwise `x = τ_v γ`, and `x²` is the translation by `v + σv + a`
  set g : Motion := tr (1 / 2) * mot σ₀ with hg
  have hl : lin g = σ₀ := by rw [hg, map_mul, lin_tr, one_mul, lin_mot]
  have hgm : g ∈ pg := Subgroup.subset_closure (by simp [hg])
  have h1 : lin ((x : Motion) * g⁻¹) = 1 := by rw [map_mul, map_inv, h, hl, mul_inv_cancel]
  have h2 := pg.mul_mem x.2 (pg.inv_mem hgm)
  rw [eq_tr h1] at h2
  obtain ⟨v, hv⟩ := (hL _).1 h2
  have h3 : (x : Motion) = tr (lc 1 Complex.I v) * g := by rw [hv, ← eq_tr h1]; group
  have h4 := change_square (f := lc 1 Complex.I) (γ := g) (θ := diag)
    (by rw [hl]; exact act_diag) pg_sq v
  rw [← h3] at h4
  have h5 : x ^ 2 = 1 := trans _ hx.pow (by
    rw [Subgroup.coe_pow, h4, lin_tr])
  have h6 := congrArg (Subtype.val) h5
  rw [Subgroup.coe_pow, h4] at h6
  have h7 : lc 1 Complex.I ((1, 0) + v + diag v) = lc 1 Complex.I 0 := by
    have := congrArg (fun γ : Motion => γ 0) h6
    simpa using this
  have h8 := congrArg Prod.fst (lc_injective D_one h7)
  rw [diag_apply] at h8
  simp only [Prod.fst_add, Prod.fst_zero] at h8
  omega

lemma pm_not_pg : IsEmpty (pm ≃* pg) := by
  refine ⟨fun φ => ?_⟩
  have hs : mot σ₀ ∈ pm := Subgroup.subset_closure (by simp)
  have h1 : (⟨mot σ₀, hs⟩ : pm) ^ 2 = 1 := Subtype.ext mot_sq
  have h2 := pg_torsionfree (φ ⟨mot σ₀, hs⟩)
    (isOfFinOrder_iff_pow_eq_one.2 ⟨2, two_pos, by rw [← map_pow, h1, map_one]⟩)
  rw [map_eq_one_iff φ φ.injective] at h2
  have h3 := congrArg (fun x : pm => lin (x : Motion)) h2
  simp only [lin_mot, Subgroup.coe_one, map_one] at h3
  exact σ₀_ne h3

/-- The order of the point group is determined by the group. -/
lemma card_eq {Γ Δ : Subgroup Motion} (hΓ : IsCrystallographic Γ) (hΔ : IsCrystallographic Δ)
    (φ : Γ ≃* Δ) : Nat.card (pointGroup Γ) = Nat.card (pointGroup Δ) := by
  obtain ⟨-, ⟨-, -, ⟨q⟩⟩, -, -, hiso⟩ := bieberbach.{0, 0} Complex.finrank_real_complex hΓ
  obtain ⟨-, ⟨-, -, ⟨q'⟩⟩, -⟩ := bieberbach.{0, 0} Complex.finrank_real_complex hΔ
  rw [← Nat.card_congr q.toEquiv, ← Nat.card_congr q'.toEquiv]
  exact Nat.card_congr (QuotientGroup.congr _ _ φ (hiso hΔ φ)).toEquiv

/-- grp.crystal.rotations-and-one-reflection.proof. The plane is `ℂ` with its Euclidean metric.
(a) If the point group contains only rotations, it is cyclic of order 1, 2, 3, 4 or 6, and `Γ` is a
semidirect product `ℤ² ⋊ Cₙ`. For each of these `n` there is a group, two groups with the same `n`
are isomorphic, and isomorphic groups have the same `n`.
(b) If the point group is generated by one reflection, `Γ` is isomorphic to pm, pg or cm. No two of
these are isomorphic, they are crystallographic with such a point group, and pg has no element of
finite order except `1`. -/
theorem fewSymmetries :
    ((∀ Γ : Subgroup Motion, IsCrystallographic Γ → (∀ A ∈ pointGroup Γ, dt A = 1) →
        IsCyclic (pointGroup Γ) ∧ allowed (Nat.card (pointGroup Γ)) ∧
        ∃ φ : Multiplicative (ZMod (Nat.card (pointGroup Γ))) →* MulAut (Multiplicative (ℤ × ℤ)),
          Nonempty (Γ ≃* Multiplicative (ℤ × ℤ) ⋊[φ]
            Multiplicative (ZMod (Nat.card (pointGroup Γ))))) ∧
      (∀ n, allowed n → ∃ Γ : Subgroup Motion, IsCrystallographic Γ ∧
        (∀ A ∈ pointGroup Γ, dt A = 1) ∧ Nat.card (pointGroup Γ) = n) ∧
      (∀ Γ Δ : Subgroup Motion, IsCrystallographic Γ → IsCrystallographic Δ →
        (∀ A ∈ pointGroup Γ, dt A = 1) → (∀ A ∈ pointGroup Δ, dt A = 1) →
        (Nonempty (Γ ≃* Δ) ↔ Nat.card (pointGroup Γ) = Nat.card (pointGroup Δ)))) ∧
    ((∀ Γ : Subgroup Motion, IsCrystallographic Γ →
        (∃ σ, dt σ = -1 ∧ pointGroup Γ = Subgroup.zpowers σ) →
        Nonempty (Γ ≃* pm) ∨ Nonempty (Γ ≃* pg) ∨ Nonempty (Γ ≃* cm)) ∧
      (IsEmpty (pm ≃* pg) ∧ IsEmpty (pm ≃* cm) ∧ IsEmpty (pg ≃* cm)) ∧
      (∀ Γ ∈ ({pm, pg, cm} : Set (Subgroup Motion)), IsCrystallographic Γ ∧
        ∃ σ, dt σ = -1 ∧ pointGroup Γ = Subgroup.zpowers σ) ∧
      ∀ x : pg, IsOfFinOrder x → x = 1) := by
  have ne0 {n : ℕ} (hn : allowed n) : n ≠ 0 := by rintro rfl; simp [allowed] at hn
  have card {Γ : Subgroup Motion} {n : ℕ} (hn : allowed n)
      (hP : pointGroup Γ = Subgroup.zpowers (rotation (ζ n))) : Nat.card (pointGroup Γ) = n := by
    rw [hP, Nat.card_zpowers, ζ_order (ne0 hn)]
  refine ⟨⟨fun Γ hΓ hr => ?_, fun n hn => ?_, fun Γ Δ hΓ hΔ hr hr' => ⟨?_, fun h => ?_⟩⟩,
    ⟨fun Γ hΓ => ?_, ⟨pm_not_pg, ⟨fun φ => ?_⟩, ⟨fun φ => ?_⟩⟩, ?_, pg_torsionfree⟩⟩
  · obtain ⟨n, hn, hP⟩ := Rotations.step1 hΓ hr
    obtain ⟨M⟩ := Rotations.step3 hΓ hn hP
    have : NeZero n := ⟨ne0 hn⟩
    rw [card hn hP]
    exact ⟨by rw [hP]; infer_instance, hn, M.semidirect⟩
  · obtain ⟨Γ, hΓ, hP⟩ := exists_group hn
    refine ⟨Γ, hΓ, fun A hA => ?_, card hn hP⟩
    obtain ⟨j, rfl⟩ : A ∈ Subgroup.zpowers (rotation (ζ n)) := hP ▸ hA
    change dt (rotation (ζ n) ^ j) = 1
    rw [← map_zpow]; exact det_rotation _
  · rintro ⟨φ⟩; exact card_eq hΓ hΔ φ
  · obtain ⟨n, hn, hP⟩ := Rotations.step1 hΓ hr
    obtain ⟨n', hn', hP'⟩ := Rotations.step1 hΔ hr'
    rw [card hn hP, card hn' hP'] at h
    subst h
    obtain ⟨M⟩ := Rotations.step3 hΓ hn hP
    obtain ⟨M'⟩ := Rotations.step3 hΔ hn' hP'
    exact ⟨M.iso M'⟩
  · rintro ⟨σ, hσ, hP⟩
    obtain ⟨-, -, -, ⟨M1⟩⟩ := facts_pm
    obtain ⟨-, -, -, ⟨M2⟩⟩ := facts_pg
    obtain ⟨-, -, -, ⟨M3⟩⟩ := facts_cm
    rcases step5 hΓ hσ hP with h | h | h <;> obtain ⟨M⟩ := h
    · exact Or.inl ⟨M.iso M1⟩
    · exact Or.inr (Or.inl ⟨M.iso M2⟩)
    · exact Or.inr (Or.inr ⟨M.iso M3⟩)
  · exact cm_not_splits ((splits_of_square facts_pm.2.2.1).transport facts_pm.1 facts_cm.1
      facts_pm.2.1 facts_cm.2.1 φ)
  · exact cm_not_splits ((splits_of_square facts_pg.2.2.1).transport facts_pg.1 facts_cm.1
      facts_pg.2.1 facts_cm.2.1 φ)
  · rintro Γ (rfl | rfl | rfl)
    · exact ⟨facts_pm.1, σ₀, dt_σ₀, facts_pm.2.1⟩
    · exact ⟨facts_pg.1, σ₀, dt_σ₀, facts_pg.2.1⟩
    · exact ⟨facts_cm.1, σ₀, dt_σ₀, facts_cm.2.1⟩

end Arche.Lessons.Crystals.FewSymmetries
