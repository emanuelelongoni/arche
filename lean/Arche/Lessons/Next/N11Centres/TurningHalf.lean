import Arche.Lessons.Crystals.FewSymmetries
import Arche.Lessons.Next.N11Centres.TwoCentres

/-!
The elements of a plane crystallographic group whose linear part has the determinant `1` form a
crystallographic group of index 1 or 2, and it is one of the five groups `ℤ² ⋊ Cₙ`.
-/

noncomputable section

namespace Arche.Lessons.Next.N11Centres.TurningHalf

open Arche.Lessons.Crystals Bieberbach Models PlaneGroups Rotations FewSymmetries
open Arche.Lessons.Reflections.Crystal (allowed)

/-! ### Step 1 -/

lemma dt_mul (A B : ℂ ≃ₗᵢ[ℝ] ℂ) : dt (A * B) = dt A * dt B :=
  LinearMap.det_comp (A.toLinearEquiv : ℂ →ₗ[ℝ] ℂ) (B.toLinearEquiv : ℂ →ₗ[ℝ] ℂ)

lemma dt_one : dt 1 = 1 := LinearMap.det_id

/-- The determinant of the linear part, as a homomorphism. -/
def sgn : Motion →* ℝ where
  toFun γ := dt (lin γ)
  map_one' := by rw [map_one, dt_one]
  map_mul' γ δ := by rw [map_mul, dt_mul]

lemma sgn_cases (γ : Motion) : sgn γ = 1 ∨ sgn γ = -1 :=
  (rot_or_refl (lin γ)).imp And.left And.left

/-- The group `Γ⁺`. -/
def half (Γ : Subgroup Motion) : Subgroup Motion := Γ ⊓ sgn.ker

lemma mem_half {Γ : Subgroup Motion} {γ : Motion} : γ ∈ half Γ ↔ γ ∈ Γ ∧ dt (lin γ) = 1 := Iff.rfl

/-- `Γ⁺` is the kernel of a homomorphism from `Γ` to `{1, -1}`. -/
lemma half_index (Γ : Subgroup Motion) :
    ((half Γ).subgroupOf Γ).Normal ∧
      (((half Γ).subgroupOf Γ).index = 1 ∨ ((half Γ).subgroupOf Γ).index = 2) := by
  let f : Γ →* ℝˣ := (sgn.comp Γ.subtype).toHomUnits
  have hf : (half Γ).subgroupOf Γ = f.ker := by
    ext x
    rw [Subgroup.mem_subgroupOf, mem_half, MonoidHom.mem_ker, Units.ext_iff]
    exact ⟨fun h => h.2, fun h => ⟨x.2, h⟩⟩
  rw [hf]
  refine ⟨inferInstance, ?_⟩
  have hle : f.range ≤ Subgroup.zpowers (-1 : ℝˣ) := by
    rintro _ ⟨x, rfl⟩
    rcases sgn_cases x with h | h
    · have : f x = 1 := Units.ext h
      rw [this]; exact one_mem _
    · have : f x = -1 := Units.ext h
      rw [this]; exact Subgroup.mem_zpowers _
  have h2 : Nat.card (Subgroup.zpowers (-1 : ℝˣ)) = 2 := by
    rw [Nat.card_zpowers]
    refine orderOf_eq_prime (by simp) fun h => ?_
    have := congrArg Units.val h
    norm_num at this
  have hd := Subgroup.card_dvd_of_le hle
  rw [h2] at hd
  rw [Subgroup.index_ker]
  exact (Nat.dvd_prime Nat.prime_two).1 hd

lemma lattice_half (Γ : Subgroup Motion) : lattice (half Γ) = lattice Γ := by
  ext v
  rw [mem_lattice, mem_lattice, mem_half, lin_tr, dt_one]
  exact and_iff_left rfl

/-! ### Step 2 -/

lemma half_crystallographic {Γ : Subgroup Motion} (hΓ : IsCrystallographic Γ) :
    IsCrystallographic (half Γ) := by
  refine ⟨fun r => (hΓ.discrete r).subset fun γ hγ => ⟨hγ.1.1, hγ.2⟩, ?_⟩
  obtain ⟨R, hR⟩ := hΓ.cocompact
  by_cases h : ∀ γ ∈ Γ, sgn γ = 1
  · refine ⟨R, fun x => ?_⟩
    obtain ⟨γ, hγ, hx⟩ := hR x
    exact ⟨γ, ⟨hγ, h γ hγ⟩, hx⟩
  push Not at h
  obtain ⟨g, hg, hg1⟩ := h
  have hg1 := (sgn_cases g).resolve_left hg1
  refine ⟨R + ‖g 0‖, fun x => ?_⟩
  obtain ⟨γ, hγ, hx⟩ := hR x
  rcases sgn_cases γ with h1 | h1
  · exact ⟨γ, ⟨hγ, h1⟩, hx.trans (le_add_of_nonneg_right (norm_nonneg _))⟩
  · have hδ : sgn (γ * g⁻¹) = 1 := by
      have h2 : sgn (γ * g⁻¹) * sgn g = sgn γ := by rw [← map_mul, inv_mul_cancel_right]
      rw [hg1, h1] at h2; linarith
    refine ⟨γ * g⁻¹, ⟨Γ.mul_mem hγ (Γ.inv_mem hg), hδ⟩, ?_⟩
    have h3 : γ 0 = (γ * g⁻¹) (g 0) := by
      change γ 0 = γ (g⁻¹ (g 0))
      rw [show g⁻¹ (g 0) = 0 from g.symm_apply_apply 0]
    have h4 : dist (γ 0) ((γ * g⁻¹) 0) = ‖g 0‖ := by
      rw [h3, AffineIsometryEquiv.dist_map, dist_zero_right]
    calc dist x ((γ * g⁻¹) 0) ≤ dist x (γ 0) + dist (γ 0) ((γ * g⁻¹) 0) := dist_triangle _ _ _
      _ ≤ R + ‖g 0‖ := by rw [h4]; gcongr

/-! ### Step 3 -/

/-- `Cₙ` acts on `ℤ²` as the rotations by the multiples of `2π/n` act on a lattice `ℤp + ℤq` of the
plane: `p` and `q` are linearly independent, and the class of `j` acts as the rotation by `2πj/n`. -/
def ActsByRotations (n : ℕ) (φ : Multiplicative (ZMod n) →* MulAut Z2) : Prop :=
  ∃ p q : ℂ, LinearIndependent ℝ ![p, q] ∧ ∀ (j : ℤ) (v : Z2),
    lc p q (φ (.ofAdd (j : ZMod n)) v).toAdd = (ζ n : ℂ) ^ j * lc p q v.toAdd

lemma D_ne_iff {v w : ℂ} : LinearIndependent ℝ ![v, w] ↔ D v w ≠ 0 := by
  rw [LinearIndependent.pair_iff]
  refine ⟨fun key => TwoCentres.D_ne (LinearIndependent.pair_iff.2 key), ?_⟩
  · intro hD s t h
    have h1 := congrArg Complex.re h
    have h2 := congrArg Complex.im h
    simp at h1 h2
    constructor
    · refine (mul_eq_zero.1 ?_).resolve_right hD
      unfold D; linear_combination w.im * h1 - w.re * h2
    · refine (mul_eq_zero.1 ?_).resolve_right hD
      unfold D; linear_combination v.re * h2 - v.im * h1

/-- A semidirect product with a cyclic group is an extension in the sense of `Model`. -/
def sdModel {N : Type*} [Group N] {n : ℕ} (φ : Multiplicative (ZMod n) →* MulAut N) :
    Model (N ⋊[φ] Multiplicative (ZMod n)) (φ (.ofAdd 1)) n 1 where
  a := SemidirectProduct.inl
  inj := SemidirectProduct.inl_injective
  g := SemidirectProduct.inr (.ofAdd 1)
  conj v := by rw [SemidirectProduct.inl_aut, map_inv]
  pow := by
    rw [← map_pow, ← ofAdd_nsmul, map_one]; simp
  cover x := by
    obtain ⟨j, hj⟩ := ZMod.intCast_surjective x.right.toAdd
    refine ⟨x.left, j, ?_⟩
    rw [← map_zpow, ← ofAdd_zsmul, zsmul_one, hj, ofAdd_toAdd,
      SemidirectProduct.inl_left_mul_inr_right]
  dvd j := by
    rintro ⟨v, hv⟩
    have h := congrArg SemidirectProduct.rightHom hv
    rw [SemidirectProduct.rightHom_inl, ← map_zpow, SemidirectProduct.rightHom_inr,
      ← ofAdd_zsmul, zsmul_one] at h
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd j n).1 (Multiplicative.ofAdd.injective h.symm)

lemma ne0 {n : ℕ} (hn : allowed n) : n ≠ 0 := by rintro rfl; simp [allowed] at hn

lemma ζ_pow {n : ℕ} (hn : n ≠ 0) : rotation (ζ n) ^ n = 1 := by
  rw [← orderOf_dvd_iff_pow_eq_one, ζ_order hn]

/-- The semidirect products of the statement are crystallographic groups with a point group of `n`
rotations. -/
lemma realise {n : ℕ} (hn : allowed n) {φ : Multiplicative (ZMod n) →* MulAut Z2}
    (hφ : ActsByRotations n φ) : ∃ Δ : Subgroup Motion, IsCrystallographic Δ ∧
      (∀ A ∈ pointGroup Δ, dt A = 1) ∧ Nat.card (pointGroup Δ) = n ∧
      Nonempty (Δ ≃* Z2 ⋊[φ] Multiplicative (ZMod n)) := by
  obtain ⟨p, q, hi, h⟩ := hφ
  have hD := D_ne_iff.1 hi
  have hn0 := ne0 hn
  let θ : (ℤ × ℤ) ≃+ (ℤ × ℤ) := AddEquiv.toMultiplicative.symm (φ (.ofAdd 1))
  have hθ : ∀ v, lin (mot (rotation (ζ n))) (lc p q v) = lc p q (θ v) := by
    intro v
    have := h 1 (.ofAdd v)
    rw [Int.cast_one, zpow_one] at this
    rw [lin_mot, rotation_apply]; exact this.symm
  have hpow : mot (rotation (ζ n)) ^ n = tr (lc p q 0) := by
    rw [mot_pow, ζ_pow hn0, mot_one, map_zero]; ext; simp
  have hP : pointGroup (Grp (lc p q) (mot (rotation (ζ n))) θ hθ)
      = Subgroup.zpowers (rotation (ζ n)) := by rw [pointGroup_Grp, lin_mot]
  have hord : orderOf (lin (mot (rotation (ζ n)))) = n := by rw [lin_mot, ζ_order hn0]
  refine ⟨Grp (lc p q) (mot (rotation (ζ n))) θ hθ,
    crystallographic hD (Nat.pos_of_ne_zero hn0) hpow, fun A hA => ?_, ?_, ?_⟩
  · obtain ⟨j, rfl⟩ : A ∈ Subgroup.zpowers (rotation (ζ n)) := hP ▸ hA
    change dt (rotation (ζ n) ^ j) = 1
    rw [← map_zpow]; exact det_rotation _
  · rw [hP, Nat.card_zpowers, ζ_order hn0]
  · have M := mkModel _ (lc p q) (lc_injective hD)
      (lattice_Grp (h := hθ) (Nat.pos_of_ne_zero hn0) hord hpow) _ g_mem
      (by rw [pointGroup_Grp]) n hord θ hθ 0 hpow
    exact ⟨M.iso (sdModel φ)⟩

/-- A basis of the lattice of a crystallographic group is linearly independent over `ℝ`. -/
lemma basis_independent {Γ : Subgroup Motion} (hΓ : IsCrystallographic Γ) {p q : ℂ}
    (hinj : Function.Injective (lc p q)) (hL : ∀ z, z ∈ lattice Γ ↔ ∃ v, lc p q v = z) :
    LinearIndependent ℝ ![p, q] := by
  rw [D_ne_iff]
  intro hD
  have hp : p ≠ 0 := by
    rintro rfl
    have := hinj (a₁ := (1, 0)) (a₂ := 0) (by simp [lc_apply])
    simp at this
  let B : ℂ →ₗ[ℝ] ℂ :=
    { toFun := fun z => (D p z : ℂ)
      map_add' := fun z w => by simp only [D, Complex.add_re, Complex.add_im]; push_cast; ring
      map_smul' := fun r z => by
        simp only [D, Complex.real_smul, Complex.re_ofReal_mul, Complex.im_ofReal_mul,
          RingHom.id_apply]
        push_cast; ring }
  have hB : B (Complex.I * p) ≠ 0 := by
    change ((D p (Complex.I * p) : ℝ) : ℂ) ≠ 0
    rw [Complex.ofReal_ne_zero]
    have : D p (Complex.I * p) = Complex.normSq p := by
      rw [Complex.normSq_apply]; simp [D]
    rw [this]; exact (Complex.normSq_pos.2 hp).ne'
  obtain ⟨v, hv, hne⟩ := exists_ne hΓ B hB
  obtain ⟨w, rfl⟩ := (hL v).1 hv
  apply hne
  change ((D p (lc p q w) : ℝ) : ℂ) = 0
  have : D p (lc p q w) = w.2 * D p q := by
    unfold D; rw [lc_re, lc_im]; ring
  rw [this, hD]; simp

/-- A crystallographic group whose point group consists of rotations is one of the semidirect
products of the statement. -/
lemma classify {Γ : Subgroup Motion} (hΓ : IsCrystallographic Γ)
    (hr : ∀ A ∈ pointGroup Γ, dt A = 1) : ∃ n, allowed n ∧
      ∃ φ : Multiplicative (ZMod n) →* MulAut Z2, ActsByRotations n φ ∧
        Nonempty (Γ ≃* Z2 ⋊[φ] Multiplicative (ZMod n)) := by
  obtain ⟨n, hn, hP⟩ := Rotations.step1 hΓ hr
  have hn0 := ne0 hn
  obtain ⟨p, q, hinj, hL, hact⟩ := Rotations.step2 hΓ hn hP
  obtain ⟨M⟩ := Rotations.step3 hΓ hn hP
  let θ : MulAut Z2 := AddEquiv.toMultiplicative (rotAut n)
  -- the powers of `θ` are the powers of the rotation
  have hpow (j : ℤ) (v : Z2) :
      lc p q ((θ ^ j) v).toAdd = (ζ n : ℂ) ^ j * lc p q v.toAdd := by
    have h1 := conj_zpow (θ := θ) (a := T (lc p q)) (g := mot (rotation (ζ n)))
      (T_conj fun v => by rw [lin_mot]; exact hact v) j v
    rw [T_apply, T_apply, conj_tr, map_zpow, lin_mot, ← map_zpow, rotation_apply] at h1
    rw [← tr_inj h1, Circle.coe_zpow]
  have hθ : θ ^ (n : ℤ) = 1 := by
    ext1 v
    apply Multiplicative.toAdd.injective
    apply hinj
    rw [hpow, ← Circle.coe_zpow]
    have : ζ n ^ (n : ℤ) = 1 := by
      apply rotation_injective
      rw [map_zpow, zpow_natCast, ζ_pow hn0, map_one]
    rw [this, Circle.coe_one, one_mul]; rfl
  let f : ZMod n →+ Additive (MulAut Z2) :=
    ZMod.lift n ⟨zmultiplesHom _ (Additive.ofMul θ), by
      rw [zmultiplesHom_apply, ← ofMul_zpow, hθ]; rfl⟩
  let φ : Multiplicative (ZMod n) →* MulAut Z2 :=
    { toFun := fun x => (f x.toAdd).toMul
      map_one' := by rw [toAdd_one, map_zero]; rfl
      map_mul' := fun x y => by rw [toAdd_mul, map_add]; rfl }
  have hφ (j : ℤ) : φ (.ofAdd (j : ZMod n)) = θ ^ j := by
    change (f (j : ZMod n)).toMul = _
    rw [ZMod.lift_coe]; rfl
  have hφ1 : φ (.ofAdd 1) = θ := by simpa using hφ 1
  refine ⟨n, hn, φ, ⟨p, q, basis_independent hΓ hinj hL, fun j v => by rw [hφ, hpow]⟩, ?_⟩
  have M' := sdModel φ
  rw [hφ1] at M'
  exact ⟨M.iso M'⟩

/-- grp.centres.turning-half.proof. Let `Γ` be a crystallographic group of the plane `ℂ` and
`half Γ` the set `Γ⁺` of its elements whose linear part has the determinant `1`.
(a) `Γ⁺` is a normal subgroup of index 1 or 2 in `Γ`, crystallographic, with the same shifts.
(b) For exactly one `n` in `{1, 2, 3, 4, 6}` the group `Γ⁺` is isomorphic to `ℤ² ⋊ Cₙ`, where `Cₙ`
acts as the rotations by the multiples of `2π/n` act on a lattice that they preserve; and for
this `n` it is isomorphic to `ℤ² ⋊ Cₙ` for every such action, so the five groups are well defined.
So `Γ` is one of these five groups or contains one of them with index 2. -/
theorem turningHalf (Γ : Subgroup Motion) (hΓ : IsCrystallographic Γ) :
    (∀ γ, γ ∈ half Γ ↔ γ ∈ Γ ∧ dt (lin γ) = 1) ∧
    (((half Γ).subgroupOf Γ).Normal ∧
      (((half Γ).subgroupOf Γ).index = 1 ∨ ((half Γ).subgroupOf Γ).index = 2) ∧
      IsCrystallographic (half Γ) ∧ lattice (half Γ) = lattice Γ) ∧
    (∃! n, allowed n ∧ ∃ φ : Multiplicative (ZMod n) →* MulAut Z2, ActsByRotations n φ ∧
      Nonempty (half Γ ≃* Z2 ⋊[φ] Multiplicative (ZMod n))) ∧
    (∀ n, allowed n → (∃ φ : Multiplicative (ZMod n) →* MulAut Z2, ActsByRotations n φ ∧
        Nonempty (half Γ ≃* Z2 ⋊[φ] Multiplicative (ZMod n))) →
      ∀ ψ : Multiplicative (ZMod n) →* MulAut Z2, ActsByRotations n ψ →
        Nonempty (half Γ ≃* Z2 ⋊[ψ] Multiplicative (ZMod n))) ∧
    (half Γ = Γ ∨ ((half Γ).subgroupOf Γ).index = 2) := by
  have hc := half_crystallographic hΓ
  have hr : ∀ A ∈ pointGroup (half Γ), dt A = 1 := by rintro _ ⟨γ, hγ, rfl⟩; exact hγ.2
  obtain ⟨⟨-, -, huniq⟩, -⟩ := fewSymmetries
  -- the number `n` is the order of the point group
  have hcard {n : ℕ} (hn : allowed n) {φ : Multiplicative (ZMod n) →* MulAut Z2}
      (hφ : ActsByRotations n φ) (e : half Γ ≃* Z2 ⋊[φ] Multiplicative (ZMod n)) :
      Nat.card (pointGroup (half Γ)) = n := by
    obtain ⟨Δ, hΔ, hr', hc', ⟨e'⟩⟩ := realise hn hφ
    rw [← hc']
    exact (huniq _ _ hc hΔ hr hr').1 ⟨e.trans e'.symm⟩
  refine ⟨fun γ => mem_half, ⟨(half_index Γ).1, (half_index Γ).2, hc, lattice_half Γ⟩, ?_, ?_, ?_⟩
  · obtain ⟨n, hn, φ, hφ, ⟨e⟩⟩ := classify hc hr
    refine ⟨n, ⟨hn, φ, hφ, ⟨e⟩⟩, ?_⟩
    rintro m ⟨hm, ψ, hψ, ⟨e'⟩⟩
    rw [← hcard hn hφ e, hcard hm hψ e']
  · rintro n hn ⟨φ, hφ, ⟨e⟩⟩ ψ hψ
    obtain ⟨Δ, hΔ, hr', hc', ⟨e'⟩⟩ := realise hn hψ
    obtain ⟨e''⟩ := (huniq _ _ hc hΔ hr hr').2 (by rw [hcard hn hφ e, hc'])
    exact ⟨e''.trans e'⟩
  · refine (half_index Γ).2.imp_left fun h => le_antisymm inf_le_left ?_
    exact Subgroup.subgroupOf_eq_top.1 (Subgroup.index_eq_one.1 h)

end Arche.Lessons.Next.N11Centres.TurningHalf
