import Arche.Lessons.Crystals.Rotations
import Mathlib.LinearAlgebra.FreeModule.Finite.CardQuotient

/-!
The orders of the centres of a plane crystallographic group without reflections:
`grp.centres.count`, following `grp.centres.count.proof` step by step. Crystallographic groups,
lattices and point groups are those of `Arche.Lessons.Crystals`.
-/

noncomputable section

namespace Arche.Lessons.Next.N11Centres.Count

open Arche.Lessons.Crystals Bieberbach PlaneGroups Rotations Module

variable {Γ : Subgroup Motion}

/-! ### Centres, their orders and their orbits -/

/-- A centre of `Γ`: a point that an element of `Γ` other than the identity fixes. -/
abbrev Centre (Γ : Subgroup Motion) : Type := {p : ℂ // ∃ γ ∈ Γ, γ ≠ 1 ∧ γ p = p}

/-- The number of elements of `Γ` that fix `p`. -/
def order (Γ : Subgroup Motion) (p : ℂ) : ℕ := Nat.card {γ : Motion // γ ∈ Γ ∧ γ p = p}

lemma mul_app' (γ δ : Motion) (x : ℂ) : (γ * δ) x = γ (δ x) := rfl

lemma inv_app (γ : Motion) (x : ℂ) : γ⁻¹ (γ x) = x := by
  rw [← mul_app', inv_mul_cancel]; rfl

/-- `Γ` acts on its centres. -/
instance : MulAction Γ (Centre Γ) where
  smul γ p := ⟨(γ : Motion) p.1, by
    obtain ⟨δ, hδ, h1, h2⟩ := p.2
    refine ⟨γ * δ * (γ : Motion)⁻¹, Γ.mul_mem (Γ.mul_mem γ.2 hδ) (Γ.inv_mem γ.2), ?_, ?_⟩
    · simpa using h1
    · rw [mul_app', inv_app, mul_app', h2]⟩
  one_smul _ := rfl
  mul_smul _ _ _ := rfl

lemma smul_val (γ : Γ) (p : Centre Γ) : (γ • p).1 = (γ : Motion) p.1 := rfl

/-- The orbits of centres. -/
abbrev Orbits (Γ : Subgroup Motion) : Type := MulAction.orbitRel.Quotient Γ (Centre Γ)

/-- Conjugation by `γ` carries the stabiliser of `p` to that of `γ p`. -/
lemma order_map {γ : Motion} (hγ : γ ∈ Γ) (p : ℂ) : order Γ (γ p) = order Γ p := by
  symm
  refine Nat.card_congr
    { toFun := fun δ => ⟨γ * δ * γ⁻¹, Γ.mul_mem (Γ.mul_mem hγ δ.2.1) (Γ.inv_mem hγ), by
        rw [mul_app', inv_app, mul_app', δ.2.2]⟩
      invFun := fun δ => ⟨γ⁻¹ * δ * γ, Γ.mul_mem (Γ.mul_mem (Γ.inv_mem hγ) δ.2.1) hγ, by
        rw [mul_app', mul_app', δ.2.2, inv_app]⟩
      left_inv := fun δ => Subtype.ext (by simp [mul_assoc])
      right_inv := fun δ => Subtype.ext (by simp [mul_assoc]) }

/-- The common order of the centres in an orbit. -/
def orbitOrder : Orbits Γ → ℕ :=
  Quotient.lift (fun p : Centre Γ => order Γ p.1) (by
    rintro _ q ⟨γ, rfl⟩
    exact order_map γ.2 q.1)

/-! ### Step 1: each turn has one fixed point -/

lemma solve {A : ℂ ≃ₗᵢ[ℝ] ℂ} (hA : dt A = 1) (h1 : A ≠ 1) (v : ℂ) : ∃! p, p - A p = v := by
  rcases rot_or_refl A with ⟨-, a, rfl⟩ | ⟨h, -⟩
  · have ha : (1 : ℂ) - a ≠ 0 := by
      intro h
      apply h1
      have : a = 1 := Circle.ext (sub_eq_zero.1 h).symm
      rw [this, map_one]
    refine ⟨v / (1 - a), ?_, fun q hq => ?_⟩
    · simp only [rotation_apply]; field_simp
    · simp only [rotation_apply] at hq
      rw [eq_div_iff ha, ← hq]; ring
  · rw [hA] at h; norm_num at h

lemma fix_iff (γ : Motion) (p : ℂ) : γ p = p ↔ p - lin γ p = γ 0 := by
  rw [apply_eq γ p, sub_eq_iff_eq_add, add_comm (γ 0), eq_comm]

/-- An element with a rotation `≠ 1` as its linear part fixes exactly one point. -/
lemma step1 {γ : Motion} (hA : dt (lin γ) = 1) (h1 : lin γ ≠ 1) : ∃! p, γ p = p := by
  simpa only [fix_iff] using solve hA h1 (γ 0)

/-- A shift other than the identity fixes no point. -/
lemma lin_ne_one {γ : Motion} (h1 : γ ≠ 1) {p : ℂ} (hp : γ p = p) : lin γ ≠ 1 := by
  intro h
  rw [fix_iff, h] at hp
  exact h1 (motion_ext (by simpa using h) (by simpa using hp.symm))

/-- An element of the stabiliser of a point is known from its linear part. -/
lemma stab_inj {γ δ : Motion} {p : ℂ} (hγ : γ p = p) (hδ : δ p = p) (h : lin γ = lin δ) :
    γ = δ := by
  rw [fix_iff] at hγ hδ
  exact motion_ext h (by rw [← hγ, ← hδ, h])

/-! ### The action of the point group on the classes modulo the lattice -/

/-- The classes `p + L`. -/
abbrev Cl (Γ : Subgroup Motion) : Type := ℂ ⧸ lattice Γ

lemma mk_eq {p q : ℂ} : (p : Cl Γ) = q ↔ q - p ∈ lattice Γ := by
  rw [QuotientAddGroup.eq, neg_add_eq_sub]

/-- An element of `Γ` with a given linear part. -/
def lift (A : pointGroup Γ) : Motion := A.2.choose

lemma lift_mem (A : pointGroup Γ) : lift A ∈ Γ := A.2.choose_spec.1
lemma lin_lift (A : pointGroup Γ) : lin (lift A) = A := A.2.choose_spec.2

lemma sub_map (γ : Motion) (p q : ℂ) : γ p - γ q = lin γ (p - q) := by
  rw [apply_eq γ p, apply_eq γ q, map_sub]; ring

/-- Two elements of `Γ` with the same linear part differ by a shift in `Γ`. -/
lemma same_lin {γ δ : Motion} (hγ : γ ∈ Γ) (hδ : δ ∈ Γ) (h : lin γ = lin δ) (p : ℂ) :
    ((γ p : ℂ) : Cl Γ) = (δ p : ℂ) := by
  have h2 : δ * γ⁻¹ = tr ((δ * γ⁻¹) 0) := eq_tr (by simp [h])
  have h3 : δ p = (δ * γ⁻¹) 0 + γ p := by
    rw [← tr_apply, ← h2, mul_app', inv_app]
  rw [mk_eq, h3, add_sub_cancel_right, mem_lattice, ← h2]
  exact Γ.mul_mem hδ (Γ.inv_mem hγ)

/-- `P` acts on the classes: `A` sends `p + L` to `γ p + L`, where `γ` has the linear part `A`. -/
instance : MulAction (pointGroup Γ) (Cl Γ) where
  smul A := Quotient.lift (fun p : ℂ => ((lift A p : ℂ) : Cl Γ)) (by
    intro p q h
    have h : q - p ∈ lattice Γ := mk_eq.1 (Quotient.sound h)
    change ((lift A p : ℂ) : Cl Γ) = (lift A q : ℂ)
    rw [mk_eq, sub_map, lin_lift]
    exact pointGroup_maps A.2 h)
  one_smul x := by
    induction x using QuotientAddGroup.induction_on with | H p => ?_
    exact same_lin (lift_mem 1) Γ.one_mem (by rw [lin_lift]; simp) p
  mul_smul A B x := by
    induction x using QuotientAddGroup.induction_on with | H p => ?_
    exact same_lin (lift_mem (A * B)) (Γ.mul_mem (lift_mem A) (lift_mem B))
      (by rw [map_mul, lin_lift, lin_lift, lin_lift]; rfl) p

lemma smul_mk (A : pointGroup Γ) {γ : Motion} (hγ : γ ∈ Γ) (h : lin γ = A) (p : ℂ) :
    A • (p : Cl Γ) = (γ p : ℂ) := same_lin (lift_mem A) hγ (by rw [lin_lift, h]) p

/-- `A` fixes the class of `p` exactly if an element with the linear part `A` fixes `p`. -/
lemma fixes_iff (A : pointGroup Γ) (p : ℂ) :
    A • (p : Cl Γ) = p ↔ ∃ γ ∈ Γ, lin γ = A ∧ γ p = p := by
  constructor
  · intro h
    rw [smul_mk A (lift_mem A) (lin_lift A), mk_eq, mem_lattice] at h
    refine ⟨_, Γ.mul_mem h (lift_mem A), by rw [map_mul, lin_tr, one_mul, lin_lift], ?_⟩
    rw [mul_app', tr_apply, sub_add_cancel]
  · rintro ⟨γ, hγ, h, hp⟩
    rw [smul_mk A hγ h, hp]

/-- The stabiliser of `p + L` in `P` is the image of the stabiliser of `p`. -/
lemma card_stab (p : ℂ) :
    Nat.card (MulAction.stabilizer (pointGroup Γ) (p : Cl Γ)) = order Γ p := by
  symm
  refine Nat.card_congr (Equiv.ofBijective
    (fun γ => ⟨⟨lin γ.1, γ.1, γ.2.1, rfl⟩, (fixes_iff _ p).2 ⟨γ.1, γ.2.1, rfl, γ.2.2⟩⟩) ⟨?_, ?_⟩)
  · intro γ δ h
    exact Subtype.ext (stab_inj γ.2.2 δ.2.2 (congrArg (fun x => (x.1.1)) h))
  · rintro ⟨A, hA⟩
    obtain ⟨γ, hγ, h, hp⟩ := (fixes_iff A p).1 hA
    exact ⟨⟨γ, hγ, hp⟩, Subtype.ext (Subtype.ext h)⟩

/-! ### Step 2: the fixed points modulo the lattice for one linear part -/

/-- The trace of a linear part. -/
def trace (A : ℂ ≃ₗᵢ[ℝ] ℂ) : ℝ := LinearMap.trace ℝ ℂ (A.toLinearEquiv : ℂ →ₗ[ℝ] ℂ)

/-- The trace of a rotation other than the identity is less than `2`. -/
lemma trace_lt {A : ℂ ≃ₗᵢ[ℝ] ℂ} (hA : dt A = 1) (h1 : A ≠ 1) : trace A < 2 := by
  rcases rot_or_refl A with ⟨-, a, rfl⟩ | ⟨h, -⟩
  · have e : trace (rotation a) = 2 * (a : ℂ).re := by
      rw [trace, LinearMap.trace_eq_matrix_trace ℝ Complex.basisOneI, Matrix.trace_fin_two]
      simp [LinearMap.toMatrix_apply]; ring
    have hn : (a : ℂ).re * (a : ℂ).re + (a : ℂ).im * (a : ℂ).im = 1 := by
      rw [← Complex.normSq_apply, Circle.normSq_coe]
    rw [e]
    by_contra h
    push Not at h
    have hr : (a : ℂ).re = 1 := by nlinarith [mul_self_nonneg (a : ℂ).im]
    have hi : (a : ℂ).im = 0 := by
      rw [hr] at hn; exact mul_self_eq_zero.1 (by linarith)
    apply h1
    rw [show a = 1 from Circle.ext (Complex.ext (by simpa using hr) (by simpa using hi)), map_one]
  · rw [hA] at h; norm_num at h

/-- The map `1 - A` of the lattice. -/
def oneSub (A : pointGroup Γ) : Module.End ℤ (latticeZ Γ) := 1 - act Γ A

lemma oneSub_val (A : pointGroup Γ) (b : latticeZ Γ) :
    (oneSub A b : ℂ) = b - (A : ℂ ≃ₗᵢ[ℝ] ℂ) b := rfl

/-- `1 - A` is an integer matrix in a basis of `L`, and its determinant is `2 - tr A`. -/
lemma det_oneSub (hΓ : IsCrystallographic Γ) (A : pointGroup Γ)
    (hA : dt (A : ℂ ≃ₗᵢ[ℝ] ℂ) = 1) : ((LinearMap.det (oneSub A) : ℤ) : ℝ) = 2 - trace A := by
  obtain ⟨b, b', hb⟩ := Bieberbach.step3 hΓ Complex.finrank_real_complex
  let M : Matrix (Fin 2) (Fin 2) ℤ := LinearMap.toMatrix b' b' (act Γ A)
  let f : ℂ →ₗ[ℝ] ℂ := ((A : ℂ ≃ₗᵢ[ℝ] ℂ).toLinearEquiv : ℂ →ₗ[ℝ] ℂ)
  have hM : LinearMap.toMatrix b b f = M.map (Int.cast : ℤ → ℝ) := by
    ext i j
    have h := congrArg Subtype.val (b'.sum_repr (act Γ A (b' j)))
    rw [Submodule.coe_sum] at h
    have h2 : f (b j) = ∑ i, (M i j : ℝ) • b i := by
      rw [← hb j]
      refine h.symm.trans (Finset.sum_congr rfl fun i _ => ?_)
      rw [← hb i]
      simp [M, LinearMap.toMatrix_apply]
    rw [LinearMap.toMatrix_apply, h2, b.repr_sum_self]; rfl
  have hd : (M.map (Int.cast : ℤ → ℝ)).det = 1 := by
    rw [← hM, LinearMap.det_toMatrix]; exact hA
  have ht : trace A = (M.map (Int.cast : ℤ → ℝ)).trace := by
    rw [← hM]; exact LinearMap.trace_eq_matrix_trace ℝ b f
  have e : LinearMap.det (oneSub A) = (1 - M).det := by
    rw [← LinearMap.det_toMatrix b', oneSub, map_sub, LinearMap.toMatrix_one]
  rw [e, ht]
  rw [Matrix.det_fin_two] at hd ⊢
  rw [Matrix.trace_fin_two]
  simp only [Matrix.map_apply] at hd ⊢
  simp only [Matrix.sub_apply, Matrix.one_apply_eq, ne_eq, zero_ne_one, not_false_eq_true,
    Matrix.one_apply_ne, one_ne_zero]
  push_cast
  linear_combination hd

/-- The classes of the fixed points of the elements with the linear part `A` correspond to the
cosets of `(1 - A) L` in `L`. -/
lemma card_fixed (A : pointGroup Γ) (hA : dt (A : ℂ ≃ₗᵢ[ℝ] ℂ) = 1) (h1 : A ≠ 1) :
    Nat.card (MulAction.fixedBy (Cl Γ) A) = Nat.card (latticeZ Γ ⧸ LinearMap.range (oneSub A)) := by
  have h1' : (A : ℂ ≃ₗᵢ[ℝ] ℂ) ≠ 1 := fun h => h1 (Subtype.ext h)
  choose s hs hu using solve hA h1'
  -- `s v` is `(1 - A)⁻¹ v`, and `s (a + b)` is the fixed point of `(A, a + b)`
  let a : ℂ := lift A 0
  have hfix (b : latticeZ Γ) : A • ((s (a + b) : ℂ) : Cl Γ) = (s (a + b) : ℂ) := by
    refine (fixes_iff A _).2 ⟨tr (b : ℂ) * lift A, Γ.mul_mem b.2 (lift_mem A), ?_, ?_⟩
    · rw [map_mul, lin_tr, one_mul, lin_lift]
    · rw [fix_iff, map_mul, lin_tr, one_mul, lin_lift, mul_app', tr_apply, add_comm]
      exact hs _
  have hrel (b b' : latticeZ Γ) : ((s (a + b) : ℂ) : Cl Γ) = (s (a + b') : ℂ) ↔
      b' - b ∈ LinearMap.range (oneSub A) := by
    have e : s (a + b') - s (a + b) - (A : ℂ ≃ₗᵢ[ℝ] ℂ) (s (a + b') - s (a + b)) = b' - b := by
      rw [map_sub]; linear_combination hs (a + b') - hs (a + b)
    rw [mk_eq]
    constructor
    · intro h; exact ⟨⟨_, h⟩, Subtype.ext e⟩
    · rintro ⟨c, hc⟩
      have hc : (c : ℂ) - (A : ℂ ≃ₗᵢ[ℝ] ℂ) c = b' - b := congrArg Subtype.val hc
      rw [(solve hA h1' _).unique e hc]; exact c.2
  symm
  refine Nat.card_congr (Equiv.ofBijective (Quotient.lift
    (fun b : latticeZ Γ => (⟨_, hfix b⟩ : MulAction.fixedBy (Cl Γ) A)) ?_) ⟨?_, ?_⟩)
  · intro b b' h
    refine Subtype.ext ((hrel b b').2 ?_)
    have := (Submodule.quotientRel_def _).1 h
    rw [← neg_sub]; exact neg_mem this
  · intro x y
    refine Quotient.inductionOn₂ x y fun b b' h => Quotient.sound ?_
    have := (hrel b b').1 (congrArg Subtype.val h)
    refine (Submodule.quotientRel_def _).2 ?_
    rw [← neg_sub]; exact neg_mem this
  · rintro ⟨x, hx⟩
    induction x using QuotientAddGroup.induction_on with | H p => ?_
    obtain ⟨γ, hγ, h, hp⟩ := (fixes_iff A p).1 hx
    -- `γ` is `(A, a + b)` with `b ∈ L`
    have hb : γ 0 - a ∈ lattice Γ := mk_eq.1 (same_lin (lift_mem A) hγ (by rw [lin_lift, h]) 0)
    refine ⟨Quotient.mk _ (⟨_, hb⟩ : latticeZ Γ), Subtype.ext ?_⟩
    change ((s (a + (γ 0 - a)) : ℂ) : Cl Γ) = p
    rw [fix_iff, h] at hp
    rw [add_sub_cancel, ← hu _ p hp]

/-- Step 2: for `A ≠ 1` there are exactly `2 - tr A` classes of fixed points. -/
lemma step2 (hΓ : IsCrystallographic Γ) (A : pointGroup Γ)
    (hA : dt (A : ℂ ≃ₗᵢ[ℝ] ℂ) = 1) (h1 : A ≠ 1) :
    (Nat.card (MulAction.fixedBy (Cl Γ) A) : ℝ) = 2 - trace A := by
  have h1' : (A : ℂ ≃ₗᵢ[ℝ] ℂ) ≠ 1 := fun h => h1 (Subtype.ext h)
  obtain ⟨-, b', -⟩ := Bieberbach.step3 hΓ Complex.finrank_real_complex
  have := Module.Free.of_basis b'
  have := Module.Finite.of_basis b'
  have hinj : Function.Injective (oneSub A) := fun b c h =>
    Subtype.ext ((solve hA h1' _).unique (congrArg Subtype.val h) rfl)
  have h := Submodule.natAbs_det_equiv (LinearMap.range (oneSub A))
    (LinearEquiv.ofInjective (oneSub A) hinj)
  have e : (LinearMap.range (oneSub A)).subtype ∘ₗ AddMonoidHom.toIntLinearMap
      ((LinearEquiv.ofInjective (oneSub A) hinj : latticeZ Γ →+ LinearMap.range (oneSub A)))
      = oneSub A := by ext; rfl
  rw [e] at h
  rw [card_fixed A hA h1, ← h, Nat.cast_natAbs, Int.cast_abs, det_oneSub hΓ A hA,
    abs_of_pos (by linarith [trace_lt hA h1'])]

/-! ### Step 3: the sum over all linear parts -/

lemma sum_trace [Fintype (pointGroup Γ)] (hrot : ∀ A ∈ pointGroup Γ, dt A = 1)
    (hn : 2 ≤ Nat.card (pointGroup Γ)) : ∑ A : pointGroup Γ, trace A = 0 := by
  let S : ℂ →ₗ[ℝ] ℂ := ∑ A : pointGroup Γ, ((A : ℂ ≃ₗᵢ[ℝ] ℂ).toLinearEquiv : ℂ →ₗ[ℝ] ℂ)
  have : Nontrivial (pointGroup Γ) := Finite.one_lt_card_iff_nontrivial.1 hn
  obtain ⟨B, hB⟩ := exists_ne (1 : pointGroup Γ)
  have hS (x : ℂ) : S x = ∑ A : pointGroup Γ, (A : ℂ ≃ₗᵢ[ℝ] ℂ) x := by
    simp [S, LinearMap.sum_apply]
  have hBS (x : ℂ) : (B : ℂ ≃ₗᵢ[ℝ] ℂ) (S x) = S x := by
    rw [hS, map_sum]
    exact Fintype.sum_equiv (Equiv.mulLeft B) _ _ fun A => rfl
  have h0 : S = 0 := by
    ext1 x
    exact (solve (hrot B B.2) (fun h => hB (Subtype.ext h)) 0).unique
      (by rw [hBS, sub_self]) (by simp)
  have h := congrArg (LinearMap.trace ℝ ℂ) h0
  rw [map_sum, map_zero] at h
  exact h

lemma trace_one : trace 1 = 2 := by
  have : trace 1 = LinearMap.trace ℝ ℂ LinearMap.id := rfl
  rw [this, LinearMap.trace_id, Complex.finrank_real_complex]; norm_num

open Classical in
/-- Step 3: the pairs of an `A ≠ 1` and a class that it fixes are `2n` in number. -/
lemma step3 [Fintype (pointGroup Γ)] (hΓ : IsCrystallographic Γ)
    (hrot : ∀ A ∈ pointGroup Γ, dt A = 1) (hn : 2 ≤ Nat.card (pointGroup Γ)) :
    ∑ A ∈ Finset.univ.erase (1 : pointGroup Γ), Nat.card (MulAction.fixedBy (Cl Γ) A)
      = 2 * Nat.card (pointGroup Γ) := by
  have h : ∑ A ∈ Finset.univ.erase (1 : pointGroup Γ), (Nat.card (MulAction.fixedBy (Cl Γ) A) : ℝ)
      = 2 * Nat.card (pointGroup Γ) := by
    rw [Finset.sum_congr rfl fun A hA => step2 hΓ A (hrot A A.2) (Finset.ne_of_mem_erase hA),
      Finset.sum_erase _ (by rw [Subgroup.coe_one, trace_one, sub_self]), Finset.sum_sub_distrib,
      sum_trace hrot hn, Finset.sum_const, Finset.card_univ, Nat.card_eq_fintype_card]
    simp [mul_comm]
  exact_mod_cast h

/-! ### Step 4: the same pairs counted by orbits -/

/-- The set `X` of the classes of centres. -/
def X (Γ : Subgroup Motion) : Set (Cl Γ) := {x | ∃ p : Centre Γ, (p.1 : Cl Γ) = x}

lemma mem_X {x : Cl Γ} : x ∈ X Γ ↔ ∃ A : pointGroup Γ, A ≠ 1 ∧ A • x = x := by
  constructor
  · rintro ⟨⟨p, γ, hγ, h1, hp⟩, rfl⟩
    exact ⟨⟨lin γ, γ, hγ, rfl⟩, fun h => lin_ne_one h1 hp (congrArg Subtype.val h),
      (fixes_iff _ p).2 ⟨γ, hγ, rfl, hp⟩⟩
  · rintro ⟨A, h1, hx⟩
    induction x using QuotientAddGroup.induction_on with | H p => ?_
    obtain ⟨γ, hγ, h, hp⟩ := (fixes_iff A p).1 hx
    exact ⟨⟨p, γ, hγ, fun e => h1 (Subtype.ext (by rw [← h, e, map_one]; rfl)), hp⟩, rfl⟩

/-- `X` is finite, by step 2. -/
lemma X_finite (hΓ : IsCrystallographic Γ) (hrot : ∀ A ∈ pointGroup Γ, dt A = 1) :
    (X Γ).Finite := by
  have := pointGroup_finite hΓ
  have h : X Γ = ⋃ A ∈ {A : pointGroup Γ | A ≠ 1}, MulAction.fixedBy (Cl Γ) A := by
    ext x; simp [mem_X]
  rw [h]
  refine (Set.toFinite _).biUnion fun A hA => ?_
  have h1' : (A : ℂ ≃ₗᵢ[ℝ] ℂ) ≠ 1 := fun h => hA (Subtype.ext h)
  have h2 := step2 hΓ A (hrot A A.2) hA
  refine Nat.finite_of_card_ne_zero (α := MulAction.fixedBy (Cl Γ) A) fun h0 => ?_
  rw [h0] at h2
  have := trace_lt (hrot A A.2) h1'
  norm_num at h2; linarith

/-- Two centres lie in one orbit of `Γ` exactly if their classes lie in one orbit of `P`. -/
lemma orbit_iff (p q : Centre Γ) : (Quotient.mk _ p : Orbits Γ) = Quotient.mk _ q ↔
    (p.1 : Cl Γ) ∈ MulAction.orbit (pointGroup Γ) (q.1 : Cl Γ) := by
  rw [Quotient.eq]
  constructor
  · rintro ⟨γ, rfl⟩
    exact ⟨⟨lin γ, γ, γ.2, rfl⟩, smul_mk _ γ.2 rfl _⟩
  · rintro ⟨A, h⟩
    change A • (q.1 : Cl Γ) = p.1 at h
    rw [smul_mk A (lift_mem A) (lin_lift A), mk_eq, mem_lattice] at h
    refine ⟨⟨_, Γ.mul_mem h (lift_mem A)⟩, Subtype.ext ?_⟩
    change (tr (p.1 - lift A q.1) * lift A : Motion) q.1 = p.1
    rw [mul_app', tr_apply, sub_add_cancel]

/-- Part (a): the orbits of centres are finite in number. -/
lemma orbits_finite (hΓ : IsCrystallographic Γ) (hrot : ∀ A ∈ pointGroup Γ, dt A = 1) :
    Finite (Orbits Γ) := by
  have : Finite (X Γ) := X_finite hΓ hrot
  refine Finite.of_injective (fun ω : Orbits Γ => (⟨_, ω.out, rfl⟩ : X Γ)) fun ω ω' h => ?_
  have h : (ω.out.1 : Cl Γ) = ω'.out.1 := congrArg Subtype.val h
  rw [← Quotient.out_eq ω, ← Quotient.out_eq ω', orbit_iff, h]
  exact MulAction.mem_orbit_self _

lemma orbitOrder_out (ω : Orbits Γ) : order Γ ω.out.1 = orbitOrder ω := by
  conv_rhs => rw [← Quotient.out_eq ω]
  rfl

/-- The orbit of the class of a centre of order `m` has `n / m` elements. -/
lemma orbit_card (ω : Orbits Γ) :
    Nat.card (MulAction.orbit (pointGroup Γ) (ω.out.1 : Cl Γ)) * orbitOrder ω
      = Nat.card (pointGroup Γ) := by
  rw [← orbitOrder_out, ← card_stab, ← Nat.card_prod]
  exact Nat.card_congr (MulAction.orbitProdStabilizerEquivGroup _ _)

open Classical in
/-- The pairs counted by the orbits. -/
lemma pairs [Fintype (pointGroup Γ)] [Fintype (Orbits Γ)] (hX : (X Γ).Finite) :
    ∑ A ∈ Finset.univ.erase (1 : pointGroup Γ), Nat.card (MulAction.fixedBy (Cl Γ) A)
      = ∑ ω : Orbits Γ, Nat.card (MulAction.orbit (pointGroup Γ) (ω.out.1 : Cl Γ))
          * (orbitOrder ω - 1) := by
  let F := hX.toFinset
  let O (ω : Orbits Γ) : Finset (Cl Γ) :=
    Finset.univ.image fun A : pointGroup Γ => A • (ω.out.1 : Cl Γ)
  have hO (ω : Orbits Γ) (x : Cl Γ) :
      x ∈ O ω ↔ x ∈ MulAction.orbit (pointGroup Γ) (ω.out.1 : Cl Γ) := by
    simp [O, MulAction.mem_orbit_iff]
  have h1 : ∀ A ∈ Finset.univ.erase (1 : pointGroup Γ),
      Nat.card (MulAction.fixedBy (Cl Γ) A) = (F.filter fun x => A • x = x).card := by
    intro A hA
    refine Nat.subtype_card _ fun x => ?_
    rw [Finset.mem_filter]
    exact ⟨fun h => h.2,
      fun h => ⟨hX.mem_toFinset.2 (mem_X.2 ⟨A, Finset.ne_of_mem_erase hA, h⟩), h⟩⟩
  have h2 (x : Cl Γ) : ((Finset.univ.erase (1 : pointGroup Γ)).filter fun A => A • x = x).card
      = Nat.card (MulAction.stabilizer (pointGroup Γ) x) - 1 := by
    rw [Finset.filter_erase, Finset.card_erase_of_mem (by simp), Nat.card_eq_fintype_card,
      Fintype.card_subtype]
    rfl
  have h3 : F = Finset.univ.biUnion O := by
    ext x
    simp only [F, hO, Set.Finite.mem_toFinset, Finset.mem_biUnion, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨p, rfl⟩
      exact ⟨Quotient.mk _ p, (orbit_iff _ _).1 (Quotient.out_eq _).symm⟩
    · rintro ⟨ω, A, rfl⟩
      exact ⟨(⟨lift A, lift_mem A⟩ : Γ) • ω.out, rfl⟩
  have h4 : ∀ ω ω' : Orbits Γ, ω ≠ ω' → Disjoint (O ω) (O ω') := by
    intro ω ω' hne
    refine Finset.disjoint_left.2 fun x hx hx' => hne ?_
    rw [hO] at hx hx'
    rw [← Quotient.out_eq ω, ← Quotient.out_eq ω', orbit_iff, ← MulAction.orbit_eq_iff,
      ← MulAction.orbit_eq_iff.2 hx, ← MulAction.orbit_eq_iff.2 hx']
  rw [Finset.sum_congr rfl h1,
    show ∑ A ∈ Finset.univ.erase (1 : pointGroup Γ), (F.filter fun x => A • x = x).card
      = ∑ x ∈ F, ((Finset.univ.erase (1 : pointGroup Γ)).filter fun A => A • x = x).card from
      Finset.sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow _,
    Finset.sum_congr rfl fun x _ => h2 x, h3, Finset.sum_biUnion fun ω _ ω' _ h => h4 ω ω' h]
  refine Finset.sum_congr rfl fun ω _ => ?_
  have h5 : ∀ x ∈ O ω, Nat.card (MulAction.stabilizer (pointGroup Γ) x) - 1
      = orbitOrder ω - 1 := by
    intro x hx
    rw [hO] at hx
    obtain ⟨A, rfl⟩ := hx
    change Nat.card (MulAction.stabilizer (pointGroup Γ) (A • (ω.out.1 : Cl Γ))) - 1 = _
    rw [smul_mk A (lift_mem A) (lin_lift A), card_stab, order_map (lift_mem A), orbitOrder_out]
  rw [Finset.sum_congr rfl h5, Finset.sum_const, smul_eq_mul]
  congr 1
  exact (Nat.subtype_card _ (hO ω)).symm

lemma order_pos (hΓ : IsCrystallographic Γ) (p : ℂ) : 0 < order Γ p := by
  have := pointGroup_finite hΓ
  rw [← card_stab]; exact Nat.card_pos

/-- The order of a centre is at least `2`. -/
lemma two_le (hΓ : IsCrystallographic Γ) (ω : Orbits Γ) : 2 ≤ orbitOrder ω := by
  have := pointGroup_finite hΓ
  rw [← orbitOrder_out, ← card_stab]
  obtain ⟨A, h1, h2⟩ := mem_X.1 ⟨ω.out, rfl⟩
  exact Finite.one_lt_card_iff_nontrivial.2 ⟨⟨A, h2⟩, 1, fun h => h1 (congrArg Subtype.val h)⟩

/-- Part (b). -/
lemma step4 [Fintype (Orbits Γ)] (hΓ : IsCrystallographic Γ)
    (hrot : ∀ A ∈ pointGroup Γ, dt A = 1) (hn : 2 ≤ Nat.card (pointGroup Γ)) :
    ∑ ω : Orbits Γ, (1 - 1 / (orbitOrder ω : ℚ)) = 2 := by
  have := pointGroup_finite hΓ
  have := Fintype.ofFinite (pointGroup Γ)
  have h := (pairs (X_finite hΓ hrot)).symm.trans (step3 hΓ hrot hn)
  have hn0 : (Nat.card (pointGroup Γ) : ℚ) ≠ 0 := by positivity
  apply mul_left_cancel₀ hn0
  have h' := congrArg (Nat.cast : ℕ → ℚ) h
  push_cast at h'
  rw [mul_comm _ (2 : ℚ), ← h', Finset.mul_sum]
  refine Finset.sum_congr rfl fun ω _ => ?_
  have h2 := two_le hΓ ω
  have h0 : (orbitOrder ω : ℚ) ≠ 0 := by positivity
  rw [← orbit_card ω, Nat.cast_sub (by omega)]
  push_cast; field_simp

/-! ### Step 5: the solutions -/

/-- The four solutions of the equation. -/
lemma solutions {k : ℕ} (m : Fin k → ℕ) (hm : Antitone m) (h2 : ∀ i, 2 ≤ m i)
    (hs : ∑ i, (1 - 1 / (m i : ℚ)) = 2) :
    List.ofFn m ∈ ({[2, 2, 2, 2], [3, 3, 3], [4, 4, 2], [6, 3, 2]} : Set (List ℕ)) := by
  have lo (i) : (1 : ℚ) / 2 ≤ 1 - 1 / (m i : ℚ) := by
    have : (1 : ℚ) / m i ≤ 1 / 2 := one_div_le_one_div_of_le two_pos (by exact_mod_cast h2 i)
    linarith
  have hi (i) : 1 - 1 / (m i : ℚ) < 1 := by
    have : (0 : ℚ) < 1 / m i := one_div_pos.2 (by exact_mod_cast (zero_lt_two.trans_le (h2 i)))
    linarith
  have hk4 : k ≤ 4 := by
    have := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => lo i
    rw [hs] at this
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at this
    have : (k : ℚ) ≤ 4 := by linarith
    exact_mod_cast this
  have hk3 : 3 ≤ k := by
    by_contra hk
    have hk : k ≤ 2 := by omega
    have hne : (Finset.univ : Finset (Fin k)).Nonempty := by
      by_contra h
      rw [Finset.not_nonempty_iff_eq_empty.1 h] at hs; norm_num at hs
    have := Finset.sum_lt_sum_of_nonempty hne fun i _ => hi i
    rw [hs] at this
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one] at this
    have : 2 < k := by exact_mod_cast this
    omega
  obtain rfl | rfl : k = 4 ∨ k = 3 := by omega
  · -- all terms are `1/2`
    have all (i) : m i = 2 := by
      have h := (Finset.sum_eq_sum_iff_of_le fun i (_ : i ∈ Finset.univ) => lo i).1
        (by rw [hs]; norm_num) i (Finset.mem_univ i)
      have h0 : (m i : ℚ) ≠ 0 := by have := h2 i; positivity
      field_simp at h
      have : (m i : ℚ) = 2 := by linarith
      exact_mod_cast this
    left
    simp [List.ofFn_succ, all]
  · have h01 : m 1 ≤ m 0 := hm (by decide)
    have h12 : m 2 ≤ m 1 := hm (by decide)
    have a0 := h2 0
    have a1 := h2 1
    have a2 := h2 2
    have eq : m 1 * m 2 + m 0 * m 2 + m 0 * m 1 = m 0 * m 1 * m 2 := by
      rw [Fin.sum_univ_three] at hs
      have b0 : (m 0 : ℚ) ≠ 0 := by positivity
      have b1 : (m 1 : ℚ) ≠ 0 := by positivity
      have b2 : (m 2 : ℚ) ≠ 0 := by positivity
      field_simp at hs
      have : (m 1 * m 2 + m 0 * m 2 + m 0 * m 1 : ℚ) = m 0 * m 1 * m 2 := by linarith
      exact_mod_cast this
    have l : List.ofFn m = [m 0, m 1, m 2] := by simp [List.ofFn_succ]
    rw [l]
    generalize m 0 = x at *
    generalize m 1 = y at *
    generalize m 2 = z at *
    have hz : z ≤ 3 := by
      by_contra h
      push Not at h
      have e1 : 4 * (x * y) ≤ x * y * z := by nlinarith [Nat.mul_le_mul_left (x * y) h]
      have e2 : y * z ≤ x * y := by nlinarith
      have e3 : x * z ≤ x * y := Nat.mul_le_mul_left x h12
      have e4 : 0 < x * y := by positivity
      omega
    obtain rfl | rfl : z = 3 ∨ z = 2 := by omega
    · -- `3 (x + y) = 2 x y` with `x ≥ y ≥ 3`
      obtain ⟨u, rfl⟩ := Nat.exists_eq_add_of_le h12
      obtain ⟨v, rfl⟩ := Nat.exists_eq_add_of_le (h12.trans h01)
      have : u = 0 := by nlinarith
      have : v = 0 := by nlinarith
      subst_vars; simp
    · -- `(x - 2) (y - 2) = 4`
      obtain ⟨u, rfl⟩ := Nat.exists_eq_add_of_le a0
      obtain ⟨v, rfl⟩ := Nat.exists_eq_add_of_le a1
      have e : u * v = 4 := by nlinarith
      have hv : v ≤ 2 := by nlinarith
      interval_cases v
      · omega
      · obtain rfl : u = 4 := by omega
        simp
      · obtain rfl : u = 2 := by omega
        simp

/-- No order is larger than `n`. -/
lemma le_card (hΓ : IsCrystallographic Γ) (ω : Orbits Γ) :
    orbitOrder ω ≤ Nat.card (pointGroup Γ) := by
  have := pointGroup_finite hΓ
  rw [← orbitOrder_out, ← card_stab]
  exact Subgroup.card_le_card_group _

/-- The order `n` occurs: `P` is generated by one rotation. -/
lemma exists_max (hΓ : IsCrystallographic Γ) (hrot : ∀ A ∈ pointGroup Γ, dt A = 1)
    (hn : 2 ≤ Nat.card (pointGroup Γ)) : ∃ ω : Orbits Γ, orbitOrder ω = Nat.card (pointGroup Γ) := by
  obtain ⟨j, -, hP⟩ := Rotations.step1 hΓ hrot
  let A : pointGroup Γ := ⟨rotation (ζ j), hP ▸ Subgroup.mem_zpowers _⟩
  have hgen (B : pointGroup Γ) : B ∈ Subgroup.zpowers A := by
    obtain ⟨i, hi⟩ : (B : ℂ ≃ₗᵢ[ℝ] ℂ) ∈ Subgroup.zpowers (rotation (ζ j)) := hP ▸ B.2
    exact ⟨i, Subtype.ext hi⟩
  have h1 : A ≠ 1 := by
    intro h
    have : Nontrivial (pointGroup Γ) :=
      by
        have := pointGroup_finite hΓ
        exact Finite.one_lt_card_iff_nontrivial.1 hn
    obtain ⟨B, hB⟩ := exists_ne (1 : pointGroup Γ)
    have := hgen B
    rw [h, Subgroup.zpowers_one_eq_bot, Subgroup.mem_bot] at this
    exact hB this
  obtain ⟨p, hp, -⟩ := step1 (γ := lift A) (by rw [lin_lift]; exact hrot A A.2)
    (by rw [lin_lift]; exact fun h => h1 (Subtype.ext h))
  have hfix : A • (p : Cl Γ) = p := (fixes_iff A p).2 ⟨_, lift_mem A, lin_lift A, hp⟩
  obtain ⟨c, hc⟩ := mem_X.2 ⟨A, h1, hfix⟩
  refine ⟨Quotient.mk _ c, ?_⟩
  change order Γ c.1 = _
  rw [← card_stab, hc]
  have : MulAction.stabilizer (pointGroup Γ) (p : Cl Γ) = ⊤ :=
    top_unique fun B _ => (Subgroup.zpowers_le.2 (MulAction.mem_stabilizer_iff.2 hfix)) (hgen B)
  rw [this]; exact Nat.card_congr Subgroup.topEquiv.toEquiv

/-- grp.centres.count.proof. Let `Γ` be a crystallographic group of the plane whose point group
consists of `n ≥ 2` rotations.
(a) The centres form finitely many orbits, and centres in one orbit have the same order.
(b), (c) The orbits can be listed so that the orders decrease weakly, and for each such list
`ω₁, …, ω_k` the sum of the numbers `1 - 1/n_i` is `2`, the orders are `(2,2,2,2)`, `(3,3,3)`,
`(4,4,2)` or `(6,3,2)`, and the first of them is `n`. So `n` is `2`, `3`, `4` or `6`. -/
theorem count {Γ : Subgroup Motion} (hΓ : IsCrystallographic Γ)
    (hrot : ∀ A ∈ pointGroup Γ, dt A = 1) {n : ℕ} (hcard : Nat.card (pointGroup Γ) = n)
    (hn : 2 ≤ n) :
    (Finite (Orbits Γ) ∧ ∀ (γ : Γ) (p : Centre Γ), order Γ (γ • p).1 = order Γ p.1) ∧
    (∃ (k : ℕ) (e : Fin k ≃ Orbits Γ), Antitone (orbitOrder ∘ e)) ∧
    (∀ (k : ℕ) (e : Fin k ≃ Orbits Γ), Antitone (orbitOrder ∘ e) →
      ∑ i, (1 - 1 / (orbitOrder (e i) : ℚ)) = 2 ∧
      List.ofFn (orbitOrder ∘ e) ∈
        ({[2, 2, 2, 2], [3, 3, 3], [4, 4, 2], [6, 3, 2]} : Set (List ℕ)) ∧
      (List.ofFn (orbitOrder ∘ e)).head? = some n) ∧
    (n = 2 ∨ n = 3 ∨ n = 4 ∨ n = 6) := by
  subst hcard
  have hfin := orbits_finite hΓ hrot
  have := Fintype.ofFinite (Orbits Γ)
  have hex : ∃ (k : ℕ) (e : Fin k ≃ Orbits Γ), Antitone (orbitOrder ∘ e) := by
    let e := (Finite.equivFin (Orbits Γ)).symm
    let f : Fin _ → ℕᵒᵈ := fun i => OrderDual.toDual (orbitOrder (e i))
    exact ⟨_, (Tuple.sort f).trans e, fun i j h => Tuple.monotone_sort f h⟩
  have main : ∀ (k : ℕ) (e : Fin k ≃ Orbits Γ), Antitone (orbitOrder ∘ e) →
      ∑ i, (1 - 1 / (orbitOrder (e i) : ℚ)) = 2 ∧
      List.ofFn (orbitOrder ∘ e) ∈
        ({[2, 2, 2, 2], [3, 3, 3], [4, 4, 2], [6, 3, 2]} : Set (List ℕ)) ∧
      (List.ofFn (orbitOrder ∘ e)).head? = some (Nat.card (pointGroup Γ)) := by
    intro k e he
    have hs : ∑ i, (1 - 1 / (orbitOrder (e i) : ℚ)) = 2 := by
      rw [← step4 hΓ hrot hn]; exact Fintype.sum_equiv e _ _ fun _ => rfl
    refine ⟨hs, solutions _ he (fun i => two_le hΓ _) hs, ?_⟩
    obtain ⟨ω, hω⟩ := exists_max hΓ hrot hn
    obtain ⟨i, rfl⟩ := e.surjective ω
    cases k with
    | zero => exact i.elim0
    | succ k =>
      rw [List.ofFn_succ, List.head?_cons]
      exact congrArg some (le_antisymm (le_card hΓ _) (hω ▸ he (Fin.zero_le i)))
  refine ⟨⟨hfin, fun γ p => order_map γ.2 p.1⟩, hex, main, ?_⟩
  obtain ⟨k, e, he⟩ := hex
  obtain ⟨-, h1, h2⟩ := main k e he
  rcases h1 with h | h | h | h <;> rw [h] at h2 <;> simp at h2 <;> omega

end Arche.Lessons.Next.N11Centres.Count
