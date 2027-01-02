import Mathlib
import Arche.Lessons.CertFour.LinEuclidean.HeisenbergPowers

/-! Witnesses of false claims about linear groups. -/

namespace Arche.Lessons.Sol.L4.B8

open Matrix OnePoint Polynomial
open Arche.Lessons.CertFour.LinEuclidean

/-! ### Isometries -/

abbrev Plane := EuclideanSpace ℝ (Fin 2)

lemma linear_isometry_iff (A : Matrix (Fin 2) (Fin 2) ℝ) :
    Isometry (toEuclideanLin A) ↔ A ∈ orthogonalGroup (Fin 2) ℝ := by
  have h1 : (⇑(toEuclideanLin A) : Plane → Plane) = ⇑(toEuclideanCLM (𝕜 := ℝ) A) := rfl
  have h2 : A ∈ orthogonalGroup (Fin 2) ℝ ↔
      star (toEuclideanCLM (𝕜 := ℝ) A) * toEuclideanCLM (𝕜 := ℝ) A = 1 := by
    rw [mem_orthogonalGroup_iff', ← map_star, ← map_mul]
    constructor
    · intro h
      have h' : star A * A = 1 := h
      rw [h', map_one]
    · intro h
      exact (toEuclideanCLM (𝕜 := ℝ) (n := Fin 2)).injective (h.trans (map_one _).symm)
  rw [h1, h2]
  constructor
  · intro h
    have hn : ∀ x, ‖toEuclideanCLM (𝕜 := ℝ) A x‖ = ‖x‖ := fun x => by
      have := h.dist_eq x 0
      simpa using this
    exact (ContinuousLinearMap.norm_map_iff_adjoint_comp_self _).1 hn
  · intro h
    have hn := (ContinuousLinearMap.norm_map_iff_adjoint_comp_self _).2 h
    exact AddMonoidHomClass.isometry_of_norm _ hn

/-- grp.linear.false-every-isometry-is-linear.witness -/
theorem isometryNotLinear :
    let v : Plane := EuclideanSpace.single 0 1
    let t : Plane → Plane := fun x => x + v
    Isometry t ∧ t 0 = v ∧ (¬ ∃ L : Plane →ₗ[ℝ] Plane, ⇑L = t) ∧
    (¬ ∀ f : Plane → Plane, Isometry f → ∃ L : Plane →ₗ[ℝ] Plane, ⇑L = f) ∧
    (∃ x, ‖t x‖ ≠ ‖x‖) ∧ (∃ x y, inner ℝ (t x) (t y) ≠ (inner ℝ x y : ℝ)) ∧
    (∀ A : Matrix (Fin 2) (Fin 2) ℝ,
      Isometry (toEuclideanLin A) ↔ A ∈ orthogonalGroup (Fin 2) ℝ) ∧
    (∀ L : Plane →ₗ[ℝ] Plane, ∃ A, toEuclideanLin A = L) ∧
    (∀ f : Plane → Plane, Isometry f →
      ∃ A ∈ orthogonalGroup (Fin 2) ℝ, ∃ b : Plane, ∀ x, f x = toEuclideanLin A x + b) := by
  intro v t
  have ht : Isometry t := Isometry.of_dist_eq fun x y => by simp [t]
  have t0 : t 0 = v := by simp [t]
  have hv : ‖v‖ = 1 := by simp [v]
  have nl : ¬ ∃ L : Plane →ₗ[ℝ] Plane, ⇑L = t := by
    rintro ⟨L, hL⟩
    have : v = 0 := by rw [← t0, ← hL, map_zero]
    rw [this, norm_zero] at hv
    exact zero_ne_one hv
  refine ⟨ht, t0, nl, fun h => nl (h t ht), ⟨0, by rw [t0, hv, norm_zero]; exact one_ne_zero⟩,
    ⟨0, 0, ?_⟩, linear_isometry_iff, fun L => ⟨toEuclideanLin.symm L, by simp⟩, fun f hf => ?_⟩
  · rw [t0, real_inner_self_eq_norm_sq, hv, inner_zero_left]; norm_num
  · let g := hf.affineIsometryOfStrictConvexSpace
    let L : Plane →ₗ[ℝ] Plane := g.linearIsometry.toLinearMap
    refine ⟨toEuclideanLin.symm L, ?_, f 0, fun x => ?_⟩
    · rw [← linear_isometry_iff, LinearEquiv.apply_symm_apply]
      exact g.linearIsometry.isometry
    · rw [LinearEquiv.apply_symm_apply]
      have := g.map_vadd 0 x
      simp only [vadd_eq_add, add_zero] at this
      exact this

/-! ### Möbius maps without fixed points -/

/-- grp.linear.false-every-mobius-map-has-a-fixed-point.witness -/
theorem mobiusWithoutFixedPoint :
    (∃ g : GL (Fin 2) (ZMod 2), (g : Matrix (Fin 2) (Fin 2) (ZMod 2)) = !![0, 1; 1, 1] ∧
      g • (∞ : OnePoint (ZMod 2)) = ((0 : ZMod 2) : OnePoint (ZMod 2)) ∧
      g • ((0 : ZMod 2) : OnePoint (ZMod 2)) = ((1 : ZMod 2) : OnePoint (ZMod 2)) ∧
      g • ((1 : ZMod 2) : OnePoint (ZMod 2)) = ∞ ∧
      (∀ p : OnePoint (ZMod 2), g • p ≠ p)) ∧
    (∀ x : ZMod 2, ¬ (!![0, 1; 1, 1] : Matrix (Fin 2) (Fin 2) (ZMod 2)).charpoly.IsRoot x) ∧
    (!![0, 1; 1, 1] : Matrix (Fin 2) (Fin 2) (ZMod 2)).charpoly = X ^ 2 + X + 1 ∧
    (∀ (g : GL (Fin 2) ℝ) (ν : ℝ), (g : Matrix (Fin 2) (Fin 2) ℝ) = ν • !![0, -1; 1, 0] →
      ∀ p : OnePoint ℝ, g • p ≠ p) ∧
    (∃ g : GL (Fin 2) ℝ, (g : Matrix (Fin 2) (Fin 2) ℝ) = !![0, -1; 1, 0]) := by
  have hc : (!![0, 1; 1, 1] : Matrix (Fin 2) (Fin 2) (ZMod 2)).charpoly = X ^ 2 + X + 1 := by
    rw [Matrix.charpoly_fin_two]
    have h1 : (!![0, 1; 1, 1] : Matrix (Fin 2) (Fin 2) (ZMod 2)).trace = 1 := by decide
    have h2 : (!![0, 1; 1, 1] : Matrix (Fin 2) (Fin 2) (ZMod 2)).det = 1 := by
      rw [Matrix.det_fin_two_of]; decide
    have m : (-1 : (ZMod 2)[X]) = 1 := CharTwo.neg_eq 1
    rw [h1, h2, C_1, sub_eq_add_neg, one_mul, ← neg_one_mul, m, one_mul]
  refine ⟨?_, fun x => ?_, hc, fun g ν hg p => ?_, ?_⟩
  · let g : GL (Fin 2) (ZMod 2) := GeneralLinearGroup.mkOfDetNeZero !![0, 1; 1, 1]
      (by rw [Matrix.det_fin_two_of]; decide)
    have hg : (g : Matrix (Fin 2) (Fin 2) (ZMod 2)) = !![0, 1; 1, 1] := rfl
    have a : g • (∞ : OnePoint (ZMod 2)) = ((0 : ZMod 2) : OnePoint (ZMod 2)) := by
      rw [OnePoint.smul_infty_eq_ite, hg]; simp
    have b : g • ((0 : ZMod 2) : OnePoint (ZMod 2)) = ((1 : ZMod 2) : OnePoint (ZMod 2)) := by
      rw [OnePoint.smul_some_eq_ite, hg]; simp
    have c : g • ((1 : ZMod 2) : OnePoint (ZMod 2)) = ∞ := by
      rw [OnePoint.smul_some_eq_ite, hg]
      have : (1 : ZMod 2) + 1 = 0 := by decide
      simp [this]
    refine ⟨g, hg, a, b, c, fun p => ?_⟩
    induction p using OnePoint.rec with
    | infty => rw [a]; exact OnePoint.coe_ne_infty _
    | coe z =>
      have hz : ∀ z : ZMod 2, z = 0 ∨ z = 1 := by decide
      rcases hz z with rfl | rfl
      · rw [b, Ne, OnePoint.coe_eq_coe]; decide
      · rw [c]; exact (OnePoint.coe_ne_infty _).symm
  · rw [hc, IsRoot.def]
    simp only [eval_add, eval_pow, eval_X, eval_one]
    revert x; decide
  · have hν : ν ≠ 0 := by
      rintro rfl
      exact g.det_ne_zero (by rw [hg]; simp)
    induction p using OnePoint.rec with
    | infty =>
      rw [Ne, OnePoint.smul_infty_eq_self_iff, hg]; simpa using hν
    | coe z =>
      rw [OnePoint.smul_some_eq_ite, hg]
      by_cases hz : z = 0
      · subst hz; simp
      · have h : (ν • !![0, -1; 1, 0] : Matrix (Fin 2) (Fin 2) ℝ) 1 0 * z +
            (ν • !![0, -1; 1, 0] : Matrix (Fin 2) (Fin 2) ℝ) 1 1 ≠ 0 := by simp [hν, hz]
        rw [ite_eq_right h, Ne, OnePoint.coe_eq_coe, div_eq_iff h]
        simp
        intro e
        have : ν * (z * z + 1) = 0 := by linear_combination -e
        rcases mul_eq_zero.1 this with h' | h'
        · exact hν h'
        · nlinarith [mul_self_nonneg z]
  · exact ⟨GeneralLinearGroup.mkOfDetNeZero !![0, -1; 1, 0]
      (by rw [Matrix.det_fin_two_of]; norm_num), rfl⟩

/-! ### A fixed point does not give diagonalisability -/

section
variable {F : Type*} [Field F] [DecidableEq F]

lemma diag_of_two_fixed (g : GL (Fin 2) F) (p q : OnePoint F) (hpq : p ≠ q) (hp : g • p = p)
    (hq : g • q = q) :
    ∃ P : GL (Fin 2) F, ((P⁻¹ * g * P : GL (Fin 2) F) : Matrix (Fin 2) (Fin 2) F).IsDiag := by
  suffices h : ∃ (P : GL (Fin 2) F) (d : Fin 2 → F),
      (g : Matrix (Fin 2) (Fin 2) F) * P = (P : Matrix (Fin 2) (Fin 2) F) * diagonal d by
    obtain ⟨P, d, h⟩ := h
    refine ⟨P, ?_⟩
    rw [mul_assoc, Units.val_mul, Units.val_mul, h, ← mul_assoc, Units.inv_mul, one_mul]
    exact isDiag_diagonal d
  have fin : ∀ z : F, g • (z : OnePoint F) = z →
      g 0 0 * z + g 0 1 = (g 1 0 * z + g 1 1) * z := by
    intro z h
    rw [OnePoint.smul_some_eq_ite] at h
    split at h
    · exact absurd h.symm (OnePoint.coe_ne_infty _)
    · rename_i hd
      rw [OnePoint.coe_eq_coe, div_eq_iff hd] at h
      rw [h, mul_comm]
  have inf : ∀ z : F, g • (∞ : OnePoint F) = ∞ → g • (z : OnePoint F) = z →
      ∃ (P : GL (Fin 2) F) (d : Fin 2 → F),
        (g : Matrix (Fin 2) (Fin 2) F) * P = (P : Matrix (Fin 2) (Fin 2) F) * diagonal d := by
    intro z h1 h2
    rw [OnePoint.smul_infty_eq_self_iff] at h1
    have e := fin z h2
    rw [h1, zero_mul, zero_add] at e
    refine ⟨GeneralLinearGroup.mkOfDetNeZero !![1, z; 0, 1] (by rw [det_fin_two_of]; simp),
      ![g 0 0, g 1 1], ?_⟩
    change (g : Matrix (Fin 2) (Fin 2) F) * !![1, z; 0, 1] = !![1, z; 0, 1] * diagonal _
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two, h1]
    · linear_combination e
  induction p using OnePoint.rec with
  | infty =>
    induction q using OnePoint.rec with
    | infty => exact absurd rfl hpq
    | coe w => exact inf w hp hq
  | coe z =>
    induction q using OnePoint.rec with
    | infty => exact inf z hq hp
    | coe w =>
      have hzw : z - w ≠ 0 := sub_ne_zero.2 fun h => hpq (by rw [h])
      have e1 := fin z hp
      have e2 := fin w hq
      refine ⟨GeneralLinearGroup.mkOfDetNeZero !![z, w; 1, 1] (by rw [det_fin_two_of]; simpa),
        ![g 1 0 * z + g 1 1, g 1 0 * w + g 1 1], ?_⟩
      change (g : Matrix (Fin 2) (Fin 2) F) * !![z, w; 1, 1] = !![z, w; 1, 1] * diagonal _
      ext i j
      fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
      · linear_combination e1
      · linear_combination e2

/-- grp.linear.false-fixing-a-point-means-diagonalisable.witness -/
theorem translationNotDiagonalisable :
    (∃ u : GL (Fin 2) F, (u : Matrix (Fin 2) (Fin 2) F) = !![1, 1; 0, 1] ∧
      u • (∞ : OnePoint F) = ∞ ∧
      (∀ z : F, u • (z : OnePoint F) = ((z + 1 : F) : OnePoint F)) ∧
      ∀ A : GL (Fin 2) F, (∀ p : OnePoint F, A • p = u • p) →
        ∃ ν : F, ν ≠ 0 ∧ (A : Matrix (Fin 2) (Fin 2) F) = ν • !![1, 1; 0, 1] ∧
          (A : Matrix (Fin 2) (Fin 2) F).charpoly = (X - C ν) ^ 2 ∧
          (∀ c : F, (A : Matrix (Fin 2) (Fin 2) F) ≠ scalar (Fin 2) c) ∧
          ¬ ∃ P : GL (Fin 2) F,
            ((P⁻¹ * A * P : GL (Fin 2) F) : Matrix (Fin 2) (Fin 2) F).IsDiag) ∧
    (∀ (g : GL (Fin 2) F) (p q : OnePoint F), p ≠ q → g • p = p → g • q = q →
      ∃ P : GL (Fin 2) F, ((P⁻¹ * g * P : GL (Fin 2) F) : Matrix (Fin 2) (Fin 2) F).IsDiag) := by
  refine ⟨?_, diag_of_two_fixed⟩
  let u : GL (Fin 2) F := GeneralLinearGroup.mkOfDetNeZero !![1, 1; 0, 1]
    (by rw [det_fin_two_of]; simp)
  have hu : (u : Matrix (Fin 2) (Fin 2) F) = !![1, 1; 0, 1] := rfl
  have ui : u • (∞ : OnePoint F) = ∞ := by rw [OnePoint.smul_infty_eq_self_iff, hu]; simp
  have uz : ∀ z : F, u • (z : OnePoint F) = ((z + 1 : F) : OnePoint F) := by
    intro z; rw [OnePoint.smul_some_eq_ite, hu]; simp
  refine ⟨u, hu, ui, uz, fun A hA => ?_⟩
  have h10 : A 1 0 = 0 := by
    rw [← OnePoint.smul_infty_eq_self_iff, hA, ui]
  have act : ∀ z : F, A 1 1 ≠ 0 → A 0 0 * z + A 0 1 = (z + 1) * A 1 1 := by
    intro z hd
    have h := hA z
    rw [uz, OnePoint.smul_some_eq_ite, h10, zero_mul, zero_add, ite_eq_right hd,
      OnePoint.coe_eq_coe, div_eq_iff hd] at h
    exact h
  have hdet : (A : Matrix (Fin 2) (Fin 2) F).det ≠ 0 := A.det_ne_zero
  rw [det_fin_two, h10, mul_zero, sub_zero] at hdet
  have h11 : A 1 1 ≠ 0 := right_ne_zero_of_mul hdet
  have h01 : A 0 1 = A 1 1 := by simpa using act 0 h11
  have h00 : A 0 0 = A 1 1 := by
    have := act 1 h11
    rw [h01] at this
    linear_combination this
  set ν := A 1 1 with hν
  have hAm : (A : Matrix (Fin 2) (Fin 2) F) = ν • !![1, 1; 0, 1] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [h00, h01, h10, ← hν]
  have htr : (A : Matrix (Fin 2) (Fin 2) F).trace = ν + ν := by
    rw [trace_fin_two, h00]
  have hde : (A : Matrix (Fin 2) (Fin 2) F).det = ν * ν := by
    rw [det_fin_two, h10, h00, ← hν]; ring
  have nsc : ∀ c : F, (A : Matrix (Fin 2) (Fin 2) F) ≠ scalar (Fin 2) c := by
    intro c h
    have := congrFun (congrFun h 0) 1
    rw [h01] at this
    exact h11 (by simpa using this)
  refine ⟨ν, h11, hAm, ?_, nsc, ?_⟩
  · rw [charpoly_fin_two, htr, hde]
    simp only [map_add, map_mul]
    ring
  · rintro ⟨P, hP⟩
    set D : GL (Fin 2) F := P⁻¹ * A * P with hD
    have t : (D : Matrix (Fin 2) (Fin 2) F).trace = ν + ν := by
      rw [← htr, hD]; exact trace_units_conj' P _
    have d : (D : Matrix (Fin 2) (Fin 2) F).det = ν * ν := by
      rw [← hde, hD]; exact det_units_conj' P _
    have z01 : D 0 1 = 0 := hP (by decide)
    have z10 : D 1 0 = 0 := hP (by decide)
    rw [trace_fin_two] at t
    rw [det_fin_two, z01, zero_mul, sub_zero] at d
    have a : D 0 0 = ν := by
      have : (D 0 0 - ν) ^ 2 = 0 := by linear_combination (D 0 0) * t - d
      exact sub_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 this)
    have b : D 1 1 = ν := by linear_combination t - a
    have hDs : (D : Matrix (Fin 2) (Fin 2) F) = scalar (Fin 2) ν := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [a, b, z01, z10]
    have : A = D := by
      have hc : Commute (P : GL (Fin 2) F) D := by
        have k := scalar_commute ν (fun _ => Commute.all _ _) (P : Matrix (Fin 2) (Fin 2) F)
        rw [← hDs] at k
        exact Units.ext k.eq.symm
      calc A = P * D * P⁻¹ := by rw [hD]; group
        _ = D := mul_inv_eq_iff_eq_mul.2 hc.eq
    exact nsc ν (by rw [this]; exact hDs)

end

/-! ### GL is not SL times the scalars -/

section
variable {F : Type*} [Field F] {n : ℕ}

abbrev S (F : Type*) [Field F] (n : ℕ) : Subgroup (GL (Fin n) F) :=
  (GeneralLinearGroup.det : GL (Fin n) F →* Fˣ).ker

def sc (F : Type*) [Field F] (n : ℕ) : Fˣ →* GL (Fin n) F := Units.map (scalar (Fin n)).toMonoidHom

abbrev Z (F : Type*) [Field F] (n : ℕ) : Subgroup (GL (Fin n) F) := (sc F n).range

lemma det_sc (c : Fˣ) : GeneralLinearGroup.det (sc F n c) = c ^ n := by
  ext; simp [sc]

lemma sc_inj [NeZero n] : Function.Injective (sc F n) := by
  intro a b h
  ext
  have := congrArg (fun g : GL (Fin n) F => (g : Matrix (Fin n) (Fin n) F) 0 0) h
  simpa [sc] using this

instance : (Z F n).Normal := by
  constructor
  rintro _ ⟨c, rfl⟩ g
  have : g * sc F n c = sc F n c * g := by
    apply Units.ext
    exact (scalar_commute (c : F) (fun _ => Commute.all _ _) _).symm
  rw [this, mul_inv_cancel_right]
  exact ⟨c, rfl⟩

def dg (F : Type*) [Field F] (n : ℕ) [NeZero n] : Fˣ →* GL (Fin n) F :=
  Units.map ((diagonalRingHom (Fin n) F).toMonoidHom.comp (MonoidHom.mulSingle (fun _ => F) 0))

lemma coe_dg [NeZero n] (d : Fˣ) :
    (dg F n d : Matrix (Fin n) (Fin n) F) = diagonal (Pi.mulSingle 0 (d : F)) := rfl

lemma det_dg [NeZero n] (d : Fˣ) : GeneralLinearGroup.det (dg F n d) = d := by
  ext
  simp [coe_dg, det_diagonal]

lemma dg_complement [NeZero n] : (S F n).IsComplement' (dg F n).range := by
  refine Subgroup.isComplement'_of_disjoint_and_mul_eq_univ ?_ ?_
  · rw [disjoint_iff, eq_bot_iff]
    rintro g ⟨h1, d, rfl⟩
    have h1 : GeneralLinearGroup.det (dg F n d) = 1 := h1
    rw [det_dg] at h1
    simp [h1]
  · refine Set.eq_univ_of_forall fun g => ?_
    refine ⟨g * (dg F n (GeneralLinearGroup.det g))⁻¹, ?_,
      dg F n (GeneralLinearGroup.det g), ⟨_, rfl⟩, by group⟩
    show GeneralLinearGroup.det (g * (dg F n (GeneralLinearGroup.det g))⁻¹) = 1
    rw [map_mul, map_inv, det_dg, mul_inv_cancel]

lemma dg_normal_iff [NeZero n] :
    (dg F n).range.Normal ↔ n = 1 ∨ Subsingleton Fˣ := by
  constructor
  · intro h
    by_contra hc
    rw [not_or] at hc
    obtain ⟨h1, h2⟩ := hc
    rw [not_subsingleton_iff_nontrivial] at h2
    obtain ⟨d, hd⟩ := exists_ne (1 : Fˣ)
    have hn : 2 ≤ n := by have := NeZero.ne n; omega
    let i : Fin n := ⟨1, hn⟩
    have hi : i ≠ 0 := by simp [i, Fin.ext_iff]
    let s : GL (Fin n) F := GeneralLinearGroup.mkOfDetNeZero ((Equiv.swap 0 i).permMatrix F)
      (by rw [det_permutation, Equiv.Perm.sign_swap hi.symm]; simp)
    obtain ⟨e, he⟩ := h.conj_mem _ ⟨d, rfl⟩ s
    have he' : dg F n e * s = s * dg F n d := by rw [he]; group
    have := congrArg (fun g : GL (Fin n) F => (g : Matrix (Fin n) (Fin n) F) i 0) he'
    have hs : (s : Matrix (Fin n) (Fin n) F) = (Equiv.swap 0 i).permMatrix F := rfl
    simp only [Units.val_mul, coe_dg, hs, diagonal_mul, mul_diagonal] at this
    simp [Equiv.Perm.permMatrix, PEquiv.toMatrix_apply, hi] at this
    exact hd (Units.ext (by simpa using this.symm))
  · rintro (h1 | h2)
    · subst h1
      have : (dg F 1).range = ⊤ := by
        refine eq_top_iff.2 fun g _ => ?_
        have hdc := dg_complement (F := F) (n := 1)
        have hS : S F 1 = ⊥ := by
          refine eq_bot_iff.2 fun x hx => ?_
          have hx : GeneralLinearGroup.det x = 1 := hx
          have := congrArg Units.val hx
          rw [GeneralLinearGroup.val_det_apply, det_fin_one] at this
          refine Units.ext ?_
          ext i j
          fin_cases i; fin_cases j
          simpa using this
        rw [hS, Subgroup.isComplement'_bot_left] at hdc
        rw [hdc]; trivial
      rw [this]; infer_instance
    · have : (dg F n).range = ⊥ := by
        refine eq_bot_iff.2 ?_
        rintro _ ⟨d, rfl⟩
        rw [Subsingleton.elim d 1, map_one]
        exact one_mem _
      rw [this]; infer_instance

lemma subsingleton_units_iff : Subsingleton Fˣ ↔ Nat.card F = 2 := by
  constructor
  · intro h
    have : ∀ x : F, x = 0 ∨ x = 1 := fun x => by
      by_cases hx : x = 0
      · exact Or.inl hx
      · exact Or.inr (by
          have := congrArg Units.val (Subsingleton.elim (Units.mk0 x hx) 1)
          simpa using this)
    rw [Nat.card_eq_two_iff]
    refine ⟨0, 1, zero_ne_one, Set.eq_univ_of_forall fun x => ?_⟩
    simpa using this x
  · intro h
    have : Finite F := Nat.finite_of_card_ne_zero (by omega)
    have : Nat.card Fˣ = 1 := by rw [Nat.card_units, h]
    exact (Nat.card_eq_one_iff_unique.1 this).1

lemma finite_part [Finite F] [NeZero n] :
    let r := Nat.gcd n (Nat.card F - 1)
    Nat.card (S F n ⊓ Z F n : Subgroup (GL (Fin n) F)) = r ∧
    Nat.card (S F n ⊔ Z F n : Subgroup (GL (Fin n) F)) * r = Nat.card (S F n) * (Nat.card F - 1) ∧
    Nat.card (S F n ⊔ Z F n : Subgroup (GL (Fin n) F)) * r = Nat.card (GL (Fin n) F) ∧
    ((S F n).IsComplement' (Z F n) ↔ r = 1) := by
  intro r
  have hu : Nat.card Fˣ = Nat.card F - 1 := Nat.card_units F
  have hZ : Nat.card (Z F n) = Nat.card F - 1 := by
    rw [← hu]; exact (Nat.card_congr (MonoidHom.ofInjective sc_inj).toEquiv).symm
  have hI : Nat.card (S F n ⊓ Z F n : Subgroup (GL (Fin n) F)) = r := by
    have e : (powMonoidHom n : Fˣ →* Fˣ).ker.map (sc F n) = S F n ⊓ Z F n := by
      ext g
      constructor
      · rintro ⟨c, hc, rfl⟩
        refine ⟨?_, c, rfl⟩
        show GeneralLinearGroup.det (sc F n c) = 1
        rw [det_sc]; exact hc
      · rintro ⟨h1, c, rfl⟩
        refine ⟨c, ?_, rfl⟩
        have h1 : GeneralLinearGroup.det (sc F n c) = 1 := h1
        rw [det_sc] at h1; exact h1
    rw [← e, Subgroup.card_map_of_injective sc_inj, IsCyclic.card_powMonoidHom_ker, hu, Nat.gcd_comm]
  have hdet : Function.Surjective (GeneralLinearGroup.det : GL (Fin n) F →* Fˣ) :=
    fun d => ⟨dg F n d, det_dg d⟩
  have hGL : Nat.card (GL (Fin n) F) = Nat.card (S F n) * (Nat.card F - 1) := by
    rw [← Subgroup.card_mul_index (S F n), Subgroup.index_ker,
      MonoidHom.range_eq_top.2 hdet, Subgroup.card_top, hu]
  have hrel : r * (S F n).relIndex (Z F n) = Nat.card F - 1 := by
    have := Subgroup.card_mul_index ((S F n).subgroupOf (Z F n))
    rw [hZ] at this
    rw [← hI, ← this]
    congr 1
    rw [← Subgroup.inf_subgroupOf_right]
    exact (Nat.card_congr (Subgroup.subgroupOfEquivOfLe inf_le_right).toEquiv).symm
  have hsup : Nat.card (S F n ⊔ Z F n : Subgroup (GL (Fin n) F)) =
      Nat.card (S F n) * (S F n).relIndex (Z F n) := by
    have := Subgroup.card_mul_index ((S F n).subgroupOf (S F n ⊔ Z F n))
    rw [Nat.card_congr (Subgroup.subgroupOfEquivOfLe le_sup_left).toEquiv] at this
    rw [← this]
    congr 1
    exact Subgroup.relIndex_sup_left (Z F n) (S F n)
  have hprod : Nat.card (S F n ⊔ Z F n : Subgroup (GL (Fin n) F)) * r =
      Nat.card (S F n) * (Nat.card F - 1) := by
    rw [hsup, ← hrel]; ring
  refine ⟨hI, hprod, hprod.trans hGL.symm, fun h => ?_, fun h => ?_⟩
  · rw [← hI, h.disjoint.eq_bot, Subgroup.card_bot]
  · refine Subgroup.isComplement'_of_card_mul_and_disjoint ?_ ?_
    · rw [hZ, hGL]
    · rw [disjoint_iff, ← Subgroup.card_eq_one, hI, h]

end

/-- grp.linear.false-gl-is-sl-times-scalars.witness -/
theorem glNotSlTimesScalars :
    -- the witness `GL₂(F₃)`
    ((∃ g ∈ S (ZMod 3) 2 ⊓ Z (ZMod 3) 2,
        (g : Matrix (Fin 2) (Fin 2) (ZMod 3)) = !![2, 0; 0, 2] ∧ g ≠ 1) ∧
      (∃ g : GL (Fin 2) (ZMod 3), (g : Matrix (Fin 2) (Fin 2) (ZMod 3)) = !![2, 0; 0, 1] ∧
        g ∉ S (ZMod 3) 2 ⊔ Z (ZMod 3) 2) ∧
      Nat.card (S (ZMod 3) 2 ⊔ Z (ZMod 3) 2 : Subgroup (GL (Fin 2) (ZMod 3))) = 24 ∧
      S (ZMod 3) 2 ⊔ Z (ZMod 3) 2 = S (ZMod 3) 2 ∧
      ¬ (S (ZMod 3) 2).IsComplement' (Z (ZMod 3) 2)) ∧
    -- when it holds over a finite field
    (∀ (F : Type u) [Field F] [Finite F] (n : ℕ) [NeZero n],
      let r := Nat.gcd n (Nat.card F - 1)
      (S F n).Normal ∧ (Z F n).Normal ∧
      Nat.card (S F n ⊓ Z F n : Subgroup (GL (Fin n) F)) = r ∧
      Nat.card (S F n ⊔ Z F n : Subgroup (GL (Fin n) F)) * r = Nat.card (S F n) * (Nat.card F - 1) ∧
      Nat.card (S F n ⊔ Z F n : Subgroup (GL (Fin n) F)) * r = Nat.card (GL (Fin n) F) ∧
      ((S F n).IsComplement' (Z F n) ↔ r = 1)) ∧
    (∀ (F : Type u) [Field F] [Finite F],
      (Nat.card F = 4 → (S F 2).IsComplement' (Z F 2)) ∧
      (Odd (Nat.card F) → ¬ (S F 2).IsComplement' (Z F 2)) ∧
      (Nat.card F = 4 ∨ Nat.card F = 7 → ¬ (S F 3).IsComplement' (Z F 3))) ∧
    -- the complement that always works
    (∀ (F : Type u) [Field F] (n : ℕ) [NeZero n],
      ∃ D : Subgroup (GL (Fin n) F),
        (∀ g, g ∈ D ↔ ∃ d : Fˣ,
          (g : Matrix (Fin n) (Fin n) F) = diagonal (Pi.mulSingle 0 (d : F))) ∧
        (S F n).IsComplement' D ∧ (D.Normal ↔ n = 1 ∨ Nat.card F = 2)) := by
  refine ⟨?_, fun F _ _ n _ => ?_, fun F _ _ => ?_, fun F _ n _ => ?_⟩
  · have hZS : Z (ZMod 3) 2 ≤ S (ZMod 3) 2 := by
      rintro _ ⟨c, rfl⟩
      show GeneralLinearGroup.det (sc (ZMod 3) 2 c) = 1
      rw [det_sc]
      exact (by decide : ∀ c : (ZMod 3)ˣ, c ^ 2 = 1) c
    have hsup : S (ZMod 3) 2 ⊔ Z (ZMod 3) 2 = S (ZMod 3) 2 := sup_eq_left.2 hZS
    have h := finite_part (F := ZMod 3) (n := 2)
    simp only [Nat.card_zmod] at h
    obtain ⟨_, _, hGL, hc⟩ := h
    have r2 : Nat.gcd 2 (3 - 1) = 2 := by decide
    have cGL : Nat.card (GL (Fin 2) (ZMod 3)) = 48 := by
      rw [card_GL_field, ZMod.card]; decide
    rw [r2, cGL] at hGL
    refine ⟨?_, ?_, by omega, hsup, by rw [hc, r2]; decide⟩
    · have hm : sc (ZMod 3) 2 (-1) ∈ Z (ZMod 3) 2 := ⟨_, rfl⟩
      have hv : (sc (ZMod 3) 2 (-1) : Matrix (Fin 2) (Fin 2) (ZMod 3)) = !![2, 0; 0, 2] := by
        show scalar (Fin 2) ((-1 : (ZMod 3)ˣ) : ZMod 3) = _
        ext i j; fin_cases i <;> fin_cases j <;> decide
      refine ⟨_, ⟨hZS hm, hm⟩, hv, fun e => ?_⟩
      rw [e, Units.val_one] at hv
      have := congrFun (congrFun hv 0) 0
      exact absurd this (by decide)
    · refine ⟨GeneralLinearGroup.mkOfDetNeZero !![2, 0; 0, 1]
        (by rw [det_fin_two_of]; decide), rfl, fun hm => ?_⟩
      rw [hsup] at hm
      have hm : GeneralLinearGroup.det (GeneralLinearGroup.mkOfDetNeZero
        (!![2, 0; 0, 1] : Matrix (Fin 2) (Fin 2) (ZMod 3))
        (by rw [det_fin_two_of]; decide)) = 1 := hm
      have := congrArg Units.val hm
      rw [GeneralLinearGroup.val_det_apply] at this
      change (!![2, 0; 0, 1] : Matrix (Fin 2) (Fin 2) (ZMod 3)).det = 1 at this
      rw [det_fin_two_of] at this
      exact absurd this (by decide)
  · exact ⟨inferInstance, inferInstance, finite_part⟩
  · have key (n : ℕ) [NeZero n] := (finite_part (F := F) (n := n)).2.2.2
    refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩
    · rw [key 2, h]; decide
    · rw [key 2]
      have : 2 ∣ Nat.card F - 1 := by
        obtain ⟨k, hk⟩ := h; omega
      rw [Nat.gcd_eq_left this]; decide
    · rw [key 3]
      rcases h with h | h <;> rw [h] <;> decide
  · refine ⟨(dg F n).range, fun g => ?_, dg_complement, by
      rw [dg_normal_iff, subsingleton_units_iff]⟩
    constructor
    · rintro ⟨d, rfl⟩; exact ⟨d, rfl⟩
    · rintro ⟨d, h⟩; exact ⟨d, Units.ext h.symm⟩

/-! ### GL₂(F₃) is not SL₂(F₃) × C₂ -/

abbrev G3 := GL (Fin 2) (ZMod 3)

lemma centre3 (g : G3) : g ∈ Subgroup.center G3 ↔ g = 1 ∨ g = -1 := by
  constructor
  · intro h
    rw [Subgroup.mem_center_iff] at h
    have u := congrArg Units.val (h (GeneralLinearGroup.mkOfDetNeZero !![1, 1; 0, 1]
      (by rw [det_fin_two_of]; decide)))
    have l := congrArg Units.val (h (GeneralLinearGroup.mkOfDetNeZero !![1, 0; 1, 1]
      (by rw [det_fin_two_of]; decide)))
    have d : (g : Matrix (Fin 2) (Fin 2) (ZMod 3)).det ≠ 0 := g.det_ne_zero
    have key : ∀ a b c e : ZMod 3, (!![a, b; c, e]).det ≠ 0 →
        !![1, 1; 0, 1] * !![a, b; c, e] = !![a, b; c, e] * !![1, 1; 0, 1] →
        !![1, 0; 1, 1] * !![a, b; c, e] = !![a, b; c, e] * !![1, 0; 1, 1] →
        !![a, b; c, e] = 1 ∨ !![a, b; c, e] = -1 := by
      simp only [det_fin_two_of]
      decide +kernel
    have e := eta_fin_two (g : Matrix (Fin 2) (Fin 2) (ZMod 3))
    rcases key (g 0 0) (g 0 1) (g 1 0) (g 1 1) (e ▸ d) (e ▸ u) (e ▸ l) with h' | h'
    · exact Or.inl (Units.ext (e.trans h'))
    · exact Or.inr (Units.ext (e.trans h'))
  · rintro (rfl | rfl)
    · exact one_mem _
    · rw [Subgroup.mem_center_iff]; intro x; simp

lemma prod_center {H K : Type*} [Group H] [Group K] (h : H) (k : K) :
    (h, k) ∈ Subgroup.center (H × K) ↔ h ∈ Subgroup.center H ∧ k ∈ Subgroup.center K := by
  simp only [Subgroup.mem_center_iff, Prod.forall, Prod.mk_mul_mk, Prod.mk.injEq]
  exact ⟨fun x => ⟨fun a => (x a 1).1, fun b => (x 1 b).2⟩, fun x a b => ⟨x.1 a, x.2 b⟩⟩

lemma neg_one_ne : (-1 : G3) ≠ 1 := fun h => by
  have := congrArg (fun g : G3 => (g : Matrix (Fin 2) (Fin 2) (ZMod 3)) 0 0) h
  exact absurd this (by decide)

lemma cardG3 : Nat.card G3 = 48 := by rw [card_GL_field, ZMod.card]; decide

lemma cardSL3 : Nat.card (SpecialLinearGroup (Fin 2) (ZMod 3)) = 24 := by
  rw [Nat.card_eq_fintype_card]; decide +kernel

instance : Fact (Even (Fintype.card (Fin 2))) := ⟨by decide⟩

abbrev SL3 := SpecialLinearGroup (Fin 2) (ZMod 3)

lemma neg_one_central : (-1 : SL3) ∈ Subgroup.center SL3 :=
  Subgroup.mem_center_iff.2 fun x => by rw [mul_neg_one, neg_one_mul]

lemma four_le_center : 4 ≤ Nat.card (Subgroup.center (SL3 × Multiplicative (ZMod 2))) := by
  have z1 : (-1 : SL3) ≠ 1 := by decide
  let f : Fin 2 × Multiplicative (ZMod 2) → Subgroup.center (SL3 × Multiplicative (ZMod 2)) :=
    fun p => ⟨(![1, -1] p.1, p.2), by
      rw [prod_center]
      refine ⟨?_, ?_⟩
      · obtain ⟨i, _⟩ := p
        fin_cases i
        · exact one_mem _
        · exact neg_one_central
      · rw [Subgroup.mem_center_iff]; intro x; exact mul_comm _ _⟩
  have inj : Function.Injective f := by
    rintro ⟨i, a⟩ ⟨j, b⟩ h
    have h := congrArg Subtype.val h
    simp only [f, Prod.mk.injEq] at h
    obtain ⟨h1, h2⟩ := h
    subst h2
    fin_cases i <;> fin_cases j
    · rfl
    · exact absurd h1.symm z1
    · exact absurd h1 z1
    · rfl
  have four := Nat.card_le_card_of_injective f inj
  rw [Nat.card_prod, Nat.card_fin, Nat.card_congr Multiplicative.toAdd, Nat.card_zmod] at four
  exact four

lemma centerG3_card : Nat.card (Subgroup.center G3) = 2 := by
  rw [Nat.card_eq_two_iff]
  refine ⟨1, ⟨-1, (centre3 _).2 (Or.inr rfl)⟩, fun h => neg_one_ne (congrArg Subtype.val h).symm,
    Set.eq_univ_of_forall fun x => ?_⟩
  rcases (centre3 x.1).1 x.2 with h | h
  · exact Or.inl (Subtype.ext h)
  · exact Or.inr (Subtype.ext h)

lemma not_iso_sl : ¬ Nonempty (G3 ≃* SL3 × Multiplicative (ZMod 2)) := by
  rintro ⟨e⟩
  have := Nat.card_congr (Subgroup.centerCongr e).toEquiv
  have := four_le_center
  have := centerG3_card
  omega

/-- grp.linear.false-gl-isomorphic-to-sl-times-units.witness -/
theorem glNotIsoSlTimesUnits :
    Nat.card G3 = 48 ∧
    (∀ g : G3, g ∈ Subgroup.center G3 ↔ g = 1 ∨ g = -1) ∧
    Nat.card (Subgroup.center G3) = 2 ∧
    (∀ (H K : Type) [Group H] [Group K] (h : H) (k : K),
      (h, k) ∈ Subgroup.center (H × K) ↔ h ∈ Subgroup.center H ∧ k ∈ Subgroup.center K) ∧
    4 ≤ Nat.card (Subgroup.center
      (SpecialLinearGroup (Fin 2) (ZMod 3) × Multiplicative (ZMod 2))) ∧
    ¬ Nonempty (G3 ≃* SpecialLinearGroup (Fin 2) (ZMod 3) × Multiplicative (ZMod 2)) ∧
    -- conjugation by `diag(2, 1)` moves an element of `SL₂(F₃)`
    (∃ d s : G3, (d : Matrix (Fin 2) (Fin 2) (ZMod 3)) = !![2, 0; 0, 1] ∧
      s ∈ S (ZMod 3) 2 ∧ d * s * d⁻¹ ≠ s) ∧
    -- no complement of `SL₂(F₃)` is normal
    (∀ N : Subgroup G3, N.Normal → ¬ (S (ZMod 3) 2).IsComplement' N) := by
  refine ⟨cardG3, centre3, centerG3_card, fun H K _ _ h k => prod_center h k, four_le_center,
    not_iso_sl, ?_, ?_⟩
  · let d : G3 := GeneralLinearGroup.mkOfDetNeZero !![2, 0; 0, 1] (by rw [det_fin_two_of]; decide)
    let s : G3 := GeneralLinearGroup.mkOfDetNeZero !![1, 1; 0, 1] (by rw [det_fin_two_of]; decide)
    refine ⟨d, s, rfl, ?_, fun h => ?_⟩
    · show GeneralLinearGroup.det s = 1
      refine Units.ext ?_
      rw [GeneralLinearGroup.val_det_apply]
      change (!![1, 1; 0, 1] : Matrix (Fin 2) (Fin 2) (ZMod 3)).det = 1
      rw [det_fin_two_of]; decide
    · have h' := congrArg Units.val (mul_inv_eq_iff_eq_mul.1 h)
      change (!![2, 0; 0, 1] * !![1, 1; 0, 1] : Matrix (Fin 2) (Fin 2) (ZMod 3))
        = !![1, 1; 0, 1] * !![2, 0; 0, 1] at h'
      have := congrFun (congrFun h' 0) 1
      exact absurd this (by decide)
  · intro N hN hc
    have eS : S (ZMod 3) 2 = (SpecialLinearGroup.toGL : SpecialLinearGroup (Fin 2) (ZMod 3) →* G3).range := by
      ext g
      constructor
      · intro h
        have h : GeneralLinearGroup.det g = 1 := h
        have h' := congrArg Units.val h
        rw [GeneralLinearGroup.val_det_apply] at h'
        exact ⟨⟨g, h'⟩, Units.ext rfl⟩
      · rintro ⟨s, rfl⟩
        show GeneralLinearGroup.det (SpecialLinearGroup.toGL s) = 1
        exact SpecialLinearGroup.coeToGL_det s
    have cS : Nat.card (S (ZMod 3) 2) = 24 := by
      rw [eS, ← cardSL3]
      exact (Nat.card_congr (MonoidHom.ofInjective SpecialLinearGroup.toGL_injective).toEquiv).symm
    have cN : Nat.card N = 2 := by
      have h48 : Nat.card (S (ZMod 3) 2) * Nat.card N = Nat.card G3 := hc.card_mul_card
      rw [cS, cardG3] at h48
      exact Nat.eq_of_mul_eq_mul_left (by norm_num : 0 < 24) (h48.trans (by norm_num))
    have comm : ∀ (s : S (ZMod 3) 2) (n : N), Commute (s : G3) n := fun s n =>
      Subgroup.commute_of_normal_of_disjoint _ _ inferInstance hN hc.disjoint _ _ s.2 n.2
    let φ : S (ZMod 3) 2 × N →* G3 :=
      MonoidHom.noncommCoprod (S (ZMod 3) 2).subtype N.subtype comm
    have bij : Function.Bijective φ := hc
    let a : S (ZMod 3) 2 ≃* SpecialLinearGroup (Fin 2) (ZMod 3) :=
      (MulEquiv.subgroupCongr eS).trans
        (MonoidHom.ofInjective SpecialLinearGroup.toGL_injective).symm
    have c2 : Nat.card (Multiplicative (ZMod 2)) = 2 := by
      rw [Nat.card_congr Multiplicative.toAdd, Nat.card_zmod]
    let b : N ≃* Multiplicative (ZMod 2) := mulEquivOfPrimeCardEq (p := 2) cN c2
    exact not_iso_sl ⟨(MulEquiv.ofBijective φ bij).symm.trans (a.prodCongr b)⟩

/-! ### GL₂(F₃) is not S₄ × C₂ -/

abbrev M3 := Matrix (Fin 2) (Fin 2) (ZMod 3)

def pt : Fin 4 → Fin 2 → ZMod 3 := ![![1, 0], ![0, 1], ![1, 1], ![1, 2]]

def idx (w : Fin 2 → ZMod 3) : Fin 4 :=
  if w 1 = 0 then 0 else if w 0 = 0 then 1 else if w 0 = w 1 then 2 else 3

def act (A : M3) (i : Fin 4) : Fin 4 := idx (A *ᵥ pt i)

lemma idx_smul : ∀ (c : ZMod 3) (w : Fin 2 → ZMod 3), c ≠ 0 → idx (c • w) = idx w := by decide
lemma pt_idx : ∀ w : Fin 2 → ZMod 3, w ≠ 0 → ∃ c : ZMod 3, c ≠ 0 ∧ w = c • pt (idx w) := by decide
lemma pt_ne : ∀ i, pt i ≠ 0 := by decide
lemma idx_pt : ∀ i, idx (pt i) = i := by decide

lemma act_mul (g h : G3) (i : Fin 4) :
    act ((g * h : G3) : M3) i = act (g : M3) (act (h : M3) i) := by
  have hne : (h : M3) *ᵥ pt i ≠ 0 := fun e => by
    have := congrArg (fun w => ((h⁻¹ : G3) : M3) *ᵥ w) e
    rw [mulVec_mulVec, Units.inv_mul, one_mulVec, mulVec_zero] at this
    exact pt_ne i this
  obtain ⟨c, hc, e⟩ := pt_idx _ hne
  unfold act
  rw [Units.val_mul, ← mulVec_mulVec]
  conv_lhs => rw [e, mulVec_smul, idx_smul c _ hc]

lemma act_one (i : Fin 4) : act 1 i = i := by rw [act, one_mulVec, idx_pt]

def φ3 : G3 →* Equiv.Perm (Fin 4) where
  toFun g :=
    { toFun := act g
      invFun := act ((g⁻¹ : G3) : M3)
      left_inv := fun i => by rw [← act_mul, inv_mul_cancel, Units.val_one, act_one]
      right_inv := fun i => by rw [← act_mul, mul_inv_cancel, Units.val_one, act_one] }
  map_one' := Equiv.ext fun i => act_one i
  map_mul' g h := Equiv.ext fun i => act_mul g h i

lemma φ3_one_iff (g : G3) : φ3 g = 1 ↔ g = 1 ∨ g = -1 := by
  constructor
  · intro h
    have h' : ∀ i, act (g : M3) i = i := fun i => by
      have := DFunLike.congr_fun h i
      exact this
    have key : ∀ a b c e : ZMod 3, (!![a, b; c, e]).det ≠ 0 →
        (∀ i, act !![a, b; c, e] i = i) → !![a, b; c, e] = 1 ∨ !![a, b; c, e] = -1 := by
      simp only [det_fin_two_of]
      decide +kernel
    have e := eta_fin_two (g : M3)
    have d : (g : M3).det ≠ 0 := g.det_ne_zero
    rcases key (g 0 0) (g 0 1) (g 1 0) (g 1 1) (e ▸ d) (e ▸ h') with k | k
    · exact Or.inl (Units.ext (e.trans k))
    · exact Or.inr (Units.ext (e.trans k))
  · rintro (rfl | rfl)
    · exact map_one _
    · refine Equiv.ext fun i => ?_
      show act (-1) i = i
      revert i; decide +kernel

lemma φ3_surj : Function.Surjective φ3 := by
  have k : Nat.card φ3.ker = 2 := by
    rw [Nat.card_eq_two_iff]
    refine ⟨1, ⟨-1, (φ3_one_iff _).2 (Or.inr rfl)⟩,
      fun h => neg_one_ne (congrArg Subtype.val h).symm, Set.eq_univ_of_forall fun x => ?_⟩
    rcases (φ3_one_iff x.1).1 x.2 with h | h
    · exact Or.inl (Subtype.ext h)
    · exact Or.inr (Subtype.ext h)
  have r := Subgroup.card_mul_index φ3.ker
  rw [k, Subgroup.index_ker, cardG3] at r
  rw [← MonoidHom.range_eq_top]
  apply Subgroup.eq_top_of_card_eq
  rw [Nat.card_perm, Nat.card_fin]
  show _ = 24
  omega

lemma order8_iff (g : G3) : orderOf g = 8 ↔ g ^ 8 = 1 ∧ g ^ 4 ≠ 1 := by
  constructor
  · intro h
    refine ⟨h ▸ pow_orderOf_eq_one g, fun e => ?_⟩
    have := orderOf_dvd_of_pow_eq_one e
    rw [h] at this
    exact absurd this (by decide)
  · rintro ⟨h8, h4⟩
    exact orderOf_eq_prime_pow (p := 2) (n := 2) h4 h8

lemma four_cycle_iff : ∀ σ : Equiv.Perm (Fin 4), σ.cycleType = {4} ↔ σ ^ 4 = 1 ∧ σ ^ 2 ≠ 1 := by
  decide +kernel

lemma mat_key (g : G3) : (φ3 g ^ 4 = 1 ∧ φ3 g ^ 2 ≠ 1) ↔ (g ^ 8 = 1 ∧ g ^ 4 ≠ 1) := by
  have key : ∀ a b c e : ZMod 3, (!![a, b; c, e]).det ≠ 0 →
      (((!![a, b; c, e] ^ 4 = 1 ∨ !![a, b; c, e] ^ 4 = -1) ∧
        ¬ (!![a, b; c, e] ^ 2 = 1 ∨ !![a, b; c, e] ^ 2 = -1)) ↔
      (!![a, b; c, e] ^ 8 = 1 ∧ !![a, b; c, e] ^ 4 ≠ 1)) := by
    simp only [det_fin_two_of]
    decide +kernel
  have e := eta_fin_two (g : M3)
  have d : (g : M3).det ≠ 0 := g.det_ne_zero
  have k := key (g 0 0) (g 0 1) (g 1 0) (g 1 1) (e ▸ d)
  rw [← e] at k
  rw [← map_pow, ← map_pow, Ne, φ3_one_iff, φ3_one_iff]
  simp only [Ne, Units.ext_iff, Units.val_pow_eq_pow_val, Units.val_one, Units.val_neg]
  exact k

attribute [local irreducible] φ3 in
/-- grp.linear.false-gl2-f3-is-s4-times-c2.witness -/
theorem glTwoF3NotS4TimesC2 :
    (∃ h : G3, (h : M3) = !![0, 1; 1, 1] ∧ orderOf h = 8) ∧
    (∀ x : Equiv.Perm (Fin 4) × Multiplicative (ZMod 2), orderOf x ≠ 8) ∧
    ¬ Nonempty (G3 ≃* Equiv.Perm (Fin 4) × Multiplicative (ZMod 2)) ∧
    ∃ φ : G3 →* Equiv.Perm (Fin 4), Function.Surjective φ ∧ (∀ g, φ g = 1 ↔ g = 1 ∨ g = -1) ∧
      (∀ g, (φ g).cycleType = {4} ↔ orderOf g = 8) ∧
      Nat.card {g : G3 // orderOf g = 8} = 12 ∧
      ¬ ∃ H : Subgroup G3, Function.Bijective (φ.comp H.subtype) := by
  let h : G3 := GeneralLinearGroup.mkOfDetNeZero !![0, 1; 1, 1] (by rw [det_fin_two_of]; decide)
  have h8 : orderOf h = 8 := by
    rw [order8_iff]
    simp only [Ne, Units.ext_iff, Units.val_pow_eq_pow_val, Units.val_one]
    show (!![0, 1; 1, 1] : M3) ^ 8 = 1 ∧ ¬ (!![0, 1; 1, 1] : M3) ^ 4 = 1
    decide +kernel
  have no : ∀ x : Equiv.Perm (Fin 4) × Multiplicative (ZMod 2), orderOf x ≠ 8 := by
    intro x hx
    have : ∀ y : Equiv.Perm (Fin 4) × Multiplicative (ZMod 2), y ^ 12 = 1 := by decide +kernel
    have d := orderOf_dvd_of_pow_eq_one (this x)
    rw [hx] at d
    exact absurd d (by decide)
  have iff8 : ∀ g, (φ3 g).cycleType = {4} ↔ orderOf g = 8 := fun g => by
    rw [four_cycle_iff, mat_key, order8_iff]
  refine ⟨⟨h, rfl, h8⟩, no, ?_, φ3, φ3_surj, φ3_one_iff, iff8, ?_, ?_⟩
  · rintro ⟨e⟩
    exact no (e h) (by rw [MulEquiv.orderOf_eq, h8])
  · have c : (Finset.univ.filter (fun A : M3 => A.det ≠ 0 ∧ A ^ 8 = 1 ∧ A ^ 4 ≠ 1)).card = 12 := by
      decide +kernel
    rw [← c, ← Fintype.card_subtype, ← Nat.card_eq_fintype_card]
    have key : ∀ g : G3, orderOf g = 8 ↔ (g : M3) ^ 8 = 1 ∧ (g : M3) ^ 4 ≠ 1 := fun g => by
      rw [order8_iff]
      simp only [Ne, Units.ext_iff, Units.val_pow_eq_pow_val, Units.val_one]
    exact Nat.card_congr
      { toFun := fun g => ⟨(g.1 : M3), g.1.det_ne_zero, (key _).1 g.2⟩
        invFun := fun A => ⟨GeneralLinearGroup.mkOfDetNeZero A.1 A.2.1, (key _).2 A.2.2⟩
        left_inv := fun g => Subtype.ext (Units.ext rfl)
        right_inv := fun A => Subtype.ext rfl }
  · rintro ⟨H, inj, surj⟩
    have c4 : (finRotate 4).cycleType = {4} := by decide
    obtain ⟨g, hg⟩ := surj (finRotate 4)
    have hg : φ3 g.1 = finRotate 4 := hg
    have o : orderOf g.1 = 8 := (iff8 _).1 (hg ▸ c4)
    have k : φ3 (g.1 ^ 4) = 1 := by
      rw [map_pow, hg]
      decide
    have e : g ^ 4 = 1 := by
      apply inj
      rw [map_one]
      exact k
    have : g.1 ^ 4 = 1 := congrArg Subtype.val e
    exact ((order8_iff _).1 o).2 this

/-! ### Heisenberg over F₂ is not Q₈ -/

section Heisenberg
open HeisenbergGroup QuaternionGroup

/-- grp.linear.false-heisenberg-over-f2-is-q8.witness -/
theorem heisenbergTwoNotQuaternion :
    Nat.card {g : heis (ZMod 2) // orderOf g = 2} = 5 ∧
    Nat.card {g : QuaternionGroup 2 // orderOf g = 2} = 1 ∧
    orderOf (a 2 : QuaternionGroup 2) = 2 ∧
    ¬ Nonempty (heis (ZMod 2) ≃* QuaternionGroup 2) ∧
    Nonempty (heis (ZMod 2) ≃* DihedralGroup 4) ∧
    ¬ Nonempty (DihedralGroup 4 ≃* QuaternionGroup 2) ∧
    (∀ x y z : ZMod 2, el x y z ^ 2 = el 0 0 (x * y) ∧ (el x y z ^ 2 = 1 ↔ x * y = 0)) ∧
    Nat.card {v : ZMod 2 × ZMod 2 // v.1 * v.2 = 0} = 3 ∧ Nat.card (ZMod 2 × ZMod 2) = 4 ∧
    (∀ g : heis (ZMod 2), g ∈ Subgroup.center (heis (ZMod 2)) ↔ ∃ c, g = el 0 0 c) ∧
    (∀ g : QuaternionGroup 2, g ∉ Subgroup.center (QuaternionGroup 2) → g ^ 2 = a 2) := by
  have h5 := HeisenbergPowers.heisenbergOverPrimeFields.{0}.2.2.1
  have d4 := HeisenbergPowers.heisenbergOverPrimeFields.{0}.2.2.2.2
  have q1 : Nat.card {g : QuaternionGroup 2 // orderOf g = 2} = 1 := by
    have e : ∀ g : QuaternionGroup 2, orderOf g = 2 ↔ g ^ 2 = 1 ∧ g ≠ 1 := fun g =>
      orderOf_eq_prime_iff
    rw [Nat.card_congr (Equiv.subtypeEquivRight e), Nat.card_eq_fintype_card]
    decide
  have niso : ¬ Nonempty (heis (ZMod 2) ≃* QuaternionGroup 2) := by
    rintro ⟨f⟩
    have : Nat.card {g : heis (ZMod 2) // orderOf g = 2} =
        Nat.card {g : QuaternionGroup 2 // orderOf g = 2} :=
      Nat.card_congr (f.toEquiv.subtypeEquiv fun g => by
        rw [MulEquiv.toEquiv_eq_coe, MulEquiv.coe_toEquiv, MulEquiv.orderOf_eq])
    rw [h5, q1] at this
    exact absurd this (by decide)
  have sq : ∀ x y z : ZMod 2, el x y z ^ 2 = el 0 0 (x * y) := by
    intro x y z
    rw [pow_two, el_mul, el_inj]
    revert x y z; decide
  refine ⟨h5, q1, orderOf_eq_prime (by decide) (by decide), niso, d4, fun ⟨f⟩ => ?_,
    fun x y z => ⟨sq x y z, ?_⟩, ?_, by rw [Nat.card_prod, Nat.card_zmod],
    fun g => by rw [center_eq]; rfl, fun g hg => ?_⟩
  · obtain ⟨e⟩ := d4
    exact niso ⟨e.trans f⟩
  · rw [sq, el_one, el_inj]; simp
  · rw [Nat.card_eq_fintype_card]; decide
  · rw [Subgroup.mem_center_iff] at hg
    revert hg g; decide

end Heisenberg

/-! ### A second non-abelian group of order p³ -/

section Affine
open HeisenbergGroup
variable (p : ℕ) [hp : Fact p.Prime]

abbrev red : ZMod (p ^ 2) →+* ZMod p := ZMod.castHom (dvd_pow_self p two_ne_zero) (ZMod p)

instance : NeZero (p ^ 2) := ⟨pow_ne_zero _ hp.out.ne_zero⟩

/-- The maps `x ↦ u x + t` of `ℤ/p²` with `u ≡ 1 mod p`. -/
def Mg : Subgroup (Equiv.Perm (ZMod (p ^ 2))) where
  carrier := {f | ∃ u t : ZMod (p ^ 2), red p u = 1 ∧ ∀ x, f x = u * x + t}
  mul_mem' := by
    rintro f g ⟨u, t, hu, hf⟩ ⟨v, w, hv, hg⟩
    refine ⟨u * v, u * w + t, by rw [map_mul, hu, hv, one_mul], fun x => ?_⟩
    rw [Equiv.Perm.mul_apply, hg, hf]; ring
  one_mem' := ⟨1, 0, map_one _, fun x => by simp⟩
  inv_mem' := by
    intro f hf
    have pw : ∀ n : ℕ, ∃ u t : ZMod (p ^ 2), red p u = 1 ∧ ∀ x, (f ^ n) x = u * x + t := by
      intro n
      induction n with
      | zero => exact ⟨1, 0, map_one _, fun x => by simp⟩
      | succ n ih =>
        obtain ⟨u, t, hu, h⟩ := ih
        obtain ⟨v, w, hv, hg⟩ := hf
        refine ⟨u * v, u * w + t, by rw [map_mul, hu, hv, one_mul], fun x => ?_⟩
        rw [pow_succ f n, Equiv.Perm.mul_apply, hg, h]; ring
    have : f⁻¹ = f ^ (orderOf f - 1) := by
      apply inv_eq_of_mul_eq_one_right
      rw [← pow_succ', Nat.sub_add_cancel (orderOf_pos f), pow_orderOf_eq_one]
    show ∃ u t : ZMod (p ^ 2), red p u = 1 ∧ ∀ x, f⁻¹ x = u * x + t
    rw [this]; exact pw _

lemma card_units_red : Nat.card {u : ZMod (p ^ 2) // red p u = 1} = p := by
  have surj : Function.Surjective (red p) := ZMod.ringHom_surjective _
  have e : {u : ZMod (p ^ 2) // red p u = 1} ≃ (red p).toAddMonoidHom.ker :=
    (Equiv.subRight 1).subtypeEquiv fun u => by
      simp [AddMonoidHom.mem_ker, sub_eq_zero]
  rw [Nat.card_congr e]
  have h := AddSubgroup.card_mul_index (red p).toAddMonoidHom.ker
  rw [AddSubgroup.index_ker, AddMonoidHom.range_eq_top.2 surj, AddSubgroup.card_top,
    Nat.card_zmod, Nat.card_zmod] at h
  exact Nat.eq_of_mul_eq_mul_right hp.out.pos (h.trans (pow_two p))

lemma unit_of_red {u : ZMod (p ^ 2)} (hu : red p u = 1) : IsUnit u := by
  have h : red p (u - 1) = 0 := by rw [map_sub, hu, map_one, sub_self]
  have h2 : (p : ZMod (p ^ 2)) ∣ u - 1 := by
    have : ((u - 1).val : ZMod p) = 0 := by
      rw [← map_natCast (red p), ZMod.natCast_zmod_val]; exact h
    rw [ZMod.natCast_eq_zero_iff] at this
    obtain ⟨k, hk⟩ := this
    refine ⟨k, ?_⟩
    rw [← ZMod.natCast_zmod_val (u - 1), hk, Nat.cast_mul]
  have nil : IsNilpotent (u - 1) := by
    obtain ⟨k, hk⟩ := h2
    refine ⟨2, ?_⟩
    have z : (p : ZMod (p ^ 2)) ^ 2 = 0 := by
      rw [← Nat.cast_pow, ZMod.natCast_self]
    rw [hk, mul_pow, z, zero_mul]
  have := nil.isUnit_one_add
  rwa [add_sub_cancel] at this

/-- `x ↦ u x + t` as a permutation. -/
noncomputable def aff (u t : ZMod (p ^ 2)) (hu : red p u = 1) : Equiv.Perm (ZMod (p ^ 2)) :=
  (unit_of_red p hu).unit.mulLeft.trans (Equiv.addRight t)

lemma aff_apply (u t : ZMod (p ^ 2)) (hu : red p u = 1) (x) : aff p u t hu x = u * x + t := rfl

lemma aff_mem (u t : ZMod (p ^ 2)) (hu : red p u = 1) : aff p u t hu ∈ Mg p :=
  ⟨u, t, hu, fun _ => rfl⟩

lemma card_Mg : Nat.card (Mg p) = p ^ 3 := by
  let F : {u : ZMod (p ^ 2) // red p u = 1} × ZMod (p ^ 2) → Mg p :=
    fun v => ⟨aff p v.1.1 v.2 v.1.2, aff_mem p _ _ _⟩
  have bij : Function.Bijective F := by
    constructor
    · rintro ⟨⟨u, hu⟩, t⟩ ⟨⟨v, hv⟩, w⟩ h
      have h := congrArg Subtype.val h
      have h0 := DFunLike.congr_fun h 0
      have h1 := DFunLike.congr_fun h 1
      simp only [F, aff_apply, mul_zero, zero_add, mul_one] at h0 h1
      subst h0
      exact Prod.ext (Subtype.ext (add_right_cancel h1)) rfl
    · rintro ⟨f, u, t, hu, h⟩
      exact ⟨(⟨u, hu⟩, t), Subtype.ext (Equiv.ext fun x => (h x).symm)⟩
  rw [← Nat.card_congr (Equiv.ofBijective F bij), Nat.card_prod, card_units_red, Nat.card_zmod]
  ring

lemma red_one_add : red p (1 + (p : ZMod (p ^ 2))) = 1 := by
  rw [map_add, map_one, map_natCast, ZMod.natCast_self, add_zero]

lemma p_ne : (p : ZMod (p ^ 2)) ≠ 0 := by
  rw [Ne, ZMod.natCast_eq_zero_iff]
  intro h
  have h1 := Nat.le_of_dvd hp.out.pos h
  have h2 := hp.out.one_lt
  nlinarith

/-- The translations. -/
noncomputable def tr : Multiplicative (ZMod (p ^ 2)) →* Mg p where
  toFun t := ⟨aff p 1 t.toAdd (map_one _), aff_mem p _ _ _⟩
  map_one' := Subtype.ext (Equiv.ext fun x => by simp [aff_apply])
  map_mul' a b := Subtype.ext (Equiv.ext fun x => by
    rw [Subgroup.coe_mul, Equiv.Perm.mul_apply]; simp [aff_apply]; ring)

lemma tr_inj : Function.Injective (tr p) := fun a b h => by
  have := DFunLike.congr_fun (congrArg Subtype.val h) 0
  simpa [tr, aff_apply] using this

lemma tr_order : orderOf (tr p (Multiplicative.ofAdd 1)) = p ^ 2 := by
  rw [orderOf_injective (tr p) (tr_inj p), orderOf_ofAdd_eq_addOrderOf, ZMod.addOrderOf_one]

lemma Mg_split : ∃ N K : Subgroup (Mg p), N.Normal ∧ IsCyclic N ∧ Nat.card N = p ^ 2 ∧
    (∀ f : Mg p, f ∈ N ↔ ∃ t : ZMod (p ^ 2), ∀ x, f.1 x = x + t) ∧
    IsCyclic K ∧ Nat.card K = p ∧ N.IsComplement' K := by
  let N : Subgroup (Mg p) := (tr p).range
  let K : Subgroup (Mg p) := (MulAction.stabilizer (Equiv.Perm (ZMod (p ^ 2))) (0 : ZMod (p ^ 2))).comap
    (Mg p).subtype
  have memN : ∀ f : Mg p, f ∈ N ↔ ∃ t : ZMod (p ^ 2), ∀ x, f.1 x = x + t := by
    intro f
    constructor
    · rintro ⟨t, rfl⟩
      exact ⟨t.toAdd, fun x => by simp [tr, aff_apply]⟩
    · rintro ⟨t, h⟩
      refine ⟨Multiplicative.ofAdd t, Subtype.ext (Equiv.ext fun x => ?_)⟩
      rw [h]; simp [tr, aff_apply]
  have memK : ∀ f : Mg p, f ∈ K ↔ f.1 0 = 0 := fun f => Iff.rfl
  have cN : Nat.card N = p ^ 2 := by
    rw [← Nat.card_congr (MonoidHom.ofInjective (tr_inj p)).toEquiv,
      Nat.card_congr Multiplicative.toAdd, Nat.card_zmod]
  have cK : Nat.card K = p := by
    let F : {u : ZMod (p ^ 2) // red p u = 1} → K :=
      fun u => ⟨⟨aff p u.1 0 u.2, aff_mem p _ _ _⟩, by rw [memK]; simp [aff_apply]⟩
    have bij : Function.Bijective F := by
      constructor
      · rintro ⟨u, hu⟩ ⟨v, hv⟩ h
        have h1 := DFunLike.congr_fun (congrArg (fun k : K => k.1.1) h) 1
        exact Subtype.ext (by simpa [F, aff_apply] using h1)
      · rintro ⟨⟨f, u, t, hu, h⟩, k⟩
        rw [memK] at k
        change f 0 = 0 at k
        rw [h, mul_zero, zero_add] at k
        refine ⟨⟨u, hu⟩, Subtype.ext (Subtype.ext (Equiv.ext fun x => ?_))⟩
        show u * x + 0 = f x
        rw [h, k]
    rw [← Nat.card_congr (Equiv.ofBijective F bij), card_units_red]
  have nN : N.Normal := by
    constructor
    intro n hn g
    obtain ⟨t, ht⟩ := (memN n).1 hn
    obtain ⟨u, s, hu, hg⟩ := g.2
    rw [memN]
    refine ⟨u * t, fun x => ?_⟩
    have back : u * (g⁻¹ : Mg p).1 x + s = x := by
      rw [← hg, Subgroup.coe_inv, Equiv.Perm.coe_inv, Equiv.apply_symm_apply]
    rw [Subgroup.coe_mul, Subgroup.coe_mul, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, hg, ht]
    linear_combination back
  refine ⟨N, K, nN, isCyclic_of_surjective (tr p).rangeRestrict (tr p).rangeRestrict_surjective, cN, memN, isCyclic_of_prime_card cK, cK, ?_⟩
  refine Subgroup.isComplement'_of_card_mul_and_disjoint (by rw [cN, cK, card_Mg]; ring) ?_
  rw [disjoint_iff, eq_bot_iff]
  intro f hf
  obtain ⟨t, ht⟩ := (memN f).1 hf.1
  have k := (memK f).1 hf.2
  rw [ht, zero_add] at k
  exact Subtype.ext (Equiv.ext fun x => by rw [ht, k, add_zero]; rfl)

/-- grp.linear.false-heisenberg-is-the-only-non-abelian-group-of-order-p-cubed.witness -/
theorem anotherNonAbelianOfOrderPCubed :
    (∀ f : Equiv.Perm (ZMod (p ^ 2)), f ∈ Mg p ↔
      ∃ u t : ZMod (p ^ 2), ZMod.castHom (dvd_pow_self p two_ne_zero) (ZMod p) u = 1 ∧
        ∀ x, f x = u * x + t) ∧
    Nat.card (Mg p) = p ^ 3 ∧
    (∃ a b : Mg p, (∀ x, a.1 x = (1 + (p : ZMod (p ^ 2))) * x) ∧ (∀ x, b.1 x = x + 1) ∧
      (∀ x, (b * a).1 x = (1 + (p : ZMod (p ^ 2))) * x + 1) ∧
      (∀ x, (a * b).1 x = (1 + (p : ZMod (p ^ 2))) * x + (1 + (p : ZMod (p ^ 2)))) ∧
      a * b ≠ b * a ∧ orderOf b = p ^ 2) ∧
    (Odd p → (∀ g : heis (ZMod p), g ≠ 1 → orderOf g = p) ∧ ¬ Nonempty (Mg p ≃* heis (ZMod p))) ∧
    (∃ N K : Subgroup (Mg p), N.Normal ∧ IsCyclic N ∧ Nat.card N = p ^ 2 ∧
      (∀ f : Mg p, f ∈ N ↔ ∃ t : ZMod (p ^ 2), ∀ x, f.1 x = x + t) ∧
      IsCyclic K ∧ Nat.card K = p ∧ N.IsComplement' K) ∧
    (∃ (G : Type) (_ : Group G), Nat.card G = p ^ 3 ∧ (¬ ∀ g h : G, g * h = h * g) ∧
      ¬ Nonempty (G ≃* heis (ZMod p))) ∧
    (Nat.card (QuaternionGroup 2) = 8 ∧ (¬ ∀ g h : QuaternionGroup 2, g * h = h * g) ∧
      ¬ Nonempty (QuaternionGroup 2 ≃* heis (ZMod 2))) := by
  let a : Mg p := ⟨aff p (1 + p) 0 (red_one_add p), aff_mem p _ _ _⟩
  let b : Mg p := tr p (Multiplicative.ofAdd 1)
  have ha : ∀ x, a.1 x = (1 + (p : ZMod (p ^ 2))) * x := fun x => by simp [a, aff_apply]
  have hb : ∀ x, b.1 x = x + 1 := fun x => by simp [b, tr, aff_apply]
  have hba : ∀ x, (b * a).1 x = (1 + (p : ZMod (p ^ 2))) * x + 1 := fun x => by
    rw [Subgroup.coe_mul, Equiv.Perm.mul_apply, hb, ha]
  have hab : ∀ x, (a * b).1 x = (1 + (p : ZMod (p ^ 2))) * x + (1 + (p : ZMod (p ^ 2))) := fun x => by
    rw [Subgroup.coe_mul, Equiv.Perm.mul_apply, ha, hb]; ring
  have nc : a * b ≠ b * a := fun h => by
    have := DFunLike.congr_fun (congrArg Subtype.val h) 0
    rw [hab, hba, mul_zero, zero_add, zero_add] at this
    exact p_ne p (add_left_cancel (this.trans (add_zero 1).symm))
  have odd : Odd p → (∀ g : heis (ZMod p), g ≠ 1 → orderOf g = p) ∧
      ¬ Nonempty (Mg p ≃* heis (ZMod p)) := by
    intro ho
    have ord := (((HeisenbergPowers.heisenbergOverPrimeFields.{0}.2.1 p).2) ho).1
    refine ⟨ord, fun ⟨e⟩ => ?_⟩
    have o : orderOf (e b) = p ^ 2 := by rw [MulEquiv.orderOf_eq]; exact tr_order p
    have h1 := hp.out.one_lt
    by_cases h : e b = 1
    · rw [h, orderOf_one] at o
      nlinarith
    · rw [ord _ h] at o
      nlinarith
  have q8 : Nat.card (QuaternionGroup 2) = 8 ∧
      (¬ ∀ g h : QuaternionGroup 2, g * h = h * g) ∧
      ¬ Nonempty (QuaternionGroup 2 ≃* heis (ZMod 2)) := by
    refine ⟨?_, ?_, fun ⟨e⟩ => heisenbergTwoNotQuaternion.2.2.2.1 ⟨e.symm⟩⟩
    · rw [Nat.card_eq_fintype_card, QuaternionGroup.card]
    · decide
  refine ⟨fun f => Iff.rfl, card_Mg p, ⟨a, b, ha, hb, hba, hab, nc, tr_order p⟩, odd, Mg_split p, ?_, q8⟩
  rcases hp.out.eq_two_or_odd' with h2 | ho
  · subst h2
    exact ⟨QuaternionGroup 2, inferInstance, q8⟩
  · exact ⟨Mg p, inferInstance, card_Mg p, fun h => nc (h a b), (odd ho).2⟩

end Affine

end Arche.Lessons.Sol.L4.B8
