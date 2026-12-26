import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Arche.Lessons.InverseGalois.Resolvent
import Arche.Lessons.Rings.ReductionTests
import Arche.Lessons.Next.N3Reach.SharedB

/-!
# Nine parts of a half turn, hidden in a quartic

Certifies `fld.equation.eg-three-pairings`. For roots `α 0, …, α 3` the three values are
`beta α 0 = α 0 * α 1 + α 2 * α 3` and so on, and `M ℚ α` is the field that they generate. The group of
`f` is `group h`, and `toThree` is the action of the permutations of four numbers on the three pairings.
-/

namespace Arche.Lessons.Next.N3Equation.ThreePairings

open Polynomial Module Equiv IntermediateField Arche.Lessons.InverseGalois
open Arche.Lessons.InverseGalois.Shared
open Arche.Lessons.InverseGalois.Resolvent (beta M toThree)

noncomputable section

/-- The polynomial `x⁴ + cx + d`. -/
def quartic {R : Type*} [CommRing R] (c d : R) : R[X] := X ^ 4 + C c * X + C d

/-- The polynomial `y³ + py + q`. -/
def cubic {R : Type*} [CommRing R] (p q : R) : R[X] := X ^ 3 + C p * X + C q

theorem quartic_form {R : Type*} [CommRing R] (c d : R) :
    quartic c d = X ^ 4 + C 0 * X ^ 3 + C 0 * X ^ 2 + C c * X + C d := by simp [quartic]

theorem cubic_form {R : Type*} [CommRing R] (c d : R) :
    X ^ 3 - C 0 * X ^ 2 + C (0 * c - 4 * d) * X - C (0 ^ 2 * d - 4 * 0 * d + c ^ 2) =
      cubic (-(4 * d)) (-c ^ 2) := by
  simp [cubic]; ring

theorem map_quartic {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S) (c d : R) :
    (quartic c d).map φ = quartic (φ c) (φ d) := by simp [quartic]

theorem map_cubic {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S) (p q : R) :
    (cubic p q).map φ = cubic (φ p) (φ q) := by simp [cubic]

theorem eval_cubic {R : Type*} [CommRing R] (p q y : R) :
    (cubic p q).eval y = y ^ 3 + p * y + q := by simp [cubic]

theorem quartic_monic {R : Type*} [CommRing R] [Nontrivial R] (c d : R) : (quartic c d).Monic := by
  unfold quartic; monicity!

theorem quartic_degree {R : Type*} [CommRing R] [Nontrivial R] (c d : R) :
    (quartic c d).natDegree = 4 := by unfold quartic; compute_degree!

theorem cubic_monic {R : Type*} [CommRing R] [Nontrivial R] (p q : R) : (cubic p q).Monic := by
  unfold cubic; monicity!

theorem cubic_degree {R : Type*} [CommRing R] [Nontrivial R] (p q : R) :
    (cubic p q).natDegree = 3 := by unfold cubic; compute_degree!

/-! ### The angle -/

/-- With `y = 8 cos θ` the cubic is `128 cos 3θ - 64`. -/
theorem angle (θ : ℝ) : (cubic (-48 : ℝ) (-64)).eval (8 * Real.cos θ) =
      512 * Real.cos θ ^ 3 - 384 * Real.cos θ - 64 ∧
    512 * Real.cos θ ^ 3 - 384 * Real.cos θ - 64 = 128 * Real.cos (3 * θ) - 64 := by
  rw [eval_cubic, Real.cos_three_mul]
  constructor <;> ring

/-- The angles of 20°, 100° and 140°. -/
def angles : Fin 3 → ℝ := ![Real.pi / 9, 5 * Real.pi / 9, 7 * Real.pi / 9]

theorem angles_cos (i : Fin 3) : Real.cos (3 * angles i) = 1 / 2 := by
  fin_cases i <;> simp only [angles, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val]
  · rw [show 3 * (Real.pi / 9) = Real.pi / 3 by ring, Real.cos_pi_div_three]
  · rw [show 3 * (5 * Real.pi / 9) = 2 * Real.pi - Real.pi / 3 by ring, Real.cos_two_pi_sub,
      Real.cos_pi_div_three]
  · rw [show 3 * (7 * Real.pi / 9) = Real.pi / 3 + 2 * Real.pi by ring, Real.cos_add_two_pi,
      Real.cos_pi_div_three]

theorem angles_inj : Function.Injective fun i => Real.cos (angles i) := by
  have pos := Real.pi_pos
  have mem (i : Fin 3) : angles i ∈ Set.Icc 0 Real.pi := by
    fin_cases i <;> simp only [angles, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val] <;>
      constructor <;> linarith
  intro i j e
  have e := Real.injOn_cos (mem i) (mem j) e
  fin_cases i <;> fin_cases j <;> first
    | rfl
    | (exfalso
       simp only [angles, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val] at e
       linarith)

/-- The cubic of the three values, over any field that contains the roots. -/
theorem values {L : Type*} [Field L] {c d : L} {α : Fin 4 → L}
    (h : quartic c d = ∏ i, (X - C (α i))) :
    cubic (-(4 * d)) (-c ^ 2) = ∏ i, (X - C (beta α i)) := by
  rw [← cubic_form]
  exact Resolvent.cubic α (by rw [← quartic_form]; exact h) (beta α) rfl

/-- The three values for the roots among the complex numbers. -/
theorem cosines {α : Fin 4 → ℂ} (h : quartic (8 : ℂ) 12 = ∏ i, (X - C (α i))) :
    Set.range (beta α) = Set.range fun i => ((8 * Real.cos (angles i) : ℝ) : ℂ) := by
  have hv := values h
  have hit (i : Fin 3) : ∃ j, beta α j = ((8 * Real.cos (angles i) : ℝ) : ℂ) := by
    have r : (cubic (-48 : ℝ) (-64)).eval (8 * Real.cos (angles i)) = 0 := by
      rw [(angle _).1, (angle _).2, angles_cos]; norm_num
    have r' : (cubic (-(4 * 12)) (-8 ^ 2) : ℂ[X]).eval ((8 * Real.cos (angles i) : ℝ) : ℂ) = 0 := by
      rw [eval_cubic] at r ⊢
      have := congrArg (fun x : ℝ => (x : ℂ)) r
      push_cast at this ⊢
      linear_combination this
    rw [hv, eval_prod, Finset.prod_eq_zero_iff] at r'
    obtain ⟨j, -, hj⟩ := r'
    rw [eval_sub, eval_X, eval_C, sub_eq_zero] at hj
    exact ⟨j, hj.symm⟩
  choose e he using hit
  have inj : Function.Injective e := fun i j hij => angles_inj <| by
    have h : ((8 * Real.cos (angles i) : ℝ) : ℂ) = ((8 * Real.cos (angles j) : ℝ) : ℂ) := by
      rw [← he, ← he, hij]
    exact mul_left_cancel₀ (by norm_num : (8 : ℝ) ≠ 0) (Complex.ofReal_injective h)
  have sur := Finite.injective_iff_surjective.mp inj
  rw [← funext he, ← Function.comp_def (beta α) e, sur.range_comp]

/-! ### The two polynomials over `ℚ` -/

/-- `y³ - 48y - 64` has no root, because modulo 5 it has none. -/
theorem no_root_one (y : ℚ) : y ^ 3 - 48 * y - 64 ≠ 0 := by
  intro h
  obtain ⟨n, -, -, hn⟩ := N3Reach.SharedB.cubic_root (a := 0) (b := -48) (c := -64) (y := y)
    (by push_cast; linear_combination h)
  have h5 := congrArg (Int.cast : ℤ → ZMod 5) hn
  push_cast at h5
  generalize (n : ZMod 5) = m at h5
  revert m; decide

/-- `z³ + 3z - 1` has no rational root. -/
theorem no_root_z (z : ℚ) : z ^ 3 + 3 * z - 1 ≠ 0 := by
  intro h
  obtain ⟨n, -, dv, hn⟩ := N3Reach.SharedB.cubic_root (a := 0) (b := 3) (c := -1) (y := z)
    (by push_cast; linear_combination h)
  rcases Int.isUnit_iff.mp (isUnit_of_dvd_one ((dvd_neg.mp dv))) with rfl | rfl <;> norm_num at hn

/-- With `y = 4z`. -/
theorem no_root_two (y : ℚ) : y ^ 3 + 48 * y - 64 ≠ 0 := fun h =>
  no_root_z (y / 4) (by linear_combination h / 64)

theorem cubic_irreducible {p q : ℚ} (h : ∀ y : ℚ, y ^ 3 + p * y + q ≠ 0) :
    Irreducible (cubic p q) :=
  (ReductionTests.cubic _ (cubic_degree p q)).mpr fun y => by rw [eval_cubic]; exact h y

/-- A polynomial `x⁴ + cx + d` without roots is irreducible, if it is not
`(x² + ux + v)(x² - ux + w)`. -/
theorem quartic_irreducible {F : Type*} [Field F] {c d : F} (h : ∀ x : F, x ^ 4 + c * x + d ≠ 0)
    (h' : ∀ u v w : F, v + w = u ^ 2 → u * (w - v) = c → v * w = d → False) :
    Irreducible (quartic c d) := by
  refine ReductionTests.quartic _ (quartic_monic c d) (quartic_degree c d)
    (fun x => by simpa [quartic] using h x) fun a b e w h0 h1 h2 h3 => ?_
  simp only [quartic, coeff_add, coeff_X_pow, coeff_C_mul, coeff_X, coeff_C] at h0 h1 h2 h3
  norm_num at h0 h1 h2 h3
  obtain rfl : e = -a := by linear_combination h3
  exact h' a b w (by linear_combination h2) (by linear_combination h1) h0

/-- `x⁴ + 8x + 12` has no real root, and a factorisation would give the root `u²` of the cubic. -/
theorem irreducible_one : Irreducible (quartic (8 : ℚ) 12) := by
  refine quartic_irreducible (fun x h => ?_) fun u v w h1 h2 h3 => no_root_one (u ^ 2) ?_
  · nlinarith [sq_nonneg (x ^ 2 - 2), sq_nonneg (x + 1)]
  · have : u ^ 2 * ((v + w) ^ 2 - 4 * (v * w)) = (u * (w - v)) ^ 2 := by ring
    rw [h1, h2, h3] at this
    linear_combination this

instance : Fact (Nat.Prime 7) := ⟨by norm_num⟩

/-- `x⁴ + x + 2` is irreducible modulo 7. -/
theorem irreducible_seven : Irreducible (quartic (1 : ZMod 7) 2) := by
  refine quartic_irreducible (by decide) fun u v w h1 h2 h3 => ?_
  have u0 : u ≠ 0 := by rintro rfl; rw [zero_mul] at h2; exact zero_ne_one h2
  have u6 : u ^ 6 = 1 := ZMod.pow_card_sub_one_eq_one u0
  have e8 : (w + v) ^ 2 - (w - v) ^ 2 = 1 := by
    have : (8 : ZMod 7) = 1 := by decide
    linear_combination 4 * h3 + this
  -- multiplied by `u²`
  have : u ^ 6 - 1 = u ^ 2 := by
    have h1' : w + v = u ^ 2 := by rw [add_comm, h1]
    rw [h1'] at e8
    linear_combination u ^ 2 * e8 + (u * (w - v) + 1) * h2
  rw [u6, sub_self] at this
  exact pow_ne_zero 2 u0 this.symm

/-- So `x⁴ + 8x - 12` is irreducible. -/
theorem reduction : (quartic (8 : ℤ) (-12)).map (Int.castRingHom (ZMod 7)) = quartic 1 2 := by
  rw [map_quartic]
  congr 1

theorem irreducible_two : Irreducible (quartic (8 : ℚ) (-12)) := by
  have := (ReductionTests.liftMonic (p := 7) (quartic (8 : ℤ) (-12)) (quartic_monic _ _)
    (by rw [quartic_degree]; norm_num) (by rw [reduction]; exact irreducible_seven)).2.2
  simpa only [map_quartic, map_neg, map_ofNat] using this

/-! ### The groups -/

section Groups

variable {L : Type*} [Field L] [Algebra ℚ L] {c d : ℚ} [IsSplittingField ℚ L (quartic c d)]
  {α : Fin 4 → L}

theorem product (irr : Irreducible (quartic c d)) (h : Roots (quartic c d) α) :
    (cubic (-(4 * d)) (-c ^ 2)).map (algebraMap ℚ L) = ∏ i, (X - C (beta α i)) := by
  have fac := factorisation h (quartic_monic c d) irr.separable
  rw [map_quartic] at fac
  rw [map_cubic, ← values fac, map_neg, map_neg, map_mul, map_pow, map_ofNat]

/-- The discriminant of the quartic is that of the cubic, `-4p³ - 27q²`. -/
theorem discriminant (irr : Irreducible (quartic c d)) (h : Roots (quartic c d) α) :
    algebraMap ℚ L (-4 * (-(4 * d)) ^ 3 - 27 * (-c ^ 2) ^ 2) = Discriminant.delta α ^ 2 := by
  have e := product irr h
  rw [← Resolvent.same_discriminant]
  generalize beta α = β at e ⊢
  generalize -(4 * d) = p at e ⊢
  generalize -c ^ 2 = q at e ⊢
  have e' : cubic (algebraMap ℚ L p) (algebraMap ℚ L q) = X ^ 3 - C (β 0 + β 1 + β 2) * X ^ 2 +
      C (β 0 * β 1 + β 0 * β 2 + β 1 * β 2) * X + C (-(β 0 * β 1 * β 2)) := by
    rw [← map_cubic, e, Fin.prod_univ_three]
    simp only [C_add, C_mul, C_neg]; ring
  simp only [map_sub, map_mul, map_neg, map_pow, map_ofNat]
  generalize algebraMap ℚ L p = p' at e' ⊢
  generalize algebraMap ℚ L q = q' at e' ⊢
  have co (n : ℕ) := congrArg (fun r : L[X] => r.coeff n) e'
  have c0 := co 0
  have c1 := co 1
  have c2 := co 2
  simp only [cubic, coeff_add, coeff_sub, coeff_X_pow, coeff_C_mul, coeff_X, coeff_C] at c0 c1 c2
  norm_num at c0 c1 c2
  have e3 : Discriminant.delta β = (β 0 - β 1) * (β 0 - β 2) * (β 1 - β 2) := by
    simp [Discriminant.delta, Fin.prod_univ_three, show Finset.Ioi (0 : Fin 3) = {1, 2} by decide,
      show Finset.Ioi (1 : Fin 3) = {2} by decide, show Finset.Ioi (2 : Fin 3) = ∅ by decide]
  have b2 : β 2 = -(β 0 + β 1) := by linear_combination c2
  rw [e3, c0, c1, b2]
  ring

/-- The degree of the field of the three values is 3 or 6, if the cubic is irreducible. -/
theorem degrees (irr : Irreducible (quartic c d)) (h : Roots (quartic c d) α)
    (irr' : Irreducible (cubic (-(4 * d)) (-c ^ 2))) :
    (finrank ℚ (M ℚ α) = 3 ∧ group h = alternatingGroup (Fin 4)) ∨
    (finrank ℚ (M ℚ α) = 6 ∧ group h = ⊤) := by
  obtain ⟨-, -, h1, h6, h3, -, -⟩ :=
    Resolvent.resolvent 0 0 c d _ (quartic_form c d) irr irr.separable α h
  have := IsSplittingField.finiteDimensional L (quartic c d)
  have root : aeval (beta α 0) (cubic (-(4 * d)) (-c ^ 2)) = 0 := by
    rw [← eval_map_algebraMap, product irr h, eval_prod]
    exact Finset.prod_eq_zero (Finset.mem_univ 0) (by simp)
  have deg : finrank ℚ ℚ⟮beta α 0⟯ = 3 := by
    rw [adjoin.finrank (Algebra.IsIntegral.isIntegral _),
      ← minpoly.eq_of_irreducible_of_monic irr' root (cubic_monic _ _), cubic_degree]
  have le : ℚ⟮beta α 0⟯ ≤ M ℚ α := adjoin_simple_le_iff.mpr (subset_adjoin _ _ ⟨0, rfl⟩)
  have dv : 3 ∣ finrank ℚ (M ℚ α) := deg ▸ finrank_dvd_of_le_right le
  rcases h1 with e | e | e | e
  · omega
  · omega
  · exact Or.inl ⟨e, h3 e⟩
  · exact Or.inr ⟨e, h6 e⟩

theorem not_top : ¬ (⊤ : Subgroup (Perm (Fin 4))) ≤ alternatingGroup (Fin 4) := fun h => by
  have := h (Subgroup.mem_top (swap 0 1))
  rw [Perm.mem_alternatingGroup] at this
  revert this; decide

end Groups

/-- The alternating group turns the three pairings in a cycle. -/
theorem turns : (alternatingGroup (Fin 4)).map toThree = Subgroup.zpowers (finRotate 3) := by
  have h1 : ∀ π : Perm (Fin 4), Perm.sign π = 1 →
      toThree π = 1 ∨ toThree π = finRotate 3 ∨ toThree π = finRotate 3 ^ 2 := by decide +kernel
  have h2 : ∃ π : Perm (Fin 4), Perm.sign π = 1 ∧ toThree π = finRotate 3 := by decide +kernel
  apply le_antisymm
  · rintro _ ⟨π, hπ, rfl⟩
    rcases h1 π hπ with e | e | e <;> rw [e]
    · exact one_mem _
    · exact Subgroup.mem_zpowers _
    · exact pow_mem (Subgroup.mem_zpowers _) 2
  · obtain ⟨π, hπ, e⟩ := h2
    rw [Subgroup.zpowers_le]
    exact ⟨π, hπ, e⟩

/-- `fld.equation.eg-three-pairings`. -/
theorem main :
    -- *The angle*
    (∀ {L : Type*} [Field L] (α : Fin 4 → L), (X ^ 4 + 8 * X + 12 : L[X]) = ∏ i, (X - C (α i)) →
      (X ^ 3 - 48 * X - 64 : L[X]) = (X - C (α 0 * α 1 + α 2 * α 3)) *
        (X - C (α 0 * α 2 + α 1 * α 3)) * (X - C (α 0 * α 3 + α 1 * α 2))) ∧
    (∀ θ : ℝ, (8 * Real.cos θ) ^ 3 - 48 * (8 * Real.cos θ) - 64 =
        512 * Real.cos θ ^ 3 - 384 * Real.cos θ - 64 ∧
      512 * Real.cos θ ^ 3 - 384 * Real.cos θ - 64 = 128 * Real.cos (3 * θ) - 64 ∧
      ((8 * Real.cos θ) ^ 3 - 48 * (8 * Real.cos θ) - 64 = 0 ↔ Real.cos (3 * θ) = 1 / 2)) ∧
    (∀ α : Fin 4 → ℂ, (X ^ 4 + 8 * X + 12 : ℂ[X]) = ∏ i, (X - C (α i)) →
      ({α 0 * α 1 + α 2 * α 3, α 0 * α 2 + α 1 * α 3, α 0 * α 3 + α 1 * α 2} : Set ℂ) =
        {((8 * Real.cos (Real.pi / 9) : ℝ) : ℂ), ((8 * Real.cos (5 * Real.pi / 9) : ℝ) : ℂ),
          ((8 * Real.cos (7 * Real.pi / 9) : ℝ) : ℂ)}) ∧
    Irreducible (X ^ 4 + 8 * X + 12 : ℚ[X]) ∧
    (∀ {L : Type*} [Field L] [Algebra ℚ L] [IsSplittingField ℚ L (X ^ 4 + 8 * X + 12 : ℚ[X])]
      (α : Fin 4 → L) (h : Roots (X ^ 4 + 8 * X + 12 : ℚ[X]) α),
      finrank ℚ (M ℚ α) = 3 ∧ group h = alternatingGroup (Fin 4) ∧
      (group h).map toThree = Subgroup.zpowers (finRotate 3)) ∧
    -- *One sign changed*
    ((X ^ 4 + 8 * X - 12 : ℤ[X]).map (Int.castRingHom (ZMod 7)) = X ^ 4 + X + 2 ∧
      Irreducible (X ^ 4 + X + 2 : (ZMod 7)[X]) ∧ Irreducible (X ^ 4 + 8 * X - 12 : ℚ[X])) ∧
    (∀ {L : Type*} [Field L] (α : Fin 4 → L), (X ^ 4 + 8 * X - 12 : L[X]) = ∏ i, (X - C (α i)) →
      (X ^ 3 + 48 * X - 64 : L[X]) = (X - C (α 0 * α 1 + α 2 * α 3)) *
        (X - C (α 0 * α 2 + α 1 * α 3)) * (X - C (α 0 * α 3 + α 1 * α 2))) ∧
    (∀ z : ℚ, (4 * z) ^ 3 + 48 * (4 * z) - 64 = 64 * (z ^ 3 + 3 * z - 1) ∧ z ^ 3 + 3 * z - 1 ≠ 0) ∧
    (-4 * 48 ^ 3 - 27 * 64 ^ 2 : ℚ) < 0 ∧
    (∀ {L : Type*} [Field L] [Algebra ℚ L] [IsSplittingField ℚ L (X ^ 4 + 8 * X - 12 : ℚ[X])]
      (α : Fin 4 → L) (h : Roots (X ^ 4 + 8 * X - 12 : ℚ[X]) α),
      algebraMap ℚ L (-4 * 48 ^ 3 - 27 * 64 ^ 2) = Discriminant.delta (beta α) ^ 2 ∧
      finrank ℚ (M ℚ α) = 6 ∧ group h = ⊤) := by
  have triple (β : Fin 3 → ℂ) : Set.range β = {β 0, β 1, β 2} := by
    ext x; simp [Fin.exists_fin_succ, eq_comm]
  refine ⟨fun {L} _ α h => ?_, fun θ => ?_, fun α h => ?_, ?_, fun {L} _ _ => ?_, ⟨?_, ?_, ?_⟩,
    fun {L} _ α h => ?_, fun z => ⟨by ring, no_root_z z⟩, by norm_num, fun {L} _ _ => ?_⟩
  · have := values (c := (8 : L)) (d := 12) (α := α) (by rw [← h]; simp only [quartic, C_ofNat])
    rw [Fin.prod_univ_three] at this
    refine Eq.trans ?_ this
    simp only [cubic, C_neg, C_mul, C_pow, C_ofNat]; ring
  · obtain ⟨h1, h2⟩ := angle θ
    rw [eval_cubic] at h1
    have h1 : (8 * Real.cos θ) ^ 3 - 48 * (8 * Real.cos θ) - 64 =
        512 * Real.cos θ ^ 3 - 384 * Real.cos θ - 64 := by linear_combination h1
    refine ⟨h1, h2, ?_⟩
    rw [h1, h2]
    constructor <;> intro h <;> linarith
  · have := cosines (α := α) (by rw [← h]; simp only [quartic, C_ofNat])
    rw [triple, triple] at this
    exact this
  · simpa only [quartic, C_ofNat] using irreducible_one
  · have e : (X ^ 4 + 8 * X + 12 : ℚ[X]) = quartic 8 12 := by simp only [quartic, C_ofNat]
    rw [e]
    intro _ α h
    have irr' : Irreducible (cubic (-(4 * 12)) (-8 ^ 2) : ℚ[X]) := cubic_irreducible fun y hy =>
      no_root_one y (by linear_combination hy)
    -- the discriminant is `576²`
    have alt := (Discriminant.square_iff irreducible_one.separable h two_ne_zero
      (discriminant irreducible_one h)).mp ⟨576, by norm_num⟩
    rcases degrees irreducible_one h irr' with ⟨m, g⟩ | ⟨-, g⟩
    · exact ⟨m, g, by rw [g, turns]⟩
    · exact absurd (g ▸ alt) not_top
  · have := reduction
    simpa only [quartic, C_ofNat, C_neg, C_1, one_mul, ← sub_eq_add_neg] using this
  · simpa only [quartic, C_ofNat, C_1, one_mul] using irreducible_seven
  · simpa only [quartic, C_ofNat, C_neg, ← sub_eq_add_neg] using irreducible_two
  · have := values (c := (8 : L)) (d := -12) (α := α)
      (by rw [← h]; simp only [quartic, C_ofNat, C_neg, ← sub_eq_add_neg])
    rw [Fin.prod_univ_three] at this
    refine Eq.trans ?_ this
    simp only [cubic, C_neg, C_mul, C_pow, C_ofNat]; ring
  · have e : (X ^ 4 + 8 * X - 12 : ℚ[X]) = quartic 8 (-12) := by
      simp only [quartic, C_ofNat, C_neg, ← sub_eq_add_neg]
    rw [e]
    intro _ α h
    have irr' : Irreducible (cubic (-(4 * (-12))) (-8 ^ 2) : ℚ[X]) := cubic_irreducible fun y hy =>
      no_root_two y (by linear_combination hy)
    have disc := discriminant irreducible_two h
    refine ⟨?_, ?_⟩
    · rw [Resolvent.same_discriminant, ← disc]; norm_num
    -- the discriminant is negative, so it is not a square
    have alt : ¬ group h ≤ alternatingGroup (Fin 4) := fun le => by
      obtain ⟨x, hx⟩ := (Discriminant.square_iff irreducible_two.separable h two_ne_zero disc).mpr le
      nlinarith [mul_self_nonneg x]
    rcases degrees irreducible_two h irr' with ⟨-, g⟩ | r
    · exact absurd g.le alt
    · exact r

end

end Arche.Lessons.Next.N3Equation.ThreePairings
