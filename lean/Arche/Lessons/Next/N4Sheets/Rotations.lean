import Arche.Lessons.Fibrations.QuaternionCover
import Arche.Lessons.Coverings.FreeQuotient

set_option autoImplicit false

/-! `top.sheets.rotations`: the unit quaternions cover the rotations of space with two sheets, and a
full turn made twice can be undone. The matrix `rho q` of `v ↦ q v q⁻¹` and the facts of
`geo.quaternions.rotation` about it are imported. -/

noncomputable section
namespace Arche.Lessons.Next.N4Sheets.Rotations
open Set Topology Quaternion Matrix
open Arche.Lessons.Fibrations.QuaternionCover (rho rho_continuous rho_eq rho_surjective act_pure
  pure pure_injective rotMat)
open Arche.Lessons.Fibrations.Frames (G)
open Arche.Lessons.Quaternions.RotationComputation (Axis turn turnUnit plane identify rotate act)
open scoped unitInterval Real

/-- The unit quaternions. -/
abbrev S3 := Metric.sphere (0 : ℍ) 1

/-! ### Step 1 -/

/-- The group `{1, -1}` acts on `S³` by multiplication. -/
instance signs : MulAction ℤˣ S3 where
  smul u q := if u = 1 then q else -q
  one_smul q := ite_eq_left rfl
  mul_smul u v q := by
    change (if u * v = 1 then q else -q) =
      if u = 1 then (if v = 1 then q else -q) else -(if v = 1 then q else -q)
    rcases Int.units_eq_one_or u with rfl | rfl <;> rcases Int.units_eq_one_or v with rfl | rfl <;>
      simp

lemma one_act (q : S3) : (1 : ℤˣ) • q = q := one_smul _ q
lemma neg_act (q : S3) : (-1 : ℤˣ) • q = -q := ite_eq_right (by decide)

theorem quotient : IsQuotientCoveringMap rho ℤˣ := by
  -- the sphere is compact and the group of rotations is a Hausdorff space
  refine { toIsQuotientMap := rho_continuous.isClosedMap.isQuotientMap rho_continuous rho_surjective
           toContinuousConstSMul := ⟨fun u => ?_⟩
           apply_eq_iff_mem_orbit := ?_
           disjoint := fun q => ⟨Metric.ball q 1, Metric.ball_mem_nhds _ one_pos, ?_⟩ }
  · rcases Int.units_eq_one_or u with rfl | rfl
    · simp only [one_act]; exact continuous_id
    · simp only [neg_act]; exact continuous_neg
  · intro p q
    rw [rho_eq]
    constructor
    · rintro (h | h)
      · exact ⟨1, (one_act q).trans h.symm⟩
      · exact ⟨-1, (neg_act q).trans h.symm⟩
    · rintro ⟨u, rfl⟩
      rcases Int.units_eq_one_or u with rfl | rfl
      · exact .inl (one_act q)
      · exact .inr (neg_act q)
  · -- the points at a distance less than `1` from `q`; `q` and `-q` have the distance `2`
    rintro u ⟨_, ⟨w, hw, rfl⟩, hu⟩
    rcases Int.units_eq_one_or u with rfl | rfl
    · rfl
    · exfalso
      have hu : (-1 : ℤˣ) • w ∈ Metric.ball q 1 := hu
      rw [neg_act] at hu
      have h1 : ‖(w : ℍ) - q‖ < 1 := mem_ball_iff_norm.1 hw
      have h2 : ‖-(w : ℍ) - q‖ < 1 := mem_ball_iff_norm.1 hu
      have h3 := norm_add_le ((w : ℍ) - q) (-(w : ℍ) - q)
      have h4 : (w : ℍ) - q + (-(w : ℍ) - q) = (-2 : ℝ) • (q : ℍ) := by module
      rw [h4, norm_smul, mem_sphere_zero_iff_norm.1 q.2] at h3
      norm_num at h3
      linarith

theorem covering : IsCoveringMap rho := Arche.Lessons.Coverings.FreeQuotient.covering quotient

lemma ne_neg (q : S3) : q ≠ -q := ne_neg_of_mem_unit_sphere ℝ q

theorem sheets (A : G ℝ 3) : (rho ⁻¹' {A}).ncard = 2 := by
  obtain ⟨q, rfl⟩ := rho_surjective A
  have : rho ⁻¹' {rho q} = {q, -q} := ext fun p => rho_eq
  rw [this, ncard_pair (ne_neg q)]

/-- The quaternion `1`. -/
def o : S3 := ⟨1, by simp⟩
lemma rho_o : rho o = 1 := by
  refine Subtype.ext ?_
  change rotMat 1 = 1
  ext i j
  fin_cases i <;> fin_cases j <;> simp [rotMat]

theorem two : Nat.card (FundamentalGroup (G ℝ 3) 1) = 2 := by
  obtain ⟨φ, -⟩ := Arche.Lessons.Coverings.FreeQuotient.endpointIso quotient o
  rw [← rho_o]
  refine (Nat.card_congr (MulOpposite.opEquiv.trans φ.toEquiv)).trans ?_
  rw [Nat.card_eq_fintype_card]; decide

/-! ### Step 2 -/

/-- `δ` is the path of the rotations about the axis `n` by the angles `2πks`. -/
def Turns (n : ℍ) (k : ℤ) (δ : I → G ℝ 3) : Prop :=
  ∀ (s : I) (v : Fin 3 → ℝ), pure ((δ s).1 *ᵥ v) = rotate n (2 * π * k * s) ⟨pure v, rfl⟩

/-- The lift `s ↦ cos(πks) + sin(πks) n`. -/
def up {n : ℍ} (hn : Axis n) (k : ℤ) : C(I, S3) :=
  ⟨fun s => ⟨turn n (π * k * s), mem_sphere_zero_iff_norm.2 (turnUnit hn _)⟩, by
    refine Continuous.subtype_mk ?_ _
    unfold turn
    fun_prop⟩

lemma up_turns {n : ℍ} (hn : Axis n) (k : ℤ) : Turns n k fun s => rho (up hn k s) := fun s v => by
  rw [← identify (turn n (π * k * s)) n _ hn (by
    have := plane hn (π * k * s)
    rwa [show 2 * (π * k * s) = 2 * π * k * s by ring] at this)]
  exact (act_pure _ _).symm

lemma Turns.unique {n : ℍ} {k : ℤ} {δ ε : I → G ℝ 3} (h : Turns n k δ) (h' : Turns n k ε) : δ = ε :=
  funext fun s => Subtype.ext (Matrix.ext_of_mulVec_single fun _ =>
    pure_injective ((h s _).trans (h' s _).symm))

lemma up_zero {n : ℍ} (hn : Axis n) (k : ℤ) : up hn k 0 = o :=
  Subtype.ext (by simp [up, turn, o])

/-- The end is `cos πk = (-1)ᵏ`. -/
lemma up_one {n : ℍ} (hn : Axis n) (k : ℤ) : up hn k 1 = o ↔ Even k := by
  have s0 : Real.sin (π * k) = 0 := by rw [mul_comm]; exact Real.sin_int_mul_pi k
  have c : Real.cos (π * k) = (-1) ^ k := by rw [mul_comm]; exact Real.cos_int_mul_pi k
  have e : (up hn k 1 : ℍ) = ((-1 : ℝ) ^ k) • (1 : ℍ) := by simp [up, turn, s0, c]
  rw [Subtype.ext_iff, e]
  change _ = (1 : ℍ) ↔ _
  rcases Int.even_or_odd k with h | h
  · rw [h.neg_one_zpow, one_smul]; exact iff_of_true rfl h
  · rw [h.neg_one_zpow]
    refine iff_of_false (fun H => ?_) (Int.not_even_iff_odd.2 h)
    have := congrArg QuaternionAlgebra.re H
    norm_num at this

theorem partB {n : ℍ} (hn : Axis n) (k : ℤ) (δ : Path (1 : G ℝ 3) 1) (h : Turns n k δ) :
    δ.Homotopic (Path.refl 1) ↔ Even k := by
  let γ : Path (rho o) (rho o) := δ.cast rho_o rho_o
  have lifts : rho ∘ up hn k = γ := (up_turns hn k).unique h
  obtain ⟨φ, hφ⟩ := Arche.Lessons.Coverings.FreeQuotient.endpointIso quotient o
  let c : FundamentalGroup (G ℝ 3) (rho o) := FundamentalGroup.fromPath (.mk γ)
  -- the element of `{1, -1}` that belongs to the class of `δ` moves `1` to the end of the lift
  have ends : φ (.op c) • o = up hn k 1 := by
    rw [← hφ c]
    exact covering.monodromy_eq_apply_one (γ := γ) (e := ⟨o, rfl⟩) (Γ := up hn k) lifts
      (up_zero hn k)
  have triv : φ (.op c) = 1 ↔ φ (.op c) • o = o := by
    rcases Int.units_eq_one_or (φ (.op c)) with h | h
    · rw [h]; exact iff_of_true rfl (one_act o)
    · rw [h, neg_act]; exact iff_of_false (by decide) (ne_neg o).symm
  have cls : c = 1 ↔ γ.Homotopic (Path.refl _) :=
    ⟨fun H => Path.Homotopic.Quotient.eq.1 (congrArg FundamentalGroup.toPath H),
      fun H => congrArg FundamentalGroup.fromPath (Path.Homotopic.Quotient.eq.2 H)⟩
  have cast {A : G ℝ 3} (h : A = 1) :
      δ.Homotopic (Path.refl 1) ↔ (δ.cast h h).Homotopic (Path.refl A) := by
    subst h; rfl
  have back : δ.Homotopic (Path.refl 1) ↔ γ.Homotopic (Path.refl _) := cast rho_o
  rw [back, ← cls, ← up_one hn k, ← ends, ← triv, map_eq_one_iff φ φ.injective,
    MulOpposite.op_eq_one_iff]

/-- `top.sheets.rotations.proof`. -/
theorem rotations :
    -- `rho q` is the rotation `v ↦ q v q⁻¹` of the pure quaternions
    (∀ (q : S3) (v : Fin 3 → ℝ), pure ((rho q).1 *ᵥ v) = q * pure v * (q : ℍ)⁻¹) ∧
    -- (a)
    IsCoveringMap rho ∧ (∀ A, (rho ⁻¹' {A}).ncard = 2) ∧
    Nat.card (FundamentalGroup (G ℝ 3) 1) = 2 ∧
    -- (b)
    ∀ (n : ℍ) (_ : Axis n) (k : ℤ), (∃ δ : Path (1 : G ℝ 3) 1, Turns n k δ) ∧
      ∀ δ : Path (1 : G ℝ 3) 1, Turns n k δ → (δ.Homotopic (Path.refl 1) ↔ Even k) := by
  refine ⟨fun q v => ?_, covering, sheets, two, fun n hn k => ⟨?_, fun δ h => partB hn k δ h⟩⟩
  · have : (q : ℍ)⁻¹ = star (q : ℍ) := by
      refine inv_eq_of_mul_eq_one_right ?_
      exact (Arche.Lessons.Quaternions.RotationComputation.sides
        (mem_sphere_zero_iff_norm.1 q.2)).2
    rw [this]
    exact (act_pure _ _).symm
  · refine ⟨⟨⟨fun s => rho (up hn k s), rho_continuous.comp (up hn k).continuous⟩, ?_, ?_⟩,
      up_turns hn k⟩
    · change rho (up hn k 0) = 1
      rw [up_zero, rho_o]
    · change rho (up hn k 1) = 1
      have := (rho_eq (p := up hn k 1) (q := o)).2 ?_
      · rw [this, rho_o]
      · have s0 : Real.sin (π * k) = 0 := by rw [mul_comm]; exact Real.sin_int_mul_pi k
        have c : Real.cos (π * k) = (-1) ^ k := by rw [mul_comm]; exact Real.cos_int_mul_pi k
        have e : (up hn k 1 : ℍ) = ((-1 : ℝ) ^ k) • (1 : ℍ) := by simp [up, turn, s0, c]
        rcases Int.even_or_odd k with h | h
        · exact .inl (Subtype.ext (by rw [e, h.neg_one_zpow, one_smul]; rfl))
        · exact .inr (Subtype.ext (by rw [e, h.neg_one_zpow, neg_one_smul]; rfl))

end Arche.Lessons.Next.N4Sheets.Rotations
