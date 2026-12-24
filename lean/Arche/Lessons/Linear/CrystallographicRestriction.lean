import Mathlib
import Arche.Lessons.Linear.EulerRotation
import Arche.Lessons.Linear.RotationGroupsOfSolids

namespace Arche.Lessons.Linear.CrystallographicRestriction

open Matrix Real EulerRotation RotationGroupsOfSolids
noncomputable section

local notation "R" => Int.castRingHom ℝ
local notation "Mat" n => Matrix (Fin n) (Fin n) ℝ
local notation "SO" n => specialOrthogonalGroup (Fin n) ℝ
variable {n : ℕ}

/-- grp.linear.crystallographic-restriction. Integer combinations of the columns. -/
def lattice (B : Mat n) : Set (Fin n → ℝ) :=
  Set.range fun v : Fin n → ℤ => B *ᵥ (R ∘ v)

/-- grp.linear.crystallographic-restriction.proof-the-trace-is-an-integer. Step integer-matrix. -/
theorem integerMatrix (A : SO n) (B : Mat n) (hb : B.det ≠ 0)
    (h : Set.MapsTo A.val.mulVec (lattice B) (lattice B)) :
    ∃ M : Matrix (Fin n) (Fin n) ℤ, M.det = 1 ∧ A.val * B = B * M.map R ∧
      A.val.mulVec '' lattice B = lattice B := by
  have cols (j : Fin n) : A.val *ᵥ B.col j ∈ lattice B := by
    apply h
    refine ⟨Pi.single j 1, ?_⟩
    dsimp only
    rw [show R ∘ (Pi.single j 1 : Fin n → ℤ) = Pi.single j 1 by
      ext i; by_cases e : i = j <;> simp [e], mulVec_single_one]
  choose m hm using cols
  let M : Matrix (Fin n) (Fin n) ℤ := of fun i j => m j i
  have eq : A.val * B = B * M.map R := by
    ext i j
    change (A.val * B).col j i = (B * M.map R).col j i
    rw [col_mul_eq_mulVec_col, col_mul_eq_mulVec_col]
    exact congrFun (hm j).symm i
  have hd : M.det = 1 := by
    have e := congrArg Matrix.det eq
    rw [det_mul, det_mul, show A.val.det = 1 from A.property.2, one_mul, show (M.map R).det = R M.det from ((R).map_det M).symm] at e
    have r : R M.det = 1 := mul_left_cancel₀ hb (e.symm.trans (mul_one _).symm)
    exact_mod_cast (show (M.det : ℝ) = 1 from r)
  refine ⟨M, hd, eq, Set.Subset.antisymm h.image_subset ?_⟩
  -- grp.linear.eg-integer-matrices via Matrix.mul_adjugate.
  have inv : M * M.adjugate = 1 := by rw [mul_adjugate, hd, one_smul]
  have back : (A⁻¹).val * B = B * M.adjugate.map R := by
    have f : M.map R * M.adjugate.map R = 1 := by
      simpa only [map_mul, map_one, RingHom.mapMatrix_apply] using
        congrArg ((R).mapMatrix (m := Fin n)) inv
    have ai : (A⁻¹).val * A.val = 1 := congrArg Subtype.val (inv_mul_cancel A)
    calc
      _ = (A⁻¹).val * (B * (M.map R * M.adjugate.map R)) := by rw [f, mul_one]
      _ = _ := by rw [← mul_assoc B, ← eq, ← mul_assoc, ← mul_assoc, ai, one_mul]
  rintro _ ⟨v, rfl⟩
  refine ⟨(A⁻¹).val *ᵥ (B *ᵥ (R ∘ v)), ⟨M.adjugate *ᵥ v, ?_⟩, ?_⟩
  · rw [mulVec_mulVec, back, ← mulVec_mulVec]
    exact congrArg B.mulVec (funext ((R).map_mulVec _ _))
  · have ai : A.val * (A⁻¹).val = 1 := congrArg Subtype.val (mul_inv_cancel A)
    rw [mulVec_mulVec, ai, one_mulVec]

/-- grp.linear.crystallographic-restriction.proof-the-trace-is-an-integer. Step trace, cycling B past M B⁻¹. -/
theorem traceStep (A B : Mat n) (hb : B.det ≠ 0) (M : Matrix (Fin n) (Fin n) ℤ)
    (eq : A * B = B * M.map R) : A.trace = (M.trace : ℝ) := by
  have u := isUnit_iff_ne_zero.mpr hb
  calc
    _ = (B * (M.map R * B⁻¹)).trace := by
      rw [← mul_assoc, ← eq, mul_assoc, mul_nonsing_inv B u, mul_one]
    _ = _ := by
      rw [trace_mul_comm, mul_assoc, nonsing_inv_mul B u, mul_one]
      exact (AddMonoidHom.map_trace R M).symm

/-- grp.linear.crystallographic-restriction. Plane rotation. -/
def plane (t : ℝ) : Mat 2 := !![cos t, -sin t; sin t, cos t]

/-- grp.linear.crystallographic-restriction.proof-the-trace-is-an-integer. SO(2) case of grp.linear.o2-rotations-and-reflections
from Mathlib's SO(2) criterion and complex argument. -/
theorem planeForm (A : SO 2) : ∃ t, A.val = plane t ∧ A.val.trace = 2 * cos t := by
  let B := A.val
  have shape : B = !![B 0 0, B 0 1; B 1 0, B 1 1] := by
    ext i j; fin_cases i <;> fin_cases j <;> rfl
  have h : B ∈ SO 2 := A.property
  rw [shape] at h
  obtain ⟨ha, hb, hc⟩ := of_mem_specialOrthogonalGroup_fin_two_iff.mp h
  rw [hb, neg_sq] at hc
  let z : ℂ := ⟨B 0 0, B 1 0⟩
  have hz : ‖z‖ = 1 := by
    rw [Complex.norm_def, Complex.normSq_apply]
    change √(B 0 0 * B 0 0 + B 1 0 * B 1 0) = 1
    rw [← sq, ← sq, hc, Real.sqrt_one]
  have hn : z ≠ 0 := by intro e; simp [e] at hz
  have e : A.val = plane z.arg := by
    refine shape.trans ?_
    rw [plane, Complex.cos_arg hn, Complex.sin_arg, hz, div_one, div_one]
    simp [z, ha, hb]
  exact ⟨_, e, by rw [e, trace_fin_two]; simp [plane, two_mul]⟩

/-- grp.linear.crystallographic-restriction. The two signs modulo a full turn. -/
def nearAngle (t a : ℝ) : Prop :=
  ∃ k : ℤ, t = 2 * k * π + a ∨ t = 2 * k * π - a

/-- grp.linear.crystallographic-restriction. Angle and corresponding order. -/
def row (t : ℝ) (d : ℕ) : Prop :=
  (nearAngle t 0 ∧ d = 1) ∨ (nearAngle t (π/3) ∧ d = 6) ∨
  (nearAngle t (π/2) ∧ d = 4) ∨ (nearAngle t (2*π/3) ∧ d = 3) ∨
  (nearAngle t π ∧ d = 2)

/-- grp.linear.crystallographic-restriction.proof-the-trace-is-an-integer. Step angle. Classify the five possible doubled cosines. -/
theorem angle (t : ℝ) (c : ℤ) (hc : 2 * cos t = c) : ∃ d, row t d := by
  have lo : (-2 : ℝ) ≤ c := by linarith [neg_one_le_cos t]
  have hi : (c : ℝ) ≤ 2 := by linarith [cos_le_one t]
  have l : -2 ≤ c := by exact_mod_cast lo
  have u : c ≤ 2 := by exact_mod_cast hi
  have eq (a : ℝ) (e : cos a = cos t) : nearAngle t a := cos_eq_cos_iff.mp e
  have third : cos (2*π/3) = -1/2 := by
    rw [show 2*π/3 = 2*(π/3) by ring, cos_two_mul, cos_pi_div_three]; norm_num
  interval_cases c <;> norm_num at hc
  · exact ⟨2, Or.inr <| .inr <| .inr <| .inr ⟨eq π (by linarith [cos_pi]), rfl⟩⟩
  · exact ⟨3, Or.inr <| .inr <| .inr <| .inl ⟨eq _ (by linarith [third]), rfl⟩⟩
  · exact ⟨4, Or.inr <| .inr <| .inl ⟨eq _ (by linarith [cos_pi_div_two]), rfl⟩⟩
  · exact ⟨6, Or.inr <| .inl ⟨eq _ (by linarith [cos_pi_div_three]), rfl⟩⟩
  · exact ⟨1, Or.inl ⟨eq 0 (by linarith [cos_zero]), rfl⟩⟩

/-- grp.linear.crystallographic-restriction.proof-the-trace-is-an-integer. Step order, rule R1 by the addition formulas. -/
theorem planePower (t : ℝ) (k : ℕ) : plane t ^ k = plane (k * t) := by
  induction k with
  | zero =>
    ext i j; fin_cases i <;> fin_cases j <;> simp [plane]
  | succ k ih =>
    rw [pow_succ, ih, Nat.cast_succ, add_mul, one_mul]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [plane, Matrix.mul_apply, Fin.sum_univ_two, cos_add, sin_add] <;> ring

/-- grp.linear.crystallographic-restriction.proof-the-trace-is-an-integer. Step order, the identity test from the plane atom. -/
theorem planeOne (t : ℝ) : plane t = 1 ↔ ∃ z : ℤ, z * (2 * π) = t := by
  rw [← cos_eq_one_iff]
  constructor
  · intro h
    simpa [plane] using congrArg (fun M : Mat 2 => M 0 0) h
  · intro h
    have s : sin t = 0 := by nlinarith [sin_sq_add_cos_sq t]
    ext i j; fin_cases i <;> fin_cases j <;> simp [plane, h, s]

/-- grp.linear.crystallographic-restriction.proof-the-trace-is-an-integer. Embed the plane block with a fixed first coordinate. -/
def block (C : Mat 2) : Mat 3 :=
  !![1, 0, 0; 0, C 0 0, C 0 1; 0, C 1 0, C 1 1]

/-- grp.linear.crystallographic-restriction.proof-the-trace-is-an-integer. Step order, powers of the diagonal blocks. -/
theorem blockPower (t : ℝ) (k : ℕ) : rot t ^ k = block (plane t ^ k) := by
  induction k with
  | zero =>
    ext i j; fin_cases i <;> fin_cases j <;> simp [block]
  | succ k ih =>
    rw [pow_succ, ih, pow_succ]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [block, rot, Matrix.mul_apply, Fin.sum_univ_succ, plane]

/-- grp.linear.crystallographic-restriction.proof-the-trace-is-an-integer. Step order, conjugating the power by the positive frame. -/
theorem spacePower (A : SO 3) (P : Mat 3) (hp : P ∈ SO 3) (t : ℝ)
    (e : A.val * P = P * rot t) (k : ℕ) : A ^ k = 1 ↔ plane t ^ k = 1 := by
  have ep : P * rot t ^ k = A.val ^ k * P :=
    SemiconjBy.pow_right (show SemiconjBy P (rot t) A.val from e.symm) k
  rw [blockPower] at ep
  have u : IsUnit P := (Matrix.isUnit_iff_isUnit_det P).mpr
    (by rw [show P.det = 1 from hp.2]; exact isUnit_one)
  have one : block 1 = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [block]
  rw [← SubmonoidClass.coe_pow] at ep
  constructor
  · intro h
    rw [h, show (1 : SO 3).val = 1 from rfl, one_mul] at ep
    have b := u.mul_left_cancel (ep.trans (mul_one P).symm)
    ext i j
    have f (a b' : Fin 3) := congrArg (fun M : Mat 3 => M a b') b
    fin_cases i <;> fin_cases j
    · simpa [block] using f 1 1
    · simpa [block] using f 1 2
    · simpa [block] using f 2 1
    · simpa [block] using f 2 2
  · intro h
    rw [h, one, mul_one] at ep
    exact Subtype.ext (u.mul_right_cancel (ep.symm.trans (one_mul P).symm))
/-- grp.linear.crystallographic-restriction.proof-the-trace-is-an-integer. Step order. A positive or negative 1/d turn first
returns at d, since any return at m forces d to divide m. -/
theorem firstReturn (A : SO n) (t a : ℝ) (d : ℕ) (hd : 0 < d)
    (pow : ∀ k : ℕ, A ^ k = 1 ↔ ∃ z : ℤ, z * (2 * π) = k * t)
    (h : nearAngle t a) (ha : d * a = 2 * π) : orderOf A = d := by
  obtain ⟨k, hk⟩ := h
  rw [orderOf_eq_iff hd]
  constructor
  · apply (pow d).mpr
    rcases hk with h | h
    · refine ⟨d * k + 1, ?_⟩
      push_cast
      rw [h]; linear_combination -ha
    · refine ⟨d * k - 1, ?_⟩
      push_cast
      rw [h]; linear_combination ha
  · intro m lt pos hm
    obtain ⟨z, hz⟩ := (pow m).mp hm
    have div : (d : ℤ) ∣ (m : ℤ) := by
      have nz : 2 * π ≠ 0 := by positivity
      rcases hk with h | h
      · refine ⟨z - m*k, ?_⟩
        suffices (m : ℝ) = d * (z - m*k : ℝ) by exact_mod_cast this
        apply mul_right_cancel₀ nz
        rw [h] at hz
        linear_combination - (d : ℝ) * hz - (m : ℝ) * ha
      · refine ⟨m*k - z, ?_⟩
        suffices (m : ℝ) = d * (m*k - z : ℝ) by exact_mod_cast this
        apply mul_right_cancel₀ nz
        rw [h] at hz
        linear_combination (d : ℝ) * hz - (m : ℝ) * ha
    exact lt.not_ge (Nat.le_of_dvd pos (by exact_mod_cast div))

/-- grp.linear.crystallographic-restriction.proof-the-trace-is-an-integer. Step order. Match all five rows. -/
theorem orderStep (A : SO n) (t : ℝ) (d : ℕ) (h : row t d)
    (p : ∀ k : ℕ, A ^ k = 1 ↔ plane t ^ k = 1) : orderOf A = d := by
  simp_rw [planePower, planeOne] at p
  rcases h with ⟨h,rfl⟩ | ⟨h,rfl⟩ | ⟨h,rfl⟩ | ⟨h,rfl⟩ | ⟨h,rfl⟩
  · obtain ⟨k, hk⟩ := h
    apply firstReturn A t (2*π) 1 (by decide) p _ (by norm_num)
    refine ⟨k-1, Or.inl ?_⟩
    push_cast
    rcases hk with e|e <;> linarith
  · exact firstReturn A t _ 6 (by decide) p h (by norm_num; ring)
  · exact firstReturn A t _ 4 (by decide) p h (by norm_num; ring)
  · exact firstReturn A t _ 3 (by decide) p h (by norm_num; ring)
  · exact firstReturn A t _ 2 (by decide) p h (by norm_num)

/-- grp.linear.crystallographic-restriction. The spatial angle uses the fixed unit vector and a
positive frame in the sense of grp.linear.rotation-about-a-fixed-unit-vector. -/
def spatial (A : SO 3) (t : ℝ) : Prop :=
  ∃ u : Fin 3 → ℝ, u ⬝ᵥ u = 1 ∧ A.val *ᵥ u = u ∧
    ∃ P : Mat 3, P ∈ (SO 3) ∧ P.col 0 = u ∧ turns A.val P t ∧ A.val * P = P * rot t

/-- grp.linear.crystallographic-restriction. Parts 1–3 for one dimension. -/
def Preserving (n : ℕ) (D : (SO n) → ℝ → Prop) : Prop :=
  ∀ (A : SO n) (B : Mat n), B.det ≠ 0 →
    Set.MapsTo A.val.mulVec (lattice B) (lattice B) →
    (∃ M : Matrix (Fin n) (Fin n) ℤ, M.det = 1 ∧ A.val * B = B * M.map R ∧
      A.val.mulVec '' lattice B = lattice B ∧ A.val.trace = (M.trace : ℝ)) ∧
    (∃ t, D A t ∧ row t (orderOf A)) ∧
    (orderOf A = 1 ∨ orderOf A = 2 ∨ orderOf A = 3 ∨ orderOf A = 4 ∨ orderOf A = 6)

/-- grp.linear.crystallographic-restriction. Parts 1–3 and the dimension-wise exclusion in part 4.
Mathlib assigns order zero to an element of infinite order. -/
def Restriction (n : ℕ) (D : (SO n) → ℝ → Prop) : Prop :=
  Preserving n D ∧
  (∀ A : SO n, orderOf A = 5 ∨ 7 ≤ orderOf A ∨ orderOf A = 0 →
    ∀ B : Mat n, B.det ≠ 0 → ¬ Set.MapsTo A.val.mulVec (lattice B) (lattice B))

/-- grp.linear.crystallographic-restriction.proof-the-trace-is-an-integer. Shared argument. The two geometric facts
are proved for each dimension in crystallographicRestriction below. -/
theorem byTrace (D : (SO n) → ℝ → Prop) (offset : ℤ)
    (form : ∀ A : SO n, ∃ t, D A t ∧ A.val.trace = offset + 2 * cos t)
    (powers : ∀ A : SO n, ∀ t, D A t → ∀ k : ℕ, A ^ k = 1 ↔ plane t ^ k = 1) :
    Restriction n D := by
  have parts : Preserving n D := by
    intro A B hb h
    -- integer-matrix
    obtain ⟨M, hd, eq, onto⟩ := integerMatrix A B hb h
    -- trace
    have tr := traceStep A.val B hb M eq
    -- angle
    obtain ⟨t, ht, formula⟩ := form A
    obtain ⟨d, hd'⟩ := angle t (M.trace - offset) (by push_cast; linarith)
    -- order
    have ord := orderStep A t d hd' (powers A t ht)
    refine ⟨⟨M, hd, eq, onto, tr⟩, ⟨t, ht, ord.symm ▸ hd'⟩, ?_⟩
    unfold row at hd'
    omega
  -- exclude
  refine ⟨parts, ?_⟩
  intro A bad B hb h
  have := (parts A B hb h).2.2
  omega

/-- grp.linear.crystallographic-restriction and grp.linear.crystallographic-restriction.proof-the-trace-is-an-integer.
All four numbered parts. No finiteness assumption and no quoted theorem as a premise. -/
theorem crystallographicRestriction :
    Restriction 2 (fun A t => A.val = plane t) ∧ Restriction 3 spatial ∧
    ¬ ∃ B : Mat 3, B.det ≠ 0 ∧ ∀ A : SO 3, A ∈ Rot ico →
      Set.MapsTo A.val.mulVec (lattice B) (lattice B) := by
  have two : Restriction 2 (fun A t => A.val = plane t) := by
    apply byTrace (n := 2) (fun A t => A.val = plane t) 0
    · intro A
      simpa using planeForm A
    · intro A t e k
      rw [← e, ← SubmonoidClass.coe_pow]
      exact ⟨fun h => by rw [h]; rfl, fun h => Subtype.ext h⟩
  have three : Restriction 3 spatial := by
    apply byTrace spatial 1
    · intro A
      -- EulerRotation.eulerRotation packages fixedUnit and rotation (RotationFacts).
      obtain ⟨⟨u, hu, hf⟩, facts⟩ := eulerRotation A.val A.property
      obtain ⟨⟨P, hp, col⟩, _, _, t, tr, _, _, frames⟩ := facts u hu hf
      obtain ⟨eq, ht, _⟩ := frames P hp col
      exact ⟨t, ⟨u, hu, hf, P, hp, col, ht, eq⟩, by simpa using tr⟩
    · rintro A t ⟨_, _, _, P, hp, _, _, eq⟩
      exact spacePower A P hp t eq
  -- exclude: apply the order-five obstruction to the icosahedral turn.
  refine ⟨two, three, ?_⟩
  rintro ⟨B, hb, all⟩
  exact three.2 turn (.inl turnOrder) B hb (all turn (onI (by simp [gens])))

#print axioms crystallographicRestriction

end
end Arche.Lessons.Linear.CrystallographicRestriction
