import Arche.Lessons.Zoo.CubeRotations
import TauCeti.LinearAlgebra.Matrix.CrossProduct

/-! # The quaternion group at the centres of the faces of a cube

Steps 1 and 2 of `grp.self.q8-by-rotations`. The group consists of the eight complex matrices of the
definition `grp.zoo.q8`. The cube, its rotation group `Rot cube` and the set `oct` of the six unit
vectors `±e₁, ±e₂, ±e₃` are those of the certificate of `grp.zoo.s4-cube`. -/

namespace Arche.Lessons.Next.N2Self.Quaternion

open Matrix Arche.Lessons.Linear.RotationGroupsOfSolids Arche.Lessons.Zoo.CubeRotations
noncomputable section

local notation "V" => (Fin 3 → ℝ)
local notation "M₂" => Matrix (Fin 2) (Fin 2) ℂ

/-! ## The eight matrices -/

def matA : M₂ := !![Complex.I, 0; 0, -Complex.I]
def matB : M₂ := !![0, 1; -1, 0]
def matC : M₂ := !![0, Complex.I; Complex.I, 0]

/-- The squares and the six products of two different matrices among `A, B, C`. -/
theorem table :
    (matA * matA = -1 ∧ matB * matB = -1 ∧ matC * matC = -1) ∧
    (matA * matB = matC ∧ matB * matC = matA ∧ matC * matA = matB) ∧
    (matB * matA = -matC ∧ matC * matB = -matA ∧ matA * matC = -matB) := by
  refine ⟨⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, ?_, ?_, ?_⟩ <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    simp [matA, matB, matC]

/-- The matrix at the point `v`: `A, B, C` sit at `e₁, e₂, e₃`. -/
def place (v : V) : M₂ := (v 0 : ℂ) • matA + (v 1 : ℂ) • matB + (v 2 : ℂ) • matC

theorem place_e : place (e 0) = matA ∧ place (e 1) = matB ∧ place (e 2) = matC := by
  refine ⟨?_, ?_, ?_⟩ <;> simp [place, e]

theorem place_neg (v : V) : place (-v) = -place v := by
  simp only [place, Pi.neg_apply, Complex.ofReal_neg, neg_smul]; abel

/-- The table in one formula: a scalar part, minus the dot product, and the cross product. -/
theorem place_mul (u v : V) :
    place u * place v = (-((u ⬝ᵥ v : ℝ) : ℂ)) • (1 : M₂) + place (u ⨯₃ v) := by
  obtain ⟨⟨aa, bb, cc⟩, ⟨ab, bc, ca⟩, ba, cb, ac⟩ := table
  simp only [place, add_mul, mul_add, smul_mul_smul_comm, aa, bb, cc, ab, bc, ca, ba, cb, ac,
    cross_apply, vec3_dotProduct, cons_val_zero, cons_val_one, cons_val]
  push_cast
  module

theorem place_injective : Function.Injective place := by
  intro u v h
  have p := congrFun (congrFun h 0) 0
  have q := congrFun (congrFun h 0) 1
  simp [place, matA, matB, matC] at p q
  have re := congrArg Complex.re q
  have im := congrArg Complex.im q
  simp at re im
  funext i
  fin_cases i
  · exact p
  · exact re
  · exact im

theorem place_det (v : V) : (place v).det = ((v ⬝ᵥ v : ℝ) : ℂ) := by
  simp only [place, matA, matB, matC, det_fin_two, vec3_dotProduct]
  simp
  linear_combination (-(v 0 : ℂ) ^ 2 - (v 2 : ℂ) ^ 2) * Complex.I_mul_I

/-! ## The six points -/

theorem neg_mem {u : V} (h : u ∈ oct) : -u ∈ oct := by
  obtain ⟨i, rfl | rfl⟩ := h
  · exact ⟨i, Or.inr rfl⟩
  · exact ⟨i, Or.inl (neg_neg _)⟩

/-- The opposite point. -/
def opp (u : ↥oct) : ↥oct := ⟨-u.1, neg_mem u.2⟩

theorem opp_opp (u : ↥oct) : opp (opp u) = u := Subtype.ext (neg_neg u.1)

/-- The point `eᵢ`. -/
def pt (i : Fin 3) : ↥oct := ⟨e i, i, Or.inl rfl⟩

theorem point_cases (u : ↥oct) : ∃ i, u = pt i ∨ u = opp (pt i) := by
  obtain ⟨u, i, h | h⟩ := u
  · exact ⟨i, Or.inl (Subtype.ext h)⟩
  · exact ⟨i, Or.inr (Subtype.ext h)⟩

theorem e_cross {i j : Fin 3} (h : i ≠ j) : e i ⨯₃ e j ∈ oct := by
  have a : e 0 ⨯₃ e 1 = e 2 := by funext k; fin_cases k <;> simp [e, cross_apply]
  have b : e 1 ⨯₃ e 2 = e 0 := by funext k; fin_cases k <;> simp [e, cross_apply]
  have c : e 2 ⨯₃ e 0 = e 1 := by funext k; fin_cases k <;> simp [e, cross_apply]
  have a' : e 1 ⨯₃ e 0 = -e 2 := by rw [← cross_anticomm, a]
  have b' : e 2 ⨯₃ e 1 = -e 0 := by rw [← cross_anticomm, b]
  have c' : e 0 ⨯₃ e 2 = -e 1 := by rw [← cross_anticomm, c]
  fin_cases i <;> fin_cases j <;> first
    | exact absurd rfl h
    | exact ⟨2, Or.inl a⟩
    | exact ⟨0, Or.inl b⟩
    | exact ⟨1, Or.inl c⟩
    | exact ⟨2, Or.inr a'⟩
    | exact ⟨0, Or.inr b'⟩
    | exact ⟨1, Or.inr c'⟩

/-- Two points that are neither equal nor opposite are perpendicular, and their cross product is
again one of the six points. -/
theorem perpendicular {u v : ↥oct} (h : v ≠ u) (h' : v ≠ opp u) :
    u.1 ⬝ᵥ v.1 = 0 ∧ u.1 ⨯₃ v.1 ∈ oct := by
  obtain ⟨u, i, hu⟩ := u
  obtain ⟨v, j, hv⟩ := v
  have ij : i ≠ j := by
    rintro rfl
    rcases hu with rfl | rfl <;> rcases hv with rfl | rfl
    · exact h rfl
    · exact h' rfl
    · exact h' (Subtype.ext (neg_neg _).symm)
    · exact h rfl
  refine ⟨(axesDot hu hv).mpr ij, ?_⟩
  have c := e_cross ij
  rcases hu with rfl | rfl <;> rcases hv with rfl | rfl <;>
    simp only [map_neg, LinearMap.neg_apply, neg_neg] <;> first | exact c | exact neg_mem c

/-- The point `u × v`. -/
def cross (u v : ↥oct) (h : v ≠ u) (h' : v ≠ opp u) : ↥oct := ⟨_, (perpendicular h h').2⟩

/-! ## The group -/

instance : Fact (Even (Fintype.card (Fin 2))) := ⟨by decide⟩

theorem mem_iff (g : M₂) :
    g ∈ ({1, -1, matA, -matA, matB, -matB, matC, -matC} : Set M₂) ↔
      g = 1 ∨ g = -1 ∨ ∃ u ∈ oct, g = place u := by
  obtain ⟨a, b, c⟩ := place_e
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro (h | h | h | h | h | h | h | h)
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr ⟨e 0, (pt 0).2, h.trans a.symm⟩)
    · exact Or.inr (Or.inr ⟨-e 0, neg_mem (pt 0).2, by rw [h, place_neg, a]⟩)
    · exact Or.inr (Or.inr ⟨e 1, (pt 1).2, h.trans b.symm⟩)
    · exact Or.inr (Or.inr ⟨-e 1, neg_mem (pt 1).2, by rw [h, place_neg, b]⟩)
    · exact Or.inr (Or.inr ⟨e 2, (pt 2).2, h.trans c.symm⟩)
    · exact Or.inr (Or.inr ⟨-e 2, neg_mem (pt 2).2, by rw [h, place_neg, c]⟩)
  · rintro (h | h | ⟨u, ⟨i, rfl | rfl⟩, h⟩)
    · simp [h]
    · simp [h]
    · fin_cases i <;> simp [h, a, b, c]
    · fin_cases i <;> simp [h, place_neg, a, b, c]

/-- Step 1 for matrices: the three cases of the product of two of the six elements. -/
theorem products (u v : ↥oct) :
    (v = u → place u.1 * place v.1 = -1) ∧ (v = opp u → place u.1 * place v.1 = 1) ∧
    (v ≠ u → v ≠ opp u → place u.1 * place v.1 = place (u.1 ⨯₃ v.1)) := by
  have zero : place 0 = 0 := by simp [place]
  refine ⟨?_, ?_, fun h h' => ?_⟩
  · rintro rfl
    rw [place_mul, unitAxis v.2, cross_self, zero]; simp
  · rintro rfl
    change place u.1 * place (-u.1) = 1
    rw [place_neg, mul_neg, place_mul, unitAxis u.2, cross_self, zero]; simp
  · rw [place_mul, (perpendicular h h').1]; simp

/-- The quaternion group: the eight matrices `±I, ±A, ±B, ±C`, inside the group of complex `2 × 2`
matrices of determinant one. -/
def Q8 : Subgroup (SpecialLinearGroup (Fin 2) ℂ) where
  carrier := {g | (g : M₂) ∈ ({1, -1, matA, -matA, matB, -matB, matC, -matC} : Set M₂)}
  one_mem' := Or.inl rfl
  mul_mem' {g h} hg hh := by
    simp only [Set.mem_ofPred_eq, mem_iff] at hg hh ⊢
    change g.1 * h.1 = 1 ∨ g.1 * h.1 = -1 ∨ ∃ u ∈ oct, g.1 * h.1 = place u
    have neg : ∀ u ∈ oct, ∃ w ∈ oct, -place u = place w := fun u hu =>
      ⟨-u, neg_mem hu, (place_neg u).symm⟩
    rcases hg with a | a | ⟨u, hu, a⟩ <;> rcases hh with b | b | ⟨v, hv, b⟩ <;> rw [a, b]
    · simp
    · simp
    · exact Or.inr (Or.inr ⟨v, hv, one_mul _⟩)
    · simp
    · simp
    · exact Or.inr (Or.inr (by simpa using neg v hv))
    · exact Or.inr (Or.inr ⟨u, hu, mul_one _⟩)
    · exact Or.inr (Or.inr (by simpa using neg u hu))
    · obtain ⟨p, q, r⟩ := products ⟨u, hu⟩ ⟨v, hv⟩
      by_cases h : (⟨v, hv⟩ : ↥oct) = ⟨u, hu⟩
      · exact Or.inr (Or.inl (p h))
      by_cases h' : (⟨v, hv⟩ : ↥oct) = opp ⟨u, hu⟩
      · exact Or.inl (q h')
      · exact Or.inr (Or.inr ⟨_, (perpendicular h h').2, r h h'⟩)
  inv_mem' {g} hg := by
    simp only [Set.mem_ofPred_eq, mem_iff] at hg ⊢
    rcases hg with a | a | ⟨u, hu, a⟩
    · have : g = 1 := Subtype.ext a
      rw [this]; simp
    · have : g = -1 := Subtype.ext a
      rw [this]; simp
    · refine Or.inr (Or.inr ⟨-u, neg_mem hu, ?_⟩)
      have inv : g⁻¹ = -g := by
        rw [inv_eq_iff_mul_eq_one]
        apply Subtype.ext
        change g.1 * -g.1 = 1
        rw [a, mul_neg, (products ⟨u, hu⟩ ⟨u, hu⟩).1 rfl, neg_neg]
      rw [inv, SpecialLinearGroup.coe_neg, a, place_neg]

/-- `-x` for `x` in the quaternion group. -/
instance : Neg Q8 := ⟨fun x => ⟨-x.1, by
  have h := (mem_iff _).mp x.2
  refine (mem_iff _).mpr ?_
  rw [SpecialLinearGroup.coe_neg]
  rcases h with a | a | ⟨u, hu, a⟩ <;> rw [a]
  · simp
  · simp
  · exact Or.inr (Or.inr ⟨-u, neg_mem hu, (place_neg u).symm⟩)⟩⟩

instance : HasDistribNeg Q8 := Subtype.coe_injective.hasDistribNeg _ (fun _ => rfl) fun _ _ => rfl

/-- The matrix of an element. -/
def mat (x : Q8) : M₂ := x.1.1

theorem mat_injective : Function.Injective mat := fun _ _ h => Subtype.ext (Subtype.ext h)
theorem mat_mul (x y : Q8) : mat (x * y) = mat x * mat y := rfl
theorem mat_neg (x : Q8) : mat (-x) = -mat x := rfl
theorem mat_one : mat 1 = 1 := rfl

/-- The element of the group at the point `u`. -/
def el (u : ↥oct) : Q8 :=
  ⟨⟨place u.1, by rw [place_det, unitAxis u.2]; simp⟩,
    (mem_iff _).mpr (Or.inr (Or.inr ⟨u.1, u.2, rfl⟩))⟩

theorem mat_el (u : ↥oct) : mat (el u) = place u.1 := rfl
theorem el_injective : Function.Injective el := fun _ _ h =>
  Subtype.ext (place_injective (congrArg mat h))
theorem el_opp (u : ↥oct) : el (opp u) = -el u := mat_injective (place_neg u.1)

/-- The elements `A, B, C`. -/
def A : Q8 := el (pt 0)
def B : Q8 := el (pt 1)
def C : Q8 := el (pt 2)
theorem mat_ABC : mat A = matA ∧ mat B = matB ∧ mat C = matC := place_e

/-- Step 1. For two of the six elements, at the points `u` and `v`: the product is `-I` if `v = u`, it
is `I` if `v = -u`, and otherwise it is the element at the point `u × v`. -/
theorem step_one (u v : ↥oct) :
    (v = u → el u * el v = -1) ∧ (v = opp u → el u * el v = 1) ∧
    (∀ (h : v ≠ u) (h' : v ≠ opp u), el u * el v = el (cross u v h h')) := by
  obtain ⟨p, q, r⟩ := products u v
  exact ⟨fun h => mat_injective (p h), fun h => mat_injective (q h),
    fun h h' => mat_injective (r h h')⟩

theorem sq_el (u : ↥oct) : el u * el u = -1 := (step_one u u).1 rfl

theorem neg_one_ne : (-1 : Q8) ≠ 1 := fun h => by
  have := congrFun (congrFun (congrArg mat h) 0) 0
  rw [mat_neg, mat_one] at this
  norm_num at this

/-! ## Step 2: rotations are automorphisms -/

/-- The list of the eight elements: `I` and `-I`, and one element for each of the six points. -/
def decode : Bool ⊕ ↥oct → Q8
  | .inl true => 1
  | .inl false => -1
  | .inr u => el u

theorem decode_bijective : Function.Bijective decode := by
  have ne (u : ↥oct) : el u ≠ 1 ∧ el u ≠ -1 := by
    constructor <;> intro h <;> have s := sq_el u <;> rw [h] at s
    · exact neg_one_ne (by simpa using s.symm)
    · exact neg_one_ne (by simpa using s.symm)
  constructor
  · rintro ((_ | _) | u) ((_ | _) | v) h <;> simp only [decode] at h
    · rfl
    · exact (neg_one_ne h).elim
    · exact ((ne v).2 h.symm).elim
    · exact (neg_one_ne h.symm).elim
    · rfl
    · exact ((ne v).1 h.symm).elim
    · exact ((ne u).2 h).elim
    · exact ((ne u).1 h).elim
    · exact congrArg Sum.inr (el_injective h)
  · intro x
    rcases (mem_iff _).mp x.2 with h | h | ⟨u, hu, h⟩
    · exact ⟨.inl true, mat_injective h.symm⟩
    · exact ⟨.inl false, mat_injective h.symm⟩
    · exact ⟨.inr ⟨u, hu⟩, mat_injective h.symm⟩

def list : Bool ⊕ ↥oct ≃ Q8 := Equiv.ofBijective decode decode_bijective

theorem cases (x : Q8) : x = 1 ∨ x = -1 ∨ ∃ u, x = el u := by
  obtain ⟨(_ | _) | u, rfl⟩ := decode_bijective.2 x
  · exact Or.inr (Or.inl rfl)
  · exact Or.inl rfl
  · exact Or.inr (Or.inr ⟨u, rfl⟩)

/-- The matrix of a rotation of the cube. -/
abbrev rot (ρ : Rot cube) : Matrix (Fin 3) (Fin 3) ℝ := ρ.1.1

theorem rot_mem (ρ : Rot cube) {u : V} (hu : u ∈ oct) : rot ρ *ᵥ u ∈ oct := by
  have h : ρ.1 ∈ Rot oct := cubeStep.1 ▸ ρ.2
  exact ((memRot _ _).mp h).le ⟨u, hu, rfl⟩

theorem rot_mul (ρ σ : Rot cube) : rot (ρ * σ) = rot ρ * rot σ := rfl
theorem rot_one : rot 1 = 1 := rfl

/-- A rotation of the cube permutes the six points. -/
def turn (ρ : Rot cube) : ↥oct ≃ ↥oct where
  toFun u := ⟨rot ρ *ᵥ u.1, rot_mem ρ u.2⟩
  invFun u := ⟨rot ρ⁻¹ *ᵥ u.1, rot_mem ρ⁻¹ u.2⟩
  left_inv u := Subtype.ext (by
    change rot ρ⁻¹ *ᵥ (rot ρ *ᵥ u.1) = u.1
    rw [mulVec_mulVec, ← rot_mul, inv_mul_cancel, rot_one, one_mulVec])
  right_inv u := Subtype.ext (by
    change rot ρ *ᵥ (rot ρ⁻¹ *ᵥ u.1) = u.1
    rw [mulVec_mulVec, ← rot_mul, mul_inv_cancel, rot_one, one_mulVec])

theorem turn_val (ρ : Rot cube) (u : ↥oct) : (turn ρ u).1 = rot ρ *ᵥ u.1 := rfl

/-- A rotation keeps opposite points opposite. -/
theorem turn_opp (ρ : Rot cube) (u : ↥oct) : turn ρ (opp u) = opp (turn ρ u) :=
  Subtype.ext (show rot ρ *ᵥ (-u.1) = -(rot ρ *ᵥ u.1) from mulVec_neg _ _)

/-- `ρ(u × v) = ρ(u) × ρ(v)`. -/
theorem turn_cross (ρ : Rot cube) (u v : ↥oct) :
    rot ρ *ᵥ (u.1 ⨯₃ v.1) = (turn ρ u).1 ⨯₃ (turn ρ v).1 :=
  (mulVec_cross_mulVec_of_mem_specialOrthogonalGroup ρ.1.2 u.1 v.1).symm

/-- The map `ρ*` that fixes `I` and `-I` and moves the other six elements like `ρ`. -/
def move (ρ : Rot cube) : Q8 ≃ Q8 :=
  list.symm.trans ((Equiv.sumCongr (Equiv.refl Bool) (turn ρ)).trans list)

theorem move_one (ρ : Rot cube) : move ρ 1 = 1 := by
  change move ρ (list (.inl true)) = _
  simp only [move, Equiv.trans_apply, Equiv.symm_apply_apply]; rfl
theorem move_neg_one (ρ : Rot cube) : move ρ (-1) = -1 := by
  change move ρ (list (.inl false)) = _
  simp only [move, Equiv.trans_apply, Equiv.symm_apply_apply]; rfl
theorem move_el (ρ : Rot cube) (u : ↥oct) : move ρ (el u) = el (turn ρ u) := by
  change move ρ (list (.inr u)) = _
  simp only [move, Equiv.trans_apply, Equiv.symm_apply_apply]; rfl

theorem move_neg (ρ : Rot cube) (x : Q8) : move ρ (-x) = -move ρ x := by
  rcases cases x with rfl | rfl | ⟨u, rfl⟩
  · rw [move_neg_one, move_one]
  · rw [neg_neg, move_neg_one, move_one, neg_neg]
  · rw [← el_opp, move_el, move_el, turn_opp, el_opp]

/-- `ρ*` respects all products. -/
theorem move_mul (ρ : Rot cube) (x y : Q8) : move ρ (x * y) = move ρ x * move ρ y := by
  rcases cases x with rfl | rfl | ⟨u, rfl⟩
  · rw [move_one, one_mul, one_mul]
  · rw [move_neg_one, neg_one_mul, neg_one_mul, move_neg]
  rcases cases y with rfl | rfl | ⟨v, rfl⟩
  · rw [move_one, mul_one, mul_one]
  · rw [move_neg_one, mul_neg_one, mul_neg_one, move_neg]
  -- a product of two of the six
  rw [move_el, move_el]
  by_cases h : v = u
  · rw [(step_one _ _).1 h, (step_one _ _).1 (congrArg (turn ρ) h), move_neg_one]
  by_cases h' : v = opp u
  · rw [(step_one _ _).2.1 h', (step_one _ _).2.1 (by rw [h', turn_opp]), move_one]
  · have k : turn ρ v ≠ turn ρ u := fun e => h ((turn ρ).injective e)
    have k' : turn ρ v ≠ opp (turn ρ u) := fun e =>
      h' ((turn ρ).injective (e.trans (turn_opp ρ u).symm))
    rw [(step_one _ _).2.2 h h', (step_one _ _).2.2 k k', move_el]
    exact congrArg el (Subtype.ext (turn_cross ρ u v))

/-- Step 2. `ρ ↦ ρ*` is a homomorphism from the rotations of the cube to the automorphisms. -/
def star : Rot cube →* MulAut Q8 where
  toFun ρ := MulEquiv.mk' (move ρ) (move_mul ρ)
  map_one' := MulEquiv.ext fun x => by
    change move 1 x = x
    rcases cases x with rfl | rfl | ⟨u, rfl⟩
    · exact move_one _
    · exact move_neg_one _
    · rw [move_el]; exact congrArg el (Subtype.ext (one_mulVec u.1))
  map_mul' ρ σ := MulEquiv.ext fun x => by
    change move (ρ * σ) x = move ρ (move σ x)
    rcases cases x with rfl | rfl | ⟨u, rfl⟩
    · simp only [move_one]
    · simp only [move_neg_one]
    · simp only [move_el]
      exact congrArg el (Subtype.ext (mulVec_mulVec u.1 (rot ρ) (rot σ)).symm)

theorem star_el (ρ : Rot cube) (u : ↥oct) : star ρ (el u) = el (turn ρ u) := move_el ρ u

/-- Different rotations give different automorphisms. -/
theorem star_injective : Function.Injective star := by
  intro ρ σ h
  apply Subtype.ext
  apply Subtype.ext
  apply ext_of_mulVec_single
  intro i
  have := DFunLike.congr_fun h (el (pt i))
  rw [star_el, star_el] at this
  exact congrArg Subtype.val (el_injective this)

end

end Arche.Lessons.Next.N2Self.Quaternion
