import Arche.Lessons.First.G1Affine.Lines
import Arche.Lessons.First.G1Infinity.CrossRatio
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs

set_option autoImplicit false

/-!
Certificate for the claim `m5` of `dev.geo.infinity.duality.off-the-paper`: the section "What must be
known first" and its pause.

`IsPt p v` says that `v ≠ 0` and that `p` is the point `K v`, so `IsPt p ![x, y, z]` says
`p = [x : y : z]`. A set `P + K v` with `v ≠ 0` is a line of an affine space.
-/

namespace Arche.Developments.OffThePaper.Claim5

open scoped LinearAlgebra.Projectivization Matrix
open Module Arche.Lessons.First.G1Infinity.CrossRatio
open Arche.Lessons.First.G1Affine.Lines (IsLine line line_unique isLine_through mem_through_right
  self_mem_line exists_outside)

section Projective
variable {K n : Type*} [Field K] [Fintype n]

/-- The line (for three coordinates) with the coordinates `u`: the points on which the equation
`∑ u_i x_i = 0` holds. -/
def lineOf (u : n → K) : Set (ℙ K (n → K)) := {p | ∀ x ∈ p.submodule, u ⬝ᵥ x = 0}

theorem mem_lineOf {u v : n → K} {p : ℙ K (n → K)} (h : IsPt p v) :
    p ∈ lineOf u ↔ u ⬝ᵥ v = 0 := by
  constructor
  · exact fun hp => hp v ((h.le_iff _).1 le_rfl)
  · intro h0 x hx
    rw [h.submodule, Submodule.mem_span_singleton] at hx
    obtain ⟨c, rfl⟩ := hx
    rw [dotProduct_smul, h0, smul_zero]

variable [DecidableEq n]

theorem mulVec_inj (g : GL n K) : Function.Injective (g : Matrix n n K).mulVecLin := by
  intro v w h
  have h1 : (g : Matrix n n K) *ᵥ v = (g : Matrix n n K) *ᵥ w := h
  have h2 := congrArg (((g⁻¹ : GL n K) : Matrix n n K) *ᵥ ·) h1
  simpa [Matrix.mulVec_mulVec] using h2

/-- The projective map of the invertible matrix `g`: it sends the point of `v` to the point of
`g v`. -/
def move (g : GL n K) : ℙ K (n → K) → ℙ K (n → K) :=
  Projectivization.map (g : Matrix n n K).mulVecLin (mulVec_inj g)

theorem move_pt (g : GL n K) {p : ℙ K (n → K)} {v : n → K} (h : IsPt p v) :
    IsPt (move g p) ((g : Matrix n n K) *ᵥ v) := by
  obtain ⟨h0, rfl⟩ := h
  exact ⟨fun e => h0 (mulVec_inj g (e.trans (map_zero _).symm)), rfl⟩

/-- The line with the coordinates `u` goes to the line with the coordinates `g⁻ᵀ u`. -/
theorem move_line (g : GL n K) (u : n → K) :
    move g '' lineOf u = lineOf (((g⁻¹ : GL n K) : Matrix n n K)ᵀ *ᵥ u) := by
  have key : ∀ v, (((g⁻¹ : GL n K) : Matrix n n K)ᵀ *ᵥ u) ⬝ᵥ ((g : Matrix n n K) *ᵥ v) = u ⬝ᵥ v := by
    intro v
    rw [Matrix.mulVec_transpose, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec, ← Units.val_mul,
      inv_mul_cancel, Units.val_one, Matrix.one_mulVec]
  ext q
  constructor
  · rintro ⟨p, hp, rfl⟩
    obtain ⟨v, hv⟩ := IsPt.exists p
    rw [mem_lineOf (move_pt g hv), key]
    exact (mem_lineOf hv).1 hp
  · intro hq
    obtain ⟨w, hw⟩ := IsPt.exists q
    have hv := move_pt g⁻¹ hw
    have e : (g : Matrix n n K) *ᵥ (((g⁻¹ : GL n K) : Matrix n n K) *ᵥ w) = w := by
      rw [Matrix.mulVec_mulVec, ← Units.val_mul, mul_inv_cancel, Units.val_one, Matrix.one_mulVec]
    refine ⟨move g⁻¹ q, (mem_lineOf hv).2 ?_, ?_⟩
    · rw [← key, e]
      exact (mem_lineOf hw).1 hq
    · have h := move_pt g hv
      rw [e] at h
      exact h.eq hw

end Projective

/-- The matrix of the map `[x : y : z] ↦ [2x : y : z]`. -/
noncomputable def stretch : GL (Fin 3) ℚ :=
  Matrix.GeneralLinearGroup.mkOfDetNeZero !![2, 0, 0; 0, 1, 0; 0, 0, 1]
    (by simp [Matrix.det_fin_three])

theorem stretch_mulVec (x y z : ℚ) :
    (stretch : Matrix (Fin 3) (Fin 3) ℚ) *ᵥ ![x, y, z] = ![2 * x, y, z] := by
  change !![2, 0, 0; 0, 1, 0; 0, 0, 1] *ᵥ ![x, y, z] = _
  ext i
  fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three]

theorem pt_exists {K : Type*} [Field K] (v : Fin 3 → K) (h : v ≠ 0) :
    ∃ p : ℙ K (Fin 3 → K), IsPt p v := ⟨_, h, rfl⟩

theorem stretch_line :
    move stretch '' lineOf ![(1 : ℚ), 1, 1] = lineOf ![(1 : ℚ), 2, 2] := by
  ext q
  obtain ⟨w, hw⟩ := IsPt.exists q
  rw [mem_lineOf hw]
  constructor
  · rintro ⟨p, hp, rfl⟩
    obtain ⟨v, hv⟩ := IsPt.exists p
    rw [mem_lineOf hv] at hp
    have e : v = ![v 0, v 1, v 2] := by ext i; fin_cases i <;> rfl
    have h := move_pt stretch hv
    rw [e, stretch_mulVec] at h
    obtain ⟨c, -, rfl⟩ := h.exists_smul hw
    simp [dotProduct, Fin.sum_univ_three] at hp ⊢
    linear_combination 2 * c * hp
  · intro h
    have h0 : ![w 0 / 2, w 1, w 2] ≠ 0 := by
      intro e
      apply hw.ne_zero
      have e0 := congrFun e 0
      have e1 := congrFun e 1
      have e2 := congrFun e 2
      simp at e0 e1 e2
      ext i
      fin_cases i <;> assumption
    obtain ⟨p, hp⟩ := pt_exists _ h0
    refine ⟨p, (mem_lineOf hp).2 ?_, ?_⟩
    · simp [dotProduct, Fin.sum_univ_three] at h ⊢
      linear_combination h / 2
    · have h1 := move_pt stretch hp
      rw [stretch_mulVec] at h1
      have e : ![2 * (w 0 / 2), w 1, w 2] = w := by
        ext i
        fin_cases i
        · change 2 * (w 0 / 2) = w 0
          ring
        · rfl
        · rfl
      rw [e] at h1
      exact h1.eq hw

/-- The point `[2 : -1 : 0]` lies on `x + 2y + 2z = 0` and not on `2x + y + z = 0`. -/
theorem lines_ne : lineOf ![(1 : ℚ), 2, 2] ≠ lineOf ![(2 : ℚ), 1, 1] := by
  intro e
  obtain ⟨p, hp⟩ := pt_exists ![(2 : ℚ), -1, 0] fun h => by simpa using congrFun h 0
  have h1 : p ∈ lineOf ![(1 : ℚ), 2, 2] :=
    (mem_lineOf hp).2 (by simp [dotProduct, Fin.sum_univ_three])
  rw [e, mem_lineOf hp] at h1
  norm_num [dotProduct, Fin.sum_univ_three] at h1

/-- In an affine plane there are two different lines without a common point. -/
theorem exists_parallels {K V X : Type*} [Field K] [AddCommGroup V] [Module K V] [AddTorsor V X]
    (hV : finrank K V = 2) :
    ∃ s t : Set X, IsLine K s ∧ IsLine K t ∧ s ≠ t ∧ s ∩ t = ∅ := by
  have : FiniteDimensional K V := .of_finrank_pos (by omega)
  have : Nontrivial V := nontrivial_of_finrank_pos (R := K) (by omega)
  obtain ⟨v, hv⟩ := exists_ne (0 : V)
  obtain ⟨u, hu⟩ := exists_outside (K := K) (by rw [← finrank_eq_rank, hV]; norm_num) v
  obtain ⟨P⟩ : Nonempty X := inferInstance
  have h0 : line K P v ∩ line K (u +ᵥ P) v = ∅ := by
    refine Set.eq_empty_of_forall_notMem ?_
    rintro _ ⟨⟨a, rfl⟩, b, h⟩
    rw [vadd_vadd] at h
    have h1 := vadd_right_cancel _ h
    exact hu (a - b) (by rw [sub_smul, h1, add_sub_cancel_left])
  refine ⟨_, _, ⟨P, v, hv, rfl⟩, ⟨u +ᵥ P, v, hv, rfl⟩, fun e => ?_, h0⟩
  rw [← e, Set.inter_self] at h0
  exact Set.notMem_empty P (h0 ▸ self_mem_line P v)

/-- The claim `m5`. -/
theorem certificate :
    -- the map `[x : y : z] ↦ [2x : y : z]` over `ℚ` is the projective map of an invertible matrix
    ((∀ (p : ℙ ℚ (Fin 3 → ℚ)) (x y z : ℚ), IsPt p ![x, y, z] →
        IsPt (move stretch p) ![2 * x, y, z]) ∧
      -- it sends `[1 : 1 : 1]` to `[2 : 1 : 1]`
      (∀ p : ℙ ℚ (Fin 3 → ℚ), IsPt p ![1, 1, 1] → IsPt (move stretch p) ![2, 1, 1]) ∧
      -- it sends the line `x + y + z = 0` to the line `x + 2y + 2z = 0`
      move stretch '' {p | ∀ x y z : ℚ, IsPt p ![x, y, z] → x + y + z = 0} =
        {p | ∀ x y z : ℚ, IsPt p ![x, y, z] → x + 2 * y + 2 * z = 0} ∧
      -- and this is not the line `2x + y + z = 0`
      {p : ℙ ℚ (Fin 3 → ℚ) | ∀ x y z : ℚ, IsPt p ![x, y, z] → x + 2 * y + 2 * z = 0} ≠
        {p | ∀ x y z : ℚ, IsPt p ![x, y, z] → 2 * x + y + z = 0}) ∧
    -- in general, over a field and for any number of coordinates: the invertible matrix `g` sends the
    -- point of `v` to that of `g v`, and the line with the coordinates `u` to that with `g⁻ᵀ u`
    (∀ (K n : Type*) [Field K] [Fintype n] [DecidableEq n] (g : GL n K),
      (∀ (p : ℙ K (n → K)) (v : n → K), IsPt p v → IsPt (move g p) ((g : Matrix n n K) *ᵥ v)) ∧
      (∀ (u v : n → K) (p : ℙ K (n → K)), IsPt p v → (p ∈ lineOf u ↔ ∑ i, u i * v i = 0)) ∧
      ∀ u : n → K, u ≠ 0 → ((g⁻¹ : GL n K) : Matrix n n K)ᵀ *ᵥ u ≠ 0 ∧
        move g '' lineOf u = lineOf (((g⁻¹ : GL n K) : Matrix n n K)ᵀ *ᵥ u)) ∧
    -- in an affine plane over a field there are two different lines without a common point, but two
    -- different points always have exactly one line
    ∀ (K V X : Type*) [Field K] [AddCommGroup V] [Module K V] [AddTorsor V X], finrank K V = 2 →
      (∃ s t : Set X, IsLine K s ∧ IsLine K t ∧ s ≠ t ∧ s ∩ t = ∅) ∧
      ∀ A B : X, A ≠ B → ∃! s : Set X, IsLine K s ∧ A ∈ s ∧ B ∈ s := by
  have e : ∀ a b c : ℚ, {p : ℙ ℚ (Fin 3 → ℚ) | ∀ x y z : ℚ, IsPt p ![x, y, z] →
      a * x + b * y + c * z = 0} = lineOf ![a, b, c] := by
    intro a b c
    ext p
    constructor
    · intro h
      obtain ⟨v, hv⟩ := IsPt.exists p
      have e : v = ![v 0, v 1, v 2] := by ext i; fin_cases i <;> rfl
      rw [mem_lineOf hv]
      simpa [dotProduct, Fin.sum_univ_three] using h _ _ _ (e ▸ hv)
    · intro h x y z hp
      simpa [dotProduct, Fin.sum_univ_three] using (mem_lineOf hp).1 h
  have h1 := e 1 1 1
  have h2 := e 1 2 2
  have h3 := e 2 1 1
  simp only [one_mul] at h1 h2 h3
  have key : ∀ (p : ℙ ℚ (Fin 3 → ℚ)) (x y z : ℚ), IsPt p ![x, y, z] →
      IsPt (move stretch p) ![2 * x, y, z] := fun p x y z h => by
    have h' := move_pt stretch h
    rwa [stretch_mulVec] at h'
  refine ⟨⟨key, fun p h => by simpa using key p 1 1 1 h, ?_, ?_⟩, ?_, ?_⟩
  · rw [h1, h2]
    exact stretch_line
  · rw [h2, h3]
    exact lines_ne
  · intro K n _ _ _ g
    refine ⟨fun p v => move_pt g, fun u v p hp => mem_lineOf hp, fun u hu => ⟨fun h => hu ?_,
      move_line g u⟩⟩
    have h' := congrArg ((g : Matrix n n K)ᵀ *ᵥ ·) h
    simpa [Matrix.mulVec_mulVec, ← Matrix.transpose_mul, ← Units.val_mul] using h'
  · intro K V X _ _ _ _ hV
    refine ⟨exists_parallels hV, fun A B hAB => ⟨line K A (B -ᵥ A),
      ⟨isLine_through hAB, self_mem_line _ _, mem_through_right A B⟩, fun s hs => ?_⟩⟩
    exact line_unique hs.1 hAB hs.2.1 hs.2.2

end Arche.Developments.OffThePaper.Claim5
