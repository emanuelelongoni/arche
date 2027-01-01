import Mathlib

/-! Certificate of `x.grp.linear.unitriangular-and-heisenberg.13.solution`. Written in River Pilot, set up with DeepSeek V4.1 Flash (the run does not record its model); read against the text by two Opus 5.6 sessions. -/

namespace Arche.Lessons.EasyPieces.HeisenbergCommuting

open scoped commutatorElement

namespace Exercise03

/-- The underlying set of the Heisenberg group over a field `F`, in coordinates
`(a, b, c)`. -/
structure H (F : Type*) where
  a : F
  b : F
  c : F

namespace H

@[ext] theorem ext {F : Type*} (g h : H F) (ha : g.a = h.a) (hb : g.b = h.b)
    (hc : g.c = h.c) : g = h := by
  cases g
  cases h
  simp_all

variable {F : Type*} [Field F]

instance instMul : Mul (H F) where
  mul g h := ⟨g.a + h.a, g.b + h.b, g.c + h.c + g.a * h.b⟩

instance instOne : One (H F) where
  one := ⟨0, 0, 0⟩

instance instInv : Inv (H F) where
  inv g := ⟨-g.a, -g.b, -g.c + g.a * g.b⟩

@[simp] theorem mul_def (g h : H F) :
    g * h = ⟨g.a + h.a, g.b + h.b, g.c + h.c + g.a * h.b⟩ := rfl

@[simp] theorem one_def : (1 : H F) = ⟨0, 0, 0⟩ := rfl

@[simp] theorem inv_def (g : H F) :
    g⁻¹ = ⟨-g.a, -g.b, -g.c + g.a * g.b⟩ := rfl

instance instGroup : Group (H F) where
  mul_assoc g h k := by
    apply H.ext <;> simp <;> ring
  one_mul g := by
    apply H.ext <;> simp
  mul_one g := by
    apply H.ext <;> simp
  inv_mul_cancel g := by
    apply H.ext <;> simp <;> ring

/-- The image of `(a, b, c)` in `F^2`, written as the vector `![a, b]`. -/
def proj (g : H F) : Fin 2 → F := ![g.a, g.b]

/-- The central element `(0, 0, t)`. -/
def centerOf (t : F) : H F := ⟨0, 0, t⟩

/-- The `2 x 2` matrix with columns `v` and `w`. -/
def columnMatrix (v w : Fin 2 → F) : Matrix (Fin 2) (Fin 2) F :=
  fun i j => ![v, w] j i

/-- The determinant form `det (v, w) = v₀ w₁ - v₁ w₀` on `F^2`. -/
def detForm (v w : Fin 2 → F) : F := v 0 * w 1 - v 1 * w 0

end H

open H

variable {F : Type*} [Field F]

theorem commute_iff_coord (g h : H F) :
    g * h = h * g ↔ g.a * h.b = h.a * g.b := by
  constructor
  · intro heq
    have hc := congrArg H.c heq
    simp [mul_def] at hc
    linear_combination hc
  · intro hab
    apply H.ext <;> simp [mul_def, hab] <;> ring

theorem commute_iff_sub_zero (g h : H F) :
    g * h = h * g ↔ g.a * h.b - h.a * g.b = 0 := by
  rw [commute_iff_coord]
  exact sub_eq_zero.symm

theorem columnMatrix_col (v w : Fin 2 → F) :
    (columnMatrix v w).col = ![v, w] := by
  funext j i
  rfl

theorem columnMatrix_det (v w : Fin 2 → F) :
    (columnMatrix v w).det = detForm v w := by
  rw [Matrix.det_fin_two]
  simp [columnMatrix, detForm]
  ring

theorem det_eq_zero_iff_not_linearIndependent (M : Matrix (Fin 2) (Fin 2) F) :
    M.det = 0 ↔ ¬ LinearIndependent F M.col := by
  have hLI : LinearIndependent F M.col ↔ M.det ≠ 0 := by
    calc
      LinearIndependent F M.col ↔ IsUnit M := Matrix.linearIndependent_col_iff_isUnit
      _ ↔ IsUnit M.det := Matrix.isUnit_iff_isUnit_det M
      _ ↔ M.det ≠ 0 := isUnit_iff_ne_zero
  constructor
  · intro hdet hLI'
    exact (hLI.mp hLI') hdet
  · intro hnot
    by_contra hdet
    exact hnot (hLI.mpr hdet)

theorem commute_iff_linearDependent (g h : H F) :
    g * h = h * g ↔ ¬ LinearIndependent F ![proj g, proj h] := by
  rw [commute_iff_sub_zero]
  have hiff := det_eq_zero_iff_not_linearIndependent
    (columnMatrix (proj g) (proj h))
  rw [columnMatrix_col, columnMatrix_det] at hiff
  simpa [detForm, proj, mul_comm g.b h.a] using hiff

theorem commutator_eq (g h : H F) :
    ⁅g, h⁆ = centerOf (detForm (proj g) (proj h)) := by
  apply H.ext <;>
    simp [commutatorElement_def, mul_def, inv_def, centerOf, detForm, proj] <;>
    ring

theorem mem_center_iff (g : H F) :
    g ∈ Subgroup.center (H F) ↔ g.a = 0 ∧ g.b = 0 := by
  constructor
  · intro hg
    have h1 : (⟨1, 0, 0⟩ : H F) * g = g * (⟨1, 0, 0⟩ : H F) :=
      Subgroup.mem_center_iff.mp hg (⟨1, 0, 0⟩ : H F)
    have h2 : (⟨0, 1, 0⟩ : H F) * g = g * (⟨0, 1, 0⟩ : H F) :=
      Subgroup.mem_center_iff.mp hg (⟨0, 1, 0⟩ : H F)
    rw [commute_iff_coord] at h1 h2
    simp at h1 h2
    exact ⟨h2.symm, h1⟩
  · rintro ⟨ha, hb⟩
    rw [Subgroup.mem_center_iff]
    intro x
    rw [commute_iff_coord]
    simp [ha, hb]

def projHom : H F →* Multiplicative (Fin 2 → F) where
  toFun g := Multiplicative.ofAdd (proj g)
  map_one' := by
    apply Multiplicative.ext
    funext i
    fin_cases i <;> simp [proj]
  map_mul' g h := by
    apply Multiplicative.ext
    funext i
    fin_cases i <;> simp [proj, mul_def]

theorem projHom_surjective :
    Function.Surjective (projHom : H F →* Multiplicative (Fin 2 → F)) := by
  intro v
  refine ⟨⟨(Multiplicative.toAdd v) 0, (Multiplicative.toAdd v) 1, 0⟩, ?_⟩
  apply Multiplicative.ext
  funext i
  fin_cases i <;> simp [projHom, proj]

theorem ker_projHom :
    MonoidHom.ker (projHom : H F →* Multiplicative (Fin 2 → F)) =
      Subgroup.center (H F) := by
  ext g
  rw [MonoidHom.mem_ker, mem_center_iff]
  constructor
  · intro hg
    have h0 : proj g = 0 := by
      have := congrArg Multiplicative.toAdd hg
      simpa [projHom] using this
    exact ⟨by simpa [proj] using congrFun h0 0,
      by simpa [proj] using congrFun h0 1⟩
  · rintro ⟨ha, hb⟩
    apply Multiplicative.ext
    funext i
    fin_cases i <;> simp [projHom, proj, ha, hb]

noncomputable def quotientEquiv :
    (H F ⧸ Subgroup.center (H F)) ≃* Multiplicative (Fin 2 → F) :=
  QuotientGroup.liftEquiv (N := Subgroup.center (H F))
    (φ := (projHom : H F →* Multiplicative (Fin 2 → F)))
    (hφ := projHom_surjective) (HN := ker_projHom.symm)

theorem quotientEquiv_mk (g : H F) :
    quotientEquiv (QuotientGroup.mk (s := Subgroup.center (H F)) g) =
      Multiplicative.ofAdd (proj g) := by
  rfl

theorem proj_eq_of_mk_eq {g g' : H F}
    (hg : QuotientGroup.mk (s := Subgroup.center (H F)) g =
      QuotientGroup.mk (s := Subgroup.center (H F)) g') :
    proj g = proj g' := by
  have h := congrArg (quotientEquiv (F := F)) hg
  rw [quotientEquiv_mk, quotientEquiv_mk] at h
  exact Multiplicative.ofAdd.injective h

end Exercise03

open Exercise03
open H

theorem main (F : Type*) [Field F] :
    -- (1) The product rule for `gh` and `hg`.
    (∀ g h : H F,
      g * h = ⟨g.a + h.a, g.b + h.b, g.c + h.c + g.a * h.b⟩ ∧
      h * g = ⟨h.a + g.a, h.b + g.b, h.c + g.c + h.a * g.b⟩) ∧
    -- (1), (2) First two entries agree; commutation is equality of third entries,
    -- equivalently `ab' = a'b`, equivalently `ab' - a'b = 0`.
    (∀ g h : H F,
      (g * h).a = (h * g).a ∧
      (g * h).b = (h * g).b ∧
      (g * h = h * g ↔ g.a * h.b = h.a * g.b) ∧
      (g * h = h * g ↔ g.a * h.b - h.a * g.b = 0)) ∧
    -- (3) `ab' - a'b` is the determinant of the matrix with columns `(a, b)` and
    -- `(a', b')`.
    (∀ a b a' b' : F,
      (columnMatrix ![a, b] ![a', b']).det = a * b' - a' * b ∧
      (!![a, a'; b, b'] : Matrix (Fin 2) (Fin 2) F).det = a * b' - a' * b) ∧
    -- (3) For every `2 x 2` matrix, determinant zero exactly when its columns are
    -- linearly dependent.
    (∀ M : Matrix (Fin 2) (Fin 2) F,
      M.det = 0 ↔ ¬ LinearIndependent F M.col) ∧
    -- (3) The determinant of the column matrix is the determinant form.
    (∀ v w : Fin 2 → F, (columnMatrix v w).det = detForm v w) ∧
    -- (4) `g` and `h` commute exactly when their images in `F^2` are linearly
    -- dependent.
    (∀ g h : H F,
      g * h = h * g ↔ ¬ LinearIndependent F ![proj g, proj h]) ∧
    -- Final paragraph: `[g, h] = (0, 0, ab' - a'b)`, with first two coordinates 0.
    (∀ g h : H F,
      ⁅g, h⁆ = centerOf (detForm (proj g) (proj h)) ∧
      (⁅g, h⁆).a = 0 ∧
      (⁅g, h⁆).b = 0 ∧
      (⁅g, h⁆).c = g.a * h.b - h.a * g.b) ∧
    -- The commutator depends only on the images in `F^2`.
    (∀ g h g' h' : H F,
      proj g = proj g' → proj h = proj h' → ⁅g, h⁆ = ⁅g', h'⁆) ∧
    -- The commutator descends to the quotient `H(F)/Z`.
    (∀ g h g' h' : H F,
      QuotientGroup.mk (s := Subgroup.center (H F)) g =
        QuotientGroup.mk (s := Subgroup.center (H F)) g' →
      QuotientGroup.mk (s := Subgroup.center (H F)) h =
        QuotientGroup.mk (s := Subgroup.center (H F)) h' →
      ⁅g, h⁆ = ⁅g', h'⁆) ∧
    -- `[g, h]` is linear in each image variable.
    (∀ v v' w w' : Fin 2 → F, ∀ c : F,
      detForm (v + v') w = detForm v w + detForm v' w ∧
      detForm (c • v) w = c * detForm v w ∧
      detForm v (w + w') = detForm v w + detForm v w' ∧
      detForm v (c • w) = c * detForm v w) ∧
    -- Swapping the arguments changes the sign.
    (∀ v w : Fin 2 → F, detForm w v = -detForm v w) ∧
    (∀ g h : H F, ⁅h, g⁆ = ⁅g, h⁆⁻¹ ∧
      ⁅h, g⁆ = centerOf (-(detForm (proj g) (proj h)))) ∧
    -- The center is exactly the set of elements `(0, 0, c)`.
    (∀ g : H F, g ∈ Subgroup.center (H F) ↔ g.a = 0 ∧ g.b = 0) ∧
    -- The quotient `H(F)/Z` is isomorphic to `F^2`, via the projection.
    (∃ e : (H F ⧸ Subgroup.center (H F)) ≃* Multiplicative (Fin 2 → F),
      ∀ g : H F,
        e (QuotientGroup.mk (s := Subgroup.center (H F)) g) =
          Multiplicative.ofAdd (proj g)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro g h
    exact ⟨mul_def g h, mul_def h g⟩
  · intro g h
    refine ⟨?_, ?_, ?_, ?_⟩
    · simp [mul_def, add_comm]
    · simp [mul_def, add_comm]
    · exact commute_iff_coord g h
    · exact commute_iff_sub_zero g h
  · intro a b a' b'
    refine ⟨?_, ?_⟩
    · rw [columnMatrix_det]
      simp [detForm]
      ring
    · exact Matrix.det_fin_two_of a a' b b'
  · exact fun M => det_eq_zero_iff_not_linearIndependent M
  · exact fun v w => columnMatrix_det v w
  · exact fun g h => commute_iff_linearDependent g h
  · intro g h
    refine ⟨commutator_eq g h, ?_, ?_, ?_⟩
    · rw [commutator_eq g h]
      simp [centerOf]
    · rw [commutator_eq g h]
      simp [centerOf]
    · rw [commutator_eq g h]
      simp [centerOf, detForm, proj]
      ring
  · intro g h g' h' hg hh
    rw [commutator_eq g h, commutator_eq g' h', hg, hh]
  · intro g h g' h' hg hh
    have hpg : proj g = proj g' := proj_eq_of_mk_eq hg
    have hph : proj h = proj h' := proj_eq_of_mk_eq hh
    rw [commutator_eq g h, commutator_eq g' h', hpg, hph]
  · intro v v' w w' c
    refine ⟨?_, ?_, ?_, ?_⟩
    · simp [detForm, Pi.add_apply]
      ring
    · simp [detForm, Pi.smul_apply, smul_eq_mul]
      ring
    · simp [detForm, Pi.add_apply]
      ring
    · simp [detForm, Pi.smul_apply, smul_eq_mul]
      ring
  · intro v w
    simp [detForm]
    ring
  · intro g h
    refine ⟨?_, ?_⟩
    · simpa using (commutatorElement_inv (g₁ := g) (g₂ := h)).symm
    · rw [commutator_eq h g]
      simp [detForm]
      ring
  · exact fun g => mem_center_iff g
  · exact ⟨quotientEquiv, fun g => quotientEquiv_mk g⟩

end Arche.Lessons.EasyPieces.HeisenbergCommuting
