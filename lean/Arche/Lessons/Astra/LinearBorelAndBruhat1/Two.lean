import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
import Mathlib.Topology.Compactification.OnePoint.ProjectiveLine
import Mathlib.Tactic

noncomputable section
namespace Arche.Lessons.Astra.LinearBorelAndBruhat1.Two

open Matrix OnePoint
open scoped MatrixGroups
variable {F : Type*} [Field F]

abbrev G (F : Type*) [Field F] := GL (Fin 2) F
def B (F : Type*) [Field F] : Set (G F) := {g | g 1 0 = 0}
def w : G F := GeneralLinearGroup.mkOfDetNeZero !![0, 1; 1, 0] (by simp [det_fin_two])
def u (z : F) : G F := GeneralLinearGroup.mkOfDetNeZero !![1, z; 0, 1] (by simp [det_fin_two])
def upper (p r s : F) (hp : p ≠ 0) (hs : s ≠ 0) : G F :=
  GeneralLinearGroup.mkOfDetNeZero !![p, r; 0, s] (by simp [det_fin_two, hp, hs])

def cell (F : Type*) [Field F] : Set (G F) :=
  {g | ∃ b ∈ B F, ∃ c ∈ B F, b * w * c = g}

/-- A unitriangular matrix is specified by its upper-right entry. -/
def assemble (p : F × B F) : G F := u p.1 * w * p.2.val

lemma assemble_mem (p : F × B F) : assemble p ∈ cell F :=
  ⟨u p.1, rfl, p.2.val, p.2.property, rfl⟩

lemma diag_ne {g : G F} (h : g ∈ B F) : g 0 0 ≠ 0 ∧ g 1 1 ≠ 0 := by
  change g 1 0 = 0 at h
  have hd := g.det_ne_zero
  rw [det_fin_two, h, mul_zero, sub_zero] at hd
  exact mul_ne_zero_iff.mp hd

lemma entries (p : F × B F) :
    (assemble p).val = !![p.1 * p.2.val 0 0, p.2.val 1 1 + p.1 * p.2.val 0 1;
                          p.2.val 0 0, p.2.val 0 1] := by
  have h : p.2.val 1 0 = 0 := p.2.property
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [assemble, u, w, GeneralLinearGroup.mkOfDetNeZero, Matrix.mul_apply, Fin.sum_univ_two,
      h, add_comm]

lemma card_B [Finite F] : Nat.card (B F) = Nat.card F * (Nat.card F - 1)^2 := by
  let e : (F × Fˣ × Fˣ) ≃ B F := {
    toFun := fun ⟨r,p,s⟩ => ⟨upper p r s p.ne_zero s.ne_zero, rfl⟩
    invFun := fun b => (b.val 0 1, Units.mk0 _ (diag_ne b.property).1,
      Units.mk0 _ (diag_ne b.property).2)
    left_inv := by rintro ⟨r,p,s⟩; exact Prod.ext rfl (Prod.ext (Units.ext rfl) (Units.ext rfl))
    right_inv := by
      intro b
      have h : b.val 1 0 = 0 := b.property
      apply Subtype.ext
      apply Units.ext
      change !![b.val 0 0, b.val 0 1; 0, b.val 1 1] = b.val.val
      ext i j
      fin_cases i <;> fin_cases j <;> first | rfl | exact h.symm
  }
  rw [← Nat.card_congr e, Nat.card_prod, Nat.card_prod, Nat.card_units, sq]

def Bruhat (F : Type*) [Field F] : Prop :=
  Disjoint (B F) (cell F) ∧ B F ∪ cell F = Set.univ ∧
  (∀ g : G F, g ∈ cell F ↔ g 1 0 ≠ 0) ∧
  (∀ g ∈ cell F, ∃! p : F × B F, assemble p = g) ∧
  (∀ g : G F, g 1 0 ≠ 0 →
    g.val = !![1, g 0 0 / g 1 0; 0, 1] * !![0, 1; 1, 0] *
      !![g 1 0, g 1 1; 0, -g.val.det / g 1 0]) ∧
  (Finite F → let q := Nat.card F
              Nat.card (B F) = q * (q - 1)^2 ∧ Nat.card (cell F) = q * Nat.card (B F) ∧
              Nat.card (cell F) = q^2 * (q - 1)^2)

lemma factors (p : F × B F) :
    p.1 = (assemble p) 0 0 / (assemble p) 1 0 ∧
    p.2.val.val = !![(assemble p) 1 0, (assemble p) 1 1;
                     0, -(assemble p).val.det / (assemble p) 1 0] := by
  have hp := (diag_ne p.2.property).1
  have h : p.2.val 1 0 = 0 := p.2.property
  rw [entries, det_fin_two]
  constructor
  · exact (eq_div_iff hp).mpr rfl
  · ext i j
    fin_cases i <;> fin_cases j <;> try first | rfl | exact h
    simp
    field_simp
    ring

private theorem conclude
    (moved : ∀ g ∈ cell F, g 1 0 ≠ 0)
    (existsP : ∀ g : G F, g 1 0 ≠ 0 → ∃ p, assemble p = g)
    (inj : Function.Injective (assemble (F := F))) : Bruhat F := by
  have iff' (g : G F) : g ∈ cell F ↔ g 1 0 ≠ 0 := by
    refine ⟨moved g, fun h => ?_⟩
    obtain ⟨p, rfl⟩ := existsP g h
    exact assemble_mem p
  refine ⟨Set.disjoint_left.mpr (fun {_} h hc => moved _ hc h), ?_, iff', ?_, ?_, ?_⟩
  · ext g
    simp [iff', B, em]
  · intro g h
    obtain ⟨p, hp⟩ := existsP g (moved g h)
    exact ⟨p, hp, fun q hq => inj (hq.trans hp.symm)⟩
  · intro g hg
    obtain ⟨p, rfl⟩ := existsP g hg
    rw [← (factors p).1, ← (factors p).2]
    rfl
  · intro hf q
    let f : F × B F → cell F := fun p => ⟨assemble p, assemble_mem p⟩
    have bij : Function.Bijective f := by
      refine ⟨fun _ _ h => inj (congrArg Subtype.val h), ?_⟩
      intro c
      obtain ⟨p, hp⟩ := existsP _ (moved _ c.property)
      exact ⟨p, Subtype.ext hp⟩
    have hc := (Nat.card_congr (Equiv.ofBijective f bij)).symm
    rw [Nat.card_prod] at hc
    exact ⟨card_B, hc, by rw [hc, card_B]; unfold q; ring⟩

/-- The diagonal part of the left triangular factor passes through w by
swapping its diagonal entries. The unitriangular part remains on the left. -/
lemma move_diag (b : B F) :
    ∃ z : F, ∃ d ∈ B F, b.val * w = u z * w * d := by
  obtain ⟨hp, hs⟩ := diag_ne b.property
  have hb : b.val 1 0 = 0 := b.property
  refine ⟨b.val 0 1 / b.val 1 1, upper _ 0 _ hs hp, rfl, ?_⟩
  apply Units.ext
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [u, w, upper, GeneralLinearGroup.mkOfDetNeZero, Matrix.mul_apply, Fin.sum_univ_two,
      hb, hs]

/-- Solve the four equations for the factors. -/
theorem solve (F : Type*) [Field F] : Bruhat F := by
  apply conclude
  · rintro _ ⟨b, hb, c, hc, rfl⟩
    obtain ⟨z,d,hd,he⟩ := move_diag (⟨b,hb⟩ : B F)
    change b * w = u z * w * d at he
    have hm : d * c ∈ B F := by
      change d 1 0 = 0 at hd
      change c 1 0 = 0 at hc
      change (d.val * c.val) 1 0 = 0
      simp [Matrix.mul_apply, Fin.sum_univ_two, hd, hc]
    rw [he, mul_assoc]
    let p : F × B F := (z, ⟨d * c,hm⟩)
    change (assemble p) 1 0 ≠ 0
    rw [entries]
    exact (diag_ne hm).1
  · intro g h
    have hs : -g.val.det / g 1 0 ≠ 0 := div_ne_zero (neg_ne_zero.mpr g.det_ne_zero) h
    let p : F × B F := (g 0 0 / g 1 0, ⟨upper _ (g 1 1) _ h hs,rfl⟩)
    refine ⟨p, Units.ext ?_⟩
    rw [entries]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [p, upper, GeneralLinearGroup.mkOfDetNeZero, det_fin_two, h]
    field_simp
    ring
  · intro p q eq
    obtain ⟨h₁,h₂⟩ := factors p
    rw [eq] at h₁ h₂
    exact Prod.ext (h₁.trans (factors q).1.symm)
      (Subtype.ext (Units.ext (h₂.trans (factors q).2.symm)))

section Points
variable [DecidableEq F]

lemma position (z : F) : (u z * w) • (∞ : OnePoint F) = ↑z := by
  rw [smul_infty_eq_ite]
  simp [u, w, GeneralLinearGroup.mkOfDetNeZero, Matrix.mul_apply, Fin.sum_univ_two]

lemma image (p : F × B F) : assemble p • (∞ : OnePoint F) = ↑p.1 := by
  rw [assemble, mul_smul, smul_infty_eq_self_iff.mpr p.2.property, position]

end Points

/-- On the projective line, infinity has stabilizer B. The point reached by
u(z) w from infinity has affine coordinate z, and determines the first factor. -/
theorem orbits (F : Type*) [Field F] : Bruhat F := by
  classical
  apply conclude
  · rintro _ ⟨b,hb,c,hc,rfl⟩ h
    have he := (smul_infty_eq_self_iff (g := b * w * c)).mpr h
    have hc' := (smul_infty_eq_self_iff (g := c)).mpr hc
    have hb' := (smul_infty_eq_self_iff (g := b)).mpr hb
    rw [mul_smul, hc', mul_smul] at he
    have bad : (w : G F) • (∞ : OnePoint F) = ∞ := MulAction.injective b (he.trans hb'.symm)
    exact (one_ne_zero : (1:F) ≠ 0) (smul_infty_eq_self_iff.mp bad)
  · intro g h
    let z := g 0 0 / g 1 0
    have hz : g • (∞ : OnePoint F) = (u z * w) • (∞ : OnePoint F) := by
      rw [position, smul_infty_eq_ite, ite_eq_right h]
    have hb : (u z * w)⁻¹ * g ∈ B F := by
      apply smul_infty_eq_self_iff.mp
      rw [mul_smul, inv_smul_eq_iff]
      exact hz
    exact ⟨(z,⟨_,hb⟩), mul_inv_cancel_left _ _⟩
  · intro p q eq
    have hp := image p
    rw [eq, image] at hp
    have hz : p.1 = q.1 := OnePoint.coe_eq_coe.mp hp.symm
    rw [assemble, assemble, hz] at eq
    exact Prod.ext hz (Subtype.ext (mul_left_cancel eq))

end Arche.Lessons.Astra.LinearBorelAndBruhat1.Two
