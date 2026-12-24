import Mathlib.LinearAlgebra.UnitaryGroup
import Mathlib.Topology.Instances.Matrix
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic

noncomputable section
namespace Arche.Lessons.LieGroups.FalseTorus
open Matrix

/-- The group `SO(3)`. -/
abbrev SO3 := specialOrthogonalGroup (Fin 3) ℝ

lemma mem_diag (v : Fin 3 → ℝ) (h : ∀ i, v i * v i = 1) (d : v 0 * v 1 * v 2 = 1) :
    diagonal v ∈ SO3 := by
  refine mem_specialOrthogonalGroup_iff.mpr ⟨(mem_orthogonalGroup_iff (Fin 3) ℝ).mpr ?_, ?_⟩
  · rw [diagonal_transpose, diagonal_mul_diagonal, ← diagonal_one]
    congr 1
    funext i
    exact h i
  · rw [det_diagonal, Fin.prod_univ_three, d]

/-- The half turn about the axis with the number `i`. -/
def half (i : Fin 3) : SO3 := ⟨diagonal fun j => if j = i then 1 else -1,
  mem_diag _ (fun j => by split <;> norm_num) (by fin_cases i <;> simp)⟩

lemma half_val (i : Fin 3) : (half i).val = diagonal fun j => if j = i then 1 else -1 := rfl

lemma eq_diag {g : SO3} {v : Fin 3 → ℝ} (h : g.val = diagonal v) (w : SO3)
    (hw : w.val = diagonal v) : g = w := Subtype.ext (h.trans hw.symm)

/-- The set of the identity and the three half turns. -/
def four : Set SO3 := {g | g = 1 ∨ ∃ i, g = half i}

/-- An element of `SO(3)` that is diagonal with entries `±1` is one of the four. -/
lemma four_of_diag {g : SO3} {v : Fin 3 → ℝ} (h : g.val = diagonal v)
    (hv : ∀ i, v i = 1 ∨ v i = -1) : g ∈ four := by
  have d := (mem_specialOrthogonalGroup_iff.mp g.2).2
  rw [h, det_diagonal, Fin.prod_univ_three] at d
  have cases : v = 1 ∨ ∃ i, v = fun j => if j = i then 1 else -1 := by
    rcases hv 0 with h0 | h0 <;> rcases hv 1 with h1 | h1 <;> rcases hv 2 with h2 | h2 <;>
      simp only [h0, h1, h2] at d <;> norm_num at d
    · left; funext j; fin_cases j <;> simp [h0, h1, h2]
    · right; refine ⟨0, ?_⟩; funext j; fin_cases j <;> simp [h0, h1, h2]
    · right; refine ⟨1, ?_⟩; funext j; fin_cases j <;> simp [h0, h1, h2]
    · right; refine ⟨2, ?_⟩; funext j; fin_cases j <;> simp [h0, h1, h2]
  rcases cases with rfl | ⟨i, rfl⟩
  · exact Or.inl (Subtype.ext (h.trans diagonal_one))
  · exact Or.inr ⟨i, Subtype.ext h⟩

lemma diag_of_four {g : SO3} (h : g ∈ four) :
    ∃ v : Fin 3 → ℝ, g.val = diagonal v ∧ ∀ i, v i = 1 ∨ v i = -1 := by
  rcases h with rfl | ⟨i, rfl⟩
  · exact ⟨1, diagonal_one.symm, fun _ => Or.inl rfl⟩
  · exact ⟨_, rfl, fun j => by by_cases h : j = i <;> simp [h]⟩

/-- The abelian group `B` of the identity and the three half turns. -/
def B : Subgroup SO3 where
  carrier := four
  one_mem' := Or.inl rfl
  mul_mem' := by
    intro a b ha hb
    obtain ⟨v, hv, sv⟩ := diag_of_four ha
    obtain ⟨w, hw, sw⟩ := diag_of_four hb
    refine four_of_diag (v := fun i => v i * w i) ?_ fun i => ?_
    · change a.val * b.val = _
      rw [hv, hw, diagonal_mul_diagonal]
    · rcases sv i with h | h <;> rcases sw i with h' | h' <;> simp [h, h']
  inv_mem' := by
    intro a ha
    obtain ⟨v, hv, sv⟩ := diag_of_four ha
    refine four_of_diag (v := v) ?_ sv
    change star a.val = _
    rw [hv, star_eq_conjTranspose, diagonal_conjTranspose]
    rfl

lemma abelian : ∀ a ∈ B, ∀ b ∈ B, a * b = b * a := by
  intro a ha b hb
  obtain ⟨v, hv, -⟩ := diag_of_four ha
  obtain ⟨w, hw, -⟩ := diag_of_four hb
  refine Subtype.ext ?_
  change a.val * b.val = b.val * a.val
  rw [hv, hw, diagonal_mul_diagonal, diagonal_mul_diagonal]
  congr 1; funext i; exact mul_comm _ _

/-- A matrix that commutes with the three half turns preserves the axes, so it is diagonal. -/
lemma diagonal_of_commute (g : SO3) (h : ∀ i, g * half i = half i * g) :
    g.val = diagonal fun i => g.val i i := by
  have axis (i j : Fin 3) (hij : j ≠ i) : g.val j i = 0 := by
    have e : g.val * (half i).val = (half i).val * g.val := congrArg Subtype.val (h i)
    have e := congrFun (congrFun e j) i
    rw [half_val, mul_diagonal, diagonal_mul] at e
    simp only [↓reduceIte, hij, mul_one] at e
    linarith
  ext j i
  by_cases hij : j = i
  · subst hij; simp
  · rw [axis i j hij, diagonal_apply_ne _ hij]

/-- Every abelian subgroup that contains `B` is `B`. -/
lemma maximal (C : Subgroup SO3) (hB : B ≤ C) (ab : ∀ a ∈ C, ∀ b ∈ C, a * b = b * a) : C = B := by
  refine le_antisymm (fun g hg => ?_) hB
  have dg := diagonal_of_commute g fun i => ab g hg _ (hB (Or.inr ⟨i, rfl⟩))
  refine four_of_diag dg fun i => ?_
  have o := (mem_orthogonalGroup_iff (Fin 3) ℝ).mp (mem_specialOrthogonalGroup_iff.mp g.2).1
  rw [dg, diagonal_transpose, diagonal_mul_diagonal] at o
  have o := congrFun (congrFun o i) i
  rw [diagonal_apply_eq, one_apply_eq] at o
  exact mul_self_eq_one_iff.mp o

/-- The group `B` is not connected: the first entry takes the values `1` and `-1` only. -/
lemma disconnected : ¬ IsPreconnected (B : Set SO3) := by
  intro h
  have c : Continuous fun g : SO3 => g.val 0 0 :=
    (continuous_id.matrix_elem 0 0).comp continuous_subtypeVal
  have a : (half 1).val 0 0 = -1 := by simp [half_val]
  have b : (1 : SO3).val 0 0 = 1 := one_apply_eq 0
  obtain ⟨g, hg, e⟩ := h.intermediate_value (a := half 1) (b := 1) (Or.inr ⟨1, rfl⟩) (Or.inl rfl)
    c.continuousOn (show (0 : ℝ) ∈ Set.Icc _ _ by
      simp only [a, b]; constructor <;> norm_num)
  obtain ⟨v, hv, sv⟩ := diag_of_four hg
  have e : g.val 0 0 = 0 := e
  rw [hv, diagonal_apply_eq] at e
  rcases sv 0 with h | h <;> rw [e] at h <;> norm_num at h

/-- grp.lie.false-torus.witness. The three half turns with the identity form an abelian subgroup
of `SO(3)` that lies in no connected abelian subgroup. -/
theorem witness : ¬ ∀ B : Subgroup SO3, (∀ a ∈ B, ∀ b ∈ B, a * b = b * a) →
    ∃ C : Subgroup SO3, B ≤ C ∧ (∀ a ∈ C, ∀ b ∈ C, a * b = b * a) ∧ IsConnected (C : Set SO3) := by
  intro h
  obtain ⟨C, hB, ab, con⟩ := h B abelian
  rw [maximal C hB ab] at con
  exact disconnected con.isPreconnected

end Arche.Lessons.LieGroups.FalseTorus
