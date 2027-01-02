import Mathlib

namespace Arche.Lessons.Astra.FreePingPong1.Mobius

open ModularGroup

abbrev Mat := Matrix.SpecialLinearGroup (Fin 2) ℤ
abbrev Proj := Matrix.ProjectiveSpecialLinearGroup (Fin 2) ℤ
abbrev Ω := {z : ℝ // Irrational z}

def U : Mat := S*T
def bar : Mat →* Proj := QuotientGroup.mk' (Subgroup.center Mat)

lemma center (M : Mat) : M ∈ Subgroup.center Mat ↔ M = 1 ∨ M = -1 := by
  constructor
  · intro h
    obtain ⟨r,hr,h⟩ := Matrix.SpecialLinearGroup.mem_center_iff.mp h
    rw [Fintype.card_fin,sq_eq_one_iff] at hr
    rcases hr with rfl | rfl
    · left; apply Subtype.ext; simpa using h.symm
    · right; apply Subtype.ext; simpa using h.symm
  · rintro (rfl|rfl)
    · exact one_mem _
    · exact Subgroup.mem_center_iff.mpr fun g => by rw [mul_neg,neg_mul,mul_one,one_mul]

noncomputable section

/-- Coordinate i of the image of the column (z,1). -/
def row (M : Mat) (z : ℝ) (i : Fin 2) : ℝ := M i 0 * z + M i 1

def act (M : Mat) (z : ℝ) : ℝ := row M z 0 / row M z 1

lemma det (M : Mat) :
    (M 0 0 : ℝ) * M 1 1 - M 0 1 * M 1 0 = 1 := by
  have h := M.property
  rw [Matrix.det_fin_two] at h
  exact_mod_cast h

lemma denominator (M : Mat) (z : Ω) : row M z.val 1 ≠ 0 := by
  unfold row
  intro h
  by_cases e : (M 1 0 : ℝ) = 0
  · have hh := det M
    rw [e,zero_mul,zero_add] at h
    rw [e,h] at hh
    norm_num at hh
  · apply z.property.ne_rational (-(M 1 1)) (M 1 0)
    rw [eq_div_iff e,Int.cast_neg]
    linarith

lemma irrational (M : Mat) (z : Ω) : Irrational (act M z.val) := by
  by_contra hn
  obtain ⟨c,hc⟩ := exists_rat_of_not_irrational hn
  rw [act, div_eq_iff (denominator M z),row,row] at hc
  have eq : ((M 0 0 : ℝ) - c * M 1 0) * z.val = c * M 1 1 - M 0 1 := by linarith
  by_cases e : (M 0 0 : ℝ) - c * M 1 0 = 0
  · rw [e,zero_mul] at eq
    have h := det M
    rw [sub_eq_zero.mp e,← sub_eq_zero.mp eq.symm] at h
    linarith
  · apply z.property.ne_rat ((c * M 1 1 - M 0 1) / (M 0 0 - c * M 1 0))
    push_cast
    rw [eq_div_iff e,mul_comm]
    exact eq

lemma column (M N : Mat) (z : Ω) (i : Fin 2) :
    row (M*N) z.val i = row N z.val 1 * row M (act N z.val) i := by
  have hn := denominator N z
  rw [act,row.eq_def M]
  field_simp
  simp only [row, Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two]
  push_cast
  ring

lemma act_mul (M N : Mat) (z : Ω) : act (M*N) z.val = act M (act N z.val) := by
  rw [act,column,column,mul_div_mul_left _ _ (denominator N z)]
  rfl

lemma act_one (z : ℝ) : act 1 z = z := by simp [act,row]

lemma act_neg (M : Mat) (z : ℝ) : act (-M) z = act M z := by
  have h (i) : row (-M) z i = -row M z i := by simp [row]; ring
  rw [act,h,h,neg_div_neg_eq]
  rfl

instance : MulAction Mat Ω where
  smul M z := ⟨act M z.val,irrational M z⟩
  one_smul z := Subtype.ext (act_one z.val)
  mul_smul M N z := Subtype.ext (act_mul M N z)

def project : Proj →* Equiv.Perm Ω :=
  QuotientGroup.lift (Subgroup.center Mat) (MulAction.toPermHom Mat Ω) (by
    intro M h
    apply MonoidHom.mem_ker.mpr
    apply Equiv.Perm.ext
    intro z
    apply Subtype.ext
    change act M z.val = z.val
    rcases (center M).mp h with rfl|rfl
    · exact act_one _
    · rw [act_neg,act_one])

instance : MulAction Proj Ω := MulAction.compHom Ω project

lemma smul_bar (M : Mat) (z : Ω) : (bar M • z).val = act M z.val := rfl


lemma smul_S (z : Ω) : (bar S • z).val = -1 / z.val := by
  rw [smul_bar]
  simp [act,row]

lemma smul_T (z : Ω) : (bar T • z).val = z.val + 1 := by
  rw [smul_bar]
  simp [act,row]

lemma smul_U (z : Ω) : (bar U • z).val = -1 / (z.val + 1) := by
  rw [U,map_mul,mul_smul,smul_S,smul_T]

lemma smul_U_sq (z : Ω) : (bar U ^ 2 • z).val = -1 - 1 / z.val := by
  have h : ((U^2 : Mat) : Matrix (Fin 2) (Fin 2) ℤ) = !![-1,-1;1,0] := by decide
  rw [← map_pow,smul_bar]
  simp [act,row,h]
  have hz := z.property.ne_zero
  field_simp
  ring

lemma bar_eq (M N : Mat) : bar M = bar N ↔ N = M ∨ N = -M := by
  change (M : Proj) = (N : Proj) ↔ _
  rw [QuotientGroup.eq,center,inv_mul_eq_iff_eq_mul,inv_mul_eq_iff_eq_mul,mul_one,mul_neg,mul_one]

theorem certificate :
    (∀ M : Mat, ∀ z : Ω, row M z.val 1 ≠ 0 ∧ Irrational (act M z.val)) ∧
    (∀ z : Ω, act 1 z.val = z.val) ∧
    (∀ M N : Mat, ∀ z : Ω, act (M*N) z.val = act M (act N z.val)) ∧
    (∀ M : Mat, ∀ z : Ω, act (-M) z.val = act M z.val) ∧
    (∀ M : Mat, M ∈ Subgroup.center Mat ↔ M = 1 ∨ M = -1) ∧
    (Subgroup.center Mat).Normal ∧
    (∀ M N : Mat, bar M = bar N ↔ N = M ∨ N = -M) ∧
    (∀ M : Mat, ∀ z : Ω, (bar M • z).val = act M z.val) ∧
    (∀ z : Ω, (1 : Proj) • z = z) ∧
    (∀ g h : Proj, ∀ z : Ω, (g*h) • z = g • (h • z)) ∧
    (∀ z : Ω, (bar S • z).val = -1 / z.val ∧ (bar U • z).val = -1 / (z.val + 1) ∧
      (bar U ^ 2 • z).val = -1 - 1 / z.val ∧ (bar T • z).val = z.val + 1) :=
  ⟨fun M z => ⟨denominator M z,irrational M z⟩,fun z => act_one z.val,act_mul,
   fun M z => act_neg M z.val,center,inferInstance,bar_eq,smul_bar,one_smul _,mul_smul,
   fun z => ⟨smul_S z,smul_U z,smul_U_sq z,smul_T z⟩⟩

end
end Arche.Lessons.Astra.FreePingPong1.Mobius
