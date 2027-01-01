import Mathlib

/-! Certificate of `m3`. Written by DeepSeek V4.1 Flash, read against the text by two Opus 5.6 readers. -/
open scoped Matrix Pointwise Function
namespace Arche.Lessons.EasyPieces.FourJumps

noncomputable def A : GL (Fin 2) ℝ :=
  Matrix.GeneralLinearGroup.mkOfDetNeZero !![(3 : ℝ), 0; 0, (1/3 : ℝ)] (by norm_num [Matrix.det_fin_two])

noncomputable def Ainv : GL (Fin 2) ℝ :=
  Matrix.GeneralLinearGroup.mkOfDetNeZero !![(1/3 : ℝ), 0; 0, (3 : ℝ)] (by norm_num [Matrix.det_fin_two])

noncomputable def B : GL (Fin 2) ℝ :=
  Matrix.GeneralLinearGroup.mkOfDetNeZero !![(5/3 : ℝ), (4/3 : ℝ); (4/3 : ℝ), (5/3 : ℝ)] (by norm_num [Matrix.det_fin_two])

noncomputable def Binv : GL (Fin 2) ℝ :=
  Matrix.GeneralLinearGroup.mkOfDetNeZero !![(5/3 : ℝ), (-4/3 : ℝ); (-4/3 : ℝ), (5/3 : ℝ)] (by norm_num [Matrix.det_fin_two])

lemma A_inv_eq : A⁻¹ = Ainv := by
  apply inv_eq_of_mul_eq_one_right
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [A, Ainv, Matrix.mul_apply, Fin.sum_univ_two]

lemma B_inv_eq : B⁻¹ = Binv := by
  apply inv_eq_of_mul_eq_one_right
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [B, Binv, Matrix.mul_apply, Fin.sum_univ_two]
  all_goals norm_num

abbrev V := {v : Fin 2 → ℝ // v ≠ 0}

lemma V_pos (u : V) : 0 < (u.val 0)^2 + (u.val 1)^2 := by
  rcases eq_or_ne (u.val 0) 0 with h0 | h0
  · have h1 : u.val 1 ≠ 0 := by
      intro h1; apply u.property; ext i; fin_cases i <;> simp [h0, h1]
    nlinarith [sq_pos_of_ne_zero h1]
  · nlinarith [sq_pos_of_ne_zero h0]

def X0 : Set V := {v | (25/4 : ℝ) * (v.val 1)^2 < (v.val 0)^2}
def Y0 : Set V := {v | (v.val 0)^2 < (4/25 : ℝ) * (v.val 1)^2}
def X1 : Set V := {v | (v.val 0 - v.val 1)^2 < (1/9 : ℝ) * (v.val 0 + v.val 1)^2}
def Y1 : Set V := {v | (25/4 : ℝ) * (v.val 0 + v.val 1)^2 < (v.val 0 - v.val 1)^2}

lemma hA_X : A • (Y0ᶜ) ⊆ X0 := by
  rintro v ⟨u, hu, rfl⟩
  simp only [Set.mem_compl_iff, Y0, Set.mem_ofPred_eq, not_lt] at hu
  change (25/4 : ℝ) * ((A • u).val 1)^2 < ((A • u).val 0)^2
  simp [Matrix.GeneralLinearGroup.fin_two_smul, A]
  ring_nf
  nlinarith [V_pos u, sq_nonneg (u.val 1)]

lemma hA_Y : A⁻¹ • (X0ᶜ) ⊆ Y0 := by
  rintro v ⟨u, hu, rfl⟩
  simp only [Set.mem_compl_iff, X0, Set.mem_ofPred_eq, not_lt] at hu
  rw [A_inv_eq]
  change ((Ainv • u).val 0)^2 < (4/25 : ℝ) * ((Ainv • u).val 1)^2
  simp [Matrix.GeneralLinearGroup.fin_two_smul, Ainv]
  ring_nf
  nlinarith [V_pos u, sq_nonneg (u.val 1)]

lemma hB_X : B • (Y1ᶜ) ⊆ X1 := by
  rintro v ⟨u, hu, rfl⟩
  simp only [Set.mem_compl_iff, Y1, Set.mem_ofPred_eq, not_lt] at hu
  have hsd : (u.val 0 + u.val 1)^2 + (u.val 0 - u.val 1)^2 = 2 * ((u.val 0)^2 + (u.val 1)^2) := by ring
  change ((B • u).val 0 - (B • u).val 1)^2 < (1/9 : ℝ) * ((B • u).val 0 + (B • u).val 1)^2
  simp [Matrix.GeneralLinearGroup.fin_two_smul, B]
  ring_nf
  nlinarith [V_pos u]

lemma hB_Y : B⁻¹ • (X1ᶜ) ⊆ Y1 := by
  rintro v ⟨u, hu, rfl⟩
  simp only [Set.mem_compl_iff, X1, Set.mem_ofPred_eq, not_lt] at hu
  rw [B_inv_eq]
  have hsd : (u.val 0 + u.val 1)^2 + (u.val 0 - u.val 1)^2 = 2 * ((u.val 0)^2 + (u.val 1)^2) := by ring
  change (25/4 : ℝ) * ((Binv • u).val 0 + (Binv • u).val 1)^2 <
    ((Binv • u).val 0 - (Binv • u).val 1)^2
  simp [Matrix.GeneralLinearGroup.fin_two_smul, Binv]
  ring_nf
  nlinarith [V_pos u]

lemma disj_X0_Y0 : Disjoint X0 Y0 := by
  rw [Set.disjoint_left]
  intro v hx hy
  simp only [X0, Y0, Set.mem_ofPred_eq] at hx hy
  nlinarith [sq_nonneg (v.val 1)]

lemma disj_X1_Y1 : Disjoint X1 Y1 := by
  rw [Set.disjoint_left]
  intro v hx hy
  simp only [X1, Y1, Set.mem_ofPred_eq] at hx hy
  nlinarith [sq_nonneg (v.val 0 + v.val 1)]

lemma disj_X0_X1 : Disjoint X0 X1 := by
  rw [Set.disjoint_left]
  intro v hx h1
  simp only [X0, X1, Set.mem_ofPred_eq] at hx h1
  nlinarith [sq_nonneg (v.val 0 - v.val 1), sq_nonneg (v.val 0 + v.val 1), sq_nonneg (v.val 1)]

lemma disj_Y0_X1 : Disjoint Y0 X1 := by
  rw [Set.disjoint_left]
  intro v hy h1
  simp only [Y0, X1, Set.mem_ofPred_eq] at hy h1
  nlinarith [sq_nonneg (v.val 0 + v.val 1), sq_nonneg (v.val 1)]

lemma disj_X0_Y1 : Disjoint X0 Y1 := by
  rw [Set.disjoint_left]
  intro v hx hy
  simp only [X0, Y1, Set.mem_ofPred_eq] at hx hy
  nlinarith [sq_nonneg (v.val 0 - v.val 1), sq_nonneg (v.val 0 + v.val 1), sq_nonneg (v.val 1)]

lemma disj_Y0_Y1 : Disjoint Y0 Y1 := by
  rw [Set.disjoint_left]
  intro v hy hy1
  simp only [Y0, Y1, Set.mem_ofPred_eq] at hy hy1
  nlinarith [sq_nonneg (v.val 0 - v.val 1), sq_nonneg (v.val 0 + v.val 1), sq_nonneg (v.val 0)]

noncomputable def gen : Fin 2 → GL (Fin 2) ℝ := ![A, B]
noncomputable def Xset : Fin 2 → Set V := ![X0, X1]
noncomputable def Yset : Fin 2 → Set V := ![Y0, Y1]

lemma X_nonempty : ∀ i, (Xset i).Nonempty := by
  intro i
  fin_cases i
  · refine ⟨⟨![10, 1], by simp⟩, ?_⟩
    norm_num [Xset, X0]
  · refine ⟨⟨![1, 1], by simp⟩, ?_⟩
    norm_num [Xset, X1]

lemma X_disj : Pairwise (fun i j => Disjoint (Xset i) (Xset j)) := by
  intro i j hij
  fin_cases i <;> fin_cases j
  · contradiction
  · simpa [Xset] using disj_X0_X1
  · simpa [Xset] using disj_X0_X1.symm
  · contradiction

lemma Y_disj : Pairwise (fun i j => Disjoint (Yset i) (Yset j)) := by
  intro i j hij
  fin_cases i <;> fin_cases j
  · contradiction
  · simpa [Yset] using disj_Y0_Y1
  · simpa [Yset] using disj_Y0_Y1.symm
  · contradiction

lemma XY_disj : ∀ i j, Disjoint (Xset i) (Yset j) := by
  intro i j
  fin_cases i <;> fin_cases j
  · simpa [Xset, Yset] using disj_X0_Y0
  · simpa [Xset, Yset] using disj_X0_Y1
  · simpa [Xset, Yset] using disj_Y0_X1.symm
  · simpa [Xset, Yset] using disj_X1_Y1

lemma ping_X : ∀ i, gen i • (Yset i)ᶜ ⊆ Xset i := by
  intro i
  fin_cases i
  · simpa [gen, Yset, Xset] using hA_X
  · simpa [gen, Yset, Xset] using hB_X

lemma ping_Y : ∀ i, (gen i)⁻¹ • (Xset i)ᶜ ⊆ Yset i := by
  intro i
  fin_cases i
  · simpa [gen, Xset, Yset] using hA_Y
  · simpa [gen, Xset, Yset] using hB_Y

lemma lift_injective : Function.Injective (FreeGroup.lift gen) := by
  exact FreeGroup.injective_lift_of_ping_pong gen Xset Yset
    X_nonempty X_disj Y_disj XY_disj ping_X ping_Y

noncomputable def freeHom : FreeGroup (Fin 2) →* GL (Fin 2) ℝ := FreeGroup.lift gen
noncomputable def Gsub : Subgroup (GL (Fin 2) ℝ) := freeHom.range
noncomputable def freeToGsub : FreeGroup (Fin 2) →* Gsub := freeHom.rangeRestrict

lemma freeToGsub_injective : Function.Injective freeToGsub := by
  intro a b hab
  apply lift_injective
  exact congrArg Subtype.val hab

noncomputable def freeEquivGsub : FreeGroup (Fin 2) ≃* Gsub :=
  MulEquiv.ofBijective freeToGsub
    ⟨freeToGsub_injective, MonoidHom.rangeRestrict_surjective freeHom⟩

noncomputable def basisGsub : FreeGroupBasis (Fin 2) Gsub :=
  FreeGroupBasis.ofRepr freeEquivGsub.symm

lemma basisGsub_apply (i : Fin 2) : (basisGsub i : GL (Fin 2) ℝ) = gen i := by
  change (freeEquivGsub (FreeGroup.of i) : GL (Fin 2) ℝ) = gen i
  change (freeToGsub (FreeGroup.of i)).val = gen i
  change freeHom (FreeGroup.of i) = gen i
  exact FreeGroup.lift_apply_of

lemma Gsub_eq_closure : Gsub = Subgroup.closure (Set.range gen) :=
  FreeGroup.range_lift_eq_closure

theorem main :
    Function.Injective (FreeGroup.lift gen) ∧
    Gsub = Subgroup.closure (Set.range gen) ∧
    ∃ b : FreeGroupBasis (Fin 2) Gsub,
      (b 0 : GL (Fin 2) ℝ) = gen 0 ∧ (b 1 : GL (Fin 2) ℝ) = gen 1 := by
  refine ⟨lift_injective, Gsub_eq_closure, basisGsub, ?_, ?_⟩
  · simpa using basisGsub_apply 0
  · simpa using basisGsub_apply 1

end Arche.Lessons.EasyPieces.FourJumps