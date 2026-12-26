import Mathlib

namespace Arche.Lessons.Astra.LinearTransvections1.Generate

open Matrix Matrix.TransvectionStruct Matrix.Pivot Sum
open scoped MatrixGroups

variable {F : Type*} [Field F] {n : ℕ} {ι : Type*} [DecidableEq ι] [Fintype ι]

private theorem corner (A : Matrix ι ι F) (ha : A.det ≠ 0) (j k : ι) (hk : k ≠ j) :
    ∃ L : List (TransvectionStruct ι F), ((L.map toMatrix).prod * A) j j = 1 := by
  have start : ∃ (L : List (TransvectionStruct ι F)) (i : ι), i ≠ j ∧
      ((L.map toMatrix).prod * A) i j ≠ 0 := by
    by_cases h : ∃ i, i ≠ j ∧ A i j ≠ 0
    · obtain ⟨i, h⟩ := h
      exact ⟨[], i, by simpa⟩
    push Not at h
    have hj : A j j ≠ 0 := fun hj => ha (det_eq_zero_of_column_eq_zero j
      (fun i => if hi : i = j then hi.symm ▸ hj else h i hi))
    refine ⟨[⟨k, j, hk, 1⟩], k, hk, ?_⟩
    simp [transvection_mul_apply_same, h k hk, hj]
  obtain ⟨L, i, hi, hx⟩ := start
  let B := (L.map toMatrix).prod * A
  refine ⟨⟨j, i, hi.symm, (1 - B j j) / B i j⟩ :: L, ?_⟩
  rw [List.map_cons, List.prod_cons, Matrix.mul_assoc, toMatrix_mk, transvection_mul_apply_same]
  change B j j + (1 - B j j) / B i j * B i j = 1
  rw [div_mul_cancel₀ _ hx, add_sub_cancel]

private theorem block (A : Matrix (Fin (n+1) ⊕ Unit) (Fin (n+1) ⊕ Unit) F) (ha : A.det ≠ 0) :
    ∃ (L R : List (TransvectionStruct (Fin (n+1) ⊕ Unit) F)) (B : Matrix (Fin (n+1)) (Fin (n+1)) F),
      (L.map toMatrix).prod * A * (R.map toMatrix).prod = fromBlocks B 0 0 (1 : Matrix Unit Unit F) ∧
      B.det = A.det := by
  obtain ⟨L, hl⟩ := corner A ha (inr ()) (inl 0) (by simp)
  let M := (L.map toMatrix).prod * A
  let C := listTransvecStructCol M ++ L
  let R := listTransvecStructRow M
  let U := (C.map toMatrix).prod * A * (R.map toMatrix).prod
  have e : U = (listTransvecCol M).prod * M * (listTransvecRow M).prod := by
    simp [U, C, R, M, listTransvecCol, listTransvecRow, Matrix.mul_assoc]
  have hd : IsTwoBlockDiagonal U := e.symm ▸
    isTwoBlockDiagonal_listTransvecCol_mul_mul_listTransvecRow M (isUnit_iff_ne_zero.mpr (hl.trans_ne one_ne_zero))
  have hu : U (inr ()) (inr ()) = 1 := by
    rw [e, listTransvecCol_mul_mul_listTransvecRow_last_diag]; exact hl
  have hu' : U.toBlocks₂₂ = 1 := by ext i j; exact hu
  have fact : U = fromBlocks U.toBlocks₁₁ 0 0 1 := by
    conv_lhs => rw [← fromBlocks_toBlocks U]
    rw [hd.1, hd.2, hu']
  refine ⟨C, R, U.toBlocks₁₁, fact, ?_⟩
  have d := congrArg Matrix.det fact
  rw [det_fromBlocks_zero₂₁, det_one, mul_one] at d
  exact d.symm.trans (by simp [U])

theorem reduce (A : Matrix (Fin (n+1)) (Fin (n+1)) F) (ha : A.det ≠ 0) :
    ∃ L R : List (TransvectionStruct (Fin (n+1)) F),
      (L.map toMatrix).prod * A * (R.map toMatrix).prod =
      diagonal (fun i => if i = Fin.last n then A.det else 1) := by
  induction n with
  | zero =>
    refine ⟨[], [], ?_⟩
    ext i j
    fin_cases i; fin_cases j; simp [Fin.last]
  | succ n ih =>
    let e₀ : Fin (n+1+1) ≃ Fin (n+1) ⊕ Unit := Fintype.equivOfCardEq (by simp)
    let e := e₀.trans (Equiv.swap (e₀ (Fin.last (n+1))) (inl (Fin.last n)))
    have he : e (Fin.last (n+1)) = inl (Fin.last n) := by simp [e]
    let M := reindexAlgEquiv F F e A
    have dm : M.det = A.det := det_reindex_self e A
    obtain ⟨L,R,B,hB,db⟩ := block M (dm.trans_ne ha)
    obtain ⟨P,Q,pq⟩ := ih B (db.trans_ne (dm.trans_ne ha))
    let X := P.map (sumInl Unit) ++ L
    let Y := R ++ Q.map (sumInl Unit)
    have eq : (X.map toMatrix).prod * M * (Y.map toMatrix).prod =
        diagonal (fun i => if i = inl (Fin.last n) then A.det else 1) := by
      have t : (P.map (toMatrix ∘ sumInl Unit)).prod * ((L.map toMatrix).prod * M *
          (R.map toMatrix).prod) * (Q.map (toMatrix ∘ sumInl Unit)).prod =
          diagonal (fun i => if i = inl (Fin.last n) then A.det else 1) := by
        rw [hB, sumInl_toMatrix_prod_mul, mul_sumInl_toMatrix_prod, pq, db, dm]
        ext i j
        cases i <;> cases j <;> simp [diagonal_apply]
      simpa [X,Y,Matrix.mul_assoc] using t
    refine ⟨X.map (reindexEquiv e.symm), Y.map (reindexEquiv e.symm), ?_⟩
    have a : A = reindexAlgEquiv F F e.symm M := by simp [M]
    conv_lhs => rw [a]
    simp_rw [List.map_map, toMatrix_reindexEquiv_prod, ← map_mul, eq]
    simp [← he, Function.comp_def]


def elems (ι F : Type*) [DecidableEq ι] [Fintype ι] [Field F] :
    Set (SpecialLinearGroup ι F) := Set.range toSpecialLinearGroup

def allT (ι F : Type*) [DecidableEq ι] [Fintype ι] [Field F] :
    Set (SpecialLinearGroup ι F) :=
  {g | ∃ (u : ι → F) (f : Module.Dual F (ι → F)), u ≠ 0 ∧ f ≠ 0 ∧ f u = 0 ∧
      ∀ x, g • x = x + f x • u}

private theorem memAll {g : SpecialLinearGroup ι F} (u : ι → F) (f : Module.Dual F (ι → F))
    (h : f u = 0) (hg : ∀ x, g • x = x + f x • u) : g ∈ Subgroup.closure (allT ι F) := by
  by_cases z : u = 0 ∨ f = 0
  · have e : g = 1 := by
      apply Subtype.ext
      apply Matrix.ext_of_mulVec_single
      intro i
      change g • (Pi.single i (1 : F)) = (1 : Matrix ι ι F) *ᵥ _
      rcases z with z|z <;> simp [hg, z]
    rw [e]; exact one_mem _
  exact Subgroup.subset_closure ⟨u, f, (not_or.mp z).1, (not_or.mp z).2, h, hg⟩

private theorem elem_act {i j : ι} (h : i ≠ j) (c : F) (x : ι → F) :
    SpecialLinearGroup.transvection h c • x = x + (c * x j) • Pi.single i (1 : F) := by
  simp [SpecialLinearGroup.smul_def, SpecialLinearGroup.transvection_coe, Matrix.add_mulVec,
    single_mulVec_eq, Pi.single_smul']

private theorem elem_sub : elems ι F ⊆ Subgroup.closure (allT ι F) := by
  rintro _ ⟨t,rfl⟩
  apply memAll (Pi.single t.i 1) (t.c • LinearMap.proj t.j)
  · simp [Pi.single_eq_of_ne t.hij.symm]
  · exact elem_act t.hij t.c

private theorem prod_mem (L : List (TransvectionStruct ι F)) :
    (L.map toSpecialLinearGroup).prod ∈ Subgroup.closure (elems ι F) ∧
    ((L.map toSpecialLinearGroup).prod : SpecialLinearGroup ι F).val = (L.map toMatrix).prod := by
  induction L with
  | nil => exact ⟨one_mem _, rfl⟩
  | cons t L ih =>
    rw [List.map_cons, List.prod_cons]
    exact ⟨mul_mem (Subgroup.subset_closure ⟨t, rfl⟩) ih.1, by
      rw [SpecialLinearGroup.coe_mul, toSpecialLinearGroup_coe, ih.2]; rfl⟩

def Generates (n : ℕ) (F : Type*) [Field F] : Prop :=
  Subgroup.closure (elems (Fin (n+1)) F) = ⊤ ∧ Subgroup.closure (allT (Fin (n+1)) F) = ⊤

theorem byRows (n : ℕ) (F : Type*) [Field F] :
    Generates n F ∧ (∀ A : Matrix (Fin (n+1)) (Fin (n+1)) F, A.det ≠ 0 →
      ∃ L R : List (TransvectionStruct (Fin (n+1)) F), (L.map toMatrix).prod * A *
        (R.map toMatrix).prod = diagonal (fun i => if i = Fin.last n then A.det else 1)) := by
  have he : Subgroup.closure (elems (Fin (n+1)) F) = ⊤ := by
    apply top_unique
    intro g _
    obtain ⟨L,R,h⟩ := reduce g.val (g.2.trans_ne one_ne_zero)
    have eq : (L.map toSpecialLinearGroup).prod * g * (R.map toSpecialLinearGroup).prod = 1 := by
      apply Subtype.ext
      rw [SpecialLinearGroup.coe_mul, SpecialLinearGroup.coe_mul, (prod_mem L).2,
        (prod_mem R).2, h]
      simp [g.2]
    have : g = (L.map toSpecialLinearGroup).prod⁻¹ * (R.map toSpecialLinearGroup).prod⁻¹ :=
      eq_inv_mul_iff_mul_eq.mpr (eq_inv_of_mul_eq_one_left eq)
    rw [this]
    exact mul_mem (inv_mem (prod_mem L).1) (inv_mem (prod_mem R).1)
  exact ⟨⟨he, top_unique (he ▸ Subgroup.closure_le.mpr elem_sub)⟩, reduce⟩

#check Matrix.ext_of_mulVec_single
#check LinearMap.det_toMatrix'
#check LinearMap.transvection.det
#check Matrix.SpecialLinearGroup.smul_def
#check Pi.single_smul
#check Pi.single_smul'
end Arche.Lessons.Astra.LinearTransvections1.Generate
