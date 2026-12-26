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
      rw [one_mulVec, hg]
      rcases z with z|z <;> simp [z]
    rw [e]; exact one_mem _
  exact Subgroup.subset_closure ⟨u, f, (not_or.mp z).1, (not_or.mp z).2, h, hg⟩

private theorem elem_act {i j : ι} (h : i ≠ j) (c : F) (x : ι → F) :
    SpecialLinearGroup.transvection h c • x = x + (c * x j) • Pi.single i (1 : F) := by
  change ((1 : Matrix ι ι F) + single i j c) *ᵥ x = _
  rw [add_mulVec, one_mulVec, single_mulVec_eq]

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
      change t.toMatrix * (L.map toSpecialLinearGroup).prod.val = _
      rw [ih.2]; rfl⟩

theorem baseCase (F : Type*) [Field F] : elems (Fin 1) F = ∅ ∧ allT (Fin 1) F = ∅ ∧
    ∀ g : SL(1,F), g = 1 := by
  refine ⟨Set.eq_empty_of_forall_notMem ?_, Set.eq_empty_of_forall_notMem ?_, ?_⟩
  · rintro _ ⟨t,rfl⟩
    exact t.hij (Subsingleton.elim _ _)
  · rintro _ ⟨u,f,hu,hf,h,_⟩
    have nz : u 0 ≠ 0 := fun e => hu (funext fun i => by fin_cases i; exact e)
    apply hf
    apply LinearMap.ext; intro v
    have eq : (v 0 / u 0) • u = v := by
      funext i; fin_cases i; exact div_mul_cancel₀ _ nz
    calc
      f v = f ((v 0 / u 0) • u) := congrArg f eq.symm
      _ = 0 := by rw [map_smul,h,smul_zero]
  · intro g
    apply Subtype.ext
    ext i j
    fin_cases i; fin_cases j
    have h := g.2
    rw [det_fin_one] at h
    exact h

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
      change (L.map toSpecialLinearGroup).prod.val * g.val * (R.map toSpecialLinearGroup).prod.val = 1
      rw [(prod_mem L).2, (prod_mem R).2, h]
      simp [g.2]
    have : g = (L.map toSpecialLinearGroup).prod⁻¹ * (R.map toSpecialLinearGroup).prod⁻¹ :=
      eq_inv_mul_iff_mul_eq.mpr (eq_inv_of_mul_eq_one_left eq)
    rw [this]
    exact mul_mem (inv_mem (prod_mem L).1) (inv_mem (prod_mem R).1)
  refine ⟨⟨he, top_unique ?_⟩, reduce⟩
  rw [← he]
  exact (Subgroup.closure_le _).2 elem_sub


private theorem elemMem {i j : ι} (h : i ≠ j) (c : F) :
    SpecialLinearGroup.transvection h c ∈ Subgroup.closure (elems ι F) :=
  Subgroup.subset_closure ⟨⟨i,j,h,c⟩,rfl⟩

private theorem trans (u : ι → F) (f : Module.Dual F (ι → F)) (h : f u = 0) :
    ∃ g ∈ Subgroup.closure (allT ι F), ∀ x, g • x = x + f x • u := by
  let g : SpecialLinearGroup ι F := ⟨LinearMap.toMatrix' (LinearMap.transvection f u),
    by rw [LinearMap.det_toMatrix', LinearMap.transvection.det, h, add_zero]⟩
  have act (x : ι → F) : g • x = x + f x • u := by
    change LinearMap.toMatrix' (LinearMap.transvection f u) *ᵥ x = _
    rw [LinearMap.toMatrix'_mulVec]
    rfl
  exact ⟨g, memAll u f h act, act⟩

private theorem off (v : Fin (n+2) → F) (hv : v ≠ 0) :
    ∃ k ∈ Subgroup.closure (elems (Fin (n+2)) F), (k = 1 ∨ k ∈ elems (Fin (n+2)) F) ∧
    ∃ i, i ≠ 0 ∧ (k • v) i ≠ 0 := by
  by_cases h : ∃ i, i ≠ 0 ∧ v i ≠ 0
  · exact ⟨1, one_mem _, .inl rfl, by rwa [one_smul]⟩
  push Not at h
  have h0 : v 0 ≠ 0 := fun z => hv (funext fun i => if hi : i = 0 then hi.symm ▸ z else h i hi)
  have ne : (1 : Fin (n+2)) ≠ 0 := one_ne_zero
  refine ⟨_, elemMem ne (1 : F), .inr ⟨⟨1,0,ne,1⟩,rfl⟩, 1, ne, ?_⟩
  simp [elem_act, h 1 ne, h0]

/-- At most two steps to the first basis vector. The first (if needed)
makes the vector independent of it, then a functional takes value 1 on both. -/
private theorem move (v : Fin (n+2) → F) (hv : v ≠ 0) :
    ∃ s ∈ Subgroup.closure (allT (Fin (n+2)) F), s • v = Pi.single 0 1 := by
  obtain ⟨k, _, kt, i, hi, hx⟩ := off v hv
  have hk : k ∈ Subgroup.closure (allT (Fin (n+2)) F) :=
    kt.elim (fun e => e.symm ▸ one_mem _) (fun h => elem_sub h)
  let w := k • v
  let f : Module.Dual F (Fin (n+2) → F) := LinearMap.proj 0 +
    ((1 - w 0) / w i) • LinearMap.proj i
  have f1 : f (Pi.single 0 1) = 1 := by simp [f, Pi.single_eq_of_ne hi]
  have fw : f w = 1 := by
    change w 0 + (1 - w 0) / w i * w i = 1
    rw [div_mul_cancel₀ _ hx, add_sub_cancel]
  obtain ⟨g,hg,act⟩ := trans (Pi.single 0 1 - w) f (by rw [map_sub, f1, fw, sub_self])
  refine ⟨g*k, mul_mem hg hk, ?_⟩
  rw [mul_smul, act, fw, one_smul]
  exact add_sub_cancel _ _

private def tailLin : (Fin (n+1) → F) →ₗ[F] (Fin n → F) where
  toFun x i := x i.succ
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private theorem lift_T (g : SL(n,F)) (h : g ∈ Subgroup.closure (allT (Fin n) F)) :
    ∃ k ∈ Subgroup.closure (allT (Fin (n+1)) F), ∀ x : Fin (n+1) → F,
      tailLin (k • x) = g • tailLin x ∧ (k • x) 0 = x 0 := by
  induction h using Subgroup.closure_induction with
  | mem g hg =>
    obtain ⟨u, f, _, _, hz, ha⟩ := hg
    let v : Fin (n+1) → F := Fin.cons 0 u
    have tv : tailLin v = u := by funext i; simp [tailLin, v]
    obtain ⟨k, hk, act⟩ := trans v (f.comp tailLin) (by rw [LinearMap.comp_apply, tv, hz])
    refine ⟨k, hk, fun x => ?_⟩
    rw [act, map_add, map_smul, tv, ha]
    exact ⟨rfl, by simp [v]⟩
  | one => exact ⟨1,one_mem _,fun x => by simp⟩
  | mul g h _ _ i j =>
    obtain ⟨k, hk, a⟩ := i
    obtain ⟨l, hl, b⟩ := j
    exact ⟨k*l, mul_mem hk hl, fun x => by
      rw [mul_smul, mul_smul, (a _).1, (a _).2, (b _).1, (b _).2]; exact ⟨rfl,rfl⟩⟩
  | inv g _ i =>
    obtain ⟨k, hk, a⟩ := i
    refine ⟨k⁻¹, inv_mem hk, fun x => ?_⟩
    have ax := a (k⁻¹ • x)
    rw [smul_inv_smul] at ax
    exact ⟨by rw [ax.1,inv_smul_smul], ax.2.symm⟩

private theorem residual (g : SL(n+1,F)) (h : ∀ x : Fin (n+1) → F, tailLin (g • x) = tailLin x)
    (fix : g • (Pi.single 0 1 : Fin (n+1) → F) = Pi.single 0 1) :
    g ∈ Subgroup.closure (allT (Fin (n+1)) F) := by
  let f : Module.Dual F (Fin (n+1) → F) :=
    (LinearMap.proj 0).comp g.val.mulVecLin - LinearMap.proj 0
  have a (x : Fin (n+1) → F) : f x = (g • x) 0 - x 0 := rfl
  apply memAll (Pi.single 0 1) f (by rw [a, fix, sub_self])
  intro x
  funext i
  cases i using Fin.cases with
  | zero => simp [a]
  | succ i =>
    simp only [Pi.add_apply, Pi.smul_apply, Pi.single_eq_of_ne (Fin.succ_ne_zero _),
      smul_zero, add_zero]
    exact congrFun (h x) i

private theorem viaTail (n : ℕ) (g : SL(n+1,F)) :
    g ∈ Subgroup.closure (allT (Fin (n+1)) F) := by
  induction n with
  | zero =>
    have hg : g = 1 := by
      apply Subtype.ext
      ext i j
      fin_cases i; fin_cases j
      have h := g.2
      rw [det_fin_one] at h
      exact h
    rw [hg]; exact one_mem _
  | succ n ih =>
    let e : Fin (n+2) → F := Pi.single 0 1
    have he : e ≠ 0 := fun h => one_ne_zero (α := F) (by simpa [e] using congrFun h 0)
    have hv : g • e ≠ 0 := fun h => he ((MulAction.injective g) (h.trans (smul_zero g).symm))
    obtain ⟨s, hs, hv'⟩ := move _ hv
    let a := s * g
    have af : a • e = e := (mul_smul s g e).trans hv'
    have col (i) : a.val i 0 = e i := by
      change a.val *ᵥ Pi.single 0 1 = e at af
      rw [mulVec_single_one] at af
      exact congrFun af i
    let b : SL(n+1,F) := ⟨a.val.submatrix Fin.succ Fin.succ, by
      have d := a.2
      rw [det_succ_column_zero, Fin.sum_univ_succ] at d
      simpa [col,e] using d⟩
    have ab (x : Fin (n+2) → F) : tailLin (a • x) = b • tailLin x := by
      funext i
      change (a.val *ᵥ x) i.succ = (b.val *ᵥ (fun j => x j.succ)) i
      rw [mulVec, dotProduct, Fin.sum_univ_succ, col]
      simp [e, b, mulVec, dotProduct]
    obtain ⟨k, hk, act⟩ := lift_T b (ih b)
    have kfix : k • e = e := by
      funext i
      cases i using Fin.cases with
      | zero => exact (act e).2
      | succ i =>
        have t : tailLin e = 0 := by funext j; simp [tailLin,e]
        have q := (act e).1
        rw [t,smul_zero,← t] at q
        exact congrFun q i
    have r : a*k⁻¹ ∈ Subgroup.closure (allT (Fin (n+2)) F) := by
      apply residual
      · intro x
        rw [mul_smul, ab, ← (act _).1, smul_inv_smul]
      · change (a*k⁻¹) • e = e
        rw [mul_smul, inv_smul_eq_iff.mpr kfix.symm, af]
    have m := mul_mem (inv_mem hs) (mul_mem r hk)
    simpa [a] using m

private theorem normalize (v : Fin (n+2) → F) (hv : v ≠ 0) :
    ∃ k ∈ Subgroup.closure (elems (Fin (n+2)) F), k • v = Pi.single 0 1 := by
  obtain ⟨k,hk,_,i,hi,hx⟩ := off v hv
  let c := (1 - (k • v) 0) / (k • v) i
  have clear (s : Finset (Fin (n+2))) (hn : 0 ∉ s) :
      ∃ g ∈ Subgroup.closure (elems (Fin (n+2)) F),
        (g • v) 0 = 1 ∧ ∀ j ∈ s, (g • v) j = 0 := by
    induction s using Finset.induction_on with
    | empty =>
      refine ⟨_, mul_mem (elemMem hi.symm c) hk, ?_, by simp⟩
      rw [mul_smul, elem_act]
      simp [c, div_mul_cancel₀ _ hx]
    | @insert j s hj ih =>
      obtain ⟨g, hg, one, rest⟩ := ih (fun h => hn (Finset.mem_insert_of_mem h))
      have h : j ≠ 0 := fun e => hn (e ▸ Finset.mem_insert_self j s)
      refine ⟨_, mul_mem (elemMem h (-(g • v) j)) hg, ?_⟩
      rw [mul_smul, elem_act]
      constructor
      · simp [one,Pi.single_eq_of_ne h.symm]
      intro l hl
      rcases Finset.mem_insert.mp hl with rfl|hl
      · simp [one]
      · simp [rest l hl, Pi.single_eq_of_ne (show l ≠ j from fun e => hj (e ▸ hl))]
  obtain ⟨g,hg,one,rest⟩ := clear (Finset.univ.erase 0) (by simp)
  refine ⟨g,hg,funext fun i => ?_⟩
  by_cases h : i = 0
  · simp [h,one]
  · rw [rest i (by simp [h]), Pi.single_eq_of_ne h]

private theorem row (a : Fin (n+1) → F) (ha : a 0 = 0) :
    ∃ g ∈ Subgroup.closure (elems (Fin (n+1)) F), ∀ i : Fin (n+1),
      g • (Pi.single i 1 : Fin (n+1) → F) = Pi.single i 1 + a i • Pi.single 0 (1 : F) := by
  have build (s : Finset (Fin (n+1))) (hn : 0 ∉ s) :
      ∃ g ∈ Subgroup.closure (elems (Fin (n+1)) F), ∀ i : Fin (n+1),
        g • (Pi.single i 1 : Fin (n+1) → F) =
        Pi.single i 1 + (if i ∈ s then a i else 0) • Pi.single 0 (1 : F) := by
    induction s using Finset.induction_on with
    | empty => exact ⟨1,one_mem _,by simp⟩
    | @insert j s hj ih =>
      obtain ⟨g,hg,act⟩ := ih (fun h => hn (Finset.mem_insert_of_mem h))
      have h : j ≠ 0 := fun e => hn (e ▸ Finset.mem_insert_self j s)
      refine ⟨_, mul_mem (elemMem h.symm (a j)) hg, ?_⟩
      intro i
      rw [mul_smul, act, elem_act]
      by_cases eq : i = j
      · subst i; simp [hj]
      · by_cases hs : i ∈ s <;> simp [eq, hs, Pi.single_eq_of_ne h]
  obtain ⟨g,hg,act⟩ := build (Finset.univ.erase 0) (by simp)
  refine ⟨g,hg,fun i => ?_⟩
  by_cases h : i = 0 <;> simp [act, h, ha]

private theorem conjugate (t : SL(n+2,F)) (ht : t ∈ allT (Fin (n+2)) F) :
    t ∈ Subgroup.closure (elems (Fin (n+2)) F) := by
  obtain ⟨u,f,hu,_,hf,act⟩ := ht
  obtain ⟨k,hk,hku⟩ := normalize u hu
  let a (i : Fin (n+2)) := f (k⁻¹ • (Pi.single i 1 : Fin (n+2) → F))
  have ha : a 0 = 0 := by
    unfold a
    rw [← hku, inv_smul_smul, hf]
  obtain ⟨g, hg, hrow⟩ := row a ha
  have e : k * t * k⁻¹ = g := by
    apply Subtype.ext
    apply Matrix.ext_of_mulVec_single
    intro i
    change (k*t*k⁻¹) • (Pi.single i 1 : Fin (n+2) → F) = g • _
    rw [mul_smul, mul_smul, act, smul_add, smul_inv_smul, smul_comm k, hku, hrow]
  rw [← e] at hg
  have := mul_mem (inv_mem hk) (mul_mem hg hk)
  simpa using this

/-- First move the image of the first basis vector back to it, and induct on
the action on the remaining coordinates. Then conjugate the direction of each
transvection to the first basis vector by elementary matrices. -/
theorem byDimension (n : ℕ) (F : Type*) [Field F] : Generates n F := by
  have all : Subgroup.closure (allT (Fin (n+1)) F) = ⊤ :=
    top_unique fun g _ => viaTail n g
  refine ⟨top_unique ?_, all⟩
  rw [← all]
  apply (Subgroup.closure_le _).2
  intro g hg
  cases n with
  | zero =>
    have e : g = 1 := by
      apply Subtype.ext
      ext i j
      fin_cases i; fin_cases j
      have h := g.2
      rw [det_fin_one] at h
      exact h
    rw [e]; exact one_mem _
  | succ n => exact conjugate g hg

end Arche.Lessons.Astra.LinearTransvections1.Generate
