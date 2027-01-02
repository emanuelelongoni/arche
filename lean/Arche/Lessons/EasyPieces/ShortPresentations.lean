import Mathlib

/-! Certificate of `x.grp.free.presentations.14.solution`. Written by DeepSeek V4.1 Flash, read against the text by two Opus 5.6 readers. -/

namespace Arche.Lessons.EasyPieces.ShortPresentations

def coord0 : FreeGroup (Fin 2) →* Multiplicative ℤ :=
  FreeGroup.lift (fun i : Fin 2 => if i = 0 then Multiplicative.ofAdd (1 : ℤ) else 1)

def coord1 : FreeGroup (Fin 2) →* Multiplicative ℤ :=
  FreeGroup.lift (fun i : Fin 2 => if i = 1 then Multiplicative.ofAdd (1 : ℤ) else 1)

def evalHom (c0 c1 : ℤ) : FreeGroup (Fin 2) →* Multiplicative ℤ :=
  FreeGroup.lift (fun i : Fin 2 =>
    Multiplicative.ofAdd (if i = 0 then c0 else c1))

lemma evalHom_toAdd (c0 c1 : ℤ) (r : FreeGroup (Fin 2)) :
    (evalHom c0 c1 r).toAdd =
      c0 * (coord0 r).toAdd + c1 * (coord1 r).toAdd := by
  induction r using FreeGroup.induction_on with
  | one => simp [evalHom, coord0, coord1]
  | of x => fin_cases x <;> simp [evalHom, coord0, coord1]
  | inv_of x ih =>
      simp [ih]
      ring
  | mul x y ihx ihy =>
      simp [ihx, ihy]
      ring

lemma ofAdd_ne_one_int {k : ℤ} (hk : k ≠ 0) :
    Multiplicative.ofAdd k ≠ (1 : Multiplicative ℤ) := by
  intro h
  have h' := congrArg Multiplicative.toAdd h
  simp at h'
  exact hk h'

def matA : Matrix (Fin 2) (Fin 2) ℤ := !![0, -1; 1, -1]
def matB : Matrix (Fin 2) (Fin 2) ℤ := !![0, 1; -1, -1]
def matC : Matrix (Fin 2) (Fin 2) ℤ := !![1, 1; 1, 2]

noncomputable def gA : Matrix.GeneralLinearGroup (Fin 2) ℤ :=
  Matrix.GeneralLinearGroup.mk'' matA (by
    have h : Matrix.det matA = 1 := by
      norm_num [matA, Matrix.det_fin_two]
    rw [h]
    exact isUnit_one)

noncomputable def gB : Matrix.GeneralLinearGroup (Fin 2) ℤ :=
  Matrix.GeneralLinearGroup.mk'' matB (by
    have h : Matrix.det matB = 1 := by
      norm_num [matB, Matrix.det_fin_two]
    rw [h]
    exact isUnit_one)

lemma gA_coe : (gA : Matrix (Fin 2) (Fin 2) ℤ) = matA := by simp [gA]

lemma gB_coe : (gB : Matrix (Fin 2) (Fin 2) ℤ) = matB := by simp [gB]

lemma gA_pow_three : gA ^ 3 = 1 := by
  apply Matrix.GeneralLinearGroup.ext
  intro i j
  fin_cases i <;> fin_cases j <;>
    norm_num [gA, matA, Matrix.mul_apply, Fin.sum_univ_two, pow_succ]

lemma gB_pow_three : gB ^ 3 = 1 := by
  apply Matrix.GeneralLinearGroup.ext
  intro i j
  fin_cases i <;> fin_cases j <;>
    norm_num [gB, matB, Matrix.mul_apply, Fin.sum_univ_two, pow_succ]

lemma gA_ne_one : gA ≠ 1 := by
  intro h
  have hm : (gA : Matrix (Fin 2) (Fin 2) ℤ) = 1 := by
    simpa using congrArg Units.val h
  have h00 : (gA : Matrix (Fin 2) (Fin 2) ℤ) 0 0 =
      (1 : Matrix (Fin 2) (Fin 2) ℤ) 0 0 := by
    rw [hm]
  norm_num [gA, matA] at h00

lemma gB_ne_one : gB ≠ 1 := by
  intro h
  have hm : (gB : Matrix (Fin 2) (Fin 2) ℤ) = 1 := by
    simpa using congrArg Units.val h
  have h00 : (gB : Matrix (Fin 2) (Fin 2) ℤ) 0 0 =
      (1 : Matrix (Fin 2) (Fin 2) ℤ) 0 0 := by
    rw [hm]
  norm_num [gB, matB] at h00

lemma matA_mul_matB : matA * matB = matC := by
  apply Matrix.ext
  intro i j
  fin_cases i <;> fin_cases j <;>
    norm_num [matA, matB, matC, Matrix.mul_apply, Fin.sum_univ_two]

noncomputable def gC : Matrix.GeneralLinearGroup (Fin 2) ℤ := gA * gB

lemma gC_coe : (gC : Matrix (Fin 2) (Fin 2) ℤ) = matC := by
  calc
    (gC : Matrix (Fin 2) (Fin 2) ℤ) = (gA : Matrix (Fin 2) (Fin 2) ℤ) *
        (gB : Matrix (Fin 2) (Fin 2) ℤ) := rfl
    _ = matA * matB := by simp [gA, gB]
    _ = matC := matA_mul_matB

lemma matC_apply (i j : Fin 2) :
    matC i j = if i = 0 then 1 else if j = 0 then 1 else 2 := by
  fin_cases i <;> fin_cases j <;> rfl

lemma matC_pow_pos (n : ℕ) :
    ∀ i j : Fin 2, 0 < (matC ^ (n + 1)) i j := by
  induction n with
  | zero =>
      intro i j
      fin_cases i <;> fin_cases j <;> norm_num [matC]
  | succ n ih =>
      intro i j
      rw [pow_succ, Matrix.mul_apply, Fin.sum_univ_two]
      rw [matC_apply (0 : Fin 2) j, matC_apply (1 : Fin 2) j]
      fin_cases i <;> fin_cases j <;>
        simp <;>
        nlinarith [ih 0 0, ih 0 1, ih 1 0, ih 1 1]

lemma matC_pow_br_gt_one (n : ℕ) :
    1 < (matC ^ (n + 1)) 1 1 := by
  cases n with
  | zero => norm_num [matC]
  | succ n =>
      rw [pow_succ, Matrix.mul_apply, Fin.sum_univ_two]
      rw [matC_apply (0 : Fin 2) 1, matC_apply (1 : Fin 2) 1]
      norm_num
      have h0 := matC_pow_pos n 1 0
      have h1 := matC_pow_pos n 1 1
      nlinarith

lemma matC_pow_br_strict (n : ℕ) :
    (matC ^ (n + 1)) 1 1 < (matC ^ (n + 2)) 1 1 := by
  have hR : (matC ^ (n + 2)) 1 1 =
      (matC ^ (n + 1)) 1 0 + (matC ^ (n + 1)) 1 1 * 2 := by
    rw [show n + 2 = (n + 1) + 1 by omega, pow_succ, Matrix.mul_apply,
      Fin.sum_univ_two]
    rw [matC_apply (0 : Fin 2) 1, matC_apply (1 : Fin 2) 1]
    norm_num
  rw [hR]
  have h0 := matC_pow_pos n 1 0
  have h1 := matC_pow_pos n 1 1
  nlinarith

lemma gC_pow_coe (n : ℕ) :
    ((gC ^ n : Matrix.GeneralLinearGroup (Fin 2) ℤ) : Matrix (Fin 2) (Fin 2) ℤ) =
      matC ^ n := by
  rw [Units.val_pow_eq_pow_val]
  congr 1
  exact gC_coe

lemma gC_pow_ne_one (n : ℕ) (hn : 0 < n) : gC ^ n ≠ 1 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.pos_iff_ne_zero.mp hn)
  intro h
  have hm : ((gC ^ (k + 1) : Matrix.GeneralLinearGroup (Fin 2) ℤ) :
      Matrix (Fin 2) (Fin 2) ℤ) = 1 := by
    simpa using congrArg Units.val h
  have hpow := gC_pow_coe (k + 1)
  have h11 : (matC ^ (k + 1)) 1 1 = 1 := by
    have hh : (matC ^ (k + 1)) = (1 : Matrix (Fin 2) (Fin 2) ℤ) := hpow.symm.trans hm
    rw [hh]
    rfl
  have hgt := matC_pow_br_gt_one k
  rw [h11] at hgt
  exact lt_irrefl (1 : ℤ) hgt

def relA0 : FreeGroup (Fin 2) := (FreeGroup.of (0 : Fin 2)) ^ 3
def relA1 : FreeGroup (Fin 2) := (FreeGroup.of (1 : Fin 2)) ^ 3
def relsA : Set (FreeGroup (Fin 2)) := {relA0, relA1}

noncomputable def genMapA : Fin 2 → Matrix.GeneralLinearGroup (Fin 2) ℤ :=
  fun i => if i = 0 then gA else gB

noncomputable def phiA : PresentedGroup relsA →* Matrix.GeneralLinearGroup (Fin 2) ℤ :=
  PresentedGroup.toGroup (rels := relsA) (f := genMapA) (by
    intro r hr
    simp only [relsA, Set.mem_insert_iff, Set.mem_singleton_iff] at hr
    rcases hr with rfl | rfl
    · simp [relA0, genMapA, gA_pow_three]
    · simp [relA1, genMapA, gB_pow_three])

noncomputable def matrixGroupA : Subgroup (Matrix.GeneralLinearGroup (Fin 2) ℤ) :=
  Subgroup.closure ({gA, gB} : Set (Matrix.GeneralLinearGroup (Fin 2) ℤ))

lemma phiA_range : phiA.range = matrixGroupA := by
  apply le_antisymm
  · intro x hx
    obtain ⟨y, rfl⟩ := hx
    have hy : y ∈ Subgroup.comap phiA matrixGroupA := by
      refine PresentedGroup.generated_by relsA (Subgroup.comap phiA matrixGroupA) ?_ y
      intro i
      change phiA (PresentedGroup.of i) ∈ matrixGroupA
      fin_cases i
      · simpa [phiA, genMapA, matrixGroupA] using
          (Subgroup.subset_closure (show gA ∈ ({gA, gB} :
            Set (Matrix.GeneralLinearGroup (Fin 2) ℤ)) by simp))
      · simpa [phiA, genMapA, matrixGroupA] using
          (Subgroup.subset_closure (show gB ∈ ({gA, gB} :
            Set (Matrix.GeneralLinearGroup (Fin 2) ℤ)) by simp))
    simpa using hy
  · change Subgroup.closure ({gA, gB} : Set (Matrix.GeneralLinearGroup (Fin 2) ℤ)) ≤
      phiA.range
    rw [Subgroup.closure_le]
    intro x hx
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    rcases hx with rfl | rfl
    · exact ⟨PresentedGroup.of (0 : Fin 2), by simp [phiA, genMapA]⟩
    · exact ⟨PresentedGroup.of (1 : Fin 2), by simp [phiA, genMapA]⟩

lemma matrixGroupA_infinite : Infinite matrixGroupA := by
  rw [← not_finite_iff_infinite]
  intro hFin
  haveI := hFin
  have hgC : gC ∈ matrixGroupA := by
    change gC ∈ Subgroup.closure ({gA, gB} :
      Set (Matrix.GeneralLinearGroup (Fin 2) ℤ))
    apply Subgroup.mul_mem
    · exact Subgroup.subset_closure (show gA ∈ ({gA, gB} :
        Set (Matrix.GeneralLinearGroup (Fin 2) ℤ)) by simp)
    · exact Subgroup.subset_closure (show gB ∈ ({gA, gB} :
        Set (Matrix.GeneralLinearGroup (Fin 2) ℤ)) by simp)
  let z : matrixGroupA := ⟨gC, hgC⟩
  obtain ⟨n, hnpos, hn⟩ := isOfFinOrder_iff_pow_eq_one.mp (isOfFinOrder_of_finite z)
  have hpow : gC ^ n = 1 := by
    have := congrArg Subtype.val hn
    simpa using this
  exact gC_pow_ne_one n hnpos hpow

lemma relA0_ne_relA1 : relA0 ≠ relA1 := by
  intro h
  have h' := congrArg (fun x => (coord0 x).toAdd) h
  simp [relA0, relA1, coord0] at h'

lemma relsA_ncard : relsA.ncard = 2 := by
  exact Set.ncard_pair relA0_ne_relA1

lemma pA_of0_ne_one : (PresentedGroup.of (0 : Fin 2) : PresentedGroup relsA) ≠ 1 := by
  intro h
  have hA : gA = 1 := by
    simpa [phiA, genMapA] using congrArg phiA h
  exact gA_ne_one hA

lemma pA_of1_ne_one : (PresentedGroup.of (1 : Fin 2) : PresentedGroup relsA) ≠ 1 := by
  intro h
  have hB : gB = 1 := by
    simpa [phiA, genMapA] using congrArg phiA h
  exact gB_ne_one hB

lemma pA_of0_pow_three : (PresentedGroup.of (0 : Fin 2) : PresentedGroup relsA) ^ 3 = 1 := by
  have hmem : relA0 ∈ relsA := by simp [relsA]
  have h := PresentedGroup.one_of_mem (rels := relsA) hmem
  simpa [PresentedGroup.of, relA0] using h

lemma pA_of1_pow_three : (PresentedGroup.of (1 : Fin 2) : PresentedGroup relsA) ^ 3 = 1 := by
  have hmem : relA1 ∈ relsA := by simp [relsA]
  have h := PresentedGroup.one_of_mem (rels := relsA) hmem
  simpa [PresentedGroup.of, relA1] using h

lemma pA_of0_order : orderOf (PresentedGroup.of (0 : Fin 2) : PresentedGroup relsA) = 3 := by
  have : Fact (Nat.Prime 3) := ⟨by norm_num⟩
  exact orderOf_eq_prime pA_of0_pow_three pA_of0_ne_one

lemma pA_of1_order : orderOf (PresentedGroup.of (1 : Fin 2) : PresentedGroup relsA) = 3 := by
  have : Fact (Nat.Prime 3) := ⟨by norm_num⟩
  exact orderOf_eq_prime pA_of1_pow_three pA_of1_ne_one

lemma presentedA_infinite : Infinite (PresentedGroup relsA) := by
  rw [← not_finite_iff_infinite]
  intro hFin
  haveI := hFin
  let z : PresentedGroup relsA :=
    PresentedGroup.of (0 : Fin 2) * PresentedGroup.of (1 : Fin 2)
  obtain ⟨n, hnpos, hn⟩ := isOfFinOrder_iff_pow_eq_one.mp (isOfFinOrder_of_finite z)
  apply gC_pow_ne_one n hnpos
  have hmap : phiA (z ^ n) = 1 := by simpa using congrArg phiA hn
  have hmap2 : phiA (z ^ n) = gC ^ n := by
    simp [z, gC, phiA, genMapA, map_pow]
  rwa [hmap2] at hmap

lemma exists_killing_hom (r : FreeGroup (Fin 2)) :
    ∃ f : Fin 2 → Multiplicative ℤ,
      FreeGroup.lift f r = 1 ∧ ∃ i, f i ≠ 1 := by
  let a := (coord0 r).toAdd
  let b := (coord1 r).toAdd
  by_cases hab : a = 0 ∧ b = 0
  · refine ⟨fun i : Fin 2 => Multiplicative.ofAdd (if i = 0 then (1 : ℤ) else 0), ?_, ?_⟩
    · change evalHom 1 0 r = 1
      have h0 : (evalHom 1 0 r).toAdd = 0 := by
        rw [evalHom_toAdd]
        simp [a, b, hab.1, hab.2]
      exact Multiplicative.toAdd.injective (by simpa using h0)
    · refine ⟨(0 : Fin 2), ?_⟩
      change Multiplicative.ofAdd (if (0 : Fin 2) = 0 then (1 : ℤ) else 0) ≠ 1
      rw [if_pos rfl]
      exact ofAdd_ne_one_int (by norm_num)
  · refine ⟨fun i : Fin 2 => Multiplicative.ofAdd (if i = 0 then b else -a), ?_, ?_⟩
    · change evalHom b (-a) r = 1
      have h0 : (evalHom b (-a) r).toAdd = 0 := by
        rw [evalHom_toAdd]
        dsimp [a, b]
        ring
      exact Multiplicative.toAdd.injective (by simpa using h0)
    · by_cases hb : b = 0
      · have ha : a ≠ 0 := by
          intro ha
          exact hab ⟨ha, hb⟩
        refine ⟨(1 : Fin 2), ?_⟩
        change Multiplicative.ofAdd (if (1 : Fin 2) = 0 then b else -a) ≠ 1
        rw [if_neg (by norm_num : (1 : Fin 2) ≠ 0)]
        exact ofAdd_ne_one_int (by omega)
      · refine ⟨(0 : Fin 2), ?_⟩
        change Multiplicative.ofAdd (if (0 : Fin 2) = 0 then b else -a) ≠ 1
        rw [if_pos rfl]
        exact ofAdd_ne_one_int hb

lemma singleton_presentedGroup_infinite (r : FreeGroup (Fin 2)) :
    Infinite (PresentedGroup ({r} : Set (FreeGroup (Fin 2)))) := by
  obtain ⟨f, hkill, i, hi⟩ := exists_killing_hom r
  let ψ : PresentedGroup ({r} : Set (FreeGroup (Fin 2))) →* Multiplicative ℤ :=
    PresentedGroup.toGroup (rels := {r}) (f := f) (by
      intro x hx
      rw [Set.mem_singleton_iff] at hx
      exact hx ▸ hkill)
  have hψi : ψ (PresentedGroup.of (rels := {r}) i) = f i := by simp [ψ]
  have hk : (f i).toAdd ≠ 0 := by
    intro hk0
    apply hi
    exact Multiplicative.toAdd.injective (by simpa using hk0)
  have hpow_ne_one : ∀ n : ℕ, 0 < n →
      (PresentedGroup.of (rels := {r}) i) ^ n ≠ 1 := by
    intro n hn h
    have himg : ψ ((PresentedGroup.of (rels := {r}) i) ^ n) = 1 := by simp [h]
    rw [map_pow, hψi] at himg
    have hto := congrArg Multiplicative.toAdd himg
    rw [Int.toAdd_pow] at hto
    have hnz : (n : ℤ) ≠ 0 := by exact_mod_cast (Nat.pos_iff_ne_zero.mp hn)
    rcases mul_eq_zero.mp hto with hk0 | hn0
    · exact hk hk0
    · exact hnz hn0
  have hord : orderOf (PresentedGroup.of (rels := {r}) i) = 0 :=
    orderOf_eq_zero_iff'.mpr hpow_ne_one
  rw [← not_finite_iff_infinite]
  intro hfin
  haveI := hfin
  have hpos : 0 < orderOf (PresentedGroup.of (rels := {r}) i) :=
    orderOf_pos_iff.mpr (isOfFinOrder_of_finite _)
  rw [hord] at hpos
  exact Nat.lt_irrefl 0 hpos

lemma no_finite_two_generators_one_relator :
    ∀ rels : Set (FreeGroup (Fin 2)), rels.ncard = 1 → ¬ Finite (PresentedGroup rels) := by
  intro rels h1 hF
  obtain ⟨r, hr⟩ := Set.ncard_eq_one.mp h1
  rw [hr] at hF
  exact (not_finite_iff_infinite.mpr (singleton_presentedGroup_infinite r)) hF

def relC1 : FreeGroup (Fin 2) :=
  FreeGroup.of (0 : Fin 2) * (FreeGroup.of (1 : Fin 2))⁻¹

def relC2 : FreeGroup (Fin 2) :=
  (FreeGroup.of (0 : Fin 2)) ^ 2 * FreeGroup.of (1 : Fin 2)

def relsC : Set (FreeGroup (Fin 2)) := {relC1, relC2}

lemma relC1_ne_relC2 : relC1 ≠ relC2 := by
  intro h
  have h' := congrArg (fun x => (coord0 x).toAdd) h
  simp [relC1, relC2, coord0] at h'

lemma relsC_ncard : relsC.ncard = 2 := by
  exact Set.ncard_pair relC1_ne_relC2

lemma pC_of0_eq_of1 :
    (PresentedGroup.of (0 : Fin 2) : PresentedGroup relsC) = PresentedGroup.of (1 : Fin 2) := by
  have hmem : relC1 ∈ relsC := by simp [relsC]
  have h := PresentedGroup.one_of_mem (rels := relsC) hmem
  have h' : (PresentedGroup.of (0 : Fin 2) : PresentedGroup relsC) *
      (PresentedGroup.of (1 : Fin 2))⁻¹ = 1 := by
    simpa [PresentedGroup.of, relC1] using h
  exact eq_of_mul_inv_eq_one h'

lemma pC_of0_pow_three :
    (PresentedGroup.of (0 : Fin 2) : PresentedGroup relsC) ^ 3 = 1 := by
  have hmem : relC2 ∈ relsC := by simp [relsC]
  have h := PresentedGroup.one_of_mem (rels := relsC) hmem
  have h2 : (PresentedGroup.of (0 : Fin 2) : PresentedGroup relsC) ^ 2 *
      PresentedGroup.of (1 : Fin 2) = 1 := by
    simpa [PresentedGroup.of, relC2] using h
  rw [← pC_of0_eq_of1] at h2
  simpa [pow_succ] using h2

lemma one_zmod3_cube :
    (Multiplicative.ofAdd (1 : ZMod 3)) ^ 3 = 1 := by
  decide

lemma ofAdd_one_ne_one_zmod3 :
    Multiplicative.ofAdd (1 : ZMod 3) ≠ (1 : Multiplicative (ZMod 3)) := by
  intro h
  have h' := congrArg Multiplicative.toAdd h
  norm_num at h'

noncomputable def phiC : PresentedGroup relsC →* Multiplicative (ZMod 3) :=
  PresentedGroup.toGroup (rels := relsC)
    (f := fun _ : Fin 2 => Multiplicative.ofAdd (1 : ZMod 3)) (by
      intro r hr
      simp only [relsC, Set.mem_insert_iff, Set.mem_singleton_iff] at hr
      rcases hr with rfl | rfl
      · simp [relC1]
      · simp only [relC2, map_mul, map_pow]
        change (Multiplicative.ofAdd (1 : ZMod 3)) ^ 2 *
          Multiplicative.ofAdd (1 : ZMod 3) = 1
        rw [← pow_succ]
        exact one_zmod3_cube)

lemma pC_of0_ne_one :
    (PresentedGroup.of (0 : Fin 2) : PresentedGroup relsC) ≠ 1 := by
  intro h
  have hc : Multiplicative.ofAdd (1 : ZMod 3) = 1 := by
    simpa [phiC] using congrArg phiC h
  exact ofAdd_one_ne_one_zmod3 hc

lemma pC_of0_order :
    orderOf (PresentedGroup.of (0 : Fin 2) : PresentedGroup relsC) = 3 := by
  have : Fact (Nat.Prime 3) := ⟨by norm_num⟩
  exact orderOf_eq_prime pC_of0_pow_three pC_of0_ne_one

lemma pC_zpowers_top :
    Subgroup.zpowers (PresentedGroup.of (0 : Fin 2) : PresentedGroup relsC) = ⊤ := by
  rw [eq_top_iff]
  intro x _
  refine PresentedGroup.generated_by relsC
    (Subgroup.zpowers (PresentedGroup.of (0 : Fin 2) : PresentedGroup relsC)) ?_ x
  intro j
  fin_cases j
  · exact Subgroup.mem_zpowers _
  · simpa [pC_of0_eq_of1] using
      (Subgroup.mem_zpowers (PresentedGroup.of (1 : Fin 2) : PresentedGroup relsC))

lemma pC_card : Nat.card (PresentedGroup relsC) = 3 := by
  have h := orderOf_eq_card_of_zpowers_eq_top pC_zpowers_top
  rw [pC_of0_order] at h
  exact h.symm

lemma pC_isCyclic : IsCyclic (PresentedGroup relsC) := by
  exact isCyclic_iff_exists_zpowers_eq_top.mpr
    ⟨PresentedGroup.of (0 : Fin 2), pC_zpowers_top⟩

lemma pC_finite : Finite (PresentedGroup relsC) := by
  apply Nat.finite_of_card_ne_zero
  rw [pC_card]
  norm_num

lemma pC_nontrivial : Nontrivial (PresentedGroup relsC) :=
  ⟨⟨PresentedGroup.of (0 : Fin 2), 1, pC_of0_ne_one⟩⟩

lemma phiC_surjective : Function.Surjective phiC := by
  intro y
  have hcard : Nat.card (Multiplicative (ZMod 3)) = 3 := by
    simp
  have hz : Subgroup.zpowers (Multiplicative.ofAdd (1 : ZMod 3)) = ⊤ := by
    exact zpowers_eq_top_of_prime_card (p := 3) hcard ofAdd_one_ne_one_zmod3
  have hy : y ∈ Subgroup.zpowers (Multiplicative.ofAdd (1 : ZMod 3)) := by
    rw [hz]
    trivial
  obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.mp hy
  refine ⟨(PresentedGroup.of (0 : Fin 2) : PresentedGroup relsC) ^ k, ?_⟩
  rw [map_zpow]
  have hphi : phiC (PresentedGroup.of (0 : Fin 2) : PresentedGroup relsC) =
      Multiplicative.ofAdd (1 : ZMod 3) := by simp [phiC]
  rw [hphi, hk]

lemma not_power_of_single_symbol {r : FreeGroup (Fin 2)}
    (h0 : (coord0 r).toAdd ≠ 0) (h1 : (coord1 r).toAdd ≠ 0) :
    ¬ ∃ (i : Fin 2) (n : ℤ), r = (FreeGroup.of i) ^ n := by
  rintro ⟨i, n, hi⟩
  fin_cases i
  · apply h1
    have h' := congrArg (fun x => (coord1 x).toAdd) hi
    simpa [coord1] using h'
  · apply h0
    have h' := congrArg (fun x => (coord0 x).toAdd) hi
    simpa [coord0] using h'

lemma relC1_not_power_of_symbol :
    ¬ ∃ (i : Fin 2) (n : ℤ), relC1 = (FreeGroup.of i) ^ n := by
  apply not_power_of_single_symbol
  · simp [relC1, coord0]
  · simp [relC1, coord1]

lemma relC2_not_power_of_symbol :
    ¬ ∃ (i : Fin 2) (n : ℤ), relC2 = (FreeGroup.of i) ^ n := by
  apply not_power_of_single_symbol
  · simp [relC2, coord0]
  · simp [relC2, coord1]

theorem main :
    (relsA.ncard = 2 ∧
      (gA : Matrix (Fin 2) (Fin 2) ℤ) = matA ∧
      (gB : Matrix (Fin 2) (Fin 2) ℤ) = matB ∧
      gA ^ 3 = 1 ∧ gB ^ 3 = 1 ∧ gA ≠ 1 ∧ gB ≠ 1 ∧
      (gC : Matrix (Fin 2) (Fin 2) ℤ) = matC ∧
      (∀ n : ℕ, ((gC ^ n : Matrix.GeneralLinearGroup (Fin 2) ℤ) :
        Matrix (Fin 2) (Fin 2) ℤ) = matC ^ n) ∧
      (∀ n : ℕ, ∀ i j : Fin 2, 0 < (matC ^ (n + 1)) i j) ∧
      (∀ n : ℕ, 1 < (matC ^ (n + 1)) 1 1) ∧
      (∀ n : ℕ, (matC ^ (n + 1)) 1 1 < (matC ^ (n + 2)) 1 1) ∧
      (∀ n : ℕ, 0 < n → gC ^ n ≠ 1) ∧
      phiA.range = matrixGroupA ∧
      Infinite matrixGroupA ∧
      Infinite (PresentedGroup relsA) ∧
      orderOf (PresentedGroup.of (0 : Fin 2) : PresentedGroup relsA) = 3 ∧
      orderOf (PresentedGroup.of (1 : Fin 2) : PresentedGroup relsA) = 3) ∧
    (∀ rels : Set (FreeGroup (Fin 2)), rels.ncard = 1 →
      ¬ Finite (PresentedGroup rels)) ∧
    (relsC.ncard = 2 ∧
      (PresentedGroup.of (0 : Fin 2) : PresentedGroup relsC) =
        PresentedGroup.of (1 : Fin 2) ∧
      (PresentedGroup.of (0 : Fin 2) : PresentedGroup relsC) ^ 3 = 1 ∧
      Subgroup.zpowers (PresentedGroup.of (0 : Fin 2) : PresentedGroup relsC) = ⊤ ∧
      Finite (PresentedGroup relsC) ∧
      Nontrivial (PresentedGroup relsC) ∧
      IsCyclic (PresentedGroup relsC) ∧
      Nat.card (PresentedGroup relsC) = 3 ∧
      orderOf (PresentedGroup.of (0 : Fin 2) : PresentedGroup relsC) = 3 ∧
      Function.Surjective phiC ∧
      (¬ ∃ (i : Fin 2) (n : ℤ), relC1 = (FreeGroup.of i) ^ n) ∧
      (¬ ∃ (i : Fin 2) (n : ℤ), relC2 = (FreeGroup.of i) ^ n)) := by
  refine ⟨⟨relsA_ncard, gA_coe, gB_coe, gA_pow_three, gB_pow_three,
    gA_ne_one, gB_ne_one, gC_coe, gC_pow_coe, matC_pow_pos,
    matC_pow_br_gt_one, matC_pow_br_strict, gC_pow_ne_one, phiA_range,
    matrixGroupA_infinite, presentedA_infinite, pA_of0_order,
    pA_of1_order⟩,
    no_finite_two_generators_one_relator,
    ⟨relsC_ncard, pC_of0_eq_of1, pC_of0_pow_three, pC_zpowers_top,
      pC_finite, pC_nontrivial, pC_isCyclic, pC_card, pC_of0_order,
      phiC_surjective, relC1_not_power_of_symbol, relC2_not_power_of_symbol⟩⟩

end Arche.Lessons.EasyPieces.ShortPresentations
