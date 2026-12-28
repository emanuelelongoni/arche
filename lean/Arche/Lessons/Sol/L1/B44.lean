import Mathlib
import Mathlib.GroupTheory.SpecificGroups.Alternating.Simple

/-!
Certificates for worked solutions on normal subgroups and on Poincaré's inequality (batch B44).
-/

namespace Arche.Lessons.Sol.L1.B44

open scoped Pointwise
open Equiv Equiv.Perm

/-! ## Normal subgroups of A4 -/

abbrev A4 := alternatingGroup (Fin 4)

def V4 : Subgroup A4 where
  carrier := {x | x * x = 1}
  one_mem' := by simp
  mul_mem' := by
    intro a b ha hb
    have h : ∀ a b : A4, a * a = 1 → b * b = 1 → (a * b) * (a * b) = 1 := by decide
    exact h a b ha hb
  inv_mem' := by
    intro a ha
    have h : ∀ a : A4, a * a = 1 → a⁻¹ * a⁻¹ = 1 := by decide
    exact h a ha

instance : DecidablePred (· ∈ V4) := fun x => inferInstanceAs (Decidable (x * x = 1))

lemma card_A4 : Nat.card A4 = 12 := by
  rw [Nat.card_eq_fintype_card]; decide

lemma card_V4 : Nat.card V4 = 4 := by
  rw [Nat.card_eq_fintype_card]; decide

instance V4_normal : V4.Normal := by
  constructor
  intro x hx g
  have h : ∀ x g : A4, x * x = 1 → (g * x * g⁻¹) * (g * x * g⁻¹) = 1 := by decide
  exact h x g hx

/-- `x.grp.cosets.normal-subgroups.07.solution` -/
theorem normal07 :
    (∀ H : Subgroup A4, H.Normal ↔ H = ⊥ ∨ H = V4 ∨ H = ⊤) ∧
    (V4 : Set A4) = {x | x * x = 1} ∧ Nat.card V4 = 4 ∧
    ((({3, 4, 4} : Multiset ℕ).powerset.map (fun s => 1 + s.sum)).toFinset
      = {1, 4, 5, 8, 9, 12}) ∧
    ({1, 4, 5, 8, 9, 12} : Finset ℕ).filter (· ∣ 12) = {1, 4, 12} := by
  refine ⟨fun H => ⟨fun hH => ?_, ?_⟩, rfl, card_V4, by decide, by decide⟩
  · by_cases h3 : ∃ x ∈ H, x * x ≠ 1
    · obtain ⟨x, hx, hx2⟩ := h3
      right; right
      have h9 : ∀ x : A4, x * x ≠ 1 → 9 ≤ (insert 1 (Finset.univ.image (fun a : A4 => a * x * a⁻¹)
          ∪ Finset.univ.image (fun a : A4 => a * x⁻¹ * a⁻¹))).card := by decide
      have hsub : ((insert 1 (Finset.univ.image (fun a : A4 => a * x * a⁻¹)
          ∪ Finset.univ.image (fun a : A4 => a * x⁻¹ * a⁻¹)) : Finset A4) : Set A4) ⊆ (H : Set A4) := by
        intro y hy
        simp only [Finset.coe_insert, Finset.coe_union, Finset.coe_image, Finset.coe_univ,
          Set.image_univ, Set.mem_insert_iff, Set.mem_union, Set.mem_range] at hy
        rcases hy with rfl | ⟨a, rfl⟩ | ⟨a, rfl⟩
        · exact H.one_mem
        · exact hH.conj_mem _ hx a
        · exact hH.conj_mem _ (H.inv_mem hx) a
      have hle : 9 ≤ Nat.card H := by
        refine le_trans (h9 x hx2) ?_
        have := Set.ncard_le_ncard hsub (Set.toFinite _)
        rw [Set.ncard_coe_finset] at this
        exact this
      have hd : Nat.card H ∣ 12 := card_A4 ▸ H.card_subgroup_dvd_card
      apply Subgroup.eq_top_of_card_eq
      rw [card_A4]
      obtain ⟨k, hk⟩ := hd
      have hk0 : k ≠ 0 := by rintro rfl; simp at hk
      have hk2 : k < 2 := by
        by_contra hc
        have : 9 * 2 ≤ Nat.card H * k := Nat.mul_le_mul hle (by omega)
        omega
      have : k = 1 := by omega
      subst this; omega
    · push Not at h3
      by_cases hb : H = ⊥
      · exact Or.inl hb
      · right; left
        obtain ⟨x, hx, hx1⟩ := H.bot_or_exists_ne_one.resolve_left hb
        apply le_antisymm
        · exact fun y hy => h3 y hy
        · intro y hy
          have h : ∀ x y : A4, x * x = 1 → x ≠ 1 → y * y = 1 → y = 1 ∨ ∃ a : A4, y = a * x * a⁻¹ := by
            decide
          rcases h x y (h3 x hx) hx1 hy with rfl | ⟨a, rfl⟩
          · exact H.one_mem
          · exact hH.conj_mem _ hx a
  · rintro (rfl | rfl | rfl)
    · infer_instance
    · exact V4_normal
    · infer_instance

/-- `x.grp.cosets.normal-subgroups.08.solution` -/
theorem normal08 :
    (∀ H : Subgroup (alternatingGroup (Fin 5)), H.Normal ↔ H = ⊥ ∨ H = ⊤) ∧
    ((({15, 20, 12, 12} : Multiset ℕ).powerset.map (fun s => 1 + s.sum)).toFinset
      = {1, 13, 16, 21, 25, 28, 33, 36, 40, 45, 48, 60}) ∧
    Nat.divisors 60 = {1, 2, 3, 4, 5, 6, 10, 12, 15, 20, 30, 60} ∧
    ({1, 13, 16, 21, 25, 28, 33, 36, 40, 45, 48, 60} : Finset ℕ) ∩ Nat.divisors 60 = {1, 60} := by
  refine ⟨fun H => ⟨fun hH => ?_, ?_⟩, by decide, by decide, by decide⟩
  · have : IsSimpleGroup (alternatingGroup (Fin 5)) :=
      alternatingGroup.isSimpleGroup (by simp)
    exact hH.eq_bot_or_eq_top
  · rintro (rfl | rfl) <;> infer_instance

/-! ## Subgroups of GL_n(ℚ) -/

open Matrix

lemma not_normal_of {G : Type*} [Group G] (S : Subgroup G) (P X : G) (hX : X ∈ S)
    (h : P * X * P⁻¹ ∉ S) : ¬ S.Normal := fun hS => h (hS.conj_mem X hX P)

section
variable (n : ℕ)

def Sc : Subgroup (GL (Fin n) ℚ) where
  carrier := {A | ∃ c : ℚ, c ≠ 0 ∧ A.val = c • 1}
  one_mem' := ⟨1, one_ne_zero, by simp⟩
  mul_mem' := by
    rintro A B ⟨a, ha, hA⟩ ⟨b, hb, hB⟩
    exact ⟨a * b, mul_ne_zero ha hb, by simp [hA, hB, smul_smul, mul_comm]⟩
  inv_mem' := by
    rintro A ⟨a, ha, hA⟩
    refine ⟨a⁻¹, inv_ne_zero ha, ?_⟩
    have : A.val * (a⁻¹ • 1) = 1 := by
      rw [hA]; simp [smul_smul, ha]
    exact Units.inv_eq_of_mul_eq_one_right this

def Di : Subgroup (GL (Fin n) ℚ) where
  carrier := {A | A.val.IsDiag}
  one_mem' := by simp [Matrix.isDiag_one]
  mul_mem' := by
    intro A B hA hB
    have hA' := hA.diagonal_diag
    have hB' := hB.diagonal_diag
    show (A.val * B.val).IsDiag
    rw [← hA', ← hB', Matrix.diagonal_mul_diagonal]
    exact Matrix.isDiag_diagonal _
  inv_mem' := by
    intro A hA
    show (A⁻¹ : GL (Fin n) ℚ).val.IsDiag
    rw [Matrix.coe_units_inv, ← (show A.val.IsDiag from hA).diagonal_diag, Matrix.inv_diagonal]
    exact Matrix.isDiag_diagonal _

def Up : Subgroup (GL (Fin n) ℚ) where
  carrier := {A | A.val.BlockTriangular id}
  one_mem' := Matrix.blockTriangular_one
  mul_mem' := fun hA hB => Matrix.BlockTriangular.mul hA hB
  inv_mem' := by
    intro A hA
    show (A⁻¹ : GL (Fin n) ℚ).val.BlockTriangular id
    rw [Matrix.coe_units_inv]
    have : Invertible A.val := A.invertible
    exact Matrix.blockTriangular_inv_of_blockTriangular hA

def SLs : Subgroup (GL (Fin n) ℚ) := (Matrix.GeneralLinearGroup.det).ker

def Or' : Subgroup (GL (Fin n) ℚ) where
  carrier := {A | A.val * A.valᵀ = 1}
  one_mem' := by simp
  mul_mem' := by
    intro A B (hA : A.val * A.valᵀ = 1) (hB : B.val * B.valᵀ = 1)
    show (A.val * B.val) * (A.val * B.val)ᵀ = 1
    rw [Matrix.transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc B.val, hB, Matrix.one_mul, hA]
  inv_mem' := by
    intro A (hA : A.val * A.valᵀ = 1)
    show (A⁻¹ : GL (Fin n) ℚ).val * ((A⁻¹ : GL (Fin n) ℚ).val)ᵀ = 1
    have h1 : (A⁻¹ : GL (Fin n) ℚ).val = A.valᵀ := Units.inv_eq_of_mul_eq_one_right hA
    rw [h1, Matrix.transpose_transpose]
    exact mul_eq_one_comm.mp hA

end

def mk {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℚ) (h1 : A * B = 1) (h2 : B * A = 1) :
    GL (Fin n) ℚ := ⟨A, B, h1, h2⟩

lemma not_diag {n : ℕ} (i j : Fin n) (hij : i ≠ j) : ¬ (Di n).Normal := by
  have t1 : (Matrix.transvection i j (1:ℚ)) * Matrix.transvection i j (-1) = 1 := by
    rw [Matrix.transvection_mul_transvection_same i j hij]; simp
  have t2 : (Matrix.transvection i j (-1:ℚ)) * Matrix.transvection i j 1 = 1 := by
    rw [Matrix.transvection_mul_transvection_same i j hij]; simp
  let d : Fin n → ℚ := Function.update 1 j 2
  let e : Fin n → ℚ := Function.update 1 j 2⁻¹
  have de : Matrix.diagonal d * Matrix.diagonal e = 1 := by
    rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]; congr 1; funext k
    by_cases h : k = j <;> simp [d, e, h]
  have ed : Matrix.diagonal e * Matrix.diagonal d = 1 := mul_eq_one_comm.mp de
  refine not_normal_of _ (mk _ _ t1 t2) (mk _ _ de ed) (Matrix.isDiag_diagonal d) ?_
  intro h
  have h' := h hij
  change (show Matrix (Fin n) (Fin n) ℚ from
    Matrix.transvection i j (1:ℚ) * Matrix.diagonal d * Matrix.transvection i j (-1)) i j = 0 at h'
  simp [Matrix.transvection, Matrix.add_mul, Matrix.mul_add, d, hij, hij.symm,
    Matrix.diagonal_apply_ne _ hij.symm] at h'
  norm_num at h'

lemma not_upper {n : ℕ} (i j : Fin n) (hij : i < j) : ¬ (Up n).Normal := by
  have hne : i ≠ j := ne_of_lt hij
  have t1 : (Matrix.transvection i j (1:ℚ)) * Matrix.transvection i j (-1) = 1 := by
    rw [Matrix.transvection_mul_transvection_same i j hne]; simp
  have t2 : (Matrix.transvection i j (-1:ℚ)) * Matrix.transvection i j 1 = 1 := by
    rw [Matrix.transvection_mul_transvection_same i j hne]; simp
  let S : Matrix (Fin n) (Fin n) ℚ := (Equiv.swap i j).permMatrix ℚ
  have SS : S * S = 1 := by
    simp only [S]
    rw [← Matrix.permMatrix_mul, Equiv.swap_mul_self, Matrix.permMatrix_one]
  refine not_normal_of _ (mk _ _ SS SS) (mk _ _ t1 t2) ?_ ?_
  · show (Matrix.transvection i j (1:ℚ)).BlockTriangular id
    exact Matrix.blockTriangular_transvection (b := id) (le_of_lt hij) 1
  · intro h
    have h' := h (i := j) (j := i) hij
    change (show Matrix (Fin n) (Fin n) ℚ from S * Matrix.transvection i j (1:ℚ) * S) j i = 0 at h'
    simp only [S, Equiv.Perm.permMatrix, PEquiv.toMatrix_toPEquiv_mul,
      PEquiv.mul_toMatrix_toPEquiv, Matrix.submatrix_apply, id, Equiv.symm_swap,
      Equiv.swap_apply_left, Equiv.swap_apply_right] at h'
    simp [Matrix.transvection, Matrix.one_apply_ne hne] at h'

lemma not_orth {n : ℕ} (i j : Fin n) (hij : i ≠ j) : ¬ (Or' n).Normal := by
  let d : Fin n → ℚ := Function.update 1 i 2
  let e : Fin n → ℚ := Function.update 1 i 2⁻¹
  have de : Matrix.diagonal d * Matrix.diagonal e = 1 := by
    rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]; congr 1; funext k
    by_cases h : k = i <;> simp [d, e, h]
  have ed : Matrix.diagonal e * Matrix.diagonal d = 1 := mul_eq_one_comm.mp de
  let S : Matrix (Fin n) (Fin n) ℚ := (Equiv.swap i j).permMatrix ℚ
  have SS : S * S = 1 := by
    simp only [S]
    rw [← Matrix.permMatrix_mul, Equiv.swap_mul_self, Matrix.permMatrix_one]
  have St : Sᵀ = S := by
    simp only [S]
    rw [Matrix.transpose_permMatrix]; simp
  refine not_normal_of _ (mk _ _ de ed) (mk _ _ SS SS) ?_ ?_
  · show S * Sᵀ = 1
    rw [St, SS]
  · intro h
    change (Matrix.diagonal d * S * Matrix.diagonal e) *
      (Matrix.diagonal d * S * Matrix.diagonal e)ᵀ = 1 at h
    have h' := congrFun (congrFun h i) i
    have hr : ∀ k, (Matrix.diagonal d * S * Matrix.diagonal e) i k = if k = j then 2 else 0 := by
      intro k
      rw [Matrix.mul_diagonal, Matrix.diagonal_mul]
      simp only [S, Equiv.Perm.permMatrix, PEquiv.toMatrix_apply, Equiv.toPEquiv_apply,
        Equiv.swap_apply_left, Option.mem_def, Option.some.injEq]
      by_cases hk : k = j
      · subst hk
        simp [d, e, hij.symm]
      · simp [hk, Ne.symm hk]
    rw [Matrix.mul_apply] at h'
    simp only [Matrix.transpose_apply, hr, Matrix.one_apply_eq] at h'
    simp at h'
    norm_num at h'

/-- `x.grp.cosets.normal-subgroups.09.solution` -/
theorem normal09 :
    (∀ n : ℕ, 2 ≤ n →
      (∃ S : Subgroup (GL (Fin n) ℚ), (S : Set (GL (Fin n) ℚ)) = {A | ∃ c : ℚ, c ≠ 0 ∧ A.val = c • 1}
        ∧ S.Normal ∧ S ≤ Subgroup.center (GL (Fin n) ℚ)) ∧
      (∃ S : Subgroup (GL (Fin n) ℚ), (S : Set (GL (Fin n) ℚ)) = {A | A.val.IsDiag} ∧ ¬ S.Normal) ∧
      (∃ S : Subgroup (GL (Fin n) ℚ), (S : Set (GL (Fin n) ℚ)) = {A | A.val.BlockTriangular id}
        ∧ ¬ S.Normal) ∧
      (∃ S : Subgroup (GL (Fin n) ℚ), (S : Set (GL (Fin n) ℚ)) = {A | A.val.det = 1} ∧ S.Normal) ∧
      (∃ S : Subgroup (GL (Fin n) ℚ), (S : Set (GL (Fin n) ℚ)) = {A | A.val * A.valᵀ = 1}
        ∧ ¬ S.Normal)) ∧
    (!![1, 1; 0, 1] * !![1, 0; 0, 2] * !![1, -1; 0, 1] = (!![1, 1; 0, 2] : Matrix (Fin 2) (Fin 2) ℚ)) ∧
    (!![0, 1; 1, 0] * !![1, 1; 0, 1] * !![0, 1; 1, 0] = (!![1, 0; 1, 1] : Matrix (Fin 2) (Fin 2) ℚ)) ∧
    (!![2, 0; 0, 1] * !![0, -1; 1, 0] * !![1/2, 0; 0, 1]
      = (!![0, -2; 1/2, 0] : Matrix (Fin 2) (Fin 2) ℚ)) ∧
    ((!![0, -1; 1, 0] : Matrix (Fin 2) (Fin 2) ℚ) * (!![0, -1; 1, 0])ᵀ = 1) ∧
    ((!![0, -2; 1/2, 0] : Matrix (Fin 2) (Fin 2) ℚ) * (!![0, -2; 1/2, 0])ᵀ ≠ 1) ∧
    (∀ H : Subgroup (GL (Fin 1) ℚ), H.Normal) ∧
    (∀ n : ℕ, ∀ A : GL (Fin n) (ZMod 2), A.val.IsDiag → A = 1) := by
  refine ⟨fun n hn => ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have hc : Sc n ≤ Subgroup.center (GL (Fin n) ℚ) := by
      rintro A ⟨c, -, hA⟩
      rw [Subgroup.mem_center_iff]
      intro g
      apply Units.ext
      simp [hA]
    let i : Fin n := ⟨0, by omega⟩
    let j : Fin n := ⟨1, by omega⟩
    have hij : i < j := by simp [i, j, Fin.lt_def]
    refine ⟨⟨Sc n, rfl, ⟨fun x hx g => ?_⟩, hc⟩, ⟨Di n, rfl, not_diag i j hij.ne⟩,
      ⟨Up n, rfl, not_upper i j hij⟩, ⟨SLs n, ?_, ?_⟩, ⟨Or' n, rfl, not_orth i j hij.ne⟩⟩
    · have := Subgroup.mem_center_iff.mp (hc hx) g
      rw [this, mul_inv_cancel_right]; exact hx
    · ext A
      simp [SLs, MonoidHom.mem_ker, Units.ext_iff]
    · unfold SLs; infer_instance
  · ext a b; fin_cases a <;> fin_cases b <;> norm_num [Matrix.mul_apply, Fin.sum_univ_two]
  · ext a b; fin_cases a <;> fin_cases b <;> norm_num [Matrix.mul_apply, Fin.sum_univ_two]
  · ext a b; fin_cases a <;> fin_cases b <;> norm_num [Matrix.mul_apply, Fin.sum_univ_two]
  · ext a b; fin_cases a <;> fin_cases b <;> norm_num [Matrix.mul_apply, Fin.sum_univ_two]
  · intro h
    have := congrFun (congrFun h 0) 0
    norm_num [Matrix.mul_apply, Fin.sum_univ_two] at this
  · intro H
    have comm : ∀ a b : GL (Fin 1) ℚ, a * b = b * a := by
      intro a b
      apply Units.ext
      ext i j
      fin_cases i; fin_cases j
      simp [Matrix.mul_apply, mul_comm]
    exact ⟨fun x hx g => by rw [comm g x, mul_inv_cancel_right]; exact hx⟩
  · intro n A hA
    apply Units.ext
    have hd := hA.diagonal_diag
    have hdet : A.val.det ≠ 0 := ((Matrix.isUnit_iff_isUnit_det _).mp A.isUnit).ne_zero
    rw [← hd, Matrix.det_diagonal, Finset.prod_ne_zero_iff] at hdet
    have : A.val.diag = 1 := by
      funext k
      have h2 : ∀ x : ZMod 2, x ≠ 0 → x = 1 := by decide
      exact h2 _ (hdet k (Finset.mem_univ _))
    rw [← hd, this]
    exact Matrix.diagonal_one

/-! ## Cosets -/

/-- `x.grp.cosets.normal-subgroups.11.solution` -/
theorem normal11 {G : Type*} [Group G] (H : Subgroup G) :
    (∀ a b : G, (fun h => a * h) '' (H : Set G) = (fun h => h * b) '' (H : Set G) →
      (fun h => a * h) '' (H : Set G) = (fun h => h * a) '' (H : Set G)) ∧
    (Set.range (fun a : G => (fun h => a * h) '' (H : Set G))
      = Set.range (fun a : G => (fun h => h * a) '' (H : Set G)) ↔ H.Normal) := by
  have L : ∀ a x : G, x ∈ (fun h => a * h) '' (H : Set G) ↔ a⁻¹ * x ∈ H := by
    intro a x
    constructor
    · rintro ⟨h, hh, rfl⟩; simpa using hh
    · intro h; exact ⟨_, h, by simp⟩
  have R : ∀ a x : G, x ∈ (fun h => h * a) '' (H : Set G) ↔ x * a⁻¹ ∈ H := by
    intro a x
    constructor
    · rintro ⟨h, hh, rfl⟩; simpa using hh
    · intro h; exact ⟨_, h, by simp⟩
  have partA : ∀ a b : G, (fun h => a * h) '' (H : Set G) = (fun h => h * b) '' (H : Set G) →
      (fun h => a * h) '' (H : Set G) = (fun h => h * a) '' (H : Set G) := by
    intro a b e
    have ha : a * b⁻¹ ∈ H := by
      rw [← R, ← e, L]; simp
    rw [e]
    ext x
    rw [R, R]
    have : x * a⁻¹ = (x * b⁻¹) * (a * b⁻¹)⁻¹ := by group
    rw [this, H.mul_mem_cancel_right (H.inv_mem ha)]
  refine ⟨partA, ?_, ?_⟩
  · intro e
    constructor
    intro h hh g
    have : (fun h => g * h) '' (H : Set G) ∈ Set.range (fun a : G => (fun h => h * a) '' (H : Set G)) :=
      e ▸ ⟨g, rfl⟩
    obtain ⟨b, hb⟩ := this
    have e2 := partA g b hb.symm
    have : g * h ∈ (fun h => g * h) '' (H : Set G) := ⟨h, hh, rfl⟩
    rw [e2, R] at this
    exact this
  · intro hN
    have : (fun a : G => (fun h => a * h) '' (H : Set G)) = (fun a => (fun h => h * a) '' (H : Set G)) := by
      funext a
      ext x
      rw [L, R]
      exact hN.mem_comm_iff
    rw [this]

/-- `x.grp.cosets.normal-subgroups.12.solution` -/
theorem normal12 {G : Type*} [Group G] [Finite G] (p m : ℕ) (hp : p.Prime) (hm : m < p)
    (hG : Nat.card G = p * m) (H : Subgroup G) (hH : Nat.card H = p) :
    (∀ K : Subgroup G, Nat.card K = p → K = H) ∧ H.Normal := by
  have uniq : ∀ H K : Subgroup G, Nat.card H = p → Nat.card K = p → K = H := by
    intro H K hH hK
    by_contra hne
    have hd : Nat.card (H ⊓ K : Subgroup G) ∣ p := hH ▸ Subgroup.card_dvd_of_le inf_le_left
    rcases (Nat.dvd_prime hp).mp hd with h1 | h1
    · have hb : H ⊓ K = ⊥ := Subgroup.eq_bot_of_card_eq _ h1
      have inj := Subgroup.mul_injective_of_disjoint (disjoint_iff.mpr hb)
      have := Nat.card_le_card_of_injective _ inj
      rw [Nat.card_prod, hH, hK, hG] at this
      have : p * m < p * p := Nat.mul_lt_mul_of_pos_left hm hp.pos
      omega
    · have e1 : H ⊓ K = H := Subgroup.eq_of_le_of_card_ge inf_le_left (by rw [h1, hH])
      have e2 : H ⊓ K = K := Subgroup.eq_of_le_of_card_ge inf_le_right (by rw [h1, hK])
      exact hne (e2.symm.trans e1)
  refine ⟨fun K hK => uniq H K hH hK, ⟨fun x hx g => ?_⟩⟩
  have hc : Nat.card (H.map (MulAut.conj g).toMonoidHom) = p := by
    rw [Subgroup.card_map_of_injective (MulAut.conj g).injective, hH]
  have := uniq H _ hH hc
  rw [← this]
  exact ⟨x, hx, rfl⟩

set_option maxRecDepth 20000 in
/-- `x.grp.cosets.normal-subgroups.16.solution` -/
theorem normal16 :
    let H : Finset (Perm (Fin 3)) := {1, swap 0 1};
    let L : Finset (Finset (Perm (Fin 3))) := Finset.univ.image (fun a : Perm (Fin 3) => a • H);
    (H : Set (Perm (Fin 3))) = (Subgroup.zpowers (swap (0 : Fin 3) 1) : Set (Perm (Fin 3))) ∧
    H * (swap (0 : Fin 3) 2 • H) = {swap 0 2, finRotate 3, (finRotate 3)⁻¹, swap 1 2} ∧
    (H * (swap (0 : Fin 3) 2 • H)).card = 4 ∧
    L.card = 3 ∧ (L ×ˢ L).card = 9 ∧
    (L ×ˢ L).filter (fun p => p.1 * p.2 ∈ L) = L.image (fun X => (X, H)) ∧
    ((L ×ˢ L).filter (fun p => p.1 * p.2 ∈ L)).card = 3 := by
  intro H L
  refine ⟨?_, by decide, by decide, by decide, by decide, by decide, by decide⟩
  ext x
  constructor
  · intro hx
    simp only [H, Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff] at hx
    rcases hx with rfl | rfl
    · exact one_mem _
    · exact Subgroup.mem_zpowers _
  · intro hx
    have : Subgroup.zpowers (swap (0 : Fin 3) 1) ≤
        { carrier := (H : Set (Perm (Fin 3)))
          one_mem' := by simp [H]
          mul_mem' := by
            intro a b ha hb
            have h : ∀ a ∈ H, ∀ b ∈ H, a * b ∈ H := by decide
            exact h a ha b hb
          inv_mem' := by
            intro a ha
            have h : ∀ a ∈ H, a⁻¹ ∈ H := by decide
            exact h a ha } := by
      rw [Subgroup.zpowers_le]
      show swap (0 : Fin 3) 1 ∈ H
      simp [H]
    exact this hx

/-- `x.grp.cosets.normal-subgroups.17.solution` -/
theorem normal17.{u, v} :
    (∀ (G : Type u) (K : Type v) [Group G] [Group K] (φ : G →* K),
      (φ.ker : Set G) = {g | φ g = 1} ∧ φ.ker.Normal) ∧
    (∀ (G : Type u) [Group G] (N : Subgroup G) [N.Normal],
      {g : G | ∀ x : G ⧸ N, g • x = x} = (N : Set G) ∧
      ∃ (Q : Type u) (_ : Group Q) (f : G →* Q), f.ker = N) ∧
    (∀ (G : Type u) [Group G] (H : Subgroup G),
      {g : G | ∀ x : G ⧸ H, g • x = x} = {g | ∀ x : G, g ∈ (fun h => x * h * x⁻¹) '' (H : Set G)} ∧
      {g : G | ∀ x : G ⧸ H, g • x = x} = (H.normalCore : Set G) ∧
      H.normalCore.Normal ∧ H.normalCore ≤ H ∧ (¬ H.Normal → H.normalCore < H)) := by
  have fix : ∀ (G : Type u) [Group G] (H : Subgroup G),
      {g : G | ∀ x : G ⧸ H, g • x = x} = ((MulAction.toPermHom G (G ⧸ H)).ker : Set G) := by
    intro G _ H
    ext g
    simp [MonoidHom.mem_ker, Equiv.ext_iff]
  refine ⟨fun G K _ _ φ => ⟨rfl, φ.normal_ker⟩, fun G _ N _ => ?_, fun G _ H => ?_⟩
  · have k : (MulAction.toPermHom G (G ⧸ N)).ker = N := by
      rw [← Subgroup.normalCore_eq_ker, Subgroup.normalCore_eq_self]
    exact ⟨by rw [fix, k], _, inferInstance, _, k⟩
  · have e : {g : G | ∀ x : G ⧸ H, g • x = x} = (H.normalCore : Set G) := by
      rw [fix, ← Subgroup.normalCore_eq_ker]
    refine ⟨?_, e, inferInstance, H.normalCore_le, fun hn => ?_⟩
    · rw [e]
      ext g
      constructor
      · intro hg x
        refine ⟨x⁻¹ * g * x, ?_, by group⟩
        have := hg x⁻¹
        simpa using this
      · intro hg x
        obtain ⟨h, hh, e'⟩ := hg x⁻¹
        have : x * g * x⁻¹ = h := by rw [← e']; group
        rw [this]; exact hh
    · refine lt_of_le_of_ne H.normalCore_le (fun e' => hn ?_)
      rw [← e']; infer_instance

/-- `x.grp.cosets.normal-subgroups.19.solution` -/
theorem normal19 :
    (∀ (G : Type*) [Group G] [Finite G] (p : ℕ), p.Prime → p ∣ Nat.card G →
      (∀ q : ℕ, q.Prime → q ∣ Nat.card G → p ≤ q) →
      ∀ N : Subgroup G, N.Normal → Nat.card N = p → ∀ x ∈ N, ∀ g : G, g * x = x * g) ∧
    ((alternatingGroup (Fin 3)).Normal ∧ Nat.card (alternatingGroup (Fin 3)) = 3 ∧
      Nat.card (Perm (Fin 3)) = 6 ∧ Nat.minFac 6 = 2 ∧
      sign (finRotate 3) = 1 ∧
      finRotate 3 * swap 0 1 ≠ swap 0 1 * finRotate 3) := by
  constructor
  · intro G _ _ p hp hpG hmin N hN hNp x hx g
    by_cases hx1 : x = 1
    · subst hx1; simp
    have hsub : MulAction.orbit (ConjAct G) x ⊆ (N : Set G) \ {1} := by
      rintro y ⟨c, rfl⟩
      refine ⟨?_, ?_⟩
      · exact hN.conj_mem x hx (ConjAct.ofConjAct c)
      · intro h
        have h' : c • x = 1 := h
        exact hx1 ((smul_eq_iff_eq_inv_smul c).mp h' |>.trans (by simp))
    have hlt : (MulAction.orbit (ConjAct G) x).ncard < p := by
      have h1 := Set.ncard_le_ncard hsub (Set.toFinite _)
      rw [Set.ncard_sdiff_singleton_of_mem N.one_mem] at h1
      have : (N : Set G).ncard = p := by rw [← hNp]; rfl
      have := hp.pos
      omega
    have hdvd : (MulAction.orbit (ConjAct G) x).ncard ∣ Nat.card G := by
      rw [← MulAction.index_stabilizer]
      exact Subgroup.index_dvd_card _
    have hone : (MulAction.orbit (ConjAct G) x).ncard = 1 := by
      by_contra h
      have hq := Nat.minFac_prime h
      have := hmin _ hq ((Nat.minFac_dvd _).trans hdvd)
      have h0 : 0 < (MulAction.orbit (ConjAct G) x).ncard :=
        (Set.ncard_pos (Set.toFinite _)).mpr ⟨x, MulAction.mem_orbit_self x⟩
      have := Nat.minFac_le h0
      omega
    obtain ⟨y, hy⟩ := Set.ncard_eq_one.mp hone
    have h1 : x ∈ ({y} : Set G) := hy ▸ MulAction.mem_orbit_self x
    have h2 : ConjAct.toConjAct g • x ∈ ({y} : Set G) := hy ▸ MulAction.mem_orbit _ _
    have : g * x * g⁻¹ = x := by
      rw [Set.mem_singleton_iff] at h1 h2
      rw [ConjAct.toConjAct_smul] at h2
      rw [h2, h1]
    calc g * x = g * x * g⁻¹ * g := by group
      _ = x * g := by rw [this]
  · refine ⟨inferInstance, ?_, ?_, by norm_num, by decide, by decide⟩
    · rw [Nat.card_eq_fintype_card]; decide
    · rw [Nat.card_eq_fintype_card]; decide

lemma coprime_unique {G : Type*} [Group G] [Finite G] (N : Subgroup G) [N.Normal]
    (h : Nat.Coprime (Nat.card N) N.index) (K : Subgroup G) (hK : Nat.card K = Nat.card N) :
    K = N := by
  have a : N.relIndex K ∣ Nat.card N := hK ▸ Subgroup.index_dvd_card _
  have b : N.relIndex K ∣ N.index := Subgroup.relIndex_dvd_index_of_normal N K
  have c : N.relIndex K = 1 := Nat.eq_one_of_dvd_coprimes h a b
  have : K ≤ N := Subgroup.relIndex_eq_one.mp c
  exact Subgroup.eq_of_le_of_card_ge this (le_of_eq hK.symm)

/-- `x.grp.cosets.normal-subgroups.20.solution` -/
theorem normal20 :
    (∀ (G : Type*) [Group G] [Finite G] (N : Subgroup G), N.Normal →
      Nat.Coprime (Nat.card N) N.index →
      (∀ K : Subgroup G, Nat.card K = Nat.card N → K = N) ∧
      (∀ φ : G ≃* G, N.map φ.toMonoidHom = N)) ∧
    (Nat.card V4 = 4 ∧ V4.index = 3 ∧ ∀ K : Subgroup A4, Nat.card K = 4 → K = V4) := by
  have i3 : V4.index = 3 := by
    have := V4.card_mul_index
    rw [card_V4, card_A4] at this
    omega
  refine ⟨fun G _ _ N hN h => ?_, card_V4, i3, fun K hK => ?_⟩
  · refine ⟨fun K hK => coprime_unique N h K hK, fun φ => ?_⟩
    exact coprime_unique N h _ (Subgroup.card_map_of_injective φ.injective)
  · refine coprime_unique V4 ?_ K (hK.trans card_V4.symm)
    rw [card_V4, i3]; decide

def W : Subgroup (Perm (Fin 4)) where
  carrier := {x | x ∈ ({1, swap 0 1 * swap 2 3, swap 0 2 * swap 1 3, swap 0 3 * swap 1 2} :
    Finset (Perm (Fin 4)))}
  one_mem' := by simp
  mul_mem' := by
    intro a b ha hb
    have h : ∀ a ∈ ({1, swap 0 1 * swap 2 3, swap 0 2 * swap 1 3, swap 0 3 * swap 1 2} :
        Finset (Perm (Fin 4))), ∀ b ∈ ({1, swap 0 1 * swap 2 3, swap 0 2 * swap 1 3,
        swap 0 3 * swap 1 2} : Finset (Perm (Fin 4))), a * b ∈
        ({1, swap 0 1 * swap 2 3, swap 0 2 * swap 1 3, swap 0 3 * swap 1 2} :
        Finset (Perm (Fin 4))) := by decide
    exact h a ha b hb
  inv_mem' := by
    intro a ha
    have h : ∀ a ∈ ({1, swap 0 1 * swap 2 3, swap 0 2 * swap 1 3, swap 0 3 * swap 1 2} :
        Finset (Perm (Fin 4))), a⁻¹ ∈
        ({1, swap 0 1 * swap 2 3, swap 0 2 * swap 1 3, swap 0 3 * swap 1 2} :
        Finset (Perm (Fin 4))) := by decide
    exact h a ha

instance : W.Normal := by
  constructor
  intro x hx g
  have h : ∀ x ∈ ({1, swap 0 1 * swap 2 3, swap 0 2 * swap 1 3, swap 0 3 * swap 1 2} :
      Finset (Perm (Fin 4))), ∀ g : Perm (Fin 4), g * x * g⁻¹ ∈
      ({1, swap 0 1 * swap 2 3, swap 0 2 * swap 1 3, swap 0 3 * swap 1 2} :
      Finset (Perm (Fin 4))) := by decide
  exact h x hx g

/-- `x.grp.cosets.normal-subgroups.21.solution` -/
theorem normal21 :
    (∀ (G : Type*) [Group G] (H : Subgroup G), (∀ a b : G, a * b ∈ H → b * a ∈ H) → H.Normal) ∧
    (∃ H K : Subgroup (Perm (Fin 4)), H.Normal ∧ K ≤ H ∧ ¬ K.Normal ∧ (K.subgroupOf H).Normal ∧
      (∀ a ∈ H, ∀ b ∈ H, a * b = b * a) ∧
      (H : Set (Perm (Fin 4))) = {1, swap 0 1 * swap 2 3, swap 0 2 * swap 1 3, swap 0 3 * swap 1 2} ∧
      (K : Set (Perm (Fin 4))) = {1, swap 0 1 * swap 2 3}) ∧
    (∀ (G : Type*) [Group G] (H K : Subgroup G), H.Normal → ((H ⊓ K).subgroupOf K).Normal) := by
  refine ⟨fun G _ H h => ⟨fun x hx g => ?_⟩, ?_, fun G _ H K hH => ?_⟩
  · have := h (x * g⁻¹) g (by simpa using hx)
    simpa [mul_assoc] using this
  · have comm : ∀ a ∈ W, ∀ b ∈ W, a * b = b * a := by
      intro a ha b hb
      have h : ∀ a ∈ ({1, swap 0 1 * swap 2 3, swap 0 2 * swap 1 3, swap 0 3 * swap 1 2} :
          Finset (Perm (Fin 4))), ∀ b ∈ ({1, swap 0 1 * swap 2 3, swap 0 2 * swap 1 3,
          swap 0 3 * swap 1 2} : Finset (Perm (Fin 4))), a * b = b * a := by decide
      exact h a ha b hb
    have inv : (swap (0 : Fin 4) 1 * swap 2 3) * (swap 0 1 * swap 2 3) = 1 := by decide
    let K : Subgroup (Perm (Fin 4)) :=
      { carrier := {1, swap 0 1 * swap 2 3}
        one_mem' := Or.inl rfl
        mul_mem' := by
          rintro a b (rfl | rfl) (rfl | rfl)
          · left; simp
          · right; simp
          · right; simp
          · left; exact inv
        inv_mem' := by
          rintro a (rfl | rfl)
          · left; simp
          · right; exact inv_eq_of_mul_eq_one_right inv }
    have KW : K ≤ W := by
      rintro x (rfl | rfl)
      · exact W.one_mem
      · show _ ∈ ({1, swap 0 1 * swap 2 3, swap 0 2 * swap 1 3, swap 0 3 * swap 1 2} :
          Finset (Perm (Fin 4)))
        simp
    refine ⟨W, K, inferInstance, KW, ?_, ?_, comm, ?_, rfl⟩
    · intro hK
      have h1 := hK.conj_mem (swap 0 1 * swap 2 3) (Or.inr rfl) (swap 0 2)
      have h2 : swap (0 : Fin 4) 2 * (swap 0 1 * swap 2 3) * (swap 0 2)⁻¹ ≠ 1 ∧
          swap (0 : Fin 4) 2 * (swap 0 1 * swap 2 3) * (swap 0 2)⁻¹ ≠ swap 0 1 * swap 2 3 := by
        decide
      rcases h1 with h | h
      · exact h2.1 h
      · exact h2.2 h
    · constructor
      intro x hx g
      have e : g * x * g⁻¹ = x := by
        apply Subtype.ext
        show (g : Perm (Fin 4)) * x * (g : Perm (Fin 4))⁻¹ = x
        rw [comm _ g.2 _ x.2, mul_inv_cancel_right]
      rw [e]; exact hx
    · ext x
      show x ∈ ({1, swap 0 1 * swap 2 3, swap 0 2 * swap 1 3, swap 0 3 * swap 1 2} :
          Finset (Perm (Fin 4))) ↔ _
      simp
  · rw [Subgroup.inf_subgroupOf_right]
    infer_instance

/-! ## Poincaré -/

lemma prod_univ_iff {G : Type*} [Group G] (H K : Subgroup G) (hK : K.index ≠ 0) :
    K.relIndex H = K.index ↔ (H : Set G) * (K : Set G) = Set.univ := by
  have : Finite (G ⧸ K) := Nat.finite_of_card_ne_zero hK
  let f : H ⧸ K.subgroupOf H → G ⧸ K :=
    Quotient.map' (fun h : H => (h : G)) (fun a b hab => by
      rw [QuotientGroup.leftRel_apply] at hab ⊢
      exact hab)
  have inj : Function.Injective f := by
    intro a b
    induction a using Quotient.inductionOn'
    induction b using Quotient.inductionOn'
    intro h
    apply Quotient.sound'
    rw [QuotientGroup.leftRel_apply]
    have := Quotient.exact' h
    rw [QuotientGroup.leftRel_apply] at this
    exact this
  have surj : Function.Surjective f ↔ (H : Set G) * (K : Set G) = Set.univ := by
    constructor
    · intro s
      rw [Set.eq_univ_iff_forall]
      intro g
      obtain ⟨a, ha⟩ := s (QuotientGroup.mk g)
      induction a using Quotient.inductionOn' with
      | h a =>
        have h' : (QuotientGroup.mk (a : G) : G ⧸ K) = QuotientGroup.mk g := ha
        rw [QuotientGroup.eq] at h'
        exact ⟨a, a.2, _, h', by simp⟩
    · intro e q
      induction q using Quotient.inductionOn' with
      | h g =>
        have : g ∈ (H : Set G) * (K : Set G) := e ▸ Set.mem_univ g
        obtain ⟨h, hh, k, hk, rfl⟩ := this
        refine ⟨QuotientGroup.mk ⟨h, hh⟩, ?_⟩
        show (QuotientGroup.mk h : G ⧸ K) = QuotientGroup.mk (h * k)
        rw [QuotientGroup.eq]
        simpa using hk
  rw [← surj]
  show Nat.card (H ⧸ K.subgroupOf H) = Nat.card (G ⧸ K) ↔ _
  constructor
  · intro h
    exact ((Nat.bijective_iff_injective_and_card f).mpr ⟨inj, h⟩).2
  · intro s
    exact Nat.card_eq_of_bijective f ⟨inj, s⟩

lemma tower {G : Type*} [Group G] (H K : Subgroup G) :
    K.relIndex H * H.index = (H ⊓ K).index := by
  rw [← Subgroup.inf_relIndex_left, Subgroup.relIndex_mul_index inf_le_left]

lemma eq_iff {G : Type*} [Group G] (H K : Subgroup G) (hH : H.index ≠ 0) (hK : K.index ≠ 0) :
    (H ⊓ K).index = H.index * K.index ↔ (H : Set G) * (K : Set G) = Set.univ := by
  rw [← prod_univ_iff H K hK, ← tower, mul_comm H.index]
  exact ⟨fun h => Nat.eq_of_mul_eq_mul_right (Nat.pos_of_ne_zero hH) h, fun h => by rw [h]⟩

set_option maxRecDepth 20000 in
def dset (d : ℕ) : Finset (DihedralGroup 15) :=
  (Finset.range 15).image (fun k => DihedralGroup.r 1 ^ (d * k)) ∪
  (Finset.range 15).image (fun k => DihedralGroup.sr 0 * DihedralGroup.r 1 ^ (d * k))

lemma dclos (d : ℕ) (h1 : ∀ a ∈ dset d, ∀ b ∈ dset d, a * b ∈ dset d)
    (h2 : ∀ a ∈ dset d, a⁻¹ ∈ dset d) (h0 : (1 : DihedralGroup 15) ∈ dset d)
    (hr : DihedralGroup.r (d : ZMod 15) ∈ dset d) (hs : DihedralGroup.sr 0 ∈ dset d) :
    (Subgroup.closure {DihedralGroup.r (d : ZMod 15), DihedralGroup.sr 0} :
      Set (DihedralGroup 15)) = (dset d : Set (DihedralGroup 15)) := by
  apply Set.Subset.antisymm
  · have : Subgroup.closure {DihedralGroup.r (d : ZMod 15), DihedralGroup.sr 0} ≤
        { carrier := (dset d : Set (DihedralGroup 15))
          one_mem' := h0
          mul_mem' := fun ha hb => h1 _ ha _ hb
          inv_mem' := fun ha => h2 _ ha } := by
      rw [Subgroup.closure_le]
      rintro x (rfl | rfl)
      · exact hr
      · exact hs
    exact this
  · intro x hx
    have hm : ∀ k : ℕ, DihedralGroup.r 1 ^ (d * k) ∈
        Subgroup.closure {DihedralGroup.r (d : ZMod 15), DihedralGroup.sr 0} := by
      intro k
      rw [pow_mul, DihedralGroup.r_one_pow]
      exact pow_mem (Subgroup.subset_closure (Or.inl rfl)) _
    simp only [dset, Finset.coe_union, Finset.coe_image, Set.mem_union, Set.mem_image] at hx
    rcases hx with ⟨k, -, rfl⟩ | ⟨k, -, rfl⟩
    · exact hm k
    · exact mul_mem (Subgroup.subset_closure (Or.inr rfl)) (hm k)

set_option maxRecDepth 20000 in
/-- `x.grp.cosets.poincare.01.solution` -/
theorem poincare01 :
    ((AddSubgroup.zmultiples (6 : ℤ)).index = 6 ∧ (AddSubgroup.zmultiples (10 : ℤ)).index = 10 ∧
      (AddSubgroup.zmultiples (35 : ℤ)).index = 35 ∧
      (AddSubgroup.zmultiples (6 : ℤ) ⊓ AddSubgroup.zmultiples 10).index = 30 ∧ 30 < 6 * 10 ∧
      AddSubgroup.zmultiples (6 : ℤ) ⊔ AddSubgroup.zmultiples 10 = AddSubgroup.zmultiples 2 ∧
      AddSubgroup.zmultiples (2 : ℤ) ≠ ⊤ ∧
      (AddSubgroup.zmultiples (6 : ℤ) ⊓ AddSubgroup.zmultiples 35).index = 210 ∧ 210 = 6 * 35 ∧
      AddSubgroup.zmultiples (6 : ℤ) ⊔ AddSubgroup.zmultiples 35 = ⊤) ∧
    (∀ (G : Type*) [Group G] (H K : Subgroup G), Nat.card G = 30 → Nat.card H = 10 →
      Nat.card K = 6 → H.index = 3 ∧ K.index = 5 ∧ (H ⊓ K).index = 15 ∧
      Nat.card (H ⊓ K : Subgroup G) = 2 ∧ (H : Set G) * (K : Set G) = Set.univ ∧
      ((H : Set G) * (K : Set G)).ncard = 30) ∧
    (let r : DihedralGroup 15 := DihedralGroup.r 1;
     let s : DihedralGroup 15 := DihedralGroup.sr 0;
     let H := Subgroup.closure {r ^ 3, s};
     let K := Subgroup.closure {r ^ 5, s};
     Nat.card (DihedralGroup 15) = 30 ∧ orderOf r = 15 ∧ Nat.card H = 10 ∧ Nat.card K = 6 ∧
     ((H ⊓ K : Subgroup (DihedralGroup 15)) : Set (DihedralGroup 15)) = {1, s}) := by
  have mem : ∀ a x : ℤ, x ∈ AddSubgroup.zmultiples a ↔ a ∣ x := fun a x => Int.mem_zmultiples_iff
  have inf : ∀ a b c : ℤ, (∀ x, a ∣ x ∧ b ∣ x ↔ c ∣ x) →
      AddSubgroup.zmultiples a ⊓ AddSubgroup.zmultiples b = AddSubgroup.zmultiples c := by
    intro a b c h
    ext x
    rw [AddSubgroup.mem_inf, mem, mem, mem]
    exact h x
  have sup : ∀ a b c u v : ℤ, c ∣ a → c ∣ b → a * u + b * v = c →
      AddSubgroup.zmultiples a ⊔ AddSubgroup.zmultiples b = AddSubgroup.zmultiples c := by
    intro a b c u v ha hb e
    apply le_antisymm
    · apply sup_le <;> rw [AddSubgroup.zmultiples_le, mem] <;> assumption
    · rw [AddSubgroup.zmultiples_le, AddSubgroup.mem_sup]
      refine ⟨a * u, ?_, b * v, ?_, e⟩
      · rw [mem]; exact dvd_mul_right _ _
      · rw [mem]; exact dvd_mul_right _ _
  refine ⟨?_, ?_, ?_⟩
  · refine ⟨by simp [Int.index_zmultiples], by simp [Int.index_zmultiples],
      by simp [Int.index_zmultiples], ?_, by norm_num, sup 6 10 2 2 (-1) (by norm_num) (by norm_num)
      (by norm_num), ?_, ?_, by norm_num, ?_⟩
    · rw [inf 6 10 30 (fun x => by omega)]; simp [Int.index_zmultiples]
    · intro h
      have : (1 : ℤ) ∈ AddSubgroup.zmultiples (2 : ℤ) := h ▸ AddSubgroup.mem_top _
      rw [mem] at this
      omega
    · rw [inf 6 35 210 (fun x => by omega)]; simp [Int.index_zmultiples]
    · rw [sup 6 35 1 6 (-1) (by norm_num) (by norm_num) (by norm_num), AddSubgroup.eq_top_iff']
      intro x; rw [mem]; exact one_dvd _
  · intro G _ H K hG hH hK
    have : Finite G := Nat.finite_of_card_ne_zero (by omega)
    have iH : H.index = 3 := by
      have := H.card_mul_index
      rw [hH, hG] at this; omega
    have iK : K.index = 5 := by
      have := K.card_mul_index
      rw [hK, hG] at this; omega
    have d1 : 3 ∣ (H ⊓ K).index := iH ▸ Subgroup.index_dvd_of_le inf_le_left
    have d2 : 5 ∣ (H ⊓ K).index := iK ▸ Subgroup.index_dvd_of_le inf_le_right
    have le : (H ⊓ K).index ≤ 15 := by
      have := Subgroup.index_inf_le (H := H) (K := K)
      rw [iH, iK] at this; exact this
    have ne : (H ⊓ K).index ≠ 0 := Subgroup.index_ne_zero_of_finite
    have i15 : (H ⊓ K).index = 15 := by omega
    have u : (H : Set G) * (K : Set G) = Set.univ :=
      (eq_iff H K (by omega) (by omega)).mp (by rw [i15, iH, iK])
    refine ⟨iH, iK, i15, ?_, u, ?_⟩
    · have := (H ⊓ K).card_mul_index
      rw [i15, hG] at this; omega
    · rw [u, Set.ncard_univ, hG]
  · intro r s H K
    have e3 : r ^ 3 = DihedralGroup.r ((3 : ℕ) : ZMod 15) := DihedralGroup.r_one_pow 3
    have e5 : r ^ 5 = DihedralGroup.r ((5 : ℕ) : ZMod 15) := DihedralGroup.r_one_pow 5
    have hH : (H : Set (DihedralGroup 15)) = (dset 3 : Set (DihedralGroup 15)) := by
      simp only [H, e3, s]
      exact dclos 3 (by decide) (by decide) (by decide) (by decide) (by decide)
    have hK : (K : Set (DihedralGroup 15)) = (dset 5 : Set (DihedralGroup 15)) := by
      simp only [K, e5, s]
      exact dclos 5 (by decide) (by decide) (by decide) (by decide) (by decide)
    refine ⟨?_, DihedralGroup.orderOf_r_one, ?_, ?_, ?_⟩
    · rw [DihedralGroup.nat_card]
    · show Nat.card (H : Set (DihedralGroup 15)) = 10
      rw [hH, Nat.card_coe_set_eq, Set.ncard_coe_finset]; decide
    · show Nat.card (K : Set (DihedralGroup 15)) = 6
      rw [hK, Nat.card_coe_set_eq, Set.ncard_coe_finset]; decide
    · rw [Subgroup.coe_inf, hH, hK, ← Finset.coe_inter]
      have : dset 3 ∩ dset 5 = {1, DihedralGroup.sr 0} := by decide
      rw [this]
      simp [s]

/-- `x.grp.cosets.poincare.06.solution` -/
theorem poincare06 :
    (∀ (G : Type*) [Group G] (H K : Subgroup G) (m n : ℕ), H.index = m → K.index = n →
      m ≠ 0 → n ≠ 0 → Nat.Coprime m n →
      ((H ⊓ K).index ≠ 0 ∧ (H ⊓ K).index = m * K.relIndex H ∧ m ∣ (H ⊓ K).index) ∧
      n ∣ (H ⊓ K).index ∧ m * n ∣ (H ⊓ K).index ∧
      (H ⊓ K).index ≤ m * n ∧ (H ⊓ K).index = m * n ∧
      (H : Set G) * (K : Set G) = Set.univ) ∧
    (∃ D : Subgroup (Perm (Fin 4)), Nat.card D = 8 ∧ Nat.card (alternatingGroup (Fin 4)) = 12 ∧
      D.index = 3 ∧ (alternatingGroup (Fin 4)).index = 2 ∧
      ((D ⊓ alternatingGroup (Fin 4) : Subgroup (Perm (Fin 4))) : Set (Perm (Fin 4)))
        = (W : Set (Perm (Fin 4))) ∧ D ⊓ alternatingGroup (Fin 4) ≠ ⊥) ∧
    (∀ (G : Type*) [Group G] [Finite G] (H K : Subgroup G), Nat.Coprime H.index K.index →
      H.index ∣ Nat.card G ∧ K.index ∣ Nat.card G ∧ H.index * K.index ∣ Nat.card G) := by
  refine ⟨?_, ?_, ?_⟩
  · intro G _ H K m n hm hn m0 n0 cop
    subst hm hn
    have ne : (H ⊓ K).index ≠ 0 := Subgroup.index_inf_ne_zero m0 n0
    have d1 : H.index ∣ (H ⊓ K).index := Subgroup.index_dvd_of_le inf_le_left
    have d2 : K.index ∣ (H ⊓ K).index := Subgroup.index_dvd_of_le inf_le_right
    have d := cop.mul_dvd_of_dvd_of_dvd d1 d2
    have le := Subgroup.index_inf_le (H := H) (K := K)
    have e : (H ⊓ K).index = H.index * K.index :=
      le_antisymm le (Nat.le_of_dvd (Nat.pos_of_ne_zero ne) d)
    refine ⟨⟨ne, ?_, d1⟩, d2, d, le, e, (eq_iff H K m0 n0).mp e⟩
    rw [mul_comm, tower]
  · let D : Subgroup (Perm (Fin 4)) := Subgroup.closure {swap 0 1 * swap 2 3, swap 0 2 * swap 1 3, swap 0 1}
    let S : Finset (Perm (Fin 4)) := {1, swap 0 1 * swap 2 3, swap 0 2 * swap 1 3, swap 0 3 * swap 1 2,
      swap 0 1, swap 2 3, swap 0 1 * (swap 0 2 * swap 1 3), swap 2 3 * (swap 0 2 * swap 1 3)}
    have hmul : ∀ a ∈ S, ∀ b ∈ S, a * b ∈ S := by decide
    have hinv : ∀ a ∈ S, a⁻¹ ∈ S := by decide
    have hD : (D : Set (Perm (Fin 4))) = (S : Set (Perm (Fin 4))) := by
      apply Set.Subset.antisymm
      · have : D ≤
            { carrier := (S : Set (Perm (Fin 4)))
              one_mem' := by simp [S]
              mul_mem' := fun ha hb => hmul _ ha _ hb
              inv_mem' := fun ha => hinv _ ha } := by
          rw [Subgroup.closure_le]
          rintro x (rfl | rfl | rfl) <;> simp [S]
        exact this
      · have g1 : swap (0 : Fin 4) 1 * swap 2 3 ∈ D := Subgroup.subset_closure (Or.inl rfl)
        have g2 : swap (0 : Fin 4) 2 * swap 1 3 ∈ D := Subgroup.subset_closure (Or.inr (Or.inl rfl))
        have g3 : swap (0 : Fin 4) 1 ∈ D := Subgroup.subset_closure (Or.inr (Or.inr rfl))
        have g4 : swap (2 : Fin 4) 3 ∈ D := by
          have : swap (0 : Fin 4) 1 * (swap 0 1 * swap 2 3) = swap 2 3 := by decide
          exact this ▸ mul_mem g3 g1
        have g5 : swap (0 : Fin 4) 3 * swap 1 2 ∈ D := by
          have : (swap 0 1 * swap 2 3) * (swap 0 2 * swap 1 3) = swap (0 : Fin 4) 3 * swap 1 2 := by
            decide
          exact this ▸ mul_mem g1 g2
        intro x hx
        simp only [S, Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
          Set.mem_singleton_iff] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · exact one_mem _
        · exact g1
        · exact g2
        · exact g5
        · exact g3
        · exact g4
        · exact mul_mem g3 g2
        · exact mul_mem g4 g2
    have cD : Nat.card D = 8 := by
      show Nat.card (D : Set (Perm (Fin 4))) = 8
      rw [hD, Nat.card_coe_set_eq, Set.ncard_coe_finset]; decide
    have cP : Nat.card (Perm (Fin 4)) = 24 := by
      rw [Nat.card_eq_fintype_card]; decide
    have inter : ((D ⊓ alternatingGroup (Fin 4) : Subgroup (Perm (Fin 4))) : Set (Perm (Fin 4)))
        = (W : Set (Perm (Fin 4))) := by
      rw [Subgroup.coe_inf, hD]
      have h : ∀ x : Perm (Fin 4), (x ∈ S ∧ sign x = 1) ↔
          x ∈ ({1, swap 0 1 * swap 2 3, swap 0 2 * swap 1 3, swap 0 3 * swap 1 2} :
            Finset (Perm (Fin 4))) := by decide
      ext x
      exact h x
    refine ⟨D, cD, card_A4, ?_, alternatingGroup.index_eq_two, inter, ?_⟩
    · have := D.card_mul_index
      rw [cD, cP] at this; omega
    · intro h
      have : swap (0 : Fin 4) 1 * swap 2 3 ∈ (D ⊓ alternatingGroup (Fin 4)) := by
        rw [← SetLike.mem_coe, inter]
        show _ ∈ ({1, swap 0 1 * swap 2 3, swap 0 2 * swap 1 3, swap 0 3 * swap 1 2} :
          Finset (Perm (Fin 4)))
        simp
      rw [h, Subgroup.mem_bot] at this
      exact absurd this (by decide)
  · intro G _ _ H K cop
    exact ⟨H.index_dvd_card, K.index_dvd_card,
      cop.mul_dvd_of_dvd_of_dvd H.index_dvd_card K.index_dvd_card⟩

/-- `x.grp.cosets.poincare.08.solution` -/
theorem poincare08 {G : Type*} [Group G] (H K : Subgroup G)
    (hHK : (H : Set G) * (K : Set G) = Set.univ) :
    (∀ a b h k : G, h ∈ H → k ∈ K → a⁻¹ * b = h * k →
      a * h ∈ (fun x => a * x) '' (H : Set G) ∧ a * h = b * k⁻¹ ∧
      a * h ∈ (fun x => b * x) '' (K : Set G)) ∧
    (∀ a b : G, ∃ g, g ∈ (fun x => a * x) '' (H : Set G) ∧ g ∈ (fun x => b * x) '' (K : Set G)) ∧
    (K : Set G) * (H : Set G) = Set.univ ∧
    (∀ a k' : G, a * k' ∈ (fun x => a * x) '' (H : Set G) → k' ∈ H) ∧
    (∀ a b : G, ∃ g : G, (QuotientGroup.mk g : G ⧸ H) = QuotientGroup.mk a ∧
      (QuotientGroup.mk g : G ⧸ K) = QuotientGroup.mk b) ∧
    (H.index ≠ 0 → K.index ≠ 0 → (H ⊓ K).index = H.index * K.index) := by
  have line : ∀ a b h k : G, h ∈ H → k ∈ K → a⁻¹ * b = h * k → a * h = b * k⁻¹ := by
    intro a b h k _ _ e
    have : b = a * (h * k) := by rw [← e]; group
    rw [this]; group
  have dec : ∀ x : G, ∃ h ∈ H, ∃ k ∈ K, x = h * k := by
    intro x
    have : x ∈ (H : Set G) * (K : Set G) := hHK ▸ Set.mem_univ x
    obtain ⟨h, hh, k, hk, e⟩ := this
    exact ⟨h, hh, k, hk, e.symm⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro a b h k hh hk e
    exact ⟨⟨h, hh, rfl⟩, line a b h k hh hk e, ⟨k⁻¹, K.inv_mem hk, (line a b h k hh hk e).symm⟩⟩
  · intro a b
    obtain ⟨h, hh, k, hk, e⟩ := dec (a⁻¹ * b)
    exact ⟨a * h, ⟨h, hh, rfl⟩, ⟨k⁻¹, K.inv_mem hk, (line a b h k hh hk e).symm⟩⟩
  · rw [Set.eq_univ_iff_forall]
    intro x
    obtain ⟨h, hh, k, hk, e⟩ := dec x⁻¹
    refine ⟨k⁻¹, K.inv_mem hk, h⁻¹, H.inv_mem hh, ?_⟩
    show k⁻¹ * h⁻¹ = x
    rw [← _root_.mul_inv_rev, ← e, inv_inv]
  · rintro a k' ⟨x, hx, e⟩
    exact (mul_left_cancel e) ▸ hx
  · intro a b
    obtain ⟨h, hh, k, hk, e⟩ := dec (a⁻¹ * b)
    refine ⟨a * h, ?_, ?_⟩
    · rw [QuotientGroup.eq]; simpa using hh
    · rw [line a b h k hh hk e, QuotientGroup.eq]; simpa using hk
  · intro hH hK
    exact (eq_iff H K hH hK).mpr hHK

/-- `x.grp.cosets.poincare.10.solution` -/
theorem poincare10 {G : Type*} [Group G] (H K : Subgroup G) (hH : H.index = 2) (hK : K.index = 2)
    (hne : H ≠ K) :
    ¬ H ≤ K ∧ (H : Set G) * (K : Set G) = Set.univ ∧ (H ⊓ K).index = 4 ∧ (H ⊓ K).Normal ∧
    (∀ g : G, g ^ 2 ∈ H ⊓ K) ∧
    (∀ [(H ⊓ K).Normal], Nat.card (G ⧸ (H ⊓ K)) = 4 ∧ ∀ q : G ⧸ (H ⊓ K), q ^ 2 = 1) := by
  have nle : ¬ H ≤ K := by
    intro h
    have t := Subgroup.relIndex_mul_index h
    rw [hH, hK] at t
    have : H.relIndex K = 1 := by omega
    exact hne (le_antisymm h (Subgroup.relIndex_eq_one.mp this))
  have nH : H.Normal := Subgroup.normal_of_index_eq_two hH
  have nK : K.Normal := Subgroup.normal_of_index_eq_two hK
  have r2 : K.relIndex H = 2 := by
    have h1 : K.relIndex H ≠ 1 := fun h => nle (Subgroup.relIndex_eq_one.mp h)
    have h2 : K.relIndex H ∣ 2 := hK ▸ Subgroup.relIndex_dvd_index_of_normal K H
    rcases (Nat.dvd_prime Nat.prime_two).mp h2 with h | h
    · exact absurd h h1
    · exact h
  have u : (H : Set G) * (K : Set G) = Set.univ :=
    (prod_univ_iff H K (by omega)).mp (by rw [r2, hK])
  have i4 : (H ⊓ K).index = 4 := by
    rw [(eq_iff H K (by omega) (by omega)).mpr u, hH, hK]
  have sq : ∀ g : G, g ^ 2 ∈ H ⊓ K := fun g =>
    ⟨Subgroup.sq_mem_of_index_two hH g, Subgroup.sq_mem_of_index_two hK g⟩
  refine ⟨nle, u, i4, inferInstance, sq, ?_⟩
  intro _
  refine ⟨i4, fun q => ?_⟩
  induction q using QuotientGroup.induction_on with
  | H g =>
    rw [← QuotientGroup.mk_pow, QuotientGroup.eq_one_iff]
    exact sq g

/-- `x.grp.cosets.poincare.11.solution` -/
theorem poincare11 {G : Type*} [Group G] (A B C : Subgroup G) (hA : A.index ≠ 0) (hB : B.index ≠ 0)
    (hC : C.index ≠ 0) :
    (A ⊓ B ⊓ C).index ≠ 0 ∧ (A ⊓ B ⊓ C).index ≤ A.index * B.index * C.index ∧
    ((A ⊓ B ⊓ C).index = A.index * B.index * C.index ↔
      (A : Set G) * (B : Set G) = Set.univ ∧ ((A ⊓ B : Subgroup G) : Set G) * (C : Set G) = Set.univ) := by
  have hD : (A ⊓ B).index ≠ 0 := Subgroup.index_inf_ne_zero hA hB
  have hT : (A ⊓ B ⊓ C).index ≠ 0 := Subgroup.index_inf_ne_zero hD hC
  have le1 : (A ⊓ B).index ≤ A.index * B.index := Subgroup.index_inf_le
  have le2 : C.relIndex (A ⊓ B) ≤ C.index := by
    have h1 := Subgroup.index_inf_le (H := A ⊓ B) (K := C)
    rw [← tower (A ⊓ B) C, mul_comm (A ⊓ B).index] at h1
    exact Nat.le_of_mul_le_mul_right h1 (Nat.pos_of_ne_zero hD)
  have t : (A ⊓ B ⊓ C).index = (A ⊓ B).index * C.relIndex (A ⊓ B) := by
    rw [mul_comm, tower]
  have y0 : C.relIndex (A ⊓ B) ≠ 0 := by
    intro h; rw [h, mul_zero] at t; exact hT t
  refine ⟨hT, ?_, ?_⟩
  · rw [t]; exact Nat.mul_le_mul le1 le2
  · rw [← eq_iff A B hA hB, ← prod_univ_iff (A ⊓ B) C hC, t]
    constructor
    · intro h
      have xpos := Nat.pos_of_ne_zero hD
      have ypos := Nat.pos_of_ne_zero y0
      refine ⟨?_, ?_⟩
      · by_contra c
        have l : (A ⊓ B).index < A.index * B.index := lt_of_le_of_ne le1 c
        have : (A ⊓ B).index * C.relIndex (A ⊓ B) < (A.index * B.index) * C.index :=
          lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right l ypos) (Nat.mul_le_mul_left _ le2)
        omega
      · by_contra c
        have l : C.relIndex (A ⊓ B) < C.index := lt_of_le_of_ne le2 c
        have : (A ⊓ B).index * C.relIndex (A ⊓ B) < (A.index * B.index) * C.index :=
          lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_left l xpos) (Nat.mul_le_mul_right _ le1)
        omega
    · rintro ⟨h1, h2⟩
      rw [h1, h2]

end Arche.Lessons.Sol.L1.B44
