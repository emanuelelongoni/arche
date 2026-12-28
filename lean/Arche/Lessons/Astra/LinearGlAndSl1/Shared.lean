import Mathlib
namespace Arche.Lessons.Astra.LinearGlAndSl1.Shared
open Matrix
variable {n : ℕ} {F : Type*} [Field F]
abbrev M (n : ℕ) (F : Type*) := Matrix (Fin n) (Fin n) F
abbrev GLn (n : ℕ) (F : Type*) [Field F] := Matrix.GeneralLinearGroup (Fin n) F

def V (n : ℕ) (F : Type*) [Field F] (k : ℕ) : Submodule F (Fin n → F) where
  carrier := {x | ∀ i, k ≤ i.val → x i = 0}
  add_mem' := by intro x y hx hy i hi; simp [hx i hi,hy i hi]
  zero_mem' := by intro i _; rfl
  smul_mem' := by intro c x hx i hi; simp [hx i hi]

lemma basis_mem (j : Fin n) : Pi.single j (1 : F) ∈ V n F (j.val+1) := by
  intro i hi
  exact Pi.single_eq_of_ne (show i ≠ j by omega) _

lemma span (k : ℕ) :
    V n F k = Submodule.span F {v | ∃ i : Fin n, i.val < k ∧ v = Pi.single i 1} := by
  apply le_antisymm
  · intro x hx
    nth_rw 1 [← Finset.univ_sum_single x]
    apply Submodule.sum_mem
    intro i _
    by_cases h : i.val < k
    · have eq : Pi.single i (x i) = x i • (Pi.single i (1 : F) : Fin n → F) := by
        ext j; simp [Pi.single_apply, mul_ite]
      rw [eq]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i,h,rfl⟩)
    · simp [hx i (le_of_not_gt h)]
  · apply Submodule.span_le.mpr
    rintro _ ⟨j,hj,rfl⟩ i hi
    exact Pi.single_eq_of_ne (show i ≠ j by omega) _

def Upper (A : M n F) := ∀ i j, j < i → A i j = 0
def Uni (A : M n F) := Upper A ∧ ∀ i, A i i = 1

lemma upper (A : M n F) : Upper A ↔
    ∀ k : ℕ, ∀ v ∈ V n F k, A *ᵥ v ∈ V n F k := by
  constructor
  · intro h k v hv i hi
    rw [mulVec, dotProduct]
    apply Finset.sum_eq_zero
    intro j _
    by_cases l : j < i
    · exact mul_eq_zero_of_left (h i j l) _
    · exact mul_eq_zero_of_right _ (hv j (by omega))
  · intro h i j hj
    have e := h _ _ (basis_mem j) i (by omega)
    simpa [mulVec_single_one] using e

lemma uni (A : M n F) : Uni A ↔
    ∀ k : ℕ, ∀ v ∈ V n F (k+1), A *ᵥ v - v ∈ V n F k := by
  constructor
  · intro h k v hv i hi
    change (A *ᵥ v) i - v i = 0
    rw [sub_eq_zero, mulVec, dotProduct, Finset.sum_eq_single i]
    · simp [h.2 i]
    · intro j _ hj
      by_cases l : j < i
      · exact mul_eq_zero_of_left (h.1 i j l) _
      · exact mul_eq_zero_of_right _ (hv j (by omega))
    · simp
  · intro h
    constructor
    · intro i j hj
      have e := h _ _ (basis_mem j) i (by omega)
      simpa [mulVec_single_one, Pi.single_eq_of_ne (ne_of_gt hj)] using e
    · intro i
      have e := h _ _ (basis_mem i) i le_rfl
      simpa [mulVec_single_one, sub_eq_zero] using e

lemma mul (g h : GLn n F) (a : Upper g.val) (b : Upper h.val) :
    Upper (g*h).val := by
  apply (upper _).mpr
  intro k v hv
  rw [Units.val_mul, ← mulVec_mulVec]
  exact (upper _).mp a _ _ ((upper _).mp b _ _ hv)

lemma inv (g : GLn n F) (a : Upper g.val) : Upper (g⁻¹).val := by
  apply (upper _).mpr
  intro k v hv
  let f := g.val.mulVecLin.restrict (p := V n F k) (q := V n F k) ((upper _).mp a k)
  have inj : Function.Injective f := fun _ _ he =>
    Subtype.ext (mulVec_injective_of_isUnit g.isUnit (congrArg Subtype.val he))
  obtain ⟨w, hw⟩ := LinearMap.surjective_of_injective inj ⟨v,hv⟩
  have e : g.val *ᵥ w.val = v := congrArg Subtype.val hw
  rw [← e, mulVec_mulVec, Units.inv_mul, one_mulVec]
  exact w.property

def B (n : ℕ) (F : Type*) [Field F] : Subgroup (GLn n F) where
  carrier := {g | Upper g.val}
  one_mem' := fun _ _ h => Matrix.one_apply_ne (ne_of_gt h)
  mul_mem' := mul _ _
  inv_mem' := inv _

def L (n : ℕ) (F : Type*) [Field F] : Subgroup (GLn n F) where
  carrier := {g | Upper g.valᵀ}
  one_mem' := by change Upper (1 : M n F)ᵀ; rw [transpose_one]; exact (B n F).one_mem
  mul_mem' := by
    intro a b ha hb
    change Upper (a.val * b.val)ᵀ
    rw [transpose_mul]
    exact mul (GeneralLinearGroup.transposeMulEquiv _ b).unop
      (GeneralLinearGroup.transposeMulEquiv _ a).unop hb ha
  inv_mem' := by
    intro a ha
    exact inv (GeneralLinearGroup.transposeMulEquiv _ a).unop ha

def U (n : ℕ) (F : Type*) [Field F] : Subgroup (GLn n F) where
  carrier := {g | Uni g.val}
  one_mem' := ⟨(B n F).one_mem, fun i => Matrix.one_apply_eq _⟩
  mul_mem' := by
    intro a b ha hb
    apply (uni _).mpr
    intro k v hv
    have m := (upper _).mp ha.1 k _ ((uni _).mp hb k v hv)
    rw [mulVec_sub] at m
    rw [Units.val_mul, ← mulVec_mulVec]
    simpa using (V n F k).add_mem m ((uni _).mp ha k v hv)
  inv_mem' := by
    intro a ha
    apply (uni _).mpr
    intro k v hv
    have m := (upper _).mp (inv a ha.1) k _ ((uni _).mp ha k v hv)
    rw [mulVec_sub, mulVec_mulVec, Units.inv_mul, one_mulVec] at m
    simpa using (V n F k).neg_mem m

noncomputable def T (n : ℕ) (F : Type*) [Field F] : Subgroup (GLn n F) :=
  GeneralLinearGroup.diagonal.range

lemma diag_iff (g : GLn n F) : g ∈ T n F ↔ ∀ i j, i ≠ j → g.val i j = 0 := by
  constructor
  · rintro ⟨t,rfl⟩ i j ne
    rw [GeneralLinearGroup.coe_diagonal_apply_apply,ite_eq_right ne]
  · intro h
    have d := GeneralLinearGroup.det_ne_zero g
    rw [det_of_isUpperTriangular (show Upper g.val from fun i j l => h i j (ne_of_gt l))] at d
    refine ⟨fun i => Units.mk0 _ (Finset.prod_ne_zero_iff.mp d i (Finset.mem_univ _)),
      Units.ext (Matrix.ext ?_)⟩
    intro i j
    rw [GeneralLinearGroup.coe_diagonal_apply_apply]
    split
    · subst j; rfl
    · exact (h i j ‹i ≠ j›).symm

theorem certificate (n : ℕ) (F : Type*) [Field F] :
    (∀ g : GLn n F, (g ∈ B n F ↔ Upper g.val) ∧
      (g ∈ L n F ↔ ∀ i j, i < j → g.val i j = 0) ∧ (g ∈ U n F ↔ Uni g.val) ∧
      (g ∈ T n F ↔ ∀ i j, i ≠ j → g.val i j = 0)) ∧
    U n F ≤ B n F ∧ T n F = B n F ⊓ L n F ∧
    (∀ k, V n F k = Submodule.span F {v | ∃ i : Fin n, i.val < k ∧ v = Pi.single i 1}) ∧
    ∀ A : M n F, (Upper A ↔ ∀ k, ∀ v ∈ V n F k, A *ᵥ v ∈ V n F k) ∧
      (Uni A ↔ ∀ k, ∀ v ∈ V n F (k+1), (A - 1) *ᵥ v ∈ V n F k) := by
  refine ⟨?_,fun _ h => h.1,?_,span,fun A => ⟨upper A,by simpa [sub_mulVec] using uni A⟩⟩
  · intro g
    exact ⟨Iff.rfl,⟨fun h i j l => h j i l,fun h i j l => h j i l⟩,Iff.rfl,diag_iff g⟩
  ext g
  rw [diag_iff]
  constructor
  · exact fun h => ⟨fun i j l => h i j (ne_of_gt l),fun i j l => h j i (ne_of_lt l)⟩
  · intro h i j ne
    rcases lt_or_gt_of_ne ne with l|l
    · exact h.2 j i l
    · exact h.1 i j l

end Arche.Lessons.Astra.LinearGlAndSl1.Shared
