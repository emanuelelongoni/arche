import Arche.Lessons.LieAlgebras.Sl2

/-! Representations of sl₂(ℂ): three operators with the three relations are the same thing
as a Lie module over the algebra of 2 by 2 matrices of trace 0. The ladder V_m of
`LieAlgebras/Sl2.lean` becomes a Lie module. -/
namespace Arche.Lessons.LieRepresentations.Sl2Model
open LieAlgebras.Sl2
attribute [local instance 100] LieRing.ofAssociativeRing

abbrev L := LieAlgebra.SpecialLinear.sl (Fin 2) ℂ

def h : L := ⟨!![1,0;0,-1], by simp [LieAlgebra.SpecialLinear.sl, Matrix.trace, Fin.sum_univ_two]⟩
def e : L := ⟨!![0,1;0,0], by simp [LieAlgebra.SpecialLinear.sl, Matrix.trace, Fin.sum_univ_two]⟩
def f : L := ⟨!![0,0;1,0], by simp [LieAlgebra.SpecialLinear.sl, Matrix.trace, Fin.sum_univ_two]⟩

lemma lower (x : L) : x.val 1 1 = -x.val 0 0 := by
  have t : Matrix.trace x.val = 0 := x.property
  rw [Matrix.trace_fin_two] at t
  linear_combination t

lemma expand (x : L) : x = x.val 0 0 • h + x.val 0 1 • e + x.val 1 0 • f := by
  apply Subtype.ext
  ext i j
  fin_cases i <;> fin_cases j <;> simp [h,e,f,lower]

lemma he : ⁅h,e⁆ = (2:ℂ) • e := by
  apply Subtype.ext
  rw [LieAlgebra.SpecialLinear.sl_bracket]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [h,e]; norm_num

lemma hf : ⁅h,f⁆ = (-2:ℂ) • f := by
  apply Subtype.ext
  rw [LieAlgebra.SpecialLinear.sl_bracket]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [h,f]; norm_num

lemma ef : ⁅e,f⁆ = h := by
  apply Subtype.ext
  rw [LieAlgebra.SpecialLinear.sl_bracket]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [h,e,f]

section Modules
variable {V : Type*} [AddCommGroup V] [Module ℂ V]

/-- Three operators with the relations of h, e, f define a representation. -/
def act (H E F : Module.End ℂ V)
    (rhe : ∀ x, H (E x) = E (H x) + (2:ℂ) • E x)
    (rhf : ∀ x, H (F x) = F (H x) + (-2:ℂ) • F x)
    (ref : ∀ x, E (F x) = F (E x) + H x) : L →ₗ⁅ℂ⁆ Module.End ℂ V where
  toFun x := x.val 0 0 • H + x.val 0 1 • E + x.val 1 0 • F
  map_add' x y := by simp; module
  map_smul' c x := by simp; module
  map_lie' {x y} := by
    ext v
    simp only [LieAlgebra.SpecialLinear.sl_bracket, Matrix.sub_apply, Matrix.mul_apply,
      Fin.sum_univ_two, lower, LinearMap.add_apply, LinearMap.smul_apply,
      LieRing.of_associative_ring_bracket, LinearMap.sub_apply, mul_apply_eq_comp, map_add,
      map_smul, rhe, rhf, ref]
    module

lemma act_h (H E F : Module.End ℂ V) (a b c) : act H E F a b c h = H := by
  ext x; simp [act,h]
lemma act_e (H E F : Module.End ℂ V) (a b c) : act H E F a b c e = E := by
  ext x; simp [act,e]
lemma act_f (H E F : Module.End ℂ V) (a b c) : act H E F a b c f = F := by
  ext x; simp [act,f]

variable [LieRingModule L V] [LieModule ℂ L V]

lemma relHE (x : V) : ⁅h,⁅e,x⁆⁆ = ⁅e,⁅h,x⁆⁆ + (2:ℂ) • ⁅e,x⁆ := by
  rw [leibniz_lie,he,smul_lie,add_comm]
lemma relHF (x : V) : ⁅h,⁅f,x⁆⁆ = ⁅f,⁅h,x⁆⁆ + (-2:ℂ) • ⁅f,x⁆ := by
  rw [leibniz_lie,hf,smul_lie,add_comm]
omit [Module ℂ V] [LieModule ℂ L V] in
lemma relEF (x : V) : ⁅e,⁅f,x⁆⁆ = ⁅f,⁅e,x⁆⁆ + ⁅h,x⁆ := by
  rw [leibniz_lie,ef,add_comm]

lemma lie_expand (x : L) (v : V) :
    ⁅x,v⁆ = x.val 0 0 • ⁅h,v⁆ + x.val 0 1 • ⁅e,v⁆ + x.val 1 0 • ⁅f,v⁆ := by
  conv_lhs => rw [expand x]
  simp only [add_lie,smul_lie]

/-- A subspace that h, e, f map into itself is invariant. -/
def ofStable (S : Submodule ℂ V) (sh : ∀ x ∈ S, ⁅h,x⁆ ∈ S) (se : ∀ x ∈ S, ⁅e,x⁆ ∈ S)
    (sf : ∀ x ∈ S, ⁅f,x⁆ ∈ S) : LieSubmodule ℂ L V :=
  { S with
    lie_mem := by
      intro x v hv
      change ⁅x,v⁆ ∈ S
      rw [lie_expand]
      exact S.add_mem (S.add_mem (S.smul_mem _ (sh v hv)) (S.smul_mem _ (se v hv)))
        (S.smul_mem _ (sf v hv)) }

variable {W : Type*} [AddCommGroup W] [Module ℂ W] [LieRingModule L W] [LieModule ℂ L W]

/-- A linear map that commutes with h, e, f commutes with the whole algebra. -/
def homOf (T : V →ₗ[ℂ] W) (sh : ∀ x, T ⁅h,x⁆ = ⁅h,T x⁆) (se : ∀ x, T ⁅e,x⁆ = ⁅e,T x⁆)
    (sf : ∀ x, T ⁅f,x⁆ = ⁅f,T x⁆) : V →ₗ⁅ℂ,L⁆ W :=
  { T with
    map_lie' := by
      intro x v
      change T ⁅x,v⁆ = ⁅x,T v⁆
      rw [lie_expand,lie_expand x (T v)]
      simp only [map_add,map_smul,sh,se,sf] }

@[simp] lemma homOf_apply (T : V →ₗ[ℂ] W) (sh se sf) (x : V) : homOf T sh se sf x = T x := rfl
end Modules

noncomputable section
/-- The ladder V_m of the dimension m+1 as a Lie module. -/
abbrev Lad (m : ℕ) := Space m
def ladAct (m : ℕ) : L →ₗ⁅ℂ⁆ Module.End ℂ (Lad m) :=
  act (wt m) (up m) (down m) (fun x => (relations m x).1) (fun x => (relations m x).2.1)
    (fun x => (relations m x).2.2)
/- The low priority leaves ℂ² = `Fin 2 → ℂ` its own action by matrices on vectors. -/
instance (priority := 50) (m : ℕ) : LieRingModule L (Lad m) := LieRingModule.compLieHom _ (ladAct m)
instance (priority := 50) (m : ℕ) : LieModule ℂ L (Lad m) := LieModule.compLieHom _ (ladAct m)

variable (m : ℕ)
lemma lad_h (x : Lad m) : ⁅h,x⁆ = wt m x := by
  change ladAct m h x = _
  rw [ladAct,act_h]
lemma lad_e (x : Lad m) : ⁅e,x⁆ = up m x := by
  change ladAct m e x = _
  rw [ladAct,act_e]
lemma lad_f (x : Lad m) : ⁅f,x⁆ = down m x := by
  change ladAct m f x = _
  rw [ladAct,act_f]

/-- The basis v_0, …, v_m of V_m. -/
def ladBasis : Module.Basis (Fin (m+1)) ℂ (Lad m) := Pi.basisFun ℂ (Fin (m+1))
lemma ladBasis_eq (i) : ladBasis m i = unitVec m i := Pi.basisFun_apply _ _ _

lemma lad_finrank : Module.finrank ℂ (Lad m) = m+1 := by
  simp

/-- The vectors v_k for all numbers k, with v_k = 0 for k > m. -/
def vec (k : ℕ) : Lad m := if q : k ≤ m then unitVec m ⟨k,by omega⟩ else 0
lemma vec_le {k : ℕ} (hk : k ≤ m) : vec m k = unitVec m ⟨k,by omega⟩ := dite_eq_left hk
lemma vec_gt {k : ℕ} (hk : m < k) : vec m k = 0 := dite_eq_right (by omega)
lemma basis_vec (i : Fin (m+1)) : ladBasis m i = vec m i.val := by
  rw [ladBasis_eq,vec_le m (by omega)]
lemma h_vec (k : ℕ) : ⁅h,vec m k⁆ = ((m:ℂ)-2*k) • vec m k := by
  by_cases hk : k ≤ m
  · rw [vec_le m hk,lad_h,(model m).1]
  · rw [vec_gt m (by omega)]; simp
lemma f_vec (k : ℕ) : ⁅f,vec m k⁆ = vec m (k+1) := by
  rcases lt_trichotomy k m with hk | rfl | hk
  · rw [vec_le m hk.le,vec_le m hk,lad_f]; exact nextVec m k hk
  · rw [vec_le k le_rfl,vec_gt k (by omega),lad_f]; exact (model k).2.2.1
  · rw [vec_gt m hk,vec_gt m (by omega)]; simp
lemma e_vec_zero : ⁅e,vec m 0⁆ = 0 := by
  rw [vec_le m (by omega),lad_e]; exact (model m).2.1
lemma e_vec (k : ℕ) : ⁅e,vec m (k+1)⁆ = ((k+1:ℂ)*(m-k)) • vec m k := by
  rcases lt_trichotomy k m with hk | rfl | hk
  · rw [vec_le m hk.le,vec_le m hk,lad_e]; exact ((model m).2.2.2 k hk).1
  · rw [vec_gt k (by omega)]; simp
  · rw [vec_gt m hk,vec_gt m (by omega)]; simp

/-- V_m is irreducible (`ring.lie.sl2`). -/
instance lad_irreducible : LieModule.IsIrreducible ℂ L (Lad m) := by
  apply LieModule.IsIrreducible.mk
  intro N hN
  apply (LieSubmodule.toSubmodule_eq_top _).mp
  apply irreducible m (N : Submodule ℂ (Lad m))
  · intro x hx
    change up m x ∈ N
    rw [← lad_e]; exact N.lie_mem hx
  · intro x hx
    change down m x ∈ N
    rw [← lad_f]; exact N.lie_mem hx
  · exact fun z => hN ((LieSubmodule.toSubmodule_eq_bot _).mp z)
end
end Arche.Lessons.LieRepresentations.Sl2Model
