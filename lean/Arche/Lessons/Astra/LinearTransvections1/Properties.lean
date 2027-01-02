import Mathlib
import Arche.Lessons.Astra.LinearTransvections1.Generate

namespace Arche.Lessons.Astra.LinearTransvections1.Properties
open Module
open LinearEquiv (transvection)

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]

def Proper (g : V ≃ₗ[K] V) : Prop :=
  ∃ (f : Dual K V) (u : V) (h : f u = 0), f ≠ 0 ∧ u ≠ 0 ∧ g = transvection h

def Hyper (g : V ≃ₗ[K] V) (H : Submodule K V) : Prop :=
  finrank K H + 1 = finrank K V ∧ (∀ x ∈ H, g x = x) ∧ ∀ x, g x - x ∈ H

def N (g : V ≃ₗ[K] V) : Module.End K V := g.toLinearMap - LinearMap.id

private lemma witness {f : Dual K V} (hf : f ≠ 0) : ∃ x, f x ≠ 0 := by
  by_contra! h
  exact hf (LinearMap.ext h)

private lemma nontrivial {f : Dual K V} {u : V} (h : f u = 0) (hf : f ≠ 0) (hu : u ≠ 0) :
    transvection h ≠ 1 := by
  obtain ⟨x,hx⟩ := witness hf
  intro e
  have he : x + f x • u = x := LinearEquiv.congr_fun e x
  exact (smul_ne_zero hx hu) (add_eq_left.mp he)

private lemma criteria [FiniteDimensional K V] (g : V ≃ₗ[K] V) :
    List.TFAE [Proper g, g ≠ 1 ∧ ∃ H, Hyper g H,
      g ≠ 1 ∧ finrank K (N g).range = 1 ∧ N g ^ 2 = 0] := by
  tfae_have 1 → 2 := by
    rintro ⟨f,u,h,hf,hu,rfl⟩
    refine ⟨nontrivial h hf hu, f.ker, Dual.finrank_ker_add_one_of_ne_zero hf, ?_, ?_⟩
    · intro x hx
      change f x = 0 at hx
      rw [LinearEquiv.transvection.apply, hx, zero_smul, add_zero]
    · intro x
      simp [LinearMap.mem_ker, LinearMap.transvection.apply,h]
  tfae_have 2 → 3 := by
    rintro ⟨hg,H,dim,fix,sub⟩
    have inc : H ≤ (N g).ker := fun x hx => sub_eq_zero.mpr (fix x hx)
    have ne : (N g).ker ≠ ⊤ := by
      intro e
      apply hg
      ext x
      exact sub_eq_zero.mp (show N g x = 0 by rw [LinearMap.ker_eq_top.mp e]; rfl)
    refine ⟨hg,?_,?_⟩
    · have := Submodule.finrank_lt ne
      have := Submodule.finrank_mono inc
      have := (N g).finrank_range_add_finrank_ker
      omega
    · ext x
      exact inc (show N g x ∈ H from sub x)
  tfae_have 3 → 1 := by
    rintro ⟨hg,hr,hs⟩
    obtain ⟨f,u,he⟩ := (LinearEquiv.mem_dilatransvections_iff_finrank (e := g)).mpr hr.le
    have act (x : V) : g x = x + f x • u := LinearMap.congr_fun he x
    have hf : f ≠ 0 := by
      intro e
      apply hg
      ext x
      simp [act,e]
    have hu : u ≠ 0 := by
      intro e
      apply hg
      ext x
      simp [act,e]
    have hn (x : V) : N g x = f x • u := by simp [N,act]
    obtain ⟨x,hx⟩ := witness hf
    have sq : N g (N g x) = 0 := LinearMap.congr_fun hs x
    have h : f u = 0 := by simpa [hn,hx,hu,smul_eq_zero] using sq
    exact ⟨f,u,h,hf,hu,LinearEquiv.ext act⟩
  tfae_finish

private lemma rescale {f d : Dual K V} {u v : V} (h : f u = 0) (k : d v = 0)
    (hu : u ≠ 0) (hd : d ≠ 0) (hv : v ≠ 0) :
    transvection h = transvection k ↔ ∃ c : K, c ≠ 0 ∧ v = c • u ∧ d = c⁻¹ • f := by
  constructor
  · intro e
    have eq (x : V) : f x • u = d x • v := add_left_cancel
      (show x + f x • u = x + d x • v from LinearEquiv.congr_fun e x)
    obtain ⟨x,hx⟩ := witness hd
    let c := (d x)⁻¹ * f x
    have ev : v = c • u := by unfold c; rw [mul_smul, eq, inv_smul_smul₀ hx]
    have hc : c ≠ 0 := fun z => hv (by rw [ev,z,zero_smul])
    refine ⟨c,hc,ev,?_⟩
    ext y
    have ey := eq y
    rw [ev,smul_smul] at ey
    have ef : f y = d y * c := smul_left_injective K hu ey
    change d y = c⁻¹ * f y
    rw [ef,mul_comm (d y),inv_mul_cancel_left₀ hc]
  · rintro ⟨c,hc,ev,ed⟩
    ext y
    rw [LinearEquiv.transvection.apply,LinearEquiv.transvection.apply,ev,ed]
    simp [smul_smul,mul_right_comm _ _ c,hc]

private theorem add {f d : Dual K V} {u : V} (h : f u = 0) (k : d u = 0) :
    transvection h * transvection k = transvection (show (f+d) u = 0 by simp [h,k]) :=
  LinearEquiv.transvection.trans_of_right_eq h k (by simp [h,k])

private theorem powers {f : Dual K V} {u : V} (h : f u = 0) (m : ℕ) :
    transvection h ^ m = transvection (show (m • f) u = 0 by simp [h]) := by
  induction m with
  | zero =>
    ext x
    rw [pow_zero,LinearEquiv.transvection.apply]
    simp
  | succ n ih =>
    rw [pow_succ,ih,add]
    ext x
    rw [LinearEquiv.transvection.apply,LinearEquiv.transvection.apply]
    simp only [succ_nsmul]

private theorem period {f : Dual K V} {u : V} (h : f u = 0) (hf : f ≠ 0) (hu : u ≠ 0) :
    orderOf (transvection h) = ringChar K := by
  have iff (m : ℕ) : transvection h ^ m = 1 ↔ ringChar K ∣ m := by
    rw [powers,← ringChar.spec]
    constructor
    · intro he
      by_contra hc
      have hn : m • f ≠ 0 := by
        rw [← Nat.cast_smul_eq_nsmul K]
        exact smul_ne_zero hc hf
      exact nontrivial _ hn hu he
    · intro hc
      ext x
      rw [LinearEquiv.transvection.apply]
      simp [← Nat.cast_smul_eq_nsmul K m f,hc]
  exact Nat.dvd_antisymm (orderOf_dvd_iff_pow_eq_one.mpr ((iff _).mpr dvd_rfl))
    ((iff _).mp (pow_orderOf_eq_one _))

/-- In the basis with direction vector at i and dual coordinate at j, the only
change to the identity is a 1 in row i, column j. -/
private lemma adaptedDet [FiniteDimensional K V] {f : Dual K V} {u : V}
    (h : f u = 0) (hf : f ≠ 0) (hu : u ≠ 0) : LinearEquiv.det (transvection h) = 1 := by
  classical
  obtain ⟨ι,b,i,j,hij,eu,ef⟩ := exists_basis_of_pairing_eq_zero h hf hu
  let := FiniteDimensional.fintypeBasisIndex b
  have mat : LinearMap.toMatrix b b (LinearMap.transvection f u) =
      Matrix.transvection i j 1 := by
    ext x y
    rw [LinearMap.toMatrix_apply, LinearMap.transvection.apply, eu, ef, Matrix.transvection]
    by_cases hy : y = j
    · subst y
      simp [Basis.coord_apply, Finsupp.single_apply, Matrix.one_apply, Matrix.single_apply,
        eq_comm]
    · simp [Basis.coord_apply, Finsupp.single_apply, Matrix.one_apply,
        Ne.symm hy]
  rw [← Units.val_inj, LinearEquiv.coe_det, Units.val_one,
    LinearEquiv.transvection.coe_toLinearMap, ← LinearMap.det_toMatrix b, mat]
  exact Matrix.det_transvection_of_ne i j hij 1

/-- The rank-one and hyperplane criteria, uniqueness of the parameters up to scaling,
determinant, group law and order. Order zero in Lean means infinite order. -/
theorem properties [FiniteDimensional K V] (g : V ≃ₗ[K] V) :
    List.TFAE [Proper g, g ≠ 1 ∧ ∃ H, Hyper g H,
      g ≠ 1 ∧ finrank K (N g).range = 1 ∧ N g ^ 2 = 0] ∧
    (∀ (f d : Dual K V) (u : V) (h : f u = 0) (k : d u = 0),
      transvection h * transvection k = transvection (show (f+d) u = 0 by simp [h,k])) ∧
    ∀ (f : Dual K V) (u : V) (h : f u = 0), f ≠ 0 → u ≠ 0 →
      (∀ H, Hyper (transvection h) H → H = f.ker) ∧
      (∀ (d : Dual K V) (v : V) (k : d v = 0), d ≠ 0 → v ≠ 0 →
        (transvection h = transvection k ↔ ∃ c : K, c ≠ 0 ∧ v = c • u ∧ d = c⁻¹ • f)) ∧
      LinearEquiv.det (transvection h) = 1 ∧
      (transvection h)⁻¹ = transvection (show (-f) u = 0 by simp [h]) ∧
      Proper (transvection h)⁻¹ ∧
      (∀ m : ℕ, transvection h ^ m = transvection (show (m • f) u = 0 by simp [h]) ∧
        (m • f ≠ 0 → Proper (transvection h ^ m))) ∧
      orderOf (transvection h) = ringChar K := by
  refine ⟨criteria g,fun _ _ _ h k => add h k,?_⟩
  intro f u h hf hu
  refine ⟨?_,fun _ _ k => rescale h k hu,adaptedDet h hf hu,
    LinearEquiv.transvection.inv_eq' h (by simp [h]),⟨-f,u,by simp [h],neg_ne_zero.mpr hf,hu,
    LinearEquiv.transvection.inv_eq' h (by simp [h])⟩,fun m => ⟨powers h m,fun hm =>
    ⟨m • f,u,by simp [h],hm,hu,powers h m⟩⟩,period h hf hu⟩
  rintro H ⟨dim,fix,_⟩
  apply Submodule.eq_of_le_of_finrank_le
  · intro x hx
    have e : x + f x • u = x := fix x hx
    exact (smul_eq_zero.mp (add_eq_left.mp e)).resolve_right hu
  · have := Dual.finrank_ker_add_one_of_ne_zero hf
    omega


open Matrix Matrix.TransvectionStruct

def lastDiag (n : ℕ) (d : K) : Matrix (Fin (n+1)) (Fin (n+1)) K :=
  diagonal (fun i => if i = Fin.last n then d else 1)

private theorem determinant (n : ℕ) (d : K) : (lastDiag n d).det = d := by
  simp [lastDiag,det_diagonal]

private theorem decompose {n : ℕ} (A : Matrix (Fin (n+1)) (Fin (n+1)) K) (ha : A.det ≠ 0) :
    ∃ L : List (TransvectionStruct (Fin (n+1)) K),
      A = (L.map toMatrix).prod * lastDiag n A.det := by
  let D := lastDiag n A.det
  have hd : IsUnit D.det := isUnit_iff_ne_zero.mpr ((determinant n _).trans_ne ha)
  let B := A * D⁻¹
  have hb : B.det = 1 := by
    rw [show B = A * D⁻¹ from rfl,det_mul,mul_comm]
    exact (congrArg (D⁻¹.det * ·) (determinant n A.det).symm).trans (D.det_nonsing_inv_mul_det hd)
  obtain ⟨L,R,h⟩ := Generate.reduce B (hb.trans_ne one_ne_zero)
  rw [hb] at h
  simp only [ite_self,diagonal_one] at h
  refine ⟨L.reverse.map TransvectionStruct.inv ++ R.reverse.map TransvectionStruct.inv,?_⟩
  have e := congrArg (fun X => (L.reverse.map (toMatrix ∘ TransvectionStruct.inv)).prod * X *
    (R.reverse.map (toMatrix ∘ TransvectionStruct.inv)).prod) h
  rw [← Matrix.mul_assoc,← Matrix.mul_assoc,reverse_inv_prod_mul_prod, Matrix.one_mul,
      Matrix.mul_assoc,prod_mul_reverse_inv_prod,Matrix.mul_one,Matrix.mul_one] at e
  rw [List.map_append,List.prod_append,List.map_map,List.map_map,← e]
  exact (D.nonsing_inv_mul_cancel_right A hd).symm

def generators (n : ℕ) (K : Type*) [Field K] : Set (GeneralLinearGroup (Fin (n+1)) K) :=
  {A | (∃ t : TransvectionStruct (Fin (n+1)) K, A.val = t.toMatrix) ∨
       ∃ d : K, d ≠ 0 ∧ A.val = lastDiag n d}

theorem rowReduction (n : ℕ) (K : Type*) [Field K] :
    (∀ A : Matrix (Fin (n+1)) (Fin (n+1)) K, A.det ≠ 0 →
      ∃ L : List (TransvectionStruct (Fin (n+1)) K),
        A = (L.map toMatrix).prod * lastDiag n A.det) ∧
    Subgroup.closure (generators n K) = ⊤ := by
  refine ⟨decompose,top_unique ?_⟩
  intro A _
  have ha : A.val.det ≠ 0 := A.det.ne_zero
  obtain ⟨L,hL⟩ := decompose A.val ha
  have prod (T : List (TransvectionStruct (Fin (n+1)) K)) :
      ∃ X ∈ Subgroup.closure (generators n K), X.val = (T.map toMatrix).prod := by
    induction T with
    | nil => exact ⟨1,one_mem _,rfl⟩
    | cons t T ih =>
      obtain ⟨X,hX,e⟩ := ih
      let Y := GeneralLinearGroup.mkOfDetNeZero t.toMatrix (t.det.trans_ne one_ne_zero)
      have y : Y ∈ generators n K := Or.inl ⟨t,rfl⟩
      refine ⟨Y * X,mul_mem (Subgroup.subset_closure y) hX,?_⟩
      rw [Units.val_mul,e,List.map_cons,List.prod_cons]
      rfl
  obtain ⟨X,hX,e⟩ := prod L
  let D := GeneralLinearGroup.mkOfDetNeZero (lastDiag n A.val.det)
    ((determinant n _).trans_ne ha)
  have d : D ∈ generators n K := Or.inr ⟨_,ha,rfl⟩
  have eq : A = X * D := Units.ext (by rw [Units.val_mul,e]; exact hL)
  rw [eq]
  exact mul_mem hX (Subgroup.subset_closure d)

end Arche.Lessons.Astra.LinearTransvections1.Properties
