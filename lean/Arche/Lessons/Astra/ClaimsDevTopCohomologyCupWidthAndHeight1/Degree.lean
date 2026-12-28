import Arche.Lessons.Astra.ClaimsDevTopCohomologyCupWidthAndHeight1.Ranks

namespace Arche.Lessons.Astra.ClaimsDevTopCohomologyCupWidthAndHeight1.Degree

noncomputable section

open Arche.Lessons.Simplicial.Chains Arche.Lessons.SimplicialCohomology
open Shared TorusProducts Module

/-- On a plane every skew bilinear map scales by the determinant. -/
lemma plane {V W : Type} [AddCommGroup V] [Module ℚ V] [AddCommGroup W] [Module ℚ W]
    (dim : finrank ℚ V = 2) (P : V →ₗ[ℚ] V →ₗ[ℚ] W)
    (skew : ∀ x y, P y x = - P x y) (A : V →ₗ[ℚ] V) (x y : V) :
    P (A x) (A y) = LinearMap.det A • P x y := by
  have : Module.Finite ℚ V := finite_of_finrank_pos (by omega)
  let b := finBasisOfFinrankEq ℚ V dim
  have coords (v : V) : v = b.repr v 0 • b 0 + b.repr v 1 • b 1 := by
    simpa only [Fin.sum_univ_two] using (b.sum_repr v).symm
  have diag (v : V) : P v v = 0 := by
    have h : P v v + P v v = 0 := (congrArg (fun w => w + P v v) (skew v v)).trans
      (neg_add_cancel _)
    calc
      _ = (1/2 : ℚ) • (P v v + P v v) := by module
      _ = 0 := by rw [h, smul_zero]
  have det : P (A (b 0)) (A (b 1)) = LinearMap.det A • P (b 0) (b 1) := by
    rw [coords (A (b 0)), coords (A (b 1)), ← LinearMap.det_toMatrix b, Matrix.det_fin_two]
    simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, diag,
      skew (b 0) (b 1), LinearMap.toMatrix_apply]
    module
  rw [coords x, coords y]
  simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, diag,
    skew (A (b 0)) (A (b 1)), skew (b 0) (b 1), det]
  module

lemma adjoint {D : Cx.{0} ℚ} (φ : Cx.Hom D D) (n : ℕ) (u : D.HC n) (v : D.H n) :
    Universal.pairing D n (φ.onHC n u) v = Universal.pairing D n u (φ.onH n v) := by
  obtain ⟨f,rfl⟩ := Cx.ccl_onto u
  obtain ⟨z,rfl⟩ := Cx.hcl_onto v
  rfl

lemma dual_det {D : Cx.{0} ℚ} (φ : Cx.Hom D D) (n : ℕ) (hd : 0 < finrank ℚ (D.H n)) :
    LinearMap.det (φ.onHC n) = LinearMap.det (φ.onH n) := by
  have : Module.Finite ℚ (D.H n) := finite_of_finrank_pos hd
  let e := Universal.dual D n
  have he : e.toLinearMap ∘ₗ φ.onHC n ∘ₗ e.symm.toLinearMap = (φ.onH n).dualMap := by
    refine LinearMap.ext fun u => LinearMap.ext fun v => ?_
    change Universal.pairing D n (φ.onHC n (e.symm u)) v = u (φ.onH n v)
    rw [adjoint]
    exact LinearMap.congr_fun (e.apply_symm_apply u) _
  rw [← LinearMap.det_conj (φ.onHC n) e, he, LinearMap.det_dualMap]

abbrev T := chains ℚ torus

def fundamental : T.H 2 := Cx.hcl (D := T) (n := 2) ⟨z ℚ, z_cycle (R := ℚ)⟩

abbrev product : T.HC 1 →ₗ[ℚ] T.HC 1 →ₗ[ℚ] T.HC 2 :=
  CupFormula.prod cyclic (show 1+1 = 2 from rfl)

lemma degree_of_ranks (hd : finrank ℚ (T.H 1) = 2 ∧ finrank ℚ (T.H 2) = 1)
    {φ : Fin 7 → Fin 7} (h : IsMap torus torus φ) :
    (pushHom (R := ℚ) h).onH 2 fundamental =
      LinearMap.det ((pushHom (R := ℚ) h).onH 1) • fundamental := by
  let F : Cx.Hom T T := pushHom h
  let x := Cx.ccl (f ℚ)
  let y := Cx.ccl (g ℚ)
  have dim : finrank ℚ (T.HC 1) = 2 := by
    exact (Universal.dual T 1).finrank_eq.trans (Subspace.dual_finrank_eq.trans hd.1)
  have skew (a b : T.HC 1) : product b a = - product a b := by
    simpa only [mul_one, pow_one, neg_smul, one_smul] using
      Cup.exchange cyclic (show 1+1 = 2 from rfl) rfl a b
  have hp : F.onHC 2 (product x y) = LinearMap.det (F.onH 1) • product x y := by
    refine (Cup.natural h cyclic cyclic (show 1+1 = 2 from rfl) x y).trans ?_
    rw [← dual_det F 1 (by rw [hd.1]; decide)]
    exact plane dim product skew (F.onHC 1) x y
  have val : Universal.pairing T 2 (product x y) fundamental = 7 := cup_z (R := ℚ)
  have nz : fundamental ≠ 0 := by
    intro he
    rw [he, map_zero] at val
    norm_num at val
  obtain ⟨m,hm⟩ := exists_smul_eq_of_finrank_eq_one hd.2 nz (F.onH 2 fundamental)
  have eq := adjoint F 2 (product x y) fundamental
  rw [hp, ← hm, map_smul, LinearMap.smul_apply, map_smul, val, smul_eq_mul, smul_eq_mul] at eq
  have hm' : m = LinearMap.det (F.onH 1) := by linarith
  rw [hm'] at hm
  exact hm.symm

/-- Here the equality of homology classes is already an equality of chains:
there are no three-dimensional simplices. -/
lemma on_chains {φ : Fin 7 → Fin 7} (h : IsMap torus torus φ) {d : ℚ}
    (eq : (pushHom (R := ℚ) h).onH 2 fundamental = d • fundamental) :
    (pushHom (R := ℚ) h).f 2 (z ℚ) = d • z ℚ := by
  let t : T.Z 2 := ⟨z ℚ, z_cycle⟩
  let F : Cx.Hom T T := pushHom h
  have he : Cx.hcl (D := T) (n := 2) ⟨F.f 2 t.val, F.cycle t.property⟩ =
      Cx.hcl (D := T) (n := 2) (d • t) := eq
  obtain ⟨a,ha⟩ := (Cx.hcl_eq _ _).mp he
  have : Subsingleton (T.X 3) := TorusHomology.noChains ℚ (K := torus) (n := 3)
    fun _ hs => Nat.lt_succ_of_le (TorusHomology.torus_small hs)
  rw [Subsingleton.elim a 0, map_zero] at ha
  exact sub_eq_zero.mp ha.symm

theorem degree
    {φ : Fin 7 → Fin 7} (h : IsMap torus torus φ)
    {ι : Type*} [Fintype ι] [DecidableEq ι] (b : Basis ι ℚ (T.H 1)) (d : ℚ)
    (det : (LinearMap.toMatrix b b ((pushHom (R := ℚ) h).onH 1)).det = d) :
    (pushHom (R := ℚ) h).onH 2 fundamental = d • fundamental ∧
    (pushHom (R := ℚ) h).f 2 (z ℚ) = d • z ℚ := by
  rw [LinearMap.det_toMatrix] at det
  subst d
  have eq := degree_of_ranks Ranks.betti h
  exact ⟨eq, on_chains h eq⟩

end
end Arche.Lessons.Astra.ClaimsDevTopCohomologyCupWidthAndHeight1.Degree
