import Mathlib

open Quaternion Real
namespace Arche.Lessons.Quaternions.Four
noncomputable section

def I : ℍ := ⟨0,1,0,0⟩
def J : ℍ := ⟨0,0,1,0⟩
def K : ℍ := ⟨0,0,0,1⟩

def turn (n : ℍ) (t : ℝ) : ℍ := cos t • (1 : ℍ) + sin t • n
def act (q v : ℍ) := q * v * star q

lemma compose (p q v : ℍ) : act (p*q) v = act p (act q v) := by
  simp [act, star_mul, mul_assoc]

lemma unitSq (q : ℍ) : ‖q‖ = 1 ↔ normSq q = 1 := by
  rw [normSq_eq_norm_mul_self]
  constructor
  · intro h; rw [h, one_mul]
  · intro h; nlinarith [norm_nonneg q]

def Axis (n : ℍ) := n.re = 0 ∧ ‖n‖ = 1

lemma sides {q : ℍ} (h : ‖q‖ = 1) : star q * q = 1 ∧ q * star q = 1 := by
  rw [star_mul_self, self_mul_star, (unitSq q).mp h]; simp

lemma undo {q : ℍ} (h : ‖q‖ = 1) (v : ℍ) : act (star q) (act q v) = v := by
  rw [← compose, (sides h).1]; simp [act]

lemma commute {q v : ℍ} (h : ‖q‖ = 1) : act q v = v ↔ q*v = v*q := by
  constructor
  · intro e
    calc
      q*v = act q v * q := by rw [act, mul_assoc (q*v), (sides h).1, mul_one]
      _ = v*q := by rw [e]
  · intro e; rw [act, e, mul_assoc, (sides h).2, mul_one]

lemma circle {x y : ℝ} (h : x^2+y^2 = 1) : ∃ t, cos t = x ∧ sin t = y := by
  let z : ℂ := ⟨x,y⟩
  have u : ‖z‖ = 1 := by rw [Complex.norm_def, Complex.normSq_apply]; simp [z, ← sq, h]
  refine ⟨z.arg, ?_, ?_⟩
  · simpa [u, z] using (show cos z.arg = x from by
      simpa only [u, one_mul] using Complex.norm_mul_cos_arg z)
  · simpa only [u, one_mul] using Complex.norm_mul_sin_arg z

lemma turnUnit {n : ℍ} (hn : Axis n) (t : ℝ) : ‖turn n t‖ = 1 := by
  have h := (unitSq n).mp hn.2
  rw [normSq_def', hn.1] at h
  rw [unitSq, normSq_def']
  simp [turn, hn.1]
  linear_combination sin t ^ 2 * h + sin_sq_add_cos_sq t
lemma polar {q : ℍ} (h : ‖q‖ = 1) : ∃ n t, Axis n ∧ q = turn n t := by
  have e : q.re^2 + ‖q.im‖^2 = 1 := by
    rw [sq ‖_‖,← normSq_eq_norm_mul_self,normSq_def']
    rw [unitSq,normSq_def'] at h
    simpa [add_assoc] using h
  obtain ⟨t,a,b⟩ := circle e
  have split : q = q.re • (1 : ℍ) + q.im := by ext <;> simp
  by_cases z : q.im = 0
  · refine ⟨I,t,⟨rfl,by rw [unitSq,normSq_def']; norm_num [I]⟩,?_⟩
    rw [turn,a,b,z,norm_zero,zero_smul]; rwa [z] at split
  · refine ⟨‖q.im‖⁻¹ • q.im,t,⟨by simp,?_⟩,?_⟩
    · rw [norm_smul,norm_inv,Real.norm_of_nonneg (norm_nonneg _),
        inv_mul_cancel₀ (norm_ne_zero_iff.mpr z)]
    · rw [turn,a,b,smul_inv_smul₀ (norm_ne_zero_iff.mpr z)]; exact split

abbrev Iso := ℍ →ₗᵢ[ℝ] ℍ
def D (A : Iso) := LinearMap.det A.toLinearMap

def S (p q : ℍ) (hp : ‖p‖ = 1) (hq : ‖q‖ = 1) : Iso where
  toFun x := p*x*star q
  map_add' x y := by simp [mul_add,add_mul]
  map_smul' c x := by simp
  norm_map' x := by simp [norm_mul,hp,hq]

lemma prodD (A B : Iso) : D (A.comp B) = D A * D B :=
  LinearMap.det_comp _ _

abbrev basis4 : Module.Basis (Fin 4) ℝ ℍ := QuaternionAlgebra.basisOneIJK (-1) 0 (-1)

set_option maxHeartbeats 600000 in
lemma detS {p q : ℍ} (hp : ‖p‖ = 1) (hq : ‖q‖ = 1) : D (S p q hp hq) = 1 := by
  obtain ⟨a,t,ha,rfl⟩ := polar hp
  obtain ⟨b,u,hb,rfl⟩ := polar hq
  let F (x : ℝ) := S (turn a (x*t)) (turn b (x*u)) (turnUnit ha _) (turnUnit hb _)
  have c : Continuous (fun x => D (F x)) := by
    simp only [D, ← LinearMap.det_toMatrix basis4]
    apply Continuous.matrix_det
    apply continuous_matrix
    intro i j
    simp only [LinearMap.toMatrix_apply]
    apply (basis4.coord i).continuous_of_finiteDimensional.comp
      (f := fun x => F x (basis4 j))
    change Continuous fun x => turn a (x*t) * basis4 j * star (turn b (x*u))
    have cturn (n : ℍ) (w : ℝ) : Continuous fun x : ℝ => turn n (x*w) := by
      unfold turn; fun_prop
    exact ((cturn a t).mul continuous_const).mul (cturn b u).star
  have mag (x) : |D (F x)| = 1 := by
    rw [D,← LinearMap.normDet_eq_abs_det]; exact (F x).normDet_eq_one
  have start : D (F 0) = 1 := by
    have e : (F 0).toLinearMap = LinearMap.id := by
      apply LinearMap.ext; intro v; change turn a (0*t) * v * star (turn b (0*u)) = v
      simp [turn]
    rw [D,e,LinearMap.det_id]
  have finish : D (F 1) = 1 := by
    rcases abs_eq (by norm_num : (0:ℝ) ≤ 1) |>.mp (mag 1) with e|e
    · exact e
    have mid : (0:ℝ) ∈ Set.uIcc (D (F 0)) (D (F 1)) := by rw [start,e]; norm_num [Set.mem_uIcc]
    obtain ⟨x,_,hx⟩ := intermediate_value_uIcc (f := fun x => D (F x)) (a := 0)
      (b := 1) c.continuousOn mid
    change D (F x) = 0 at hx
    have m := mag x; rw [hx,abs_zero] at m; norm_num at m
  simpa only [F,one_mul] using finish

def conjIso : Iso where
  toFun := star
  map_add' := star_add
  map_smul' := by intros; simp
  norm_map' := Quaternion.norm_star

lemma diagDet (A : Iso) (d : Fin 4 → ℝ)
    (h : ∀ i, A (basis4 i) = d i • basis4 i) : D A = ∏ i, d i := by
  rw [D,← LinearMap.det_toMatrix basis4]
  have e : LinearMap.toMatrix basis4 basis4 A.toLinearMap = Matrix.diagonal d := by
    ext i j
    rw [LinearMap.toMatrix_apply,LinearIsometry.coe_toLinearMap,h,map_smul]
    by_cases hij : i = j
    · subst i; simp
    · simp [hij]
  rw [e,Matrix.det_diagonal]

lemma basisValues (i : Fin 4) : basis4 i = ![1,I,J,K] i := by
  apply basis4.repr.injective
  rw [Module.Basis.repr_self]
  ext j
  fin_cases i <;> fin_cases j <;> norm_num [basis4,Finsupp.single_apply,I,J,K]

lemma detConj : D conjIso = -1 := by
  rw [diagDet conjIso ![1,-1,-1,-1]]
  · norm_num [Fin.prod_univ_four]
  · intro i
    fin_cases i <;> change star _ = _ <;>
      simp [basisValues,star_eq_neg] <;> rfl

-- The odd-dimensional rotation argument on the pure summand. Conjugation
-- is +1 on the real line and -1 on its orthogonal complement.
lemma fixedAxis (B : Iso) (d : D B = 1) (one : B 1 = 1) :
    ∃ n, Axis n ∧ B n = n := by
  let T := B.toLinearMap + conjIso.toLinearMap
  have adj : T.adjoint.det = T.det := by
    let b := stdOrthonormalBasis ℝ ℍ
    rw [← LinearMap.det_toMatrix b.toBasis,LinearMap.toMatrix_adjoint b b,
      Matrix.det_conjTranspose,star_trivial,LinearMap.det_toMatrix]
  have e : (B.toLinearMap.comp T.adjoint).comp conjIso.toLinearMap = T := by
    have eb : B.toLinearMap.comp B.toLinearMap.adjoint = LinearMap.id := by
      have sur := LinearMap.surjective_of_injective B.injective
      apply LinearMap.ext
      intro x
      obtain ⟨y,rfl⟩ := sur x
      have f := B.adjoint_comp_self'
      simp only [LinearMap.comp_apply,LinearMap.id_apply]
      rw [← LinearMap.comp_apply (f := B.toLinearMap.adjoint),f]; rfl
    simp only [T,map_add,LinearMap.comp_add,LinearMap.add_comp,LinearMap.comp_assoc,
      conjIso.adjoint_comp_self',LinearMap.comp_id]
    rw [← LinearMap.comp_assoc,eb,LinearMap.id_comp,add_comm]
  have z : T.det = 0 := by
    have g := congrArg (fun L : ℍ →ₗ[ℝ] ℍ => L.det) e
    simp only [LinearMap.det_comp,adj,show B.toLinearMap.det = 1 from d,
      show conjIso.toLinearMap.det = -1 from detConj] at g
    linarith
  obtain ⟨x,hx,hne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
    (LinearMap.det_eq_zero_iff_ker_ne_bot.mp z)
  have eq : B x = -star x := eq_neg_of_add_eq_zero_left (show B x + star x = 0 from hx)
  have re := B.inner_map_map x 1
  rw [one,eq,Quaternion.inner_def,Quaternion.inner_def] at re
  simp at re
  have pure : x.re = 0 := by linarith
  rw [star_eq_neg.mpr pure,neg_neg] at eq
  exact ⟨‖x‖⁻¹ • x,⟨by simp [pure],by rw [norm_smul,norm_inv,
    Real.norm_of_nonneg (norm_nonneg _),inv_mul_cancel₀ (norm_ne_zero_iff.mpr hne)]⟩,
    by rw [map_smul,eq]⟩

lemma coord (A : Iso) {v : ℍ} (h : A v = v) (x : ℍ) :
    (A x * star v).re = (x * star v).re := by
  have e := A.inner_map_map x v
  rwa [h,Quaternion.inner_def,Quaternion.inner_def] at e

lemma three (A : Iso) (d : D A = 1) (o : A 1 = 1) (i : A I = I) (j : A J = J) :
    ∀ x, A x = x := by
  have r := coord A o K
  have s := coord A i K
  have t := coord A j K
  simp [I,J,K] at r s t
  let k := (A K).imK
  have last : A K = k • K := by
    ext <;> simp [k,K,r,s,t]
  have e : D A = ∏ l, (![1,1,1,k] : Fin 4 → ℝ) l := by
    apply diagDet
    intro l; fin_cases l <;> simp [basisValues,o,i,j,last]
  rw [d,Fin.prod_univ_four] at e
  have h : k = 1 := by simpa using e.symm
  rw [h,one_smul] at last
  have id : A.toLinearMap = LinearMap.id := by
    apply basis4.ext
    intro l; fin_cases l <;> simp [basisValues,o,i,j,last]
  exact fun x => DFunLike.congr_fun id x

lemma starU {p : ℍ} (h : ‖p‖ = 1) : ‖star p‖ = 1 := by rw [Quaternion.norm_star,h]

lemma back {p : ℍ} (h : ‖p‖ = 1) (x : ℍ) : act p (act (star p) x) = x := by
  rw [← compose,(sides h).2]; simp [act]

-- With axis i the invariant plane has the ordered orthonormal basis j,k.
lemma aroundI (C : Iso) (d : D C = 1) (o : C 1 = 1) (i : C I = I) :
    ∃ q, ‖q‖ = 1 ∧ ∀ x, C x = act q x := by
  have r := coord C o J
  have s := coord C i J
  simp [I,J] at r s
  have u : ‖C J‖ = 1 := by rw [C.norm_map,unitSq,normSq_def']; norm_num [J]
  change (C J).re = 0 at r
  change (C J).imI = 0 at s
  rw [unitSq,normSq_def',r,s] at u
  obtain ⟨t,a,b⟩ := circle (x := (C J).imJ) (y := (C J).imK) (by simpa using u)
  let q := turn I (t/2)
  have hq : ‖q‖ = 1 := turnUnit ⟨rfl,by rw [unitSq,normSq_def']; norm_num [I]⟩ _
  have f : act q I = I := (commute hq).mpr (by simp [q,turn,mul_add,add_mul])
  have g : act q J = C J := by
    have c := cos_two_mul' (t/2)
    have w := sin_two_mul (t/2)
    rw [show 2*(t/2) = t by ring,a] at c
    rw [show 2*(t/2) = t by ring,b] at w
    simp only [J] at c w r s
    ext <;> simp [act,q,turn,I,J,r,s] <;> nlinarith
  let R := (S (star q) (star q) (starU hq) (starU hq)).comp C
  have dr : D R = 1 := by unfold R; rw [prodD,detS,d,one_mul]
  have h (x) : R x = act (star q) (C x) := rfl
  have ro : R 1 = 1 := by rw [h,o,act,mul_one,(sides (starU hq)).2]
  have ri : R I = I := by rw [h,i]; exact (congrArg (act (star q)) f.symm).trans (undo hq _)
  have rj : R J = J := by rw [h,← g,undo hq]
  refine ⟨q,hq,fun x => ?_⟩
  have eq := three R dr ro ri rj x
  rw [h] at eq
  exact (back hq _).symm.trans (congrArg (act q) eq)

lemma moveI {u : ℍ} (hu : Axis u) : ∃ q : ℍ, ‖q‖ = 1 ∧ act q I = u := by
  -- Construct the required rotation, including the antipodal case.
  by_cases h : u + I = 0
  · refine ⟨J, by rw [unitSq,normSq_def']; norm_num [J], ?_⟩
    rw [eq_neg_of_add_eq_zero_left h]
    ext <;> norm_num [act,I,J]
  let q := ‖u+I‖⁻¹ • (u+I)
  have hq : ‖q‖ = 1 := by
    unfold q; rw [norm_smul, norm_inv, Real.norm_of_nonneg (norm_nonneg _),
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr h)]
  have uu : u*u = -1 := by
    have e := (sides hu.2).2
    rw [star_eq_neg.mpr hu.1,mul_neg] at e
    exact neg_eq_iff_eq_neg.mp e
  have ii : I*I = -1 := by ext <;> norm_num [I]
  have e : q*I = u*q := by
    unfold q; rw [smul_mul_assoc,mul_smul_comm,add_mul,mul_add,uu,ii,add_comm (u*I)]
  exact ⟨q,hq,by rw [act,e,mul_assoc,(sides hq).2,mul_one]⟩

lemma lift3 (B : Iso) (d : D B = 1) (o : B 1 = 1) :
    ∃ q, ‖q‖ = 1 ∧ ∀ x, B x = act q x := by
  obtain ⟨n,hn,fix⟩ := fixedAxis B d o
  obtain ⟨a,ha,haI⟩ := moveI hn
  let C := (S (star a) (star a) (starU ha) (starU ha)).comp (B.comp (S a a ha ha))
  have h (x) : C x = act (star a) (B (act a x)) := rfl
  have dc : D C = 1 := by unfold C; rw [prodD,prodD,detS,detS,d,one_mul,one_mul]
  have oc : C 1 = 1 := by
    rw [h,show act a 1 = a*1*star a from rfl,mul_one,(sides ha).2,o,act,mul_one,(sides (starU ha)).2]
  have ic : C I = I := by rw [h,haI,fix,← haI,undo ha]
  obtain ⟨r,hr,action⟩ := aroundI C dc oc ic
  refine ⟨a*r*star a,by simp [norm_mul,ha,hr],fun x => ?_⟩
  have e := action (act (star a) x)
  rw [h,back ha] at e
  rw [compose,compose,← e,back ha]

lemma onto (A : Iso) (d : D A = 1) :
    ∃ p q : ℍ, ‖p‖ = 1 ∧ ‖q‖ = 1 ∧ ∀ x, A x = p*x*star q := by
  let p := A 1
  have hp : ‖p‖ = 1 := by simp [p]
  let B := (S (star p) 1 (starU hp) norm_one).comp A
  have h (x) : B x = star p * A x := by change _ * star (1:ℍ) = _; simp
  have dB : D B = 1 := by unfold B; rw [prodD,detS,d,one_mul]
  have o : B 1 = 1 := by rw [h]; exact (sides hp).1
  obtain ⟨q,hq,e⟩ := lift3 B dB o
  refine ⟨p*q,q,by rw [norm_mul,hp,hq,one_mul],hq,fun x => ?_⟩
  calc
    A x = p * B x := by rw [h,← mul_assoc,(sides hp).2,one_mul]
    _ = _ := by rw [e,act]; simp only [mul_assoc]

lemma central {r : ℍ} (h : ‖r‖ = 1) (e : ∀ v : ℍ, v.re = 0 → act r v = v) :
    r = 1 ∨ r = -1 := by
  have a := (commute h).mp (e I rfl)
  have b := (commute h).mp (e J rfl)
  have y := congrArg (fun x : ℍ => x.imK) a
  have z := congrArg (fun x : ℍ => x.imJ) a
  have x := congrArg (fun x : ℍ => x.imK) b
  simp [I,J] at x y z
  have X : r.imI = 0 := by linarith
  have Y : r.imJ = 0 := by linarith
  have Z : r.imK = 0 := by linarith
  rw [unitSq, normSq_def', X,Y,Z] at h
  have d : r.re = 1 ∨ r.re = -1 := by
    apply eq_or_eq_neg_of_sq_eq_sq; nlinarith
  rcases d with d|d
  · left; ext <;> simp [X,Y,Z,d]
  · right; ext <;> simp [X,Y,Z,d]

lemma pairs {p q a b : ℍ} (hp : ‖p‖ = 1) (hq : ‖q‖ = 1)
    (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) :
    (∀ x, p*x*star q = a*x*star b) ↔ (p = a ∧ q = b) ∨ (p = -a ∧ q = -b) := by
  constructor
  · intro e
    have common (x) : (star a*p)*x = x*(star b*q) := by
      have h := congrArg (fun y => star a * y * q) (e x)
      simp only [mul_assoc,(sides hq).1,mul_one] at h
      rw [← mul_assoc (star a) a,(sides ha).1,one_mul] at h
      rwa [mul_assoc]
    have same := common 1
    rw [mul_one,one_mul] at same
    have u : ‖star a*p‖ = 1 := by rw [norm_mul,starU ha,hp,one_mul]
    have fixed (v : ℍ) (_ : v.re = 0) : act (star a*p) v = v := by
      apply (commute u).mpr; rw [common,← same]
    have x : p = a*(star a*p) := by rw [← mul_assoc,(sides ha).2,one_mul]
    have y : q = b*(star a*p) := by rw [same,← mul_assoc,(sides hb).2,one_mul]
    rcases central u fixed with g|g
    · left; rw [g,mul_one] at x y; exact ⟨x,y⟩
    · right; rw [g,mul_neg,mul_one] at x y; exact ⟨x,y⟩
  · rintro (⟨rfl,rfl⟩|⟨rfl,rfl⟩) x <;> simp

/-- geo.quaternions.four.proof. The two-sided parametrization of SO(4). -/
theorem four :
    (∀ p q hp hq, D (S p q hp hq) = 1) ∧
    (∀ A : Iso, D A = 1 → ∃ p q : ℍ, ‖p‖ = 1 ∧ ‖q‖ = 1 ∧ ∀ x, A x = p*x*star q) ∧
    ∀ p q a b : ℍ, ‖p‖ = 1 → ‖q‖ = 1 → ‖a‖ = 1 → ‖b‖ = 1 →
      ((∀ x, p*x*star q = a*x*star b) ↔ (p = a ∧ q = b) ∨ (p = -a ∧ q = -b)) :=
  ⟨fun _ _ hp hq => detS hp hq,onto,fun _ _ _ _ hp hq ha hb => pairs hp hq ha hb⟩

end
end Arche.Lessons.Quaternions.Four