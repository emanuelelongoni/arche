import Mathlib
import Arche.Lessons.ModulesPid.Structure
namespace Arche.Lessons.ModulesPid.RationalForm
open Polynomial Matrix Module
variable {K : Type*} [Field K] {ι : Type*} [Fintype ι] [DecidableEq ι]
abbrev Mat (ι K : Type*) := Matrix ι ι K

noncomputable def companion {f : K[X]} (h : f.Monic) :=
  Algebra.leftMulMatrix (AdjoinRoot.powerBasis' h).basis (AdjoinRoot.root f)

/-- mod.pid.rational-form.proof, step 1 on each cyclic summand. -/
theorem cyclic {f : K[X]} (h : f.Monic) :
    minpoly K (companion h) = f ∧ (companion h).charpoly = f := by
  have hm : minpoly K (companion h) = f := by
    unfold companion
    rw [minpoly.algHom_eq _ (Algebra.leftMulMatrix_injective _) _,
      AdjoinRoot.minpoly_root h.ne_zero,h.leadingCoeff]
    simp
  have hd := (companion h).minpoly_dvd_charpoly
  rw [hm] at hd
  exact ⟨hm,eq_of_monic_of_dvd_of_natDegree_le h (charpoly_monic _) hd
    (by simp [charpoly_natDegree_eq_dim])⟩

noncomputable def block (f : K[X]) (d : ℕ) : Mat (Fin d) K :=
  Matrix.of fun i j => if j.val+1 < d then (if i.val = j.val+1 then 1 else 0)
    else -f.coeff i.val

lemma entries {f : K[X]} (h : f.Monic) : companion h = block f f.natDegree := by
  apply Matrix.ext
  intro (i : Fin f.natDegree) (j : Fin f.natDegree)
  erw [companion,Algebra.leftMulMatrix_eq_repr_mul,PowerBasis.basis_eq_pow,
    AdjoinRoot.powerBasis'_gen,← pow_succ',← AdjoinRoot.mk_X,← map_pow]
  change ((AdjoinRoot.powerBasisAux' h).repr _) i = _
  rw [AdjoinRoot.powerBasisAux'_repr_apply_to_fun, AdjoinRoot.modByMonicHom_mk,block,of_apply]
  split_ifs with hj hi
  · rw [(modByMonic_eq_self_iff h).mpr (by rw [degree_X_pow,degree_eq_natDegree h.ne_zero]; exact_mod_cast hj),
      coeff_X_pow,ite_eq_left hi]
  · rw [(modByMonic_eq_self_iff h).mpr (by rw [degree_X_pow,degree_eq_natDegree h.ne_zero]; exact_mod_cast hj),
      coeff_X_pow,ite_eq_right hi]
  · have eq : j.val+1 = f.natDegree := by omega
    have low : (X^(j.val+1) - f).degree < f.degree := degree_sub_lt_right
      (by rw [degree_X_pow,degree_eq_natDegree h.ne_zero,eq]) h.ne_zero
      (by rw [leadingCoeff_X_pow,h.leadingCoeff])
    have e := (modByMonic_eq_self_iff h).mpr low
    rw [sub_modByMonic,modByMonic_self h,sub_zero] at e
    rw [e,coeff_sub,coeff_X_pow,ite_eq_right (by omega),zero_sub]

structure Factors (K : Type*) [Field K] where
  k : ℕ
  d : Fin k → ℕ
  f : Fin k → K[X]
  deg : ∀ i, (f i).natDegree = d i
  pos : ∀ i, 0 < d i
  monic : ∀ i, (f i).Monic
  chain : ∀ i j, i ≤ j → f i ∣ f j

abbrev Idx (s : Factors K) := Σ i, Fin (s.d i)
noncomputable def normal (s : Factors K) : Mat (Idx s) K :=
  blockDiagonal' fun i => block (s.f i) (s.d i)

lemma oneBlock (s : Factors K) (i : Fin s.k) :
    minpoly K (block (s.f i) (s.d i)) = s.f i ∧
    (block (s.f i) (s.d i)).charpoly = s.f i := by
  rw [← s.deg i,← entries (s.monic i)]
  exact cyclic _

lemma annihilator (s : Factors K) (p : K[X]) :
    aeval (normal s) p = 0 ↔ ∀ i, s.f i ∣ p := by
  let R := (i : Fin s.k) → Mat (Fin (s.d i)) K
  let φ : R →ₐ[K] Mat (Idx s) K :=
    { blockDiagonal'RingHom (fun i => Fin (s.d i)) K with
      commutes' := fun r => by
        rw [Algebra.algebraMap_eq_smul_one,Algebra.algebraMap_eq_smul_one]
        exact (blockDiagonal'_smul r (1 : R)).trans (by rw [blockDiagonal'_one]) }
  let B : R := fun i => block (s.f i) (s.d i)
  change aeval (φ B) p = 0 ↔ _
  rw [aeval_algHom_apply,← map_zero φ, (show Function.Injective φ from blockDiagonal'_injective).eq_iff,
    funext_iff]
  apply forall_congr'
  intro i
  let π := Pi.evalAlgHom K (fun j => Mat (Fin (s.d j)) K) i
  change π (aeval B p) = 0 ↔ _
  rw [← aeval_algHom_apply,← (oneBlock s i).1]
  exact ⟨minpoly.dvd K _,fun h => aeval_eq_zero_of_dvd_aeval_eq_zero h (minpoly.aeval K _)⟩

/-- mod.pid.rational-form.proof, step 1, the last invariant factor. -/
theorem minimal (s : Factors K) (j : Fin s.k) (last : ∀ i, i ≤ j) :
    minpoly K (normal s) = s.f j := by
  have h := (annihilator s _).mp (minpoly.aeval K (normal s)) j
  have g := minpoly.dvd K _ ((annihilator s _).mpr fun i => s.chain i j (last i))
  exact eq_of_monic_of_dvd_of_natDegree_le (s.monic j) (minpoly.monic (normal s).isIntegral)
    h (natDegree_le_of_dvd g (s.monic j).ne_zero)

/-- mod.pid.rational-form.proof, step 1, product of cyclic characteristic polynomials. -/
theorem characteristic (s : Factors K) : (normal s).charpoly = ∏ i, s.f i := by
  let b : Idx s → Fin s.k := Sigma.fst
  have tri : (normal s).charmatrix.BlockTriangular b := by
    rintro ⟨i,u⟩ ⟨j,v⟩ lt
    have ne : i ≠ j := ne_of_gt lt
    rw [charmatrix_apply_ne _ _ _ (fun h => ne (congrArg b h)),normal,
      blockDiagonal'_apply_ne _ _ _ ne,map_zero,neg_zero]
  have sur : Function.Surjective b := fun i => ⟨⟨i,0,s.pos i⟩,rfl⟩
  rw [charpoly,tri.det,Finset.image_univ_of_surjective sur]
  apply Finset.prod_congr rfl
  intro i _
  let e : Fin (s.d i) ≃ {a // b a = i} :=
    { toFun := fun j => ⟨⟨i,j⟩,rfl⟩
      invFun := fun x => Fin.cast (congrArg s.d x.property) x.val.2
      left_inv := fun _ => rfl
      right_inv := by rintro ⟨⟨j,u⟩,hj⟩; change j = i at hj; subst j; rfl }
  rw [← det_reindex_self e.symm,← (oneBlock s i).2,charpoly]
  congr 1
  apply Matrix.ext
  intro u v
  change (normal s).charmatrix ⟨i,u⟩ ⟨i,v⟩ = _
  simp [charmatrix_apply,diagonal_apply,normal]

variable {κ ν : Type*} [Fintype κ] [Fintype ν] [DecidableEq κ] [DecidableEq ν]

def Similar (A : Mat ι K) (B : Mat κ K) :=
  ∃ (P : Matrix ι κ K) (Q : Matrix κ ι K), P*Q = 1 ∧ Q*P = 1 ∧ A*P = P*B

lemma Similar.symm {A : Mat ι K} {B : Mat κ K} (h : Similar A B) : Similar B A := by
  obtain ⟨P,Q,l,r,e⟩ := h
  refine ⟨Q,P,r,l,?_⟩
  calc
    B*Q = Q*(P*B)*Q := by rw [← Matrix.mul_assoc,r,one_mul]
    _ = Q*A := by rw [← e,Matrix.mul_assoc Q,Matrix.mul_assoc A,l,mul_one]

lemma Similar.trans {A : Mat ι K} {B : Mat κ K} {D : Mat ν K}
    (h : Similar A B) (g : Similar B D) : Similar A D := by
  obtain ⟨P,Q,l,r,e⟩ := h
  obtain ⟨U,V,a,b,f⟩ := g
  exact ⟨P*U,V*Q,by rw [Matrix.mul_assoc,← Matrix.mul_assoc U,a,Matrix.one_mul,l],
    by rw [Matrix.mul_assoc,← Matrix.mul_assoc Q,r,Matrix.one_mul,b],
    by rw [← Matrix.mul_assoc,e,Matrix.mul_assoc,f,Matrix.mul_assoc]⟩

abbrev Pieces (s : Factors K) := (i : Fin s.k) → AdjoinRoot (s.f i)
noncomputable def act (s : Factors K) (x : Pieces s) : Pieces s :=
  fun i => AdjoinRoot.root (s.f i) * x i

lemma powerCoords (f : K[X]) (h : f.Monic) (d : ℕ) (e : f.natDegree = d) :
    ∃ c : AdjoinRoot f ≃ₗ[K] (Fin d → K),
      ∀ x, block f d *ᵥ c x = c (AdjoinRoot.root f * x) := by
  subst d
  rw [← entries h]
  exact ⟨(AdjoinRoot.powerBasis' h).basis.equivFun,
    fun x => Algebra.leftMulMatrix_mulVec_repr _ _ x⟩

lemma coords (s : Factors K) :
    ∃ c : Pieces s ≃ₗ[K] (Idx s → K), ∀ x, normal s *ᵥ c x = c (act s x) := by
  choose b hb using fun i => powerCoords (s.f i) (s.monic i) (s.d i) (s.deg i)
  let c := (LinearEquiv.piCongrRight b).trans
    (LinearEquiv.piCurry K (fun i (_ : Fin (s.d i)) => K)).symm
  refine ⟨c,fun x => ?_⟩
  funext ⟨i,u⟩
  rw [mulVec,dotProduct,Fintype.sum_sigma,Finset.sum_eq_single i]
  · simp only [normal,blockDiagonal'_apply_eq]
    exact congrFun (hb i (x i)) u
  · intro j _ ne
    simp [normal,blockDiagonal'_apply_ne _ _ _ (Ne.symm ne)]
  · simp

-- A linear equivalence commuting with X is a polynomial-module equivalence.
def Decomposes (A : Mat ι K) (s : Factors K) :=
  ∃ E : Pieces s ≃ₗ[K] (ι → K), ∀ x, A *ᵥ E x = E (act s x)

/-- mod.pid.rational-form.proof, step 1, conversion in both directions. -/
theorem toBlocks (A : Mat ι K) (s : Factors K) : Decomposes A s ↔ Similar A (normal s) := by
  obtain ⟨c,hc⟩ := coords s
  constructor
  · rintro ⟨E,hE⟩
    let P := c.symm.trans E
    refine ⟨P.toLinearMap.toMatrix',P.symm.toLinearMap.toMatrix',?_,?_,?_⟩
    · apply ext_iff_mulVec.mpr
      intro x
      simp [← mulVec_mulVec]
    · apply ext_iff_mulVec.mpr
      intro x
      simp [← mulVec_mulVec]
    · apply ext_iff_mulVec.mpr
      intro v
      obtain ⟨x,rfl⟩ := c.surjective v
      simp [← mulVec_mulVec,P,hc,hE]
  · rintro ⟨P,Q,l,r,e⟩
    let F : (Idx s → K) ≃ₗ[K] (ι → K) := LinearEquiv.ofLinearMap P.mulVecLin Q.mulVecLin
      (by apply LinearMap.ext; intro x; simp [mulVec_mulVec,l]) (by apply LinearMap.ext; intro x; simp [mulVec_mulVec,r])
    refine ⟨c.trans F,fun x => ?_⟩
    change A *ᵥ P *ᵥ c x = P *ᵥ c (act s x)
    rw [mulVec_mulVec,e,← mulVec_mulVec,hc]

open Structure

abbrev Space (A : Mat ι K) := AEval K (ι → K) A.mulVecLin

noncomputable def residue (s : Factors K) : (Fin s.k → K[X]) →ₗ[K] Pieces s where
  toFun x i := AdjoinRoot.mk (s.f i) (x i)
  map_add' x y := funext fun i => map_add (AdjoinRoot.mk (s.f i)) (x i) (y i)
  map_smul' c x := funext fun i => (AdjoinRoot.smul_mk (s.f i) c (x i)).symm

lemma residue_zero (s : Factors K) (x : Fin s.k → K[X]) :
    residue s x = 0 ↔ ∀ i, s.f i ∣ x i :=
  funext_iff.trans (forall_congr' fun _ => AdjoinRoot.mk_eq_zero)

lemma residue_surj (s : Factors K) : Function.Surjective (residue s) := by
  intro y
  choose x hx using fun i => AdjoinRoot.mk_surjective (y i)
  exact ⟨x,funext hx⟩

lemma residue_X (s : Factors K) (x : Fin s.k → K[X]) :
    residue s ((X : K[X]) • x) = act s (residue s x) := by
  funext i
  exact (map_mul (AdjoinRoot.mk (s.f i)) X (x i)).trans (by rw [AdjoinRoot.mk_X]; rfl)

omit [DecidableEq ι] in
lemma fromPresentation (A : Mat ι K) (s : Factors K) (h : Presents (Space A) s.f) :
    Decomposes A s := by
  obtain ⟨p,hp,hk⟩ := h
  let c := (AEval.of K (ι → K) A.mulVecLin).symm
  let g := c.toLinearMap.comp (p.restrictScalars K)
  have ker (x) : residue s x = 0 ↔ g x = 0 := by
    change _ ↔ c (p x) = 0
    rw [residue_zero, LinearEquiv.map_eq_zero_iff, hk]
  let q := (residue s).quotKerEquivOfSurjective (residue_surj s)
  let E := ((residue s).ker.liftQ g (fun x hx => (ker x).mp hx)).comp q.symm.toLinearMap
  have he (x) : E (residue s x) = c (p x) := by
    have eq : q.symm (residue s x) = Submodule.Quotient.mk x :=
      q.symm_apply_eq.mpr rfl
    simp only [E,LinearMap.comp_apply,LinearEquiv.coe_coe,eq]
    rfl
  have inj : Function.Injective E := by
    apply (injective_iff_map_eq_zero E).mpr
    intro y
    obtain ⟨x,rfl⟩ := residue_surj s y
    rw [he]
    exact (ker x).mpr
  have sur : Function.Surjective E := by
    intro y
    obtain ⟨x,hx⟩ := (c.surjective.comp hp) y
    exact ⟨_,(he x).trans hx⟩
  refine ⟨LinearEquiv.ofBijective E ⟨inj,sur⟩,fun y => ?_⟩
  obtain ⟨x,rfl⟩ := residue_surj s y
  change A *ᵥ E (residue s x) = E _
  rw [← residue_X,he,he,map_smul]
  exact (AEval.of_symm_X_smul A.mulVecLin (p x)).symm

omit [DecidableEq ι] in
lemma standardOf (A : Mat ι K) (s : Factors K) (h : Decomposes A s) :
    Standard (Space A) s.f := by
  obtain ⟨E,hE⟩ := h
  let c := AEval.of K (ι → K) A.mulVecLin
  let g := c.toLinearMap.comp (E.toLinearMap.comp (residue s))
  have hx (x) : g ((X : K[X]) • x) = (X : K[X]) • g x := by
    change c (E (residue s _)) = (X : K[X]) • c (E (residue s x))
    rw [residue_X,← hE]
    exact (AEval.X_smul_of A.mulVecLin _).symm
  let p : (Fin s.k → K[X]) →ₗ[K[X]] Space A :=
    { g.toAddHom with
      map_smul' := by
        intro r x
        change g (r • x) = r • g x
        induction r using Polynomial.induction_on with
        | C a => simp [C_eq_algebraMap,algebraMap_smul]
        | add a b ha hb => rw [add_smul,map_add,ha,hb,add_smul]
        | monomial n a ih => rw [pow_succ,← mul_assoc,mul_comm _ X,mul_smul,hx,ih,← mul_smul] }
  refine ⟨s.chain,fun i => not_isUnit_of_natDegree_pos _ ((s.deg i).symm ▸ s.pos i),
    p,c.surjective.comp (E.surjective.comp (residue_surj s)),fun x => ?_⟩
  change c (E (residue s x)) = 0 ↔ _
  rw [LinearEquiv.map_eq_zero_iff,LinearEquiv.map_eq_zero_iff,residue_zero]

omit [DecidableEq ι] in
lemma factorsExist (A : Mat ι K) : ∃ s, Decomposes A s := by
  classical
  obtain ⟨k,d,chain,nu,p,hp,hk⟩ := bySmith (R := K[X]) (M := Space A)
  -- A free coordinate would force the monic annihilator to vanish.
  have nz (i) : d i ≠ 0 := by
    let T := A.mulVecLin
    have z : p (T.charpoly • (fun _ => (1 : K[X]))) = 0 := by
      rw [map_smul]
      apply (AEval.of K (ι → K) T).symm.injective
      rw [AEval.of_symm_smul,T.aeval_self_charpoly,zero_smul,map_zero]
    have dv := (hk _).mp z i
    change d i ∣ T.charpoly * 1 at dv
    intro e
    rw [e,mul_one,zero_dvd_iff] at dv
    exact T.charpoly_monic.ne_zero dv
  have hm i := monic_normalize (nz i)
  let s : Factors K := ⟨k,fun i => (normalize (d i)).natDegree,fun i => normalize (d i),
    fun _ => rfl,fun i => (hm i).natDegree_pos_of_not_isUnit
      (fun h => nu i ((associated_normalize _).isUnit_iff.mpr h)),hm,
    fun i j h => by simpa using chain i j h⟩
  refine ⟨s,fromPresentation A s ⟨p,hp,fun x => ?_⟩⟩
  simp [s,hk]

omit [DecidableEq ι] in
lemma factorsUnique {A : Mat ι K} {s t : Factors K}
    (h : Decomposes A s) (g : Decomposes A t) : s = t := by
  classical
  obtain ⟨k,d,f,hd,p,m,c⟩ := s
  obtain ⟨l,e,b,he,q,n,r⟩ := t
  obtain ⟨eq,hid⟩ := uniqueness (standardOf A _ h) (standardOf A _ g)
  change k = l at eq
  subst l
  have hf : f = b := by
    funext i
    have a : Associated (f i) (b i) := Ideal.span_singleton_eq_span_singleton.mp (hid i)
    exact (m i).normalize_eq_self.symm.trans ((normalize_eq_normalize_iff_associated.mpr a).trans (n i).normalize_eq_self)
  subst b
  have de : d = e := funext fun i => (hd i).symm.trans (he i)
  subst e
  rfl

/-- mod.pid.rational-form.proof, step 1, existence and uniqueness over the polynomial PID. -/
theorem form (A : Mat ι K) : ∃! s, Similar A (normal s) := by
  obtain ⟨s,h⟩ := factorsExist A
  exact ⟨s,(toBlocks A s).mp h,fun t ht => factorsUnique ((toBlocks A t).mpr ht) h⟩

section Operator
variable {V : Type*} [AddCommGroup V] [Module K V] [FiniteDimensional K V]

omit [FiniteDimensional K V] in
lemma inBasis (T : Module.End K V) (b : Basis ι K V) (s : Factors K) :
    (∃ d : Basis (Idx s) K V, LinearMap.toMatrix d d T = normal s) ↔
      Similar (LinearMap.toMatrix b b T) (normal s) := by
  rw [← toBlocks]
  obtain ⟨c,hc⟩ := coords s
  have rep (x : V) : LinearMap.toMatrix b b T *ᵥ b.equivFun x = b.equivFun (T x) :=
    LinearMap.toMatrix_mulVec_repr b b T x
  constructor
  · rintro ⟨d,hd⟩
    refine ⟨(c.trans d.equivFun.symm).trans b.equivFun,fun x => ?_⟩
    simp only [LinearEquiv.trans_apply,rep]
    apply congrArg b.equivFun
    apply d.equivFun.injective
    rw [LinearEquiv.apply_symm_apply,← hc,← hd]
    simpa only [LinearEquiv.apply_symm_apply] using (show LinearMap.toMatrix d d T *ᵥ d.equivFun (d.equivFun.symm (c x)) =
      d.equivFun (T (d.equivFun.symm (c x))) from
      LinearMap.toMatrix_mulVec_repr d d T _).symm
  · rintro ⟨E,hE⟩
    let d := Basis.ofEquivFun ((b.equivFun.trans E.symm).trans c)
    have hd (x) : d.equivFun (b.equivFun.symm (E x)) = c x := by simp only [d,Basis.equivFun_ofEquivFun,LinearEquiv.trans_apply,LinearEquiv.apply_symm_apply,LinearEquiv.symm_apply_apply]
    refine ⟨d,ext_iff_mulVec.mpr fun v => ?_⟩
    obtain ⟨x,rfl⟩ := c.surjective v
    have eq : T (b.equivFun.symm (E x)) = b.equivFun.symm (E (act s x)) := by
      apply b.equivFun.injective
      rw [← rep,LinearEquiv.apply_symm_apply,LinearEquiv.apply_symm_apply,hE]
    rw [hc,← hd x]
    exact (LinearMap.toMatrix_mulVec_repr d d T _).trans (by rw [eq]; exact hd _)

/-- mod.pid.rational-form.proof, part (a) for an arbitrary nonzero finite-dimensional space. -/
theorem operatorForm [Nontrivial V] (T : Module.End K V) :
    ∃! s : Factors K, ∃ d : Basis (Idx s) K V, LinearMap.toMatrix d d T = normal s := by
  let b := Module.finBasis K V
  simpa only [inBasis T b] using form (LinearMap.toMatrix b b T)

/-- mod.pid.rational-form.proof, part (a), the two polynomial identities for the operator. -/
theorem operatorPolys [Nontrivial V] (T : Module.End K V) (s : Factors K)
    (d : Basis (Idx s) K V) (h : LinearMap.toMatrix d d T = normal s) :
    (∃ j : Fin s.k, (∀ i, i ≤ j) ∧ minpoly K T = s.f j) ∧ T.charpoly = ∏ i, s.f i := by
  have pos : 0 < s.k := by
    obtain ⟨⟨i,_⟩⟩ := d.index_nonempty
    exact Nat.zero_lt_of_lt i.isLt
  let j : Fin s.k := ⟨s.k-1,by omega⟩
  have last : ∀ i, i ≤ j := fun i => Fin.le_def.mpr (by dsimp [j]; omega)
  refine ⟨⟨j,last,?_⟩,?_⟩
  · have eq : minpoly K (LinearMap.toMatrix d d T) = minpoly K T :=
      minpoly.algHom_eq (LinearMap.toMatrixAlgEquiv d).toAlgHom
        (LinearMap.toMatrixAlgEquiv d).injective T
    rw [← eq,h,minimal s j last]
  · rw [← T.charpoly_toMatrix d,h,characteristic]
end Operator

/-- mod.pid.rational-form.proof, step 2 using uniqueness from part (a). -/
theorem classify {A B : Mat ι K} {s t : Factors K} (a : Similar A (normal s))
    (b : Similar B (normal t)) : Similar A B ↔ s = t :=
  ⟨fun h => (form A).unique a (h.trans b),by rintro rfl; exact a.trans b.symm⟩

variable {L : Type*} [Field L] (φ : K →+* L)
noncomputable abbrev extend (s : Factors K) : Factors L :=
  ⟨s.k,s.d,fun i => (s.f i).map φ,
    fun i => (natDegree_map_eq_of_injective φ.injective _).trans (s.deg i),
    s.pos,fun i => (s.monic i).map φ,fun i j h => Polynomial.map_dvd φ (s.chain i j h)⟩

lemma extendInj : Function.Injective (extend φ) := by
  rintro ⟨k,d,f,_,_,_,_⟩ ⟨l,e,g,_,_,_,_⟩ h
  simp only [extend,Factors.mk.injEq] at h
  obtain ⟨rfl,he,hg⟩ := h
  cases he
  have eq : f = g := funext fun i => Polynomial.map_injective φ φ.injective
    (congrFun (eq_of_heq hg) i)
  subst g
  rfl

lemma baseChange {A : Mat ι K} {s : Factors K} (h : Similar A (normal s)) :
    Similar (A.map φ) (normal (extend φ s)) := by
  have eq : normal (extend φ s) = (normal s).map φ := by
    apply Matrix.ext
    rintro ⟨i,u⟩ ⟨j,v⟩
    by_cases hij : i = j
    · subst j
      rw [normal,Matrix.map_apply,normal,blockDiagonal'_apply_eq,blockDiagonal'_apply_eq]
      simp [block,extend,coeff_map,apply_ite φ]
    · rw [normal,Matrix.map_apply,normal,blockDiagonal'_apply_ne _ _ _ hij,
        blockDiagonal'_apply_ne _ _ _ hij,map_zero]
  obtain ⟨P,Q,l,r,e⟩ := h
  rw [eq]
  exact ⟨P.map φ,Q.map φ,by rw [← Matrix.map_mul (f := φ),l,Matrix.map_one _ (map_zero φ) (map_one φ)],
    by rw [← Matrix.map_mul (f := φ),r,Matrix.map_one _ (map_zero φ) (map_one φ)],
    by rw [← Matrix.map_mul (f := φ),← Matrix.map_mul (f := φ),e]⟩

/-- mod.pid.rational-form.proof, step 3 using existence and uniqueness from part (a). -/
theorem descent {A B : Mat ι K}
    (h : Similar (A.map φ) (B.map φ)) : Similar A B := by
  obtain ⟨s,a,_⟩ := form A
  obtain ⟨t,b,_⟩ := form B
  exact (classify a b).mpr (extendInj φ ((classify (baseChange φ a) (baseChange φ b)).mp h))

-- Step 4. Work with all generators simultaneously as rows. Reduction
-- by the rows of XI-A gives the constant representatives of the quotient.
lemma representatives {R : Type*} [Ring R] (A : R) (p : R[X]) :
    ∃ q, p = C (eval A p) + q * (X - C A) := by
  induction p using Polynomial.induction_on with
  | C a => exact ⟨0,by simp⟩
  | add p r hp hr =>
    obtain ⟨q,hq⟩ := hp
    obtain ⟨s,hs⟩ := hr
    refine ⟨q+s,?_⟩
    rw [eval_add,map_add,add_mul,add_add_add_comm,← hq,← hs]
  | monomial n a ih =>
    obtain ⟨q,hq⟩ := ih
    rw [pow_succ,← mul_assoc,eval_mul_X,map_mul]
    refine ⟨C (eval A (C a * X^n)) + X*q,?_⟩
    rw [add_mul,mul_assoc X,← add_assoc,mul_sub,add_sub_cancel,← X_mul,← X_mul,← mul_add,← hq]

lemma descend (A B : Mat ι K) (U V : (Mat ι K)[X]) (hu : IsUnit U)
    (e : (X - C A)*U = V*(X - C B)) :
    ∃ T : Mat ι K, IsUnit T ∧ A*T = T*B := by
  have intertwine := congrArg (eval B) e
  rw [eval_mul_X_sub_C,sub_mul,eval_sub,X_mul,eval_mul_X,eval_C_mul,
    sub_eq_zero] at intertwine
  obtain ⟨W,hw⟩ := hu
  obtain ⟨q,hq⟩ := representatives A (↑W⁻¹ : (Mat ι K)[X])
  have inv : (↑W⁻¹ : (Mat ι K)[X])*U = 1 := by rw [← hw]; simp
  rw [hq,add_mul,mul_assoc q,e,← mul_assoc q] at inv
  have left := congrArg (eval B) inv
  rw [eval_add,eval_C_mul,eval_mul_X_sub_C,add_zero,eval_one] at left
  exact ⟨_,⟨⟨_,_,mul_eq_one_comm.mp left,left⟩,rfl⟩,intertwine.symm⟩

lemma smith {R : Type*} [CommRing R] [IsDomain R] [IsPrincipalIdealRing R]
    (M : Mat ι R) (hm : M.det ≠ 0) :
    ∃ P Q : Mat ι R, IsUnit P ∧ IsUnit Q ∧ (P*M*Q)ᵀ = P*M*Q := by
  let E := Pi.basisFun R ι
  let L := Matrix.toLin E E M
  have inj : Function.Injective L := by
    unfold L E
    rw [toLin_eq_toLin',toLin'_apply']
    exact mulVec_injective_of_det_ne_zero hm
  have rank := LinearMap.finrank_range_of_inj inj
  let B := Submodule.smithNormalFormTopBasis E rank
  let D := Submodule.smithNormalFormBotBasis E rank
  let F := LinearEquiv.ofInjective L inj
  let H := D.map F.symm
  have unit (b c : Basis ι R (ι → R)) : IsUnit (b.toMatrix c) :=
    ⟨⟨_,_,b.toMatrix_mul_toMatrix_flip c,c.toMatrix_mul_toMatrix_flip b⟩,rfl⟩
  refine ⟨B.toMatrix E,E.toMatrix H,unit _ _,unit _ _,?_⟩
  have eq := basis_toMatrix_mul_linearMap_toMatrix_mul_basis_toMatrix H E B E L
  rw [show LinearMap.toMatrix E E L = M from LinearMap.toMatrix_toLin E E M] at eq
  have step (i : ι) : L (H i) = Submodule.smithNormalFormCoeffs E rank i • B i := by
    exact (congrArg Subtype.val (F.apply_symm_apply (D i))).trans
      (Submodule.smithNormalFormBotBasis_def E rank i)
  rw [eq]
  ext i j
  by_cases h : i = j
  · subst i; rfl
  simp [LinearMap.toMatrix_apply,step,h,Ne.symm h]

/-- mod.pid.rational-form.proof, step 4, similarity to the transpose. -/
theorem transposeSimilar (A : Mat ι K) :
    ∃ T : Mat ι K, IsUnit T ∧ A*T = T*Aᵀ := by
  obtain ⟨P,Q,hp,hq,e⟩ := smith A.charmatrix A.charpoly_monic.ne_zero
  rw [transpose_mul,transpose_mul,← charmatrix_transpose] at e
  obtain ⟨p,rfl⟩ := hp
  obtain ⟨q,rfl⟩ := hq
  obtain ⟨s,hs⟩ := (isUnit_transpose (p.val)).mpr p.isUnit
  rw [← hs] at e
  have rel := congrArg (fun M => (↑p⁻¹ : Mat ι K[X]) * M * (↑s⁻¹ : Mat ι K[X])) e
  change (↑p⁻¹ : Mat ι K[X]) * (q.valᵀ * (Aᵀ.charmatrix * s.val)) * ↑s⁻¹ =
    ↑p⁻¹ * (p.val * A.charmatrix * q.val) * ↑s⁻¹ at rel
  simp only [← mul_assoc,Units.inv_mul,one_mul] at rel
  simp only [mul_assoc,Units.mul_inv, mul_one] at rel
  apply descend A Aᵀ (matPolyEquiv (q.val * (↑s⁻¹ : Mat ι K[X])))
    (matPolyEquiv ((↑p⁻¹ : Mat ι K[X]) * q.valᵀ))
  · exact (q.isUnit.mul (Units.isUnit s⁻¹)).map _
  · rw [← matPolyEquiv_charmatrix,← matPolyEquiv_charmatrix,← map_mul,← map_mul]
    simpa only [mul_assoc] using congrArg (matPolyEquiv (R := K)) rel.symm
end Arche.Lessons.ModulesPid.RationalForm
