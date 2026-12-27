import Arche.Lessons.Astra.ClaimsDevChemShapesOneFormOutOfThePlane1.Counting
noncomputable section
namespace Arche.Lessons.Astra.ClaimsDevChemShapesOneFormOutOfThePlane1.Pyramid
abbrev E := EuclideanSpace ℝ (Fin 3)
open Counting
abbrev L := E ≃ₗᵢ[ℝ] E

def p (r : ℝ) : I → E :=
  ![!₂[r,0,0], !₂[0,r,0], !₂[-r,0,0], !₂[0,-r,0]]
def tip (h : ℝ) : E := !₂[0,0,h]

def R : L where
  toFun x := !₂[-x 1,x 0,x 2]
  invFun x := !₂[x 1,-x 0,x 2]
  left_inv x := by ext i; fin_cases i <;> simp
  right_inv x := by ext i; fin_cases i <;> simp
  map_add' x y := by ext i; fin_cases i <;> simp [add_comm]
  map_smul' k x := by ext i; fin_cases i <;> simp
  norm_map' x := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)]
    simp [EuclideanSpace.norm_sq_eq,Fin.sum_univ_succ]
    ring

def M : L where
  toFun x := !₂[x 0,-x 1,x 2]
  invFun x := !₂[x 0,-x 1,x 2]
  left_inv x := by ext i; fin_cases i <;> simp
  right_inv x := by ext i; fin_cases i <;> simp
  map_add' x y := by ext i; fin_cases i <;> simp [add_comm]
  map_smul' k x := by ext i; fin_cases i <;> simp
  norm_map' x := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)]
    simp [EuclideanSpace.norm_sq_eq,Fin.sum_univ_succ]
    
def det (T : L) := LinearMap.det T.toLinearEquiv.toLinearMap
lemma det_trans (S T : L) : det (S.trans T) = det T * det S :=
  LinearMap.det_comp _ _

lemma detR : det R = 1 := by
  unfold det
  rw [← LinearMap.det_toMatrix (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis, Matrix.det_fin_three]
  norm_num [LinearMap.toMatrix_apply,R]

lemma detM : det M = -1 := by
  unfold det
  rw [← LinearMap.det_toMatrix (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis, Matrix.det_fin_three]
  norm_num [LinearMap.toMatrix_apply,M]

lemma shift (r : ℝ) (i : I) : R (p r i) = p r (1+i) := by
  fin_cases i <;> ext j <;> fin_cases j <;> norm_num [R,p]
lemma reverse (r : ℝ) (i : I) : M (p r i) = p r (-i) := by
  fin_cases i <;> ext j <;> fin_cases j <;> norm_num [M,p]
def rot : ℕ → L
  | 0 => LinearIsometryEquiv.refl ℝ E
  | k+1 => (rot k).trans R
def motion (k : I) (m : Bool) : L := if m then M.trans (rot k.val) else rot k.val

lemma rot_spec (r h : ℝ) (n : ℕ) :
    det (rot n) = 1 ∧ rot n (tip h) = tip h ∧ ∀ i, rot n (p r i) = p r ((1 + ·)^[n] i) := by
  induction n with
  | zero => simp [rot,det]
  | succ n ih =>
    rw [rot,det_trans,detR,ih.1,one_mul]
    refine ⟨rfl,?_,?_⟩
    · rw [LinearIsometryEquiv.trans_apply,ih.2.1]
      ext j; fin_cases j <;> simp [R,tip]
    · intro i
      rw [LinearIsometryEquiv.trans_apply,ih.2.2,shift,Function.iterate_succ_apply']

lemma spec (r h : ℝ) (k : I) (m : Bool) :
    det (motion k m) = (if m then -1 else 1) ∧ motion k m (tip h) = tip h ∧
    ∀ i, motion k m (p r i) = p r (act k m i) := by
  obtain ⟨det',tip',p'⟩ := rot_spec r h k.val
  have t : M (tip h) = tip h := by ext j; fin_cases j <;> simp [M,tip]
  have cast : ∀ i : I, (1 + ·)^[k.val] i = k + i := (by decide : ∀ k i : I, (1 + ·)^[k.val] i = k + i) k
  cases m <;> simp [motion,act,det_trans,detM,det',t,tip',reverse,p',cast]

lemma points {r : ℝ} (hr : 0 < r) : Function.Injective (p r) := by
  intro i j e
  have a := congrArg (fun x : E => x 0) e
  have b := congrArg (fun x : E => x 1) e
  fin_cases i <;> fin_cases j <;> first | rfl | (simp [p] at a b; linarith)

def Sym (r h : ℝ) (F : E ≃ᵢ E) := F (tip h) = tip h ∧ ∃ σ : Equiv.Perm I, ∀ i, F (p r i) = p r (σ i)

lemma center {r h : ℝ} {F : E ≃ᵢ E} (hf : Sym r h F) : F 0 = 0 := by
  obtain ⟨_,σ,e⟩ := hf
  have z : ∑ i, p r i = 0 := by ext j; fin_cases j <;> simp [p,Fin.sum_univ_succ]
  have a := map_sum F.toRealLinearIsometryEquiv (p r) Finset.univ
  rw [z,map_zero] at a
  simp_rw [IsometryEquiv.toRealLinearIsometryEquiv_apply,e] at a
  rw [Finset.sum_sub_distrib,Equiv.sum_comp σ,z,Finset.sum_const,Finset.card_univ,
    Fintype.card_fin,zero_sub,eq_neg_iff_add_eq_zero] at a
  have b : (4:ℕ) • F 0 = 0 := by simpa using a
  rw [← Nat.cast_smul_eq_nsmul ℝ] at b
  exact (smul_eq_zero.mp b).resolve_left (by norm_num)

lemma unique_linear {r h : ℝ} (hr : 0 < r) (hh : 0 < h) {S T : L}
    (x : S (p r 0) = T (p r 0)) (y : S (p r 1) = T (p r 1))
    (z : S (tip h) = T (tip h)) : S = T := by
  ext w : 1
  have e : w = (w 0 / r) • p r 0 + (w 1 / r) • p r 1 + (w 2 / h) • tip h := by
    ext i; fin_cases i <;> simp [p,tip,hr.ne',hh.ne']
  rw [e,map_add,map_add,map_smul,map_smul,map_smul,x,y,z,map_add,map_add,map_smul,map_smul,map_smul]

lemma opposite (r : ℝ) (i : I) : p r (i+2) = -p r i := by
  fin_cases i <;> ext j <;> fin_cases j <;> simp [p]

lemma classify {r h : ℝ} (hr : 0 < r) (hh : 0 < h) {F : E ≃ᵢ E} (hf : Sym r h F) :
    ∃ k m, F = (motion k m).toIsometryEquiv := by
  let S := F.toRealLinearIsometryEquivOfMapZero (center hf)
  let σ := hf.2.choose
  have e : ∀ i, S (p r i) = p r (σ i) := hf.2.choose_spec
  have t := hf.1
  have op : σ 2 = σ 0 + 2 := by
    apply points hr
    rw [← e,opposite,← e,show (2:I) = 0 + 2 from rfl,opposite,map_neg]
  have next : σ 1 = σ 0 + 1 ∨ σ 1 = σ 0 + -1 := by
    have a := σ.injective.ne (by decide : (1:I) ≠ 0)
    have b := σ.injective.ne (by decide : (1:I) ≠ 2)
    rw [op] at b
    exact (by decide : ∀ i j : I, j ≠ i → j ≠ i + 2 → j = i + 1 ∨ j = i + -1) _ _ a b
  obtain ⟨m,em⟩ : ∃ m : Bool, σ 1 = act (σ 0) m 1 := next.elim (fun h => ⟨false,h⟩) (fun h => ⟨true,h⟩)
  have q := spec r h (σ 0) m
  have eq : S = motion (σ 0) m := by
    apply unique_linear hr hh
    · rw [e,q.2.2]; simp [act]
    · rw [e,q.2.2,em]
    · exact t.trans q.2.1.symm
  exact ⟨σ 0,m,congrArg LinearIsometryEquiv.toIsometryEquiv eq⟩

def direction (F : E ≃ᵢ E) := det F.toRealLinearIsometryEquiv

lemma direction_motion (k : I) (m : Bool) :
    direction (motion k m).toIsometryEquiv = if m then -1 else 1 := by
  have e : (motion k m).toIsometryEquiv.toRealLinearIsometryEquiv = motion k m := by
    ext x : 1
    rw [IsometryEquiv.toRealLinearIsometryEquiv_apply]
    change motion k m x - motion k m 0 = _
    rw [map_zero,sub_zero]
  rw [direction,e]
  exact (spec 1 1 k m).1

lemma motion_inj {r : ℝ} (hr : 0 < r) (k j : I) (m n : Bool)
    (e : (motion k m).toIsometryEquiv = (motion j n).toIsometryEquiv) :
    k = j ∧ m = n := by
  have t := congrArg direction e
  rw [direction_motion,direction_motion] at t
  have a : motion k m (p r 0) = motion j n (p r 0) := DFunLike.congr_fun e _
  rw [(spec r 1 k m).2.2,(spec r 1 j n).2.2] at a
  constructor
  · simpa [act] using points hr a
  · cases m <;> cases n <;> first | rfl | norm_num at t

lemma sym_motion (r h : ℝ) (k : I) (m : Bool) : Sym r h (motion k m).toIsometryEquiv :=
  ⟨(spec r h k m).2.1,perm k m,(spec r h k m).2.2⟩

def matches (r h d : ℝ) (x y : P) :=
  ∃ F : E ≃ᵢ E, F (tip h) = tip h ∧ direction F = d ∧
    ∀ i, F (p r i) = p r (y.symm (x i))

lemma labels {r h : ℝ} (hr : 0 < r) (hh : 0 < h) (x y : P) (m : Bool) :
    matches r h (if m then -1 else 1) x y ↔ ∃ k, ∀ i, x i = y (act k m i) := by
  constructor
  · rintro ⟨F,t,d,e⟩
    obtain ⟨k,n,rfl⟩ := classify hr hh (F := F) ⟨t,x.trans y.symm,e⟩
    rw [direction_motion] at d
    have eq : n = m := by cases n <;> cases m <;> first | rfl | norm_num at d
    subst n
    refine ⟨k,fun i => ?_⟩
    have g := points hr ((e i).symm.trans ((spec r h k m).2.2 i))
    exact (y.symm_apply_eq).mp g
  · rintro ⟨k,e⟩
    refine ⟨(motion k m).toIsometryEquiv,(spec r h k m).2.1,direction_motion k m,fun i => ?_⟩
    rw [e,y.symm_apply_apply]
    exact (spec r h k m).2.2 i

/-- The origin is the square's centre, its diagonals lie on the first
two axes and the apex is at height h. Labels are assigned to positions. -/
theorem certificate (r h : ℝ) (hr : 0 < r) (hh : 0 < h) :
    Nat.card {F : E ≃ᵢ E // Sym r h F} = 8 ∧
    Nat.card {F : E ≃ᵢ E // Sym r h F ∧ direction F = 1} = 4 ∧
    (∀ x y : P, matches r h 1 x y ↔ proper x y) ∧
    (∀ x y : P, matches r h (-1) x y ↔ mirrored x y) ∧ Counting.Claim := by
  let f : I × Bool → {F : E ≃ᵢ E // Sym r h F} :=
    fun a => ⟨_,sym_motion r h a.1 a.2⟩
  have bf : Function.Bijective f := by
    constructor
    · rintro ⟨k,m⟩ ⟨j,n⟩ e
      obtain ⟨rfl,rfl⟩ := motion_inj hr k j m n (congrArg Subtype.val e)
      rfl
    · rintro ⟨F,t⟩
      obtain ⟨k,m,rfl⟩ := classify hr hh t
      exact ⟨(k,m),rfl⟩
  let g : I → {F : E ≃ᵢ E // Sym r h F ∧ direction F = 1} :=
    fun k => ⟨_,sym_motion r h k false,direction_motion k false⟩
  have bg : Function.Bijective g := by
    constructor
    · exact fun k j e => (motion_inj hr k j false false (congrArg Subtype.val e)).1
    · rintro ⟨F,t,d⟩
      obtain ⟨k,m,rfl⟩ := classify hr hh t
      cases m
      · exact ⟨k,rfl⟩
      · rw [direction_motion] at d
        norm_num at d
  rw [← Nat.card_congr (Equiv.ofBijective f bf),← Nat.card_congr (Equiv.ofBijective g bg)]
  exact ⟨by simp [I],by simp [I],fun x y => labels hr hh x y false,
    fun x y => labels hr hh x y true,Counting.count⟩

end Arche.Lessons.Astra.ClaimsDevChemShapesOneFormOutOfThePlane1.Pyramid
