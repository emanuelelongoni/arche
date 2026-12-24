import Mathlib
import Arche.Lessons.LebesgueMeasure.LinearElementary
namespace Arche.Lessons.LebesgueMeasure.LinearBall
-- Local copy of the cited spectral SVD argument from SingularValues/Existence.
namespace Auxiliary
open LinearMap Module RCLike
open scoped InnerProductSpace
noncomputable section
variable {K E F : Type*} [RCLike K] [NormedAddCommGroup E] [InnerProductSpace K E]
  [NormedAddCommGroup F] [InnerProductSpace K F] [FiniteDimensional K E]
  [FiniteDimensional K F] {n m : ℕ} {A : E →ₗ[K] F}

structure SVD (A : E →ₗ[K] F) (n m : ℕ) where
  v : OrthonormalBasis (Fin n) K E
  u : OrthonormalBasis (Fin m) K F
  σ : Fin n → ℝ
  anti : Antitone σ
  nn : ∀ i, 0 ≤ σ i
  eqn : ∀ i j, i.val = j.val → A (v i) = (σ i : K) • u j
  tail : ∀ i, m ≤ i.val → σ i = 0 ∧ A (v i) = 0

def Complete (A : E →ₗ[K] F) (n m : ℕ) :=
  ∃ d : SVD A n m, finrank K A.range = Fintype.card {i // d.σ i ≠ 0}

def Good (A : E →ₗ[K] F) (v : OrthonormalBasis (Fin n) K E) :=
  Antitone (fun i => ‖A (v i)‖) ∧ Pairwise (fun i j => ⟪A (v i), A (v j)⟫_K = 0)

omit [FiniteDimensional K E] in
lemma finish (hm : finrank K F = m) (v : OrthonormalBasis (Fin n) K E)
    (h : Good A v) : Complete A n m := by
  classical
  let s := fun i => ‖A (v i)‖
  let w := fun i => (s i : K)⁻¹ • A (v i)
  have on : Orthonormal K (fun i : {i // s i ≠ 0} => w i.val) := by
    constructor
    · intro i
      change ‖(s i.val : K)⁻¹ • A (v i.val)‖ = 1
      rw [norm_smul, norm_inv, norm_ofReal, abs_of_nonneg (show 0 ≤ s i.val from norm_nonneg _)]
      exact inv_mul_cancel₀ i.property
    · intro i j hij
      simp [w, inner_smul_left, inner_smul_right, h.2 (show i.val ≠ j.val from
        fun e => hij (Subtype.ext e))]
  have fits (i : Fin n) (hi : s i ≠ 0) : i.val < m := by
    have pos : 0 < s i := lt_of_le_of_ne (norm_nonneg _) hi.symm
    let f : Fin (i.val+1) → {i // s i ≠ 0} := fun j =>
      ⟨⟨j.val, by omega⟩, (pos.trans_le (h.1 (show (⟨j.val, by omega⟩ : Fin n) ≤ i from
        Fin.le_def.mpr (Nat.le_of_lt_succ j.isLt)))).ne'⟩
    have inj : Function.Injective f := fun a b e => Fin.ext
      (congrArg (fun x : {i // s i ≠ 0} => x.val.val) e)
    have t := (on.comp f inj).linearIndependent.fintype_card_le_finrank
    rw [Fintype.card_fin, hm] at t
    exact t
  let I := {j : Fin m | ∃ i : Fin n, i.val = j.val ∧ s i ≠ 0}
  let g (j : Fin m) := if hj : j.val < n then w ⟨j.val,hj⟩ else 0
  have extg (i : Fin n) (j : Fin m) (e : i.val = j.val) : g j = w i := by
    simp [g, ← e]
  have orth : Orthonormal K (I.domRestrict g) := by
    choose f hf using (fun j : I => j.property)
    let l : I → {i // s i ≠ 0} := fun j => ⟨f j, (hf j).2⟩
    have inj : Function.Injective l := by
      intro a b e
      apply Subtype.ext
      apply Fin.ext
      rw [← (hf a).1, ← (hf b).1]
      exact congrArg (fun x : {i // s i ≠ 0} => x.val.val) e
    convert on.comp l inj using 1
    exact funext fun j => extg _ _ (hf j).1
  obtain ⟨u, hu⟩ := orth.exists_orthonormalBasis_extension_of_card_eq (by simpa)
  have scale (i : Fin n) : A (v i) = (s i : K) • w i := by
    by_cases hz : s i = 0
    · simp [hz, norm_eq_zero.mp hz]
    · exact (smul_inv_smul₀ (ofReal_ne_zero.mpr hz) _).symm
  let d : SVD A n m := ⟨v,u,s,h.1,fun i => norm_nonneg _,by
    intro i j e
    by_cases hz : s i = 0
    · simp [hz, norm_eq_zero.mp hz]
    rw [hu j ⟨i,e,hz⟩, extg i j e, ← scale], by
    intro i hi
    have z := not_not.mp (mt (fits i) (not_lt.mpr hi))
    exact ⟨z,norm_eq_zero.mp z⟩⟩
  refine ⟨d, ?_⟩
  have span : A.range = Submodule.span K (Set.range (fun i : {i // s i ≠ 0} => w i.val)) := by
    apply le_antisymm
    · rw [range_eq_map, ← v.toBasis.span_eq, Submodule.map_span]
      apply Submodule.span_le.mpr
      rintro _ ⟨_,⟨i,rfl⟩,rfl⟩
      change A (v i) ∈ _
      by_cases hz : s i = 0
      · rw [norm_eq_zero.mp hz]; exact Submodule.zero_mem _
      rw [scale]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨i,hz⟩,rfl⟩)
    · apply Submodule.span_le.mpr
      rintro _ ⟨i,rfl⟩
      exact A.range.smul_mem _ ⟨v i.val,rfl⟩
  rw [span]
  exact finrank_span_eq_card on.linearIndependent

/-- lin.svd.existence.proof-by-the-spectral-theorem -/
theorem spectral (A : E →ₗ[K] F) (hn : finrank K E = n) (hm : finrank K F = m) :
    Complete A n m := by
  let H := A.isSymmetric_adjoint_comp_self
  let v := H.eigenvectorBasis hn
  have gram (i j : Fin n) : ⟪A (v i), A (v j)⟫_K =
      (H.eigenvalues hn i : K) * ⟪v i,v j⟫_K := by
    rw [← adjoint_inner_left, ← comp_apply, show (A.adjoint ∘ₗ A) (v i) =
      (H.eigenvalues hn i : K) • v i from H.apply_eigenvectorBasis hn i,
      inner_smul_left, conj_ofReal]
  have sq (i) : ‖A (v i)‖ ^ 2 = H.eigenvalues hn i := by
    apply (ofReal_injective (K := K))
    simpa [inner_self_eq_norm_sq_to_K, v.orthonormal.1] using gram i i
  have root (i) : ‖A (v i)‖ = Real.sqrt (H.eigenvalues hn i) := by
    rw [← sq, Real.sqrt_sq (norm_nonneg _)]
  apply finish hm v
  constructor
  · intro i j hij
    change ‖A (v j)‖ ≤ ‖A (v i)‖
    rw [root, root]
    exact Real.sqrt_le_sqrt (H.eigenvalues_antitone hn hij)
  · intro i j hij
    rw [gram, v.orthonormal.2 hij, mul_zero]

open scoped Matrix

omit [FiniteDimensional K F] in
/-- Matrix form of both proofs of lin.svd.existence, in any reference frames. -/
theorem matrixForm (d : SVD A n m) (a : OrthonormalBasis (Fin n) K E)
    (b : OrthonormalBasis (Fin m) K F) :
    toMatrix a.toBasis b.toBasis A =
      toMatrix d.u.toBasis b.toBasis LinearMap.id *
      (Matrix.of fun (j : Fin m) (i : Fin n) => if i.val = j.val then (d.σ i : K) else 0) *
      (toMatrix d.v.toBasis a.toBasis LinearMap.id)ᴴ := by
  have diag : toMatrix d.v.toBasis d.u.toBasis A =
      Matrix.of fun (j : Fin m) (i : Fin n) => if i.val = j.val then (d.σ i : K) else 0 := by
    ext j i
    rw [toMatrix_apply,OrthonormalBasis.coe_toBasis,Matrix.of_apply]
    by_cases h : i.val < m
    · rw [d.eqn i ⟨_,h⟩ rfl, ← d.u.coe_toBasis,map_smul,d.u.toBasis.repr_self]
      by_cases e : i.val = j.val
      · simp [e,Algebra.smul_def]
      · simp [e,show (⟨i.val,h⟩ : Fin m) ≠ j from
          fun eq => e (congrArg Fin.val eq)]
    obtain ⟨z,w⟩ := d.tail i (le_of_not_gt h)
    simp [z,w]
  rw [← diag,← LinearMap.toMatrix_adjoint,← toMatrix_comp,← toMatrix_comp]
  simp

end
end Auxiliary
open Matrix MeasureTheory Set LinearElementary
open scoped ENNReal
noncomputable section
variable {n : ℕ}
local notation "M" => Matrix (Fin n) (Fin n) ℝ
local notation "V" => Fin n → ℝ
private lemma orth (U : M) (h : U ∈ orthogonalGroup _ ℝ) :
    |U.det| = 1 ∧ U.det ≠ 0 ∧ c U = 1 := by
  have l := (mem_orthogonalGroup_iff' _ _).mp h
  have r := (mem_orthogonalGroup_iff _ _).mp h
  have det : |U.det| = 1 := by
    have e := congrArg Matrix.det l
    rw [det_mul,det_transpose,det_one] at e
    nlinarith [sq_abs U.det,abs_nonneg U.det]
  have nz : U.det ≠ 0 := by intro z; simp [z] at det
  let B : Set V := {x | x ⬝ᵥ x < 1}
  have eq (x : V) : U.mulVec x ⬝ᵥ U.mulVec x = x ⬝ᵥ x := by
    rw [← dotProduct_transpose_mulVec U x (U.mulVec x), mulVec_mulVec,l,one_mulVec]
  have inv : U.mulVec '' B = B := by
    apply Subset.antisymm
    · rintro _ ⟨x,hx,rfl⟩
      exact (eq x).trans_lt hx
    · intro y hy
      have e : U.mulVec (Uᵀ.mulVec y) = y := by rw [mulVec_mulVec,r,one_mulVec]
      exact ⟨_,(eq _).symm.trans_lt (by rw [e]; exact hy),e⟩
  have pos : 0 < volume B := by
    have op : IsOpen B := isOpen_lt (by unfold dotProduct; fun_prop) continuous_const
    exact op.measure_pos volume ⟨0, by simp [B]⟩
  have fin : volume B ≠ ∞ := by
    have sub : B ⊆ Icc (-1 : V) 1 := by
      intro x hx
      have bound (i : Fin n) : -1 ≤ x i ∧ x i ≤ 1 := by
        have lt : x i * x i < 1 := lt_of_le_of_lt
          (Finset.single_le_sum (f := fun j => x j * x j)
            (fun j _ => mul_self_nonneg _) (Finset.mem_univ i)) hx
        constructor <;> nlinarith
      exact ⟨fun i => (bound i).1,fun i => (bound i).2⟩
    exact (lt_of_le_of_lt (measure_mono sub) isCompact_Icc.measure_lt_top).ne
  refine ⟨det,nz,(ENNReal.mul_left_inj pos.ne' fin).mp ?_⟩
  rw [← factor U nz,inv,one_mul]

private lemma svd (A : M) : ∃ U W : M, ∃ d : V,
    U ∈ orthogonalGroup _ ℝ ∧ W ∈ orthogonalGroup _ ℝ ∧
    (∀ i, 0 ≤ d i) ∧ A = U * diagonal d * W := by
  let b := EuclideanSpace.basisFun (Fin n) ℝ
  obtain ⟨s,_⟩ := Auxiliary.spectral (A.toLin b.toBasis b.toBasis)
    (n := n) (m := n) (by simp) (by simp)
  have e := Auxiliary.matrixForm s b b
  rw [LinearMap.toMatrix_toLin,LinearMap.toMatrix_id_eq_basis_toMatrix,
    LinearMap.toMatrix_id_eq_basis_toMatrix,OrthonormalBasis.coe_toBasis,
    OrthonormalBasis.coe_toBasis,conjTranspose_eq_transpose_of_trivial] at e
  refine ⟨_,(b.toBasis.toMatrix s.v)ᵀ,s.σ,b.toMatrix_orthonormalBasis_mem_orthogonal s.u,?_,s.nn,?_⟩
  · rw [mem_orthogonalGroup_iff,transpose_transpose]
    exact (mem_orthogonalGroup_iff' _ _).mp (b.toMatrix_orthonormalBasis_mem_orthogonal s.v)
  · convert e using 2
    congr 1
    ext i j
    by_cases e : i = j <;> simp [← Fin.ext_iff,e,Ne.symm]

private lemma plane (i : Fin n) : volume {x : V | x i = 0} = 0 := by
  let box (k : ℕ) := Set.univ.pi fun j : Fin n =>
    if j = i then {(0:ℝ)} else Icc (-(k:ℝ)) k
  have null (k : ℕ) : volume (box k) = 0 := by
    unfold box
    rw [volume_pi,Measure.pi_pi]
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp)
  apply measure_mono_null _ (measure_iUnion_null null)
  intro x hx
  obtain ⟨k,hk⟩ := exists_nat_gt ‖x‖
  refine mem_iUnion.mpr ⟨k,fun j _ => ?_⟩
  dsimp only
  split
  · next e => subst j; exact hx
  · exact abs_le.mp ((norm_le_pi_norm x j).trans hk.le)

/-- ana.lebesgue.linear.proof-by-the-ball. The Euclidean ball fixes the
orthogonal factor. The same SVD gives a null plane in the singular case. -/
theorem ball (A : M) :
    (A.det ≠ 0 → ∀ E : Set V, MeasurableSet E →
      volume (A.mulVec '' E) = ENNReal.ofReal |A.det| * volume E) ∧
    (A.det = 0 → volume (range A.mulVec) = 0) := by
  obtain ⟨U,W,d,hu,hw,_,rfl⟩ := svd A
  obtain ⟨au,nu,cu⟩ := orth U hu
  obtain ⟨aw,nw,cw⟩ := orth W hw
  constructor
  · intro h E _
    have nd : (diagonal d).det ≠ 0 := by simpa [det_mul,nu,nw] using h
    rw [factor _ h,cmul _ _ (by rw [det_mul]; exact mul_ne_zero nu nd),cmul _ _ nu,cu,cw,diag d nd,
      det_mul,det_mul,abs_mul,abs_mul,au,aw,mul_one,one_mul,mul_one,one_mul]
  · intro h
    simp [det_mul,nu,nw,det_diagonal,Finset.prod_eq_zero_iff] at h
    obtain ⟨i,hi⟩ := h
    have null : volume (U.mulVec '' {x : V | x i = 0}) = 0 := by
      rw [factor U nu,cu,plane,one_mul]
    apply measure_mono_null _ null
    rintro _ ⟨x,rfl⟩
    rw [← mulVec_mulVec,← mulVec_mulVec]
    exact ⟨_,by simp only [mem_ofPred_eq,mulVec_diagonal,hi,zero_mul],rfl⟩
end
end Arche.Lessons.LebesgueMeasure.LinearBall
