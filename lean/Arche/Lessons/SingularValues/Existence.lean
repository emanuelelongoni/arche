import Mathlib
open LinearMap Module RCLike
open scoped InnerProductSpace
noncomputable section
namespace Arche.Lessons.SingularValues.Existence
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

omit [FiniteDimensional K E] [FiniteDimensional K F] in
lemma tilt (x : E) (hx : ‖x‖ = 1) (bound : ∀ z, ‖A z‖ ≤ ‖A x‖ * ‖z‖)
    (w : E) (hw : ⟪x,w⟫_K = 0) : ⟪A x,A w⟫_K = 0 := by
  let c := ⟪A x,A w⟫_K
  let D := ‖A x‖^2 * ‖w‖^2
  let t := (D+1)⁻¹
  have hd : 0 ≤ D := by unfold D; positivity
  have ht : 0 < t := by unfold t; positivity
  have small : t * D < 1 := by
    rw [show t = _ from rfl, inv_mul_lt_iff₀ (by positivity : 0 < D+1)]
    linarith
  let a := (t : K) * (starRingEnd K) c
  have cross : re (a * c) = t * ‖c‖^2 := by
    unfold a
    rw [mul_assoc, mul_comm _ c, mul_conj, ← ofReal_pow, ← ofReal_mul, ofReal_re]
  have na : ‖a‖ = t * ‖c‖ := by simp [a, abs_of_pos ht]
  have b := pow_le_pow_left₀ (norm_nonneg _) (bound (x + a • w)) 2
  rw [map_add, map_smul, norm_add_sq (𝕜 := K), inner_smul_right, cross,
    mul_pow, norm_add_sq (𝕜 := K), hx, inner_smul_right, hw, mul_zero,
    map_zero, norm_smul, norm_smul, na] at b
  by_contra hn
  have cp : 0 < ‖c‖^2 := pow_pos (norm_pos_iff.mpr hn) _
  have bad := mul_lt_mul_of_pos_right small (mul_pos ht cp)
  unfold D at bad
  nlinarith only [b, bad, mul_pos ht cp, sq_nonneg (t * ‖c‖ * ‖A w‖)]

lemma prepend {G : Type*} [NormedAddCommGroup G] [InnerProductSpace K G]
    (x : G) (f : Fin n → G) (hx : ‖x‖ = 1) (hf : Orthonormal K f)
    (hp : ∀ i, ⟪x,f i⟫_K = 0) : Orthonormal K (Fin.cons x f : Fin (n+1) → G) := by
  constructor
  · intro i
    cases i using Fin.cases <;> simp [hx,hf.1]
  · intro i j
    cases i using Fin.cases <;> cases j using Fin.cases <;>
      simp [hp, fun i => inner_eq_zero_symm.mp (hp i)]
    exact fun h => hf.2 h

lemma longest (A : E →ₗ[K] F) (hn : finrank K E = n) :
    ∃ v : OrthonormalBasis (Fin n) K E, Good A v := by
  classical
  induction n generalizing E F with
  | zero =>
    exact ⟨(stdOrthonormalBasis K E).reindex (finCongr hn),
      fun i => Fin.elim0 i, fun i => Fin.elim0 i⟩
  | succ n ih =>
    let b := (stdOrthonormalBasis K E).reindex (finCongr hn)
    by_cases zero : A = 0
    · refine ⟨b,?_,?_⟩
      · intro i j _
        simp [zero]
      · intro i j _
        simp [zero]
    let : ProperSpace E := FiniteDimensional.proper K E
    obtain ⟨x,hx,maxx⟩ := (isCompact_sphere (0 : E) 1).exists_isMaxOn
      ⟨b 0, by simp [b.orthonormal.1]⟩ A.continuous_of_finiteDimensional.norm.continuousOn
    rw [Metric.mem_sphere, dist_zero_right] at hx
    have bound (z : E) : ‖A z‖ ≤ ‖A x‖ * ‖z‖ := by
      by_cases hz : z = 0
      · simp [hz]
      have pos := norm_pos_iff.mpr hz
      have t := maxx (show (‖z‖ : K)⁻¹ • z ∈ Metric.sphere (0 : E) 1 by
        simp [norm_smul,inv_mul_cancel₀ pos.ne'])
      change ‖A _‖ ≤ ‖A x‖ at t
      rw [map_smul,norm_smul,norm_inv,norm_ofReal,abs_norm,inv_mul_le_iff₀ pos] at t
      rwa [mul_comm]
    let L := (K ∙ x)ᗮ
    have : Fact (finrank K E = n+1) := ⟨hn⟩
    have dim : finrank K L = n := Submodule.finrank_orthogonal_span_singleton
      (by intro e; simp [e] at hx)
    have pos : 0 < ‖A x‖ := by
      by_contra! h
      apply zero
      apply LinearMap.ext
      intro z
      exact norm_eq_zero.mp (le_antisymm ((bound z).trans
        (mul_nonpos_of_nonpos_of_nonneg h (norm_nonneg _))) (norm_nonneg _))
    let u := (‖A x‖ : K)⁻¹ • A x
    have unit : ‖u‖ = 1 := by simp [u,norm_smul,inv_mul_cancel₀ pos.ne']
    let M := (K ∙ u)ᗮ
    have into (w : L) : A (L.subtype w) ∈ M := by
      apply Submodule.mem_orthogonal_singleton_iff_inner_right.mpr
      unfold u
      rw [Submodule.subtype_apply,inner_smul_left,tilt x hx bound _
        (Submodule.mem_orthogonal_singleton_iff_inner_right.mp w.property),mul_zero]
    obtain ⟨v,hv⟩ := ih ((A.comp L.subtype).codRestrict M into) dim
    let f : Fin n → E := fun i => v i
    have hp (i) : ⟪x,f i⟫_K = 0 := Submodule.mem_orthogonal_singleton_iff_inner_right.mp (v i).property
    let g : Fin (n+1) → E := Fin.cons x f
    have on : Orthonormal K g := prepend x f hx
      ⟨fun i => v.orthonormal.1 i, fun _ _ h => v.orthonormal.2 h⟩ hp
    have rest : Orthonormal K (Set.univ.domRestrict g) := on.comp _ Subtype.val_injective
    obtain ⟨u,hu⟩ := rest.exists_orthonormalBasis_extension_of_card_eq (by simpa)
    have he (i) : u i = g i := hu i trivial
    refine ⟨u,?_,?_⟩
    · intro i j hij
      change ‖A (u j)‖ ≤ ‖A (u i)‖
      rw [he,he]
      cases i using Fin.cases with
      | zero => simpa [g,on.1 j] using bound (g j)
      | succ i =>
        cases j using Fin.cases with
        | zero => exact False.elim ((Fin.succ_pos i).not_ge hij)
        | succ j => simp only [g,Fin.cons_succ]; exact hv.1 (Fin.succ_le_succ_iff.mp hij)
    · intro i j hij
      rw [he,he]
      cases i using Fin.cases <;> cases j using Fin.cases <;>
        simp only [g,Fin.cons_zero,Fin.cons_succ] at *
      · contradiction
      · exact tilt x hx bound _ (hp _)
      · exact inner_eq_zero_symm.mp (tilt x hx bound _ (hp _))
      · exact hv.2 (fun e => hij (congrArg Fin.succ e))

/-- lin.svd.existence.proof-by-maximising -/
theorem maximising (A : E →ₗ[K] F) (hn : finrank K E = n) (hm : finrank K F = m) :
    Complete A n m := by
  obtain ⟨v,h⟩ := longest A hn
  exact finish hm v h

omit [FiniteDimensional K E] in
lemma byCoords (v : OrthonormalBasis (Fin n) K E) {x y : E}
    (h : ∀ i, ⟪x,v i⟫_K = ⟪y,v i⟫_K) : x = y := by
  apply v.repr.injective
  ext i
  rw [v.repr_apply_apply,v.repr_apply_apply, ← inner_conj_symm, h, inner_conj_symm]

lemma diagonal (v : OrthonormalBasis (Fin n) K E) (T : E →ₗ[K] E)
    (s : Fin n → ℝ) (h : ∀ i, T (v i) = (s i : K) • v i) : T.adjoint = T := by
  apply v.toBasis.ext
  intro i
  change T.adjoint (v i) = T (v i)
  apply byCoords v
  intro j
  rw [adjoint_inner_left,h,h,inner_smul_left,inner_smul_right,conj_ofReal]
  by_cases e : i = j
  · rw [e]
  · rw [v.orthonormal.2 e,mul_zero,mul_zero]

lemma back (d : SVD A n m) (j : Fin m) :
    A.adjoint (d.u j) = if hj : j.val < n then
      (d.σ ⟨j.val,hj⟩ : K) • d.v ⟨j.val,hj⟩ else 0 := by
  apply byCoords d.v
  intro i
  rw [adjoint_inner_left]
  by_cases e : j.val = i.val
  · rw [dite_eq_left (e ▸ i.isLt : j.val < n),d.eqn i j e.symm,
      inner_smul_right,inner_smul_left,conj_ofReal]
    simp [e,inner_self_eq_norm_sq_to_K,d.v.orthonormal.1,d.u.orthonormal.1]
  have z : ⟪d.u j,A (d.v i)⟫_K = 0 := by
    by_cases hi : i.val < m
    · rw [d.eqn i ⟨i.val,hi⟩ rfl,inner_smul_right,d.u.orthonormal.2
        (fun h => e (congrArg Fin.val h)),mul_zero]
    rw [(d.tail i (le_of_not_gt hi)).2,inner_zero_right]
  rw [z]
  split
  · rw [inner_smul_left,d.v.orthonormal.2 (fun h => e (congrArg Fin.val h)),mul_zero]
  · rw [inner_zero_left]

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

