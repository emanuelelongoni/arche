import Arche.Lessons.HilbertSpaces.Spectral
import Arche.Lessons.Unbounded.Cayley

/-!
# Operators with compact resolvent

Certificate for `ana.unbounded.resolvent.proof`: pass to a compact self-adjoint inverse.
-/

namespace Arche.Lessons.Unbounded.Resolvent

open LinearPMap Filter Topology Basics Closed SelfAdjoint Cayley Module.End
open Complex (I)
open scoped ENNReal

universe u

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

local notation "⟪" x ", " y "⟫" => inner ℂ x y

/-- `A - z : D(A) → H` is bijective. -/
def Bij (A : E →ₗ.[ℂ] E) (z : ℂ) : Prop :=
  Function.Bijective fun x : A.domain => A x - z • (x : E)

/-- The inverse `(A - z)⁻¹ : H → H`. -/
noncomputable def res (A : E →ₗ.[ℂ] E) (z : ℂ) (h : Bij A z) (y : E) : E :=
  ((Equiv.ofBijective _ h).symm y : A.domain)

/-- `A` has compact resolvent. -/
def HasCompactResolvent (A : E →ₗ.[ℂ] E) : Prop :=
  ∃ (z : ℂ) (h : Bij A z), IsCompactOperator (res A z h)

/-- The basis of (b): eigenvectors `e_n` of `A` with real eigenvalues `λ_n`, of which only finitely
many are in each bounded interval. -/
def IsEigenbasis {ι : Type*} (A : E →ₗ.[ℂ] E) (b : HilbertBasis ι ℂ E) (l : ι → ℝ) : Prop :=
  (∀ n, ∃ h : b n ∈ A.domain, A ⟨b n, h⟩ = (l n : ℂ) • b n) ∧
    ∀ r s : ℝ, {n | l n ∈ Set.Icc r s}.Finite

section Inverse

variable {A : E →ₗ.[ℂ] E} {z : ℂ}

theorem res_mem (h : Bij A z) (y : E) : res A z h y ∈ A.domain := Subtype.property _

theorem res_right (h : Bij A z) (y : E) :
    A ⟨res A z h y, res_mem h y⟩ - z • res A z h y = y :=
  (Equiv.ofBijective _ h).apply_symm_apply y

theorem res_left (h : Bij A z) (x : A.domain) : res A z h (A x - z • (x : E)) = x :=
  congrArg Subtype.val ((Equiv.ofBijective _ h).symm_apply_apply x)

/-- `(A - k)⁻¹ - (A - z)⁻¹ = (k - z) (A - z)⁻¹ (A - k)⁻¹`. -/
theorem res_sub {k : ℂ} (h : Bij A z) (h' : Bij A k)
    (add : ∀ x y, res A z h (x + y) = res A z h x + res A z h y)
    (smul : ∀ (c : ℂ) x, res A z h (c • x) = c • res A z h x) (y : E) :
    res A k h' y = res A z h y + (k - z) • res A z h (res A k h' y) := by
  have e := res_right h' y
  have e2 : y = (A ⟨res A k h' y, res_mem h' y⟩ - z • res A k h' y) +
      (z - k) • res A k h' y := by
    nth_rw 1 [← e]; module
  have e3 : res A z h y = res A k h' y + (z - k) • res A z h (res A k h' y) := by
    nth_rw 1 [e2]
    rw [add, smul, res_left h ⟨res A k h' y, res_mem h' y⟩]
  rw [e3]; module

variable [CompleteSpace E]

/-- The inverse is bounded, by the closed graph theorem. -/
theorem exists_res (hc : A.IsClosed) (h : Bij A z) : ∃ R : E →L[ℂ] E, ∀ y, R y = res A z h y := by
  have hb : Function.Bijective (shift A (-z)) := by
    have : (fun x : A.domain => A x - z • (x : E)) = shift A (-z) := by
      funext x; rw [sub_eq_add_neg, ← neg_smul]; rfl
    rw [← this]; exact h
  obtain ⟨S, hS, -⟩ := exists_bounded_inverse (shift_isClosed hc (-z)) hb
  refine ⟨S, fun y => ?_⟩
  have := hS ⟨res A z h y, res_mem h y⟩
  have e : (shift A (-z)) ⟨res A z h y, res_mem h y⟩ = y := by
    refine Eq.trans ?_ (res_right h y)
    rw [sub_eq_add_neg, ← neg_smul]; rfl
  rwa [e] at this

/-- Step 1: part (a). -/
theorem partA (hc : A.IsClosed) (h : Bij A z) (hK : IsCompactOperator (res A z h)) {k : ℂ}
    (h' : Bij A k) : IsCompactOperator (res A k h') := by
  obtain ⟨R, hR⟩ := exists_res hc h
  obtain ⟨Q, hQ⟩ := exists_res hc h'
  have eR : (R : E → E) = res A z h := funext hR
  rw [← eR] at hK
  have e : res A k h' = (R : E → E) + (k - z) • ((R : E → E) ∘ Q) := by
    funext y
    have := res_sub h h' (fun x y => by simp only [← hR, _root_.map_add])
      (fun c x => by simp only [← hR, _root_.map_smul]) y
    rw [this]
    simp only [Pi.add_apply, Pi.smul_apply, Function.comp_apply, hR, hQ]
  rw [e]
  exact hK.add ((hK.comp_clm Q).smul (k - z))

theorem bij_I (hs : IsSelfAdjoint A) : Bij A I ∧ Bij A (-I) := by
  have hA := symmetric_of_isSelfAdjoint hs
  obtain ⟨h1, h2⟩ := (isSelfAdjoint_iff_top hA).1 hs
  have e1 : (fun x : A.domain => A x - I • (x : E)) = fun x : A.domain => A x + (-I) • (x : E) := by
    funext x; rw [sub_eq_add_neg, ← neg_smul]
  have e2 : (fun x : A.domain => A x - (-I) • (x : E)) = fun x : A.domain => A x + I • (x : E) := by
    funext x; rw [neg_smul, sub_neg_eq_add]
  unfold Bij
  rw [e1, e2]
  exact ⟨⟨injective_minus hA, image_eq_top.1 h2⟩, ⟨injective_plus hA, image_eq_top.1 h1⟩⟩

theorem isClosed_of (hs : IsSelfAdjoint A) : A.IsClosed :=
  isSelfAdjoint_def.1 hs ▸ Adjoint.adjoint_isClosed hs.dense_domain

/-- Step 2: the operator `S = (A - i)⁻¹ (A + i)⁻¹`, with what Step 3 needs. `P` is `(A + i)⁻¹`. -/
theorem exists_S (hs : IsSelfAdjoint A) (hK : HasCompactResolvent A) :
    ∃ S P : E →L[ℂ] E, IsCompactOperator S ∧ (S : E →ₗ[ℂ] E).IsSymmetric ∧ (∀ x, S x = 0 → x = 0) ∧
      (∀ x, P (S x) = S (P x)) ∧
      (∀ x, ∃ h : P x ∈ A.domain, A ⟨P x, h⟩ + I • P x = x) ∧
      (∀ x : A.domain, P (A x + I • (x : E)) = x) ∧
      ∀ x, ∃ h : S x ∈ A.domain, A ⟨S x, h⟩ - I • S x = P x := by
  obtain ⟨z, hz, hKz⟩ := hK
  have hA := symmetric_of_isSelfAdjoint hs
  have hc := isClosed_of hs
  obtain ⟨h1, h2⟩ := bij_I hs
  obtain ⟨Q, hQ⟩ := exists_res hc h1
  obtain ⟨P, hP⟩ := exists_res hc h2
  have Qr : ∀ y, ∃ h : Q y ∈ A.domain, A ⟨Q y, h⟩ - I • Q y = y := fun y => by
    rw [hQ]; exact ⟨res_mem h1 y, res_right h1 y⟩
  have Pr : ∀ y, ∃ h : P y ∈ A.domain, A ⟨P y, h⟩ + I • P y = y := fun y => by
    rw [hP]; refine ⟨res_mem h2 y, ?_⟩
    have := res_right h2 y
    rwa [neg_smul, sub_neg_eq_add] at this
  have Pl : ∀ x : A.domain, P (A x + I • (x : E)) = x := fun x => by
    have := res_left h2 x
    rwa [neg_smul, sub_neg_eq_add, ← hP] at this
  have cQ : IsCompactOperator Q := by
    have := partA hc hz hKz h1
    rwa [← funext hQ] at this
  -- the adjoint relation
  have adj : ∀ x y, ⟪P x, y⟫ = ⟪x, Q y⟫ := fun x y => by
    obtain ⟨hu, eu⟩ := Pr x
    obtain ⟨hv, ev⟩ := Qr y
    calc ⟪P x, y⟫ = ⟪P x, A ⟨Q y, hv⟩ - I • Q y⟫ := by rw [ev]
      _ = ⟪A ⟨P x, hu⟩ + I • P x, Q y⟫ := by
        rw [inner_sub_right, inner_add_left, inner_smul_left, inner_smul_right, Complex.conj_I]
        have := hA.inner_eq ⟨P x, hu⟩ ⟨Q y, hv⟩
        simp only at this
        rw [this]; ring
      _ = _ := by rw [eu]
  -- the inverse operators commute
  have comm : ∀ y, P (Q y) = Q (P y) := fun y => by
    have a := res_sub h1 h2 (fun x y => by simp only [← hQ, _root_.map_add])
      (fun c x => by simp only [← hQ, _root_.map_smul]) y
    have b := res_sub h2 h1 (fun x y => by simp only [← hP, _root_.map_add])
      (fun c x => by simp only [← hP, _root_.map_smul]) y
    simp only [← hP, ← hQ] at a b
    have e : (-I - I) • Q (P y) = (-I - I) • P (Q y) := by
      have a' : (-I - I) • Q (P y) = P y - Q y := by nth_rw 2 [a]; module
      have b' : (I - -I) • P (Q y) = Q y - P y := by nth_rw 2 [b]; module
      rw [a', show (-I - I) = -(I - -I) by ring, neg_smul, b']; module
    have ne : (-I - I) ≠ 0 := by
      rw [show (-I - I) = -(2 * I) by ring]; simp
    exact (smul_right_injective E ne e).symm
  refine ⟨Q ∘L P, P, cQ.comp_clm P, fun x y => ?_, fun x hx => ?_, fun x => ?_, Pr, Pl, fun x => ?_⟩
  · change ⟪Q (P x), y⟫ = ⟪x, Q (P y)⟫
    rw [← adj, ← comm x]
    have : ⟪P (Q x), y⟫ = ⟪Q x, Q y⟫ := adj _ _
    rw [comm, ← inner_conj_symm, ← adj, inner_conj_symm]
  · have hx : Q (P x) = 0 := hx
    have q0 : ∀ y, Q y = 0 → y = 0 := fun y h => by
      obtain ⟨hv, e⟩ := Qr y
      have : (⟨Q y, hv⟩ : A.domain) = 0 := Subtype.ext h
      rw [this, LinearPMap.map_zero, h, smul_zero, sub_zero] at e
      exact e.symm
    have p0 : P x = 0 := q0 _ hx
    obtain ⟨hv, e⟩ := Pr x
    have : (⟨P x, hv⟩ : A.domain) = 0 := Subtype.ext p0
    rw [this, LinearPMap.map_zero, p0, smul_zero, add_zero] at e
    exact e.symm
  · exact comm (P x)
  · exact Qr (P x)

end Inverse

/-! ### Step 3: the basis -/

section Basis

variable [CompleteSpace E] {A : E →ₗ.[ℂ] E}

/-- Step 3. A family of eigenvectors, indexed by the pairs of an eigenvalue `μ ≠ 0` of `S` and a
number up to the dimension of its eigenspace. -/
theorem exists_basis (hs : IsSelfAdjoint A) (hK : HasCompactResolvent A) :
    ∃ (ι : Type) (b : HilbertBasis ι ℂ E) (l : ι → ℝ), IsEigenbasis A b l := by
  obtain ⟨S, P, cS, sS, kS, comm, Pr, Pl, Sr⟩ := exists_S hs hK
  have hA := symmetric_of_isSelfAdjoint hs
  -- the spectral theorem for the compact operator `S`
  obtain ⟨-, findim, J, f, r, -, r0, hf, ⟨-, rlim, -⟩, -, ker⟩ :=
    HilbertSpaces.Spectral.spectral S sS (fun v C hv => by
      have hC := cS.isCompact_closure_image_closedBall (f := (S : E →ₗ[ℂ] E)) C
      obtain ⟨w, -, d, hd, hw⟩ := hC.tendsto_subseq (x := fun n => S (v n)) fun n =>
        subset_closure ⟨v n, by rw [mem_closedBall_zero_iff]; exact hv n, rfl⟩
      exact ⟨w, d, hd, hw⟩)
  let W : ℂ → Submodule ℂ E := fun μ => eigenspace (S : E →ₗ[ℂ] E) μ
  have mW : ∀ {μ x}, x ∈ W μ ↔ S x = μ • x := mem_eigenspace_iff
  -- an eigenvalue `μ ≠ 0` occurs among the numbers `r j`
  have occurs : ∀ μ : ℂ, ∀ x ∈ W μ, x ≠ 0 → ∃ j, μ = (r j : ℂ) := fun μ x hx x0 => by
    have : ¬ ∀ j, ⟪f j, x⟫ = 0 := fun h => x0 (kS x ((ker x).2 h))
    push Not at this
    obtain ⟨j, hj⟩ := this
    refine ⟨j, mul_right_cancel₀ hj ?_⟩
    have h1 : ⟪f j, S x⟫ = ⟪S (f j), x⟫ := (sS (f j) x).symm
    rw [mW.1 hx, hf, inner_smul_right, inner_smul_left] at h1
    rw [h1]; simp
  -- `A` maps the eigenspace to itself
  have dom : ∀ μ : ℂ, μ ≠ 0 → ∀ x ∈ W μ, x ∈ A.domain := fun μ h0 x hx => by
    obtain ⟨h, -⟩ := Sr x
    have : x = μ⁻¹ • S x := by rw [mW.1 hx, inv_smul_smul₀ h0]
    rw [this]; exact A.domain.smul_mem _ h
  have ASx : ∀ x, ∃ h : S x ∈ A.domain, A ⟨S x, h⟩ = P x + I • S x := fun x => by
    obtain ⟨h, e⟩ := Sr x; exact ⟨h, by rw [← e]; module⟩
  -- `μ A x = P x + i S x`
  have mA : ∀ μ (h0 : μ ≠ 0) x (hx : x ∈ W μ), μ • A ⟨x, dom μ h0 x hx⟩ = P x + I • S x := by
    intro μ h0 x hx
    obtain ⟨h, e⟩ := ASx x
    rw [← e, ← LinearPMap.map_smul]
    congr 1
    exact Subtype.ext (mW.1 hx).symm
  have inv : ∀ μ (h0 : μ ≠ 0) x (hx : x ∈ W μ), A ⟨x, dom μ h0 x hx⟩ ∈ W μ := by
    intro μ h0 x hx
    refine mW.2 ?_
    have e : A ⟨x, dom μ h0 x hx⟩ = μ⁻¹ • (P x + I • S x) := by
      rw [← mA μ h0 x hx, inv_smul_smul₀ h0]
    rw [e, _root_.map_smul, _root_.map_add, _root_.map_smul, ← comm, mW.1 hx]
    simp only [_root_.map_smul, mW.1 hx]
    module
  let D := {μ : ℂ // μ ≠ 0}
  let T : ∀ μ : D, W μ →ₗ[ℂ] W μ := fun μ =>
    { toFun := fun x => ⟨A ⟨x, dom μ μ.2 x x.2⟩, inv μ μ.2 x x.2⟩
      map_add' := fun x y => Subtype.ext
        (A.map_add ⟨x, dom μ μ.2 x x.2⟩ ⟨y, dom μ μ.2 y y.2⟩)
      map_smul' := fun c x => Subtype.ext (A.map_smul c ⟨x, dom μ μ.2 x x.2⟩) }
  have sT : ∀ μ, (T μ).IsSymmetric := fun μ x y =>
    hA.inner_eq ⟨x, dom μ μ.2 x x.2⟩ ⟨y, dom μ μ.2 y y.2⟩
  have fd : ∀ μ : D, FiniteDimensional ℂ (W μ) := fun μ => findim μ μ.2
  -- the spectral theorem in finite dimension
  let v : ∀ μ : D, OrthonormalBasis (Fin (Module.finrank ℂ (W μ))) ℂ (W μ) := fun μ =>
    (sT μ).eigenvectorBasis rfl
  let ev : ∀ μ : D, Fin (Module.finrank ℂ (W μ)) → ℝ := fun μ => (sT μ).eigenvalues rfl
  have hv : ∀ μ n, T μ (v μ n) = (ev μ n : ℂ) • v μ n := fun μ n =>
    (sT μ).apply_eigenvectorBasis rfl n
  let ι := Σ μ : D, Fin (Module.finrank ℂ (W μ))
  let e : ι → E := fun a => (v a.1 a.2 : E)
  have oe : Orthonormal ℂ e :=
    ((sS.orthogonalFamily_eigenspaces).comp (Subtype.val_injective (p := fun μ : ℂ => μ ≠ 0))
      ).orthonormal_sigma_orthonormal fun μ => (v μ).orthonormal
  have total : (Submodule.span ℂ (Set.range e))ᗮ = ⊥ := by
    rw [Submodule.eq_bot_iff]
    intro x hx
    have h1 : x ∈ (⨆ μ, W μ)ᗮ := by
      rw [Submodule.mem_orthogonal']
      intro y hy
      refine Submodule.iSup_induction W (motive := fun y => ⟪x, y⟫ = 0) hy (fun μ y hy => ?_)
        (inner_zero_right _) fun y z h h' => by rw [inner_add_right, h, h', add_zero]
      by_cases h0 : μ = 0
      · subst h0
        rw [mW, zero_smul] at hy
        rw [kS y hy, inner_zero_right]
      · have : y = ∑ n, ⟪v ⟨μ, h0⟩ n, ⟨y, hy⟩⟫ • (v ⟨μ, h0⟩ n : E) := by
          have := congrArg Subtype.val ((v ⟨μ, h0⟩).sum_repr' ⟨y, hy⟩)
          simpa using this.symm
        rw [this, inner_sum]
        refine Finset.sum_eq_zero fun n _ => ?_
        rw [inner_smul_right, (Submodule.mem_orthogonal' _ _).1 hx _
          (Submodule.subset_span ⟨⟨⟨μ, h0⟩, n⟩, rfl⟩), mul_zero]
    rw [ContinuousLinearMap.orthogonalComplement_iSup_eigenspaces_eq_bot cS sS] at h1
    simpa using h1
  let b := HilbertBasis.mkOfOrthogonalEqBot oe total
  have hb : ∀ a, b a = e a := fun a => congrFun (HilbertBasis.coe_mkOfOrthogonalEqBot oe total) a
  refine ⟨ι, b, fun a => ev a.1 a.2, fun a => ?_, fun s t => ?_⟩
  · rw [hb]
    exact ⟨dom _ a.1.2 _ (v a.1 a.2).2, congrArg Subtype.val (hv a.1 a.2)⟩
  · -- `(λ² + 1) μ = 1`
    have rel : ∀ a : ι, ((ev a.1 a.2 : ℂ) ^ 2 + 1) * (a.1 : ℂ) = 1 := fun a => by
      set x : E := e a with hx
      have xW : x ∈ W a.1 := (v a.1 a.2).2
      have x0 : x ≠ 0 := oe.ne_zero a
      have Ax : A ⟨x, dom _ a.1.2 _ xW⟩ = (ev a.1 a.2 : ℂ) • x := congrArg Subtype.val (hv a.1 a.2)
      have Px : P x = ((a.1 : ℂ) * (ev a.1 a.2 - I)) • x := by
        have := mA a.1 a.1.2 x xW
        rw [Ax, mW.1 xW] at this
        rw [mul_sub, sub_smul, mul_smul, this]; module
      have := Pl ⟨x, dom _ a.1.2 _ xW⟩
      simp only at this
      rw [Ax, ← add_smul, _root_.map_smul, Px, smul_smul] at this
      have h2 : ((ev a.1 a.2 : ℂ) + I) * ((a.1 : ℂ) * (ev a.1 a.2 - I)) = 1 := by
        refine smul_left_injective ℂ x0 ?_
        simpa using this
      linear_combination h2 + (a.1 : ℂ) * Complex.I_sq
    let M : ℝ := max |s| |t|
    have fin1 : {j | 1 / (M ^ 2 + 1) ≤ |r j|}.Finite := by
      have h : ∀ᶠ j in cofinite, |r j| < 1 / (M ^ 2 + 1) := by
        have := rlim.abs
        rw [abs_zero] at this
        exact this.eventually_lt_const (by positivity)
      refine (Filter.eventually_cofinite.1 h).subset fun j hj => ?_
      exact not_lt.2 hj
    let Q : Set D := {μ | ∃ j ∈ {j | 1 / (M ^ 2 + 1) ≤ |r j|}, (μ : ℂ) = r j}
    have finQ : Q.Finite := by
      refine Set.Finite.of_finite_image (f := Subtype.val) ((fin1.image fun j => (r j : ℂ)).subset ?_)
        Subtype.val_injective.injOn
      rintro _ ⟨μ, ⟨j, hj, e⟩, rfl⟩
      exact ⟨j, hj, e.symm⟩
    have finS := finQ.sigma
      (t := fun μ : D => (Set.univ : Set (Fin (Module.finrank ℂ (W μ))))) fun μ _ => Set.finite_univ
    refine finS.subset fun a ha => ⟨?_, trivial⟩
    obtain ⟨j, hj⟩ := occurs a.1 (e a) (v a.1 a.2).2 (oe.ne_zero a)
    refine ⟨j, ?_, hj⟩
    have hl : |ev a.1 a.2| ≤ M := abs_le_max_abs_abs ha.1 ha.2
    have h3 := rel a
    rw [hj] at h3
    have h4 : (ev a.1 a.2 ^ 2 + 1) * r j = 1 := by exact_mod_cast h3
    have h5 : ev a.1 a.2 ^ 2 ≤ M ^ 2 := by rw [← sq_abs]; gcongr
    change 1 / (M ^ 2 + 1) ≤ |r j|
    have h6 : (ev a.1 a.2 ^ 2 + 1) * |r j| = 1 := by
      rw [← abs_of_nonneg (show 0 ≤ ev a.1 a.2 ^ 2 + 1 by positivity), ← abs_mul, h4, abs_one]
    rw [div_le_iff₀ (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_right h5 (abs_nonneg (r j))]

end Basis

/-! ### Step 4: the domain -/

section Domain

variable [CompleteSpace E] {A : E →ₗ.[ℂ] E} {ι : Type*} {b : HilbertBasis ι ℂ E} {l : ι → ℝ}

/-- `⟨A x, e_n⟩ = λ_n ⟨x, e_n⟩`. -/
theorem coeff (hs : IsSelfAdjoint A) (hb : IsEigenbasis A b l) (x : A.domain) (n : ι) :
    ⟪b n, A x⟫ = l n * ⟪b n, (x : E)⟫ := by
  obtain ⟨h, e⟩ := hb.1 n
  have := (symmetric_of_isSelfAdjoint hs).inner_eq ⟨b n, h⟩ x
  rw [e, inner_smul_left, Complex.conj_ofReal] at this
  exact this.symm

theorem norm_coeff_sq (a : ℝ) (c : ℂ) : ‖(a : ℂ) * c‖ ^ 2 = a ^ 2 * ‖c‖ ^ 2 := by
  rw [norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs]

/-- Step 4: part (c) for `D(A)` and `A`. -/
theorem domain_iff (hs : IsSelfAdjoint A) (hb : IsEigenbasis A b l) (x : E) :
    x ∈ A.domain ↔ Summable fun n => l n ^ 2 * ‖⟪b n, x⟫‖ ^ 2 := by
  constructor
  · intro hx
    refine (b.summable_norm_inner_sq (A ⟨x, hx⟩)).congr fun n => ?_
    rw [coeff hs hb, norm_coeff_sq]
  · intro H
    -- the limit of the vectors `A x_N`
    have mem : Memℓp (fun n => (l n : ℂ) * ⟪b n, x⟫) 2 := by
      refine memℓp_gen ?_
      refine H.congr fun n => ?_
      rw [ENNReal.toReal_ofNat, Real.rpow_ofNat, norm_coeff_sq]
    have h1 := b.hasSum_repr x
    have h2 := b.hasSum_repr_symm ⟨_, mem⟩
    have step : ∀ s : Finset ι, (∑ n ∈ s, b.repr x n • b n,
        ∑ n ∈ s, ((l n : ℂ) * ⟪b n, x⟫) • b n) ∈ A.graph := fun s => by
      have : (∑ n ∈ s, b.repr x n • b n, ∑ n ∈ s, ((l n : ℂ) * ⟪b n, x⟫) • b n) =
          ∑ n ∈ s, ⟪b n, x⟫ • (b n, (l n : ℂ) • b n) := by
        refine Prod.ext ?_ ?_
        · rw [Prod.fst_sum]
          exact Finset.sum_congr rfl fun n _ => by rw [b.repr_apply_apply]; rfl
        · rw [Prod.snd_sum]
          exact Finset.sum_congr rfl fun n _ => by
            rw [Prod.smul_snd, smul_smul, mul_comm]
      rw [this]
      exact A.graph.sum_mem fun n _ => A.graph.smul_mem _ (mem_graph.2 (hb.1 n))
    exact (mem_graph.1 ((isClosed_of hs).mem_of_tendsto (h1.prodMk_nhds h2)
      (Eventually.of_forall step))).1

theorem expansion (hs : IsSelfAdjoint A) (hb : IsEigenbasis A b l) (x : A.domain) :
    HasSum (fun n => ((l n : ℂ) * ⟪b n, (x : E)⟫) • b n) (A x) := by
  have := b.hasSum_repr (A x)
  simpa only [b.repr_apply_apply, coeff hs hb] using this

/-! ### Step 5: bijective maps and the converse -/

omit [CompleteSpace E] in
theorem eq_of_coeff {x y : E} (h : ∀ n, ⟪b n, x⟫ = ⟪b n, y⟫) : x = y := by
  apply b.repr.injective
  refine lp.ext (funext fun n => ?_)
  rw [b.repr_apply_apply, b.repr_apply_apply, h]

omit [CompleteSpace E] in
/-- An operator with coefficients bounded by those of the identity. -/
theorem norm_le_of_coeff {x y : E} {C : ℝ} (hC : 0 ≤ C) (h : ∀ n, ‖⟪b n, y⟫‖ ≤ C * ‖⟪b n, x⟫‖) :
    ‖y‖ ≤ C * ‖x‖ := by
  refine (abs_le_of_sq_le_sq' ?_ (by positivity)).2
  rw [mul_pow, ← b.tsum_norm_inner_sq, ← b.tsum_norm_inner_sq, ← tsum_mul_left]
  refine (b.summable_norm_inner_sq y).tsum_le_tsum (fun n => ?_)
    ((b.summable_norm_inner_sq x).mul_left _)
  rw [← mul_pow]; exact pow_le_pow_left₀ (norm_nonneg _) (h n) 2

omit [CompleteSpace E] in
/-- The operator `y ↦ ∑ m_n ⟨y, e_n⟩ e_n` for a bounded family of numbers `m_n`. -/
theorem exists_diag (b : HilbertBasis ι ℂ E) {m : ι → ℂ} {C : ℝ} (hC : 0 ≤ C)
    (hm : ∀ n, ‖m n‖ ≤ C) : ∃ R : E →L[ℂ] E, ∀ y n, ⟪b n, R y⟫ = m n * ⟪b n, y⟫ := by
  have mem : ∀ y, Memℓp (fun n => m n * ⟪b n, y⟫) 2 := fun y => by
    refine memℓp_gen ?_
    refine ((b.summable_norm_inner_sq y).mul_left (C ^ 2)).of_nonneg_of_le
      (fun n => by positivity) fun n => ?_
    rw [ENNReal.toReal_ofNat, Real.rpow_ofNat, norm_mul, mul_pow]
    gcongr; exact hm n
  have c : ∀ y n, ⟪b n, b.repr.symm ⟨_, mem y⟩⟫ = m n * ⟪b n, y⟫ := fun y n => by
    rw [← b.repr_apply_apply, LinearIsometryEquiv.apply_symm_apply]; rfl
  let R : E →ₗ[ℂ] E :=
    { toFun := fun y => b.repr.symm ⟨_, mem y⟩
      map_add' := fun x y => eq_of_coeff (b := b) fun n => by
        rw [inner_add_right, c, c, c, inner_add_right, mul_add]
      map_smul' := fun a y => eq_of_coeff (b := b) fun n => by
        rw [RingHom.id_apply, inner_smul_right, c, c, inner_smul_right]; ring }
  exact ⟨R.mkContinuous C fun y => norm_le_of_coeff (b := b) hC fun n => by
    rw [show ⟪b n, R y⟫ = _ from c y n, norm_mul]; gcongr; exact hm n, c⟩

/-- A diagonal operator is compact if each `ε > 0` is exceeded by finitely many `|m_n|` only: it is
the limit of the operators given by finitely many terms. -/
theorem diag_compact {m : ι → ℂ} {R : E →L[ℂ] E} (hR : ∀ y n, ⟪b n, R y⟫ = m n * ⟪b n, y⟫)
    (fin : ∀ ε : ℝ, 0 < ε → {n | ε < ‖m n‖}.Finite) : IsCompactOperator R := by
  classical
  have ep : ∀ k : ℕ, (0 : ℝ) < 1 / ((k : ℝ) + 1) := fun k => by positivity
  let s : ℕ → Finset ι := fun k => (fin _ (ep k)).toFinset
  let R' : ℕ → E →L[ℂ] E := fun k => ∑ n ∈ s k, (innerSL ℂ (b n)).smulRight (m n • b n)
  have hR' : ∀ k y n, ⟪b n, R' k y⟫ = (if n ∈ s k then m n else 0) * ⟪b n, y⟫ := fun k y n => by
    have e : R' k y = ∑ j ∈ s k, ⟪b j, y⟫ • m j • b j := by simp [R', sum_apply]
    rw [e, inner_sum]
    have o : ∀ j, ⟪b n, b j⟫ = if n = j then 1 else 0 := fun j =>
      orthonormal_iff_ite.1 b.orthonormal n j
    simp only [inner_smul_right, o]
    by_cases hn : n ∈ s k
    · rw [Finset.sum_eq_single_of_mem n hn fun j _ hj => by simp [Ne.symm hj]]
      simp [hn, mul_comm]
    · rw [Finset.sum_eq_zero fun j hj => by
        have : n ≠ j := fun h => hn (h ▸ hj)
        simp [this]]
      simp [hn]
  have comp : ∀ k, IsCompactOperator (R' k) := fun k => by
    have : R' k ∈ compactOperator (RingHom.id ℂ) E E := Submodule.sum_mem _ fun n _ => by
      have h1 : IsCompactOperator (ContinuousLinearMap.toSpanSingleton ℂ (m n • b n)) :=
        isCompactOperator_of_locallyCompactSpace_rng _
      exact h1.comp_clm (innerSL ℂ (b n))
    exact this
  refine isCompactOperator_of_tendsto (F := R') (l := atTop) ?_ (Eventually.of_forall comp)
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero (fun _ => norm_nonneg _) (fun k => ?_) tendsto_one_div_add_atTop_nhds_zero_nat
  refine ContinuousLinearMap.opNorm_le_bound _ (ep k).le fun y => ?_
  refine norm_le_of_coeff (b := b) (ep k).le fun n => ?_
  rw [_root_.sub_apply, inner_sub_right, hR, hR', ← sub_mul, norm_mul]
  gcongr
  by_cases hn : n ∈ s k
  · simp only [hn, ite_true, sub_self, norm_zero]; exact (ep k).le
  · simp only [hn, ite_false, zero_sub, norm_neg]
    exact not_lt.1 fun h => hn ((fin _ (ep k)).mem_toFinset.2 h)

/-- Step 5. For `z` different from all `λ_n` the map `A - z` is bijective, and its inverse is
compact. -/
theorem converse (hs : IsSelfAdjoint A) (hb : IsEigenbasis A b l) {z : ℂ}
    (hz : ∀ n, z ≠ l n) : ∃ h : Bij A z, IsCompactOperator (res A z h) := by
  let m : ι → ℂ := fun n => ((l n : ℂ) - z)⁻¹
  have ne : ∀ n, (l n : ℂ) - z ≠ 0 := fun n => sub_ne_zero.2 (hz n).symm
  have near : ∀ d : ℝ, {n | ‖(l n : ℂ) - z‖ ≤ d}.Finite := fun d => by
    refine (hb.2 (z.re - d) (z.re + d)).subset fun n hn => ?_
    have h1 := (Complex.abs_re_le_norm ((l n : ℂ) - z)).trans hn
    rw [Complex.sub_re, Complex.ofReal_re] at h1
    have := abs_le.1 h1
    exact ⟨by linarith, by linarith⟩
  have fin : ∀ ε : ℝ, 0 < ε → {n | ε < ‖m n‖}.Finite := fun ε hε => by
    refine (near ε⁻¹).subset fun n hn => ?_
    have hn : ε < ‖((l n : ℂ) - z)⁻¹‖ := hn
    rw [norm_inv] at hn
    exact ((lt_inv_comm₀ hε (norm_pos_iff.2 (ne n))).1 hn).le
  -- the numbers `1 / (λ_n - z)` are bounded
  obtain ⟨C, hC, hm⟩ : ∃ C : ℝ, 0 ≤ C ∧ ∀ n, ‖m n‖ ≤ C := by
    let s := (fin 1 one_pos).toFinset
    refine ⟨1 + ∑ n ∈ s, ‖m n‖, by positivity, fun n => ?_⟩
    by_cases hn : n ∈ s
    · have := Finset.single_le_sum (f := fun n => ‖m n‖) (fun _ _ => norm_nonneg _) hn
      linarith
    · have h1 : ‖m n‖ ≤ 1 := not_lt.1 fun h => hn ((fin 1 one_pos).mem_toFinset.2 h)
      have : 0 ≤ ∑ n ∈ s, ‖m n‖ := Finset.sum_nonneg fun _ _ => norm_nonneg _
      linarith
  obtain ⟨R, hR⟩ := exists_diag b hC hm
  have lm : ∀ n, (l n : ℂ) * m n = 1 + z * m n := fun n => by
    have := ne n; simp only [m]; field_simp; ring
  have dom : ∀ y, R y ∈ A.domain := fun y => by
    refine (domain_iff hs hb _).2 ?_
    refine ((b.summable_norm_inner_sq y).mul_left ((1 + ‖z‖ * C) ^ 2)).of_nonneg_of_le
      (fun n => by positivity) fun n => ?_
    rw [← norm_coeff_sq, hR, ← mul_assoc, lm, norm_mul, mul_pow]
    gcongr
    calc _ ≤ ‖(1 : ℂ)‖ + ‖z * m n‖ := norm_add_le _ _
      _ ≤ _ := by rw [norm_one, norm_mul]; gcongr; exact hm n
  have right : ∀ y, A ⟨R y, dom y⟩ - z • R y = y := fun y => eq_of_coeff (b := b) fun n => by
    rw [inner_sub_right, inner_smul_right, coeff hs hb, hR]
    linear_combination ⟪b n, y⟫ * lm n
  have left : ∀ x : A.domain, R (A x - z • (x : E)) = x := fun x => eq_of_coeff (b := b) fun n => by
    rw [hR, inner_sub_right, inner_smul_right, coeff hs hb]
    linear_combination ⟪b n, (x : E)⟫ * lm n
  have bij : Bij A z := ⟨fun x y hxy => by
    have h := congrArg R hxy
    simp only [left] at h
    exact Subtype.ext h, fun y => ⟨⟨R y, dom y⟩, right y⟩⟩
  refine ⟨bij, ?_⟩
  have : res A z bij = R := funext fun y => by
    have h := left ⟨res A z bij y, res_mem bij y⟩
    rw [res_right] at h
    exact h.symm
  rw [this]
  exact diag_compact (b := b) hR fin

end Domain

/-! ### The basis as a finite or infinite sequence -/

theorem IsEigenbasis.countable [CompleteSpace E] {A : E →ₗ.[ℂ] E} {ι : Type*}
    {b : HilbertBasis ι ℂ E} {l : ι → ℝ}
    (hb : IsEigenbasis A b l) : Countable ι := by
  have : (Set.univ : Set ι) = ⋃ k : ℕ, {n | l n ∈ Set.Icc (-(k : ℝ)) k} := by
    refine (Set.eq_univ_of_forall fun n => Set.mem_iUnion.2 ?_).symm
    obtain ⟨k, hk⟩ := exists_nat_ge |l n|
    exact ⟨k, abs_le.1 hk⟩
  rw [← Set.countable_univ_iff, this]
  exact Set.countable_iUnion fun k => (hb.2 _ _).countable

theorem IsEigenbasis.reindex [CompleteSpace E] {A : E →ₗ.[ℂ] E} {ι κ : Type*}
    {b : HilbertBasis ι ℂ E} {l : ι → ℝ}
    (hb : IsEigenbasis A b l) (e : ι ≃ κ) : IsEigenbasis A (b.reindex e) (l ∘ e.symm) := by
  refine ⟨fun n => ?_, fun r s => ?_⟩
  · rw [b.reindex_apply]; exact hb.1 (e.symm n)
  · exact (hb.2 r s).preimage (f := e.symm) e.symm.injective.injOn

/-- **ana.unbounded.resolvent.proof.** Parts (a), (b) and (c), for every self-adjoint operator of a
complex Hilbert space. A sequence `e_1, e_2, …` is indexed by `Fin N` or by `ℕ`. -/
theorem resolvent [CompleteSpace E] (A : E →ₗ.[ℂ] E) (hA : IsSelfAdjoint A) :
    -- (a)
    (HasCompactResolvent A → ∀ (z : ℂ) (h : Bij A z), IsCompactOperator (res A z h)) ∧
    -- (b)
    (HasCompactResolvent A ↔
      (∃ (N : ℕ) (b : HilbertBasis (Fin N) ℂ E) (l : Fin N → ℝ), IsEigenbasis A b l) ∨
        ∃ (b : HilbertBasis ℕ ℂ E) (l : ℕ → ℝ), IsEigenbasis A b l) ∧
    -- (c)
    ∀ (ι : Type) (b : HilbertBasis ι ℂ E) (l : ι → ℝ), IsEigenbasis A b l →
      (∀ x, x ∈ A.domain ↔ Summable fun n => l n ^ 2 * ‖⟪b n, x⟫‖ ^ 2) ∧
      (∀ x : A.domain, HasSum (fun n => ((l n : ℂ) * ⟪b n, (x : E)⟫) • b n) (A x)) ∧
      ∀ z : ℂ, (∀ n, z ≠ l n) → Bij A z := by
  have conv : ∀ (ι : Type) (b : HilbertBasis ι ℂ E) (l : ι → ℝ), IsEigenbasis A b l →
      HasCompactResolvent A := fun ι b l hb => by
    obtain ⟨h, hK⟩ := converse hA hb (z := I) fun n h => by
      have := congrArg Complex.im h
      simp at this
    exact ⟨I, h, hK⟩
  refine ⟨fun ⟨z, h, hK⟩ k h' => partA (isClosed_of hA) h hK h', ⟨fun h => ?_, ?_⟩,
    fun ι b l hb => ⟨domain_iff hA hb, expansion hA hb, fun z hz => (converse hA hb hz).1⟩⟩
  · obtain ⟨ι, b, l, hb⟩ := exists_basis hA h
    have := hb.countable
    rcases finite_or_infinite ι with hf | hi
    · obtain ⟨N, ⟨e⟩⟩ := Finite.exists_equiv_fin ι
      exact Or.inl ⟨N, b.reindex e, l ∘ e.symm, hb.reindex e⟩
    · obtain ⟨e⟩ := nonempty_equiv_of_countable (α := ι) (β := ℕ)
      exact Or.inr ⟨b.reindex e, l ∘ e.symm, hb.reindex e⟩
  · rintro (⟨N, b, l, hb⟩ | ⟨b, l, hb⟩)
    · exact conv _ b l hb
    · exact conv _ b l hb

end Arche.Lessons.Unbounded.Resolvent
