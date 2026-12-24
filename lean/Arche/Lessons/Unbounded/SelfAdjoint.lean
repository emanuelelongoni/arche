import Arche.Lessons.Unbounded.Adjoint

/-!
# How to recognise self-adjoint operators

Certificate for `ana.unbounded.self-adjoint.proof`: for a closed symmetric operator the images of
`A ± is` are closed, and they have no complement.
-/

namespace Arche.Lessons.Unbounded.SelfAdjoint

open LinearPMap Filter Topology Basics Closed Adjoint Complex

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

local notation "⟪" x ", " y "⟫" => inner ℂ x y

/-- `⟨A x, x⟩` is real for a symmetric operator. -/
theorem im_inner_self {A : E →ₗ.[ℂ] E} (hA : Symmetric A) (x : A.domain) :
    (⟪A x, (x : E)⟫).im = 0 := by
  rw [← conj_eq_iff_im, inner_conj_symm, hA.inner_eq]

/-- Step 1. The length formula `‖(A + is) x‖² = ‖A x‖² + s² ‖x‖²`, for every real `s`. -/
theorem norm_sq {A : E →ₗ.[ℂ] E} (hA : Symmetric A) (s : ℝ) (x : A.domain) :
    ‖A x + ((s : ℂ) * I) • (x : E)‖ ^ 2 = ‖A x‖ ^ 2 + s ^ 2 * ‖(x : E)‖ ^ 2 := by
  have mixed : (⟪A x, ((s : ℂ) * I) • (x : E)⟫).re = 0 := by
    rw [inner_smul_right, mul_re, im_inner_self hA]
    simp
  have h := norm_add_sq (𝕜 := ℂ) (A x) (((s : ℂ) * I) • (x : E))
  rw [h, norm_smul, norm_mul, norm_I, norm_real, mul_one, mul_pow, Real.norm_eq_abs, sq_abs]
  change _ + 2 * (⟪A x, ((s : ℂ) * I) • (x : E)⟫).re + _ = _
  rw [mixed]
  ring

theorem norm_le_image {A : E →ₗ.[ℂ] E} (hA : Symmetric A) (s : ℝ) (x : A.domain) :
    |s| * ‖(x : E)‖ ≤ ‖A x + ((s : ℂ) * I) • (x : E)‖ := by
  refine abs_le_of_sq_le_sq' ?_ (norm_nonneg _) |>.2
  rw [norm_sq hA, mul_pow, sq_abs]
  exact le_add_of_nonneg_left (sq_nonneg _)

theorem norm_apply_le_image {A : E →ₗ.[ℂ] E} (hA : Symmetric A) (s : ℝ) (x : A.domain) :
    ‖A x‖ ≤ ‖A x + ((s : ℂ) * I) • (x : E)‖ := by
  refine abs_le_of_sq_le_sq' ?_ (norm_nonneg _) |>.2
  rw [norm_sq hA]
  exact le_add_of_nonneg_right (by positivity)

/-- Step 1. `A + is` is injective for `s ≠ 0`. -/
theorem injective_image {A : E →ₗ.[ℂ] E} (hA : Symmetric A) {s : ℝ} (hs : s ≠ 0) :
    Function.Injective fun x : A.domain => A x + ((s : ℂ) * I) • (x : E) := by
  intro x y h
  have h0 : (shift A ((s : ℂ) * I)).toFun (x - y) = 0 :=
    (_root_.map_sub (shift A ((s : ℂ) * I)).toFun x y).trans (sub_eq_zero.2 h)
  have h1 := norm_le_image hA s (x - y)
  rw [show A (x - y) + ((s : ℂ) * I) • ((x - y : A.domain) : E) = 0 from h0, norm_zero] at h1
  have h2 : ‖((x - y : A.domain) : E)‖ = 0 :=
    le_antisymm (nonpos_of_mul_nonpos_right h1 (abs_pos.2 hs)) (norm_nonneg _)
  exact sub_eq_zero.1 (Subtype.ext (norm_eq_zero.1 h2))

variable [CompleteSpace E]

/-- Step 1. If `A` is closed, the image of `A + is` is closed. -/
theorem image_isClosed {A : E →ₗ.[ℂ] E} (hA : Symmetric A) (hc : A.IsClosed) {s : ℝ}
    (hs : s ≠ 0) : _root_.IsClosed (image A ((s : ℂ) * I) : Set E) := by
  refine IsSeqClosed.isClosed fun p y hp hl => ?_
  choose x hx using fun n => mem_image.1 (hp n)
  have hsub : ∀ m n, A (x m - x n) + ((s : ℂ) * I) • ((x m - x n : A.domain) : E) = p m - p n := by
    intro m n
    rw [← hx m, ← hx n]
    exact _root_.map_sub (shift A ((s : ℂ) * I)).toFun (x m) (x n)
  have hC := hl.cauchySeq
  -- the formula for differences shows that `x n` converges
  have hxC : CauchySeq fun n => (x n : E) := by
    rw [Metric.cauchySeq_iff] at hC ⊢
    intro ε hε
    obtain ⟨N, hN⟩ := hC (|s| * ε) (mul_pos (abs_pos.2 hs) hε)
    refine ⟨N, fun m hm n hn => ?_⟩
    have h := hN m hm n hn
    rw [dist_eq_norm, ← hsub] at h
    rw [dist_eq_norm]
    exact lt_of_mul_lt_mul_left ((norm_le_image hA s (x m - x n)).trans_lt h) (abs_nonneg s)
  obtain ⟨z, hz⟩ := cauchySeq_tendsto_of_complete hxC
  -- and so `A (x n)` converges
  have hAz : Tendsto (fun n => A (x n)) atTop (𝓝 (y - ((s : ℂ) * I) • z)) := by
    refine (hl.sub (hz.const_smul ((s : ℂ) * I))).congr fun n => ?_
    rw [← hx n, add_sub_cancel_right]
  obtain ⟨h, e⟩ := isClosed_iff.1 hc x z _ hz hAz
  exact mem_image.2 ⟨⟨z, h⟩, by rw [e, sub_add_cancel]⟩

/-- A closed image without complement is everything. -/
theorem image_eq_top_of_kernel {A : E →ₗ.[ℂ] E} (hA : Symmetric A) (hc : A.IsClosed) {s : ℝ}
    (hs : s ≠ 0) (hk : ∀ x : A†.domain, A† x = ((s : ℂ) * I) • (x : E) → (x : E) = 0) :
    image A ((s : ℂ) * I) = ⊤ := by
  have hcomp : (image A ((s : ℂ) * I))ᗮ = ⊥ := by
    rw [Submodule.eq_bot_iff]
    intro y hy
    obtain ⟨h, e⟩ := (mem_image_orthogonal hA.dense _ y).1 hy
    refine hk ⟨y, h⟩ ?_
    have : starRingEnd ℂ ((s : ℂ) * I) = -((s : ℂ) * I) := by simp
    rw [this, neg_smul, ← sub_eq_add_neg] at e
    exact sub_eq_zero.1 e
  rw [← (image_isClosed hA hc hs).submodule_topologicalClosure_eq,
    Submodule.topologicalClosure_eq_top_iff, hcomp]

/-- Step 2, (1) ⇒ (3), as in the first step of `ana.semigroups.stone.proof`: a vector orthogonal to
the image is an eigenvector of `A` for a number that is not real. -/
theorem image_eq_top_of_isSelfAdjoint {A : E →ₗ.[ℂ] E} (h : IsSelfAdjoint A) {s : ℝ}
    (hs : s ≠ 0) : image A ((s : ℂ) * I) = ⊤ := by
  have hA := symmetric_of_isSelfAdjoint h
  have he : A† = A := isSelfAdjoint_def.1 h
  have hc : A.IsClosed := he ▸ Adjoint.adjoint_isClosed hA.dense
  refine image_eq_top_of_kernel hA hc hs ?_
  rw [he]
  intro x hx
  have hr := im_inner_self hA x
  rw [hx, inner_smul_left, inner_self_eq_norm_sq_to_K] at hr
  have : s * ‖(x : E)‖ ^ 2 = 0 := by
    have h2 : (starRingEnd ℂ ((s : ℂ) * I) * ((‖(x : E)‖ : ℂ) ^ 2)).im = -(s * ‖(x : E)‖ ^ 2) := by
      rw [← ofReal_pow, im_mul_ofReal]
      simp
    have h3 := h2.symm.trans hr
    linarith
  exact norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 ((mul_eq_zero.1 this).resolve_left hs))

/-- Step 2, (3) ⇒ (1), as in the first step of `ana.semigroups.stone.proof`. -/
theorem isSelfAdjoint_of_image {A : E →ₗ.[ℂ] E} (hA : Symmetric A) {c : ℂ}
    (h1 : image A c = ⊤) (h2 : image A (starRingEnd ℂ c) = ⊤) : IsSelfAdjoint A := by
  refine isSelfAdjoint_of_domain hA fun y hy => ?_
  obtain ⟨w, hw⟩ := image_eq_top.1 h2 (A† ⟨y, hy⟩ + starRingEnd ℂ c • y)
  have key : ∀ x : A.domain, ⟪A x + c • (x : E), y⟫ = ⟪A x + c • (x : E), (w : E)⟫ := by
    intro x
    calc ⟪A x + c • (x : E), y⟫ = ⟪(x : E), A† ⟨y, hy⟩ + starRingEnd ℂ c • y⟫ := by
          rw [inner_add_left, inner_smul_left, inner_add_right, inner_smul_right,
            inner_adjoint hA.dense x ⟨y, hy⟩]
      _ = ⟪(x : E), A w + starRingEnd ℂ c • (w : E)⟫ := by rw [← hw]
      _ = ⟪A x + c • (x : E), (w : E)⟫ := by
          rw [inner_add_left, inner_smul_left, inner_add_right, inner_smul_right, hA.inner_eq]
  have e : y = w := by
    refine ext_inner_left ℂ fun v => ?_
    obtain ⟨x, rfl⟩ := image_eq_top.1 h1 v
    exact key x
  rw [e]
  exact w.2

theorem conj_mul_I (s : ℝ) : starRingEnd ℂ ((s : ℂ) * I) = ((-s : ℝ) : ℂ) * I := by simp

/-- The equivalence of (1) and (3). -/
theorem isSelfAdjoint_iff_image {A : E →ₗ.[ℂ] E} (hA : Symmetric A) {s : ℝ} (hs : s ≠ 0) :
    IsSelfAdjoint A ↔ image A ((s : ℂ) * I) = ⊤ ∧ image A (((-s : ℝ) : ℂ) * I) = ⊤ :=
  ⟨fun h => ⟨image_eq_top_of_isSelfAdjoint h hs,
    image_eq_top_of_isSelfAdjoint h (neg_ne_zero.2 hs)⟩,
    fun h => isSelfAdjoint_of_image hA h.1 (by rw [conj_mul_I]; exact h.2)⟩

/-- Step 2, (3) ⇒ (2) for one sign: the kernel of `A* - is` is perpendicular to the image of
`A + is`, which is everything. -/
theorem kernel_of_image {A : E →ₗ.[ℂ] E} (hA : Symmetric A) {s : ℝ}
    (h : image A ((s : ℂ) * I) = ⊤) (x : A†.domain) (hx : A† x = ((s : ℂ) * I) • (x : E)) :
    (x : E) = 0 := by
  have h1 : (x : E) ∈ (image A ((s : ℂ) * I))ᗮ := by
    refine (mem_image_orthogonal hA.dense _ _).2 ⟨x.2, ?_⟩
    rw [hx, conj_mul_I, ← add_smul]
    simp
  rw [h, Submodule.top_orthogonal_eq_bot] at h1
  exact h1

/-- Step 3. The image of `Ā + is` is the closure of the image of `A + is`. -/
theorem image_closure {A : E →ₗ.[ℂ] E} (hA : Symmetric A) {s : ℝ} (hs : s ≠ 0) :
    image A.closure ((s : ℂ) * I) = (image A ((s : ℂ) * I)).topologicalClosure := by
  have hcl := symmetric_isClosable hA
  refine le_antisymm ?_ (Submodule.topologicalClosure_minimal _ ?_
    (image_isClosed (symmetric_closure hA) (closure_isClosed hcl) hs))
  · rintro _ ⟨x, rfl⟩
    obtain ⟨u, hu, hu'⟩ := exists_seq hcl x
    rw [← SetLike.mem_coe, Submodule.topologicalClosure_coe]
    exact mem_closure_of_tendsto (hu'.add (hu.const_smul ((s : ℂ) * I)))
      (Eventually.of_forall fun n => ⟨u n, rfl⟩)
  · rintro _ ⟨x, rfl⟩
    obtain ⟨h, e⟩ := le_iff.1 A.le_closure x
    exact ⟨⟨x, h⟩, congrArg (· + ((s : ℂ) * I) • (x : E)) e⟩

/-- Step 3. The criterion for the closure. -/
theorem closure_isSelfAdjoint_iff {A : E →ₗ.[ℂ] E} (hA : Symmetric A) {s : ℝ} (hs : s ≠ 0) :
    IsSelfAdjoint A.closure ↔ Dense (image A ((s : ℂ) * I) : Set E) ∧
      Dense (image A (((-s : ℝ) : ℂ) * I) : Set E) := by
  rw [isSelfAdjoint_iff_image (symmetric_closure hA) hs, image_closure hA hs,
    image_closure hA (neg_ne_zero.2 hs), Submodule.dense_iff_topologicalClosure_eq_top,
    Submodule.dense_iff_topologicalClosure_eq_top]

/-- Step 3. A self-adjoint closure is the only self-adjoint extension. -/
theorem eq_closure {A B : E →ₗ.[ℂ] E} (hA : Symmetric A) (h : IsSelfAdjoint A.closure)
    (hB : IsSelfAdjoint B) (hAB : A ≤ B) : B = A.closure := by
  have hBc : B.IsClosed := isSelfAdjoint_def.1 hB ▸ Adjoint.adjoint_isClosed hB.dense_domain
  have h1 : A.closure ≤ B := closure_le (symmetric_isClosable hA) hBc hAB
  refine le_antisymm ?_ h1
  have h2 := adjoint_anti h.dense_domain h1
  rwa [isSelfAdjoint_def.1 hB, isSelfAdjoint_def.1 h] at h2

/-- Step 4. One real number is enough. -/
theorem isSelfAdjoint_of_real {A : E →ₗ.[ℂ] E} (hA : Symmetric A) {r : ℝ}
    (h : image A (r : ℂ) = ⊤) : IsSelfAdjoint A := by
  refine isSelfAdjoint_of_domain hA fun y hy => ?_
  obtain ⟨w, hw⟩ := image_eq_top.1 h (A† ⟨y, hy⟩ + (r : ℂ) • y)
  have key : ∀ x : A.domain, ⟪A x + (r : ℂ) • (x : E), y⟫ = ⟪A x + (r : ℂ) • (x : E), (w : E)⟫ := by
    intro x
    calc ⟪A x + (r : ℂ) • (x : E), y⟫ = ⟪(x : E), A† ⟨y, hy⟩ + (r : ℂ) • y⟫ := by
          rw [inner_add_left, inner_smul_left, inner_add_right, inner_smul_right,
            inner_adjoint hA.dense x ⟨y, hy⟩, conj_ofReal]
      _ = ⟪(x : E), A w + (r : ℂ) • (w : E)⟫ := by rw [← hw]
      _ = ⟪A x + (r : ℂ) • (x : E), (w : E)⟫ := by
          rw [inner_add_left, inner_smul_left, inner_add_right, inner_smul_right, hA.inner_eq,
            conj_ofReal]
  have e : y = w := by
    refine ext_inner_left ℂ fun v => ?_
    obtain ⟨x, rfl⟩ := image_eq_top.1 h v
    exact key x
  rw [e]
  exact w.2

omit [CompleteSpace E] in
/-- The map `A - is`, written with a minus sign. -/
theorem sub_eq (A : E →ₗ.[ℂ] E) (s : ℝ) (x : A.domain) :
    A x - ((s : ℂ) * I) • (x : E) = A x + (((-s : ℝ) : ℂ) * I) • (x : E) := by
  rw [ofReal_neg, neg_mul, neg_smul, sub_eq_add_neg]

/-- **ana.unbounded.self-adjoint.proof.** Parts (a), (b), (c) for every symmetric operator in a
complex Hilbert space, every `s > 0` and every real `r`. -/
theorem selfAdjoint (A : E →ₗ.[ℂ] E) (hA : Symmetric A) (s : ℝ) (hs : 0 < s) :
    -- (a)
    [IsSelfAdjoint A,
      A.IsClosed ∧ (∀ x : A†.domain, A† x = ((s : ℂ) * I) • (x : E) → (x : E) = 0) ∧
        ∀ x : A†.domain, A† x = -(((s : ℂ) * I) • (x : E)) → (x : E) = 0,
      (Function.Surjective fun x : A.domain => A x + ((s : ℂ) * I) • (x : E)) ∧
        Function.Surjective fun x : A.domain => A x - ((s : ℂ) * I) • (x : E)].TFAE ∧
    -- (b)
    ((IsSelfAdjoint A.closure ↔
        DenseRange (fun x : A.domain => A x + ((s : ℂ) * I) • (x : E)) ∧
        DenseRange fun x : A.domain => A x - ((s : ℂ) * I) • (x : E)) ∧
      (IsSelfAdjoint A.closure → ∀ B : E →ₗ.[ℂ] E, IsSelfAdjoint B ∧ A ≤ B ↔ B = A.closure)) ∧
    -- (c)
    ∀ r : ℝ, (Function.Surjective fun x : A.domain => A x + (r : ℂ) • (x : E)) →
      IsSelfAdjoint A := by
  have hs' := hs.ne'
  have hn : -s ≠ 0 := neg_ne_zero.2 hs'
  have hneg : ∀ x : E, -(((s : ℂ) * I) • x) = (((-s : ℝ) : ℂ) * I) • x := fun x => by
    rw [ofReal_neg, neg_mul, neg_smul]
  simp only [sub_eq, hneg]
  refine ⟨?_, ⟨closure_isSelfAdjoint_iff hA hs', fun h B => ⟨fun ⟨hB, hAB⟩ =>
    eq_closure hA h hB hAB, ?_⟩⟩, fun r h => isSelfAdjoint_of_real hA (image_eq_top.2 h)⟩
  · have h13 := isSelfAdjoint_iff_image hA hs'
    rw [image_eq_top, image_eq_top] at h13
    tfae_have 1 ↔ 3 := h13
    tfae_have 1 → 2 := by
      intro h
      refine ⟨isSelfAdjoint_def.1 h ▸ Adjoint.adjoint_isClosed hA.dense, ?_, ?_⟩
      · exact kernel_of_image hA (image_eq_top.2 (h13.1 h).1)
      · exact kernel_of_image hA (image_eq_top.2 (h13.1 h).2)
    tfae_have 2 → 3 := fun ⟨hc, h1, h2⟩ =>
      ⟨image_eq_top.1 (image_eq_top_of_kernel hA hc hs' h1),
        image_eq_top.1 (image_eq_top_of_kernel hA hc hn h2)⟩
    tfae_finish
  · rintro rfl
    exact ⟨h, A.le_closure⟩

end Arche.Lessons.Unbounded.SelfAdjoint
