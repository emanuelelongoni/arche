import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Convex.Combination
import Mathlib.Analysis.Convex.Join
import Mathlib.Analysis.Convex.StrictConvexBetween
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.LinearAlgebra.AffineSpace.Independent
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.NumberTheory.Real.Irrational
import Mathlib.Tactic

/-! Certificates for claims on the page of `geo.affine.map`. -/

set_option autoImplicit false

namespace Arche.Drills.Claims.AffineMapPageB

/-- `f` is affine: some linear map `L` of the shifts satisfies `f (P + v) = f P + L v` for all points
`P` and all shifts `v`. -/
def IsAffine (K : Type*) {V W X Y : Type*} [Field K] [AddCommGroup V] [Module K V]
    [AddCommGroup W] [Module K W] [AddTorsor V X] [AddTorsor W Y] (f : X → Y) : Prop :=
  ∃ L : V →ₗ[K] W, ∀ (P : X) (v : V), f (v +ᵥ P) = L v +ᵥ f P

/-- There is a map of the real line that respects sums, is `0` at `1` and is not `0` everywhere. -/
theorem exists_additive : ∃ f : ℝ →ₗ[ℚ] ℝ, f 1 = 0 ∧ f (√2) ≠ 0 := by
  have h : √2 ∉ Submodule.span ℚ {(1 : ℝ)} := by
    rw [Submodule.mem_span_singleton]
    rintro ⟨q, hq⟩
    exact irrational_sqrt_two ⟨q, by rw [← hq, Rat.smul_def, mul_one]⟩
  obtain ⟨g, hg, hg'⟩ := Submodule.exists_le_ker_of_notMem h
  refine ⟨(LinearMap.toSpanSingleton ℚ ℝ 1).comp g, ?_, ?_⟩
  · have : g 1 = 0 := hg' (Submodule.mem_span_singleton_self 1)
    simp [this]
  · simpa using hg

/-- `x ↦ x ^ 3` is a bijection of the real line. -/
theorem cube_bijective : Function.Bijective (fun x : ℝ => x ^ 3) :=
  ⟨(Odd.strictMono_pow (by decide : Odd 3)).injective,
    (continuous_pow 3).surjective (Filter.tendsto_pow_atTop (by norm_num)) <| by
      have h := Filter.tendsto_neg_atTop_atBot.comp <|
        (Filter.tendsto_pow_atTop (α := ℝ) (n := 3) (by norm_num)).comp
          Filter.tendsto_neg_atBot_atTop
      refine h.congr fun x => ?_
      simp only [Function.comp_apply]
      ring⟩

/-- `x ↦ x ^ 3` is not affine. -/
theorem cube_not_affine : ¬ IsAffine ℝ (fun x : ℝ => x ^ 3) := by
  rintro ⟨L, hL⟩
  have e : ∀ v : ℝ, v ^ 3 = L v := fun v => by simpa using hL 0 v
  have h := map_add L 1 1
  rw [← e, ← e] at h
  norm_num at h

/-- `geo.affine.map#changed-words`: a map of the real line that respects sums and midpoints and is
not affine; over a field with two elements every map respects the averages of two points, and the
product `x y` is not affine; `x ↦ x ^ 3` is a bijection of the real line and not affine; if the
shifts from one point are changed in a linear way, so are the shifts from every point, by the same
linear map. -/
theorem changed_words :
    (∃ f : ℝ → ℝ, (∀ x y, f (x + y) = f x + f y) ∧
      (∀ x y, f ((1 / 2 : ℝ) • x + (1 / 2 : ℝ) • y) = (1 / 2 : ℝ) • f x + (1 / 2 : ℝ) • f y) ∧
      ¬ IsAffine ℝ f) ∧
    (∀ (K : Type*) [Field K], Nat.card K = 2 →
      (∀ {V W : Type*} [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W] (f : V → W)
        (a b : K) (P Q : V), a + b = 1 → f (a • P + b • Q) = a • f P + b • f Q) ∧
      ∃ f : (Fin 2 → K) → K, ¬ IsAffine K f) ∧
    (Function.Bijective (fun x : ℝ => x ^ 3) ∧ ¬ IsAffine ℝ (fun x : ℝ => x ^ 3)) ∧
    (∀ {K V W X Y : Type*} [Field K] [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
      [AddTorsor V X] [AddTorsor W Y] (f : X → Y) (P : X) (L : V →ₗ[K] W),
      (∀ v : V, f (v +ᵥ P) -ᵥ f P = L v) → ∀ (Q : X) (v : V), f (v +ᵥ Q) -ᵥ f Q = L v) := by
  refine ⟨?_, ?_, ⟨cube_bijective, cube_not_affine⟩, ?_⟩
  · obtain ⟨f, h1, h2⟩ := exists_additive
    have half : ∀ x, f ((1 / 2 : ℝ) * x) = 1 / 2 * f x := fun x => by
      have := map_add f ((1 / 2 : ℝ) * x) ((1 / 2 : ℝ) * x)
      rw [show (1 / 2 : ℝ) * x + 1 / 2 * x = x by ring] at this
      linarith
    refine ⟨f, map_add f, fun x y => ?_, ?_⟩
    · simp only [smul_eq_mul, map_add, half]
    · rintro ⟨L, hL⟩
      have e : ∀ v, f v = L v := fun v => by simpa using hL 0 v
      apply h2
      rw [e, show (√2 : ℝ) = √2 • (1 : ℝ) by simp, map_smul, ← e, h1, smul_zero]
  · intro K _ hK
    refine ⟨fun f a b P Q hab => ?_, fun x => x 0 * x 1, ?_⟩
    · have h01 : ∀ x : K, x = 0 ∨ x = 1 := fun x => by
        obtain ⟨y, _, hy⟩ := (Nat.card_eq_two_iff' (0 : K)).1 hK
        by_cases hx : x = 0
        · exact Or.inl hx
        · exact Or.inr ((hy x hx).trans (hy 1 one_ne_zero).symm)
      rcases h01 a with rfl | rfl
      · obtain rfl : b = 1 := by simpa using hab
        simp
      · obtain rfl : b = 0 := by simpa using hab
        simp
    · rintro ⟨L, hL⟩
      have e : ∀ v : Fin 2 → K, v 0 * v 1 = L v := fun v => by simpa using hL 0 v
      have h := map_add L ![1, 0] ![0, 1]
      rw [← e, ← e, ← e] at h
      simp at h
  · intro K V W X Y _ _ _ _ _ _ _ f P L h Q v
    have h1 := h (Q -ᵥ P)
    have h2 := h (v + (Q -ᵥ P))
    rw [add_vadd, vsub_vadd, map_add] at h2
    rw [vsub_vadd] at h1
    rw [← vsub_sub_vsub_cancel_right _ _ (f P), h1, h2, add_sub_cancel_right]

/-- The block matrix with the rows `(A, b)` and `(0, 1)`. -/
def block {K : Type*} [Field K] {m n : ℕ} (A : Matrix (Fin m) (Fin n) K) (b : Fin m → K) :
    Matrix (Fin m ⊕ Unit) (Fin n ⊕ Unit) K :=
  Matrix.fromBlocks A (Matrix.replicateCol Unit b) 0 1

/-- `geo.affine.map#neighbours`: the affine maps of columns are the maps `x ↦ A x + b`, each for one
`A` and one `b`, and the block matrices send `(x, 1)` to `(A x + b, 1)` and are multiplied when the
maps are composed; an affine map between vector spaces is linear exactly if it sends `0` to `0`; an
affine map whose linear part is the identity is a translation, and the identity if a point is fixed;
a map with the same derivative everywhere is affine; `x ↦ 3 x + 2` does not respect sums. -/
theorem neighbours :
    (∀ {K : Type*} [Field K] {m n : ℕ},
      (∀ (A : Matrix (Fin m) (Fin n) K) (b : Fin m → K),
        IsAffine K (fun x : Fin n → K => A.mulVec x + b) ∧
        ∀ x : Fin n → K, (block A b).mulVec (Sum.elim x 1) = Sum.elim (A.mulVec x + b) 1) ∧
      (∀ f : (Fin n → K) → (Fin m → K), IsAffine K f →
        ∃! p : Matrix (Fin m) (Fin n) K × (Fin m → K), ∀ x, f x = p.1.mulVec x + p.2)) ∧
    (∀ {K : Type*} [Field K] {l m n : ℕ} (A : Matrix (Fin l) (Fin m) K) (b : Fin l → K)
      (C : Matrix (Fin m) (Fin n) K) (d : Fin m → K),
      ∃ (E : Matrix (Fin l) (Fin n) K) (e : Fin l → K), block A b * block C d = block E e ∧
        ∀ x, E.mulVec x + e = A.mulVec (C.mulVec x + d) + b) ∧
    (∀ {K V W : Type*} [Field K] [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
      (f : V → W), IsAffine K f → ((∃ L : V →ₗ[K] W, ∀ v, f v = L v) ↔ f 0 = 0)) ∧
    (∀ {K V X : Type*} [Field K] [AddCommGroup V] [Module K V] [AddTorsor V X] (f : X → X),
      (∀ (P : X) (v : V), f (v +ᵥ P) = (LinearMap.id : V →ₗ[K] V) v +ᵥ f P) →
        (∃ c : V, ∀ P, f P = c +ᵥ P) ∧ ((∃ P, f P = P) → f = id)) ∧
    (∀ {m n : ℕ} (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
      (L : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin m)),
      (∀ x, HasFDerivAt f L x) → IsAffine ℝ f) ∧
    ¬ ∀ x y : ℝ, 3 * (x + y) + 2 = (3 * x + 2) + (3 * y + 2) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro K _ m n
    refine ⟨fun A b => ⟨⟨A.mulVecLin, fun P v => ?_⟩, fun x => ?_⟩, ?_⟩
    · simp [Matrix.mulVec_add, add_assoc]
    · ext (i | i) <;>
        simp [block, Matrix.mulVec, dotProduct, Matrix.fromBlocks]
    · rintro f ⟨L, hL⟩
      have e : ∀ x, f x = (LinearMap.toMatrix' L).mulVec x + f 0 := fun x => by
        simpa [LinearMap.toMatrix'_mulVec] using hL 0 x
      refine ⟨(LinearMap.toMatrix' L, f 0), e, ?_⟩
      rintro ⟨A, b⟩ h
      have h : ∀ x, f x = A.mulVec x + b := h
      have hb : b = f 0 := by simpa using (h 0).symm
      refine Prod.ext (Matrix.ext_of_mulVec_single fun i => ?_) hb
      have := (h (Pi.single i 1)).symm.trans (e _)
      rw [hb] at this
      exact add_right_cancel this
  · intro K _ l m n A b C d
    refine ⟨A * C, A.mulVec d + b, ?_, fun x => ?_⟩
    · ext (i | i) (j | j) <;>
        simp [block, Matrix.mul_apply, Matrix.mulVec, dotProduct]
    · simp [Matrix.mulVec_add, add_assoc]
  · rintro K V W _ _ _ _ _ f ⟨L, hL⟩
    refine ⟨fun ⟨M, hM⟩ => by rw [hM, map_zero], fun h => ⟨L, fun v => ?_⟩⟩
    simpa [h] using hL 0 v
  · intro K V X _ _ _ _ f h
    have key : ∀ P Q : X, f Q = (f P -ᵥ P) +ᵥ Q := fun P Q => by
      have := h P (Q -ᵥ P)
      rw [vsub_vadd] at this
      rw [this, LinearMap.id_apply, ← vsub_vadd (f P) P, vadd_vsub, vadd_vadd, add_comm,
        ← vadd_vadd, vsub_vadd]
    refine ⟨?_, fun ⟨P, hP⟩ => funext fun Q => ?_⟩
    · obtain ⟨P⟩ := (inferInstance : Nonempty X)
      exact ⟨_, key P⟩
    · rw [key P Q, hP, vsub_self, zero_vadd, id]
  · intro m n f L h
    have h0 : ∀ x, HasFDerivAt (fun x => f x - L x) (0 : _ →L[ℝ] _) x := fun x => by
      have := (h x).sub L.hasFDerivAt
      rw [sub_self] at this
      exact this
    have c : ∀ x y, f x - L x = f y - L y :=
      is_const_of_fderiv_eq_zero (𝕜 := ℝ) (fun x => (h0 x).differentiableAt)
        (fun x => (h0 x).fderiv)
    refine ⟨L, fun P v => ?_⟩
    have := c (v + P) P
    rw [map_add, sub_eq_iff_eq_add] at this
    simp only [vadd_eq_add, ContinuousLinearMap.coe_coe]
    rw [this]
    abel
  · intro h
    have := h 0 0
    norm_num at this

/-- Going halfway to `A`. -/
noncomputable def half {V : Type*} [AddCommGroup V] [Module ℝ V] (A P : V) : V :=
  (1 / 2 : ℝ) • A + (1 / 2 : ℝ) • P

/-- The picture after `n` steps of the game of the three copies, begun with the full triangle. -/
noncomputable def picture {V : Type*} [AddCommGroup V] [Module ℝ V] (A B C : V) : ℕ → Set V
  | 0 => convexHull ℝ {A, B, C}
  | n + 1 => half A '' picture A B C n ∪ half B '' picture A B C n ∪ half C '' picture A B C n

/-- The points of the full triangle are averages of the corners with weights that are not
negative. -/
theorem weights {V : Type*} [AddCommGroup V] [Module ℝ V] {A B C P : V}
    (h : P ∈ convexHull ℝ {A, B, C}) :
    ∃ a b c : ℝ, 0 ≤ a ∧ 0 ≤ b ∧ 0 ≤ c ∧ a + b + c = 1 ∧ P = a • A + b • B + c • C := by
  rw [convexHull_insert (Set.insert_nonempty _ _), convexHull_pair] at h
  simp only [convexJoin_singleton_left, Set.mem_iUnion] at h
  obtain ⟨R, ⟨s, t, hs, ht, hst, rfl⟩, ⟨u, v, hu, hv, huv, rfl⟩⟩ := h
  refine ⟨u, v * s, v * t, hu, mul_nonneg hv hs, mul_nonneg hv ht, ?_, ?_⟩
  · rw [add_assoc, ← mul_add, hst, mul_one, huv]
  · rw [smul_add, smul_smul, smul_smul, add_assoc]

/-- `geo.affine.map#in-the-lace`: the midpoint of `B` and `C` is in the picture after every step,
and the average of the three corners with equal weights is not in the picture after the first. -/
theorem in_the_lace (A B C : EuclideanSpace ℝ (Fin 2)) (h : AffineIndependent ℝ ![A, B, C]) :
    (∀ n, midpoint ℝ B C ∈ picture A B C n) ∧
      (1 / 3 : ℝ) • A + (1 / 3 : ℝ) • B + (1 / 3 : ℝ) • C ∉ picture A B C 1 := by
  have hC : ∀ n, C ∈ picture A B C n := fun n => by
    induction n with
    | zero => exact subset_convexHull ℝ _ (by simp)
    | succ n ih => exact Or.inr ⟨C, ih, by rw [half, ← add_smul]; norm_num⟩
  refine ⟨fun n => ?_, ?_⟩
  · cases n with
    | zero =>
      exact (convex_convexHull ℝ _).midpoint_mem (subset_convexHull ℝ _ (by simp))
        (subset_convexHull ℝ _ (by simp))
    | succ n =>
      refine Or.inl (Or.inr ⟨C, hC n, ?_⟩)
      rw [half, midpoint_eq_smul_add, smul_add, invOf_eq_inv, one_div]
  · have ind : ∀ x y z : ℝ, x + y + z = 0 → x • A + y • B + z • C = 0 →
        x = 0 ∧ y = 0 ∧ z = 0 := fun x y z h0 h1 => by
      have := affineIndependent_iff.1 h Finset.univ ![x, y, z]
        (by simpa [Fin.sum_univ_three] using h0) (by simpa [Fin.sum_univ_three] using h1)
      exact ⟨this 0 (by simp), this 1 (by simp), this 2 (by simp)⟩
    rintro ((⟨P, hP, e⟩ | ⟨P, hP, e⟩) | ⟨P, hP, e⟩) <;>
      obtain ⟨a, b, c, ha, hb, hc, hs, rfl⟩ := weights hP <;>
      rw [half, ← sub_eq_zero] at e
    · have := (ind (1 / 2 + a / 2 - 1 / 3) (b / 2 - 1 / 3) (c / 2 - 1 / 3) (by linarith)
        (by rw [← e]; module)).1
      linarith
    · have := (ind (a / 2 - 1 / 3) (1 / 2 + b / 2 - 1 / 3) (c / 2 - 1 / 3) (by linarith)
        (by rw [← e]; module)).2.1
      linarith
    · have := (ind (a / 2 - 1 / 3) (b / 2 - 1 / 3) (1 / 2 + c / 2 - 1 / 3) (by linarith)
        (by rw [← e]; module)).2.2
      linarith

/-- `geo.affine.map#distances`: in the Euclidean plane the midpoint of `P` and `Q` is the only point
at half their distance from both, and a map of the plane to itself that keeps all distances is affine
and bijective. -/
theorem distances :
    (∀ P Q N : EuclideanSpace ℝ (Fin 2), ‖P - N‖ = 1 / 2 * ‖P - Q‖ →
      ‖N - Q‖ = 1 / 2 * ‖P - Q‖ → N = midpoint ℝ P Q) ∧
    (∀ f : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2),
      (∀ P Q, ‖f P - f Q‖ = ‖P - Q‖) → IsAffine ℝ f ∧ Function.Bijective f) := by
  refine ⟨fun P Q N h1 h2 => ?_, fun f hf => ?_⟩
  · apply eq_midpoint_of_dist_eq_half <;> simp only [dist_eq_norm] <;> linarith
  · have hi : Isometry f := Isometry.of_dist_eq fun P Q => by simpa only [dist_eq_norm] using hf P Q
    let g := hi.affineIsometryOfStrictConvexSpace.toAffineMap
    have hg : ⇑g = f := rfl
    refine ⟨⟨g.linear, fun P v => g.map_vadd P v⟩, hi.injective, ?_⟩
    rw [← hg, ← AffineMap.linear_surjective_iff, ← LinearMap.injective_iff_surjective,
      AffineMap.linear_injective_iff]
    exact hi.injective

end Arche.Drills.Claims.AffineMapPageB
