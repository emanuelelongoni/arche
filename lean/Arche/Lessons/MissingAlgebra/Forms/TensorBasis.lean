import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.LinearAlgebra.Dual.Defs
import Mathlib.Tactic
import Arche.Lessons.Linear.Tensor

namespace Arche.Lessons.MissingAlgebra.Forms.TensorBasis
open Module Arche.Lessons.Linear.Tensor

noncomputable section
variable {K V W X : Type*} [Field K] [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
  [AddCommGroup X] [Module K X]

/-- Step 1. A bilinear map vanishes on the relations, so it factors, and in one way only. -/
lemma factor (f : V → W → X) (hf : IsBilinear K f) :
    ∃! σ : Tensor K V W →ₗ[K] X, ∀ v w, σ (tmul K v w) = f v w := by
  let F : ((V × W) →₀ K) →ₗ[K] X := Finsupp.linearCombination K fun p => f p.1 p.2
  have val (v w) : F (Finsupp.single (v, w) 1) = f v w := by simp [F]
  have kills : Submodule.span K (relations K V W) ≤ LinearMap.ker F := by
    refine Submodule.span_le.mpr ?_
    rintro _ (⟨a, b, u, u', v, rfl⟩ | ⟨a, b, u, v, v', rfl⟩)
    · change F _ = 0
      rw [map_sub, map_sub, map_smul, map_smul, val, val, val, hf.1]
      abel
    · change F _ = 0
      rw [map_sub, map_sub, map_smul, map_smul, val, val, val, hf.2]
      abel
  refine ⟨Submodule.liftQ _ F kills, val, fun τ hτ => LinearMap.ext fun x => ?_⟩
  -- The elementary tensors span.
  obtain ⟨n, r, v, w, rfl⟩ := (spans K V W).1 x
  simp only [map_sum, map_smul, hτ]
  exact Finset.sum_congr rfl fun i _ => congrArg _ (val _ _).symm

/-- `v ⊗ w` as a linear map in `v`. -/
def leftMap (w : W) : V →ₗ[K] Tensor K V W where
  toFun v := tmul K v w
  map_add' v v' := by simpa using (tmul_bilinear K V W).1 1 1 v v' w
  map_smul' a v := by simpa using (tmul_bilinear K V W).1 a 0 v 0 w

/-- `v ⊗ w` as a linear map in `w`. -/
def rightMap (v : V) : W →ₗ[K] Tensor K V W where
  toFun w := tmul K v w
  map_add' w w' := by simpa using (tmul_bilinear K V W).2 1 1 v w w'
  map_smul' a w := by simpa using (tmul_bilinear K V W).2 a 0 v w 0

variable {I J : Type*} (v : Basis I K V) (w : Basis J K W)

/-- Step 2, the span. -/
lemma spanning : ⊤ ≤ Submodule.span K (Set.range fun p : I × J => tmul K (v p.1) (w p.2)) := by
  intro t _
  obtain ⟨n, r, x, y, rfl⟩ := (spans K V W).1 t
  refine Submodule.sum_mem _ fun m _ => Submodule.smul_mem _ _ ?_
  have e : tmul K (x m) (y m) = ∑ i ∈ (v.repr (x m)).support, ∑ j ∈ (w.repr (y m)).support,
      (v.repr (x m) i * w.repr (y m) j) • tmul K (v i) (w j) := by
    calc tmul K (x m) (y m) = leftMap (y m) (x m) := rfl
      _ = ∑ i ∈ (v.repr (x m)).support, v.repr (x m) i • rightMap (v i) (y m) := by
        conv_lhs => rw [← v.linearCombination_repr (x m)]
        rw [Finsupp.linearCombination_apply, Finsupp.sum, map_sum]
        exact Finset.sum_congr rfl fun i _ => map_smul _ _ _
      _ = _ := by
        refine Finset.sum_congr rfl fun i _ => ?_
        conv_lhs => rw [← w.linearCombination_repr (y m)]
        rw [Finsupp.linearCombination_apply, Finsupp.sum, map_sum, Finset.smul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [map_smul, smul_smul]
        rfl
  rw [e]
  exact Submodule.sum_mem _ fun i _ => Submodule.sum_mem _ fun j _ =>
    Submodule.smul_mem _ _ (Submodule.subset_span ⟨(i, j), rfl⟩)

/-- Step 2, the independence: the product of two coefficients reads off one coefficient. -/
lemma independent : LinearIndependent K fun p : I × J => tmul K (v p.1) (w p.2) := by
  classical
  rw [linearIndependent_iff']
  rintro s c zero ⟨k, l⟩ mem
  obtain ⟨σ, hσ, _⟩ := factor (K := K) (fun x y => v.repr x k * w.repr y l)
    ⟨fun a b x x' y => by simp; ring, fun a b x y y' => by simp; ring⟩
  have h := congrArg σ zero
  rw [map_sum, map_zero, Finset.sum_eq_single (k, l)] at h
  · simpa [hσ] using h
  · rintro ⟨i, j⟩ _ ne
    rw [map_smul, hσ, Basis.repr_self, Basis.repr_self, Finsupp.single_apply, Finsupp.single_apply]
    by_cases hi : i = k
    · have : j ≠ l := fun hj => ne (by rw [hi, hj])
      simp [this.symm]
    · simp [Ne.symm hi]
  · exact fun no => (no mem).elim

/-- Part (a). The vectors `v i ⊗ w j` as a basis. -/
def basis : Basis (I × J) K (Tensor K V W) := Basis.mk (independent v w) (spanning v w)

lemma basis_apply (i : I) (j : J) : basis v w (i, j) = tmul K (v i) (w j) := by
  simp [basis]

variable (K V W) in
/-- The bilinear map behind `Φ`. -/
def pairing (f : Dual K V) (w : W) : V →ₗ[K] W := f.smulRight w

lemma pairing_bilinear : IsBilinear K (pairing K V W) :=
  ⟨fun a b f f' w => LinearMap.ext fun x => by simp [pairing, add_smul, mul_smul],
    fun a b f w w' => LinearMap.ext fun x => by simp [pairing, smul_comm (f x)]⟩

/-- `Φ(f ⊗ w)(v) = f(v) w`. -/
def IsPhi (Φ : Tensor K (Dual K V) W →ₗ[K] V →ₗ[K] W) : Prop :=
  ∀ f w x, Φ (tmul K f w) x = f x • w

/-- Step 3. `Φ` exists and is unique. -/
lemma phi_exists : ∃! Φ : Tensor K (Dual K V) W →ₗ[K] V →ₗ[K] W, IsPhi Φ := by
  obtain ⟨Φ, h, u⟩ := factor (pairing K V W) pairing_bilinear
  exact ⟨Φ, fun f w x => by rw [h]; rfl,
    fun Ψ hΨ => u Ψ fun f w => LinearMap.ext fun x => hΨ f w x⟩

variable {Φ : Tensor K (Dual K V) W →ₗ[K] V →ₗ[K] W}

/-- Terms with the same basis vector are collected. -/
lemma collect (w : Basis J K W) (t : Tensor K (Dual K V) W) :
    ∃ (s : Finset J) (f : J → Dual K V), t = ∑ j ∈ s, tmul K (f j) (w j) := by
  classical
  obtain ⟨n, r, x, y, rfl⟩ := (spans K (Dual K V) W).1 t
  let s := Finset.univ.biUnion fun m => (w.repr (y m)).support
  refine ⟨s, fun j => ∑ m, (r m * w.repr (y m) j) • x m, ?_⟩
  have e (m : Fin n) : tmul K (x m) (y m) = ∑ j ∈ s, w.repr (y m) j • tmul K (x m) (w j) := by
    change rightMap (x m) (y m) = _
    conv_lhs => rw [← w.linearCombination_repr (y m)]
    rw [Finsupp.linearCombination_apply, Finsupp.sum_of_support_subset (s := s) _
      (fun j hj => Finset.mem_biUnion.mpr ⟨m, Finset.mem_univ _, hj⟩) _ (by simp), map_sum]
    exact Finset.sum_congr rfl fun j _ => map_smul _ _ _
  have c (j : J) : tmul K (∑ m, (r m * w.repr (y m) j) • x m) (w j) =
      ∑ m, (r m * w.repr (y m) j) • tmul K (x m) (w j) := by
    change leftMap (w j) _ = _
    rw [map_sum]
    exact Finset.sum_congr rfl fun m _ => map_smul _ _ _
  simp only [c, e, Finset.smul_sum, smul_smul]
  exact Finset.sum_comm

/-- Step 3. `Φ` is injective. -/
lemma phi_injective (h : IsPhi Φ) : Function.Injective Φ := by
  let w := Basis.ofVectorSpace K W
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro t ht
  obtain ⟨s, f, rfl⟩ := collect w t
  have each (x : V) (j) (hj : j ∈ s) : f j x = 0 := by
    have z := DFunLike.congr_fun ht x
    simp only [map_sum, LinearMap.sum_apply, h _ _ _, LinearMap.zero_apply] at z
    exact linearIndependent_iff'.mp w.linearIndependent s (fun j => f j x) z j hj
  refine Finset.sum_eq_zero fun j hj => ?_
  rw [show f j = 0 from LinearMap.ext fun x => each x j hj]
  exact map_zero (leftMap (w j))

/-- Step 4. The image consists of the maps with an image of finite dimension. -/
lemma phi_image (h : IsPhi Φ) (T : V →ₗ[K] W) :
    T ∈ LinearMap.range Φ ↔ FiniteDimensional K (LinearMap.range T) := by
  constructor
  · rintro ⟨t, rfl⟩
    obtain ⟨n, r, f, x, rfl⟩ := (spans K (Dual K V) W).1 t
    have : FiniteDimensional K (Submodule.span K (Set.range x)) :=
      FiniteDimensional.span_of_finite K (Set.finite_range x)
    refine Submodule.finiteDimensional_of_le (S₂ := Submodule.span K (Set.range x)) ?_
    rintro _ ⟨y, rfl⟩
    simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, h _ _ _]
    exact Submodule.sum_mem _ fun m _ => Submodule.smul_mem _ _ (Submodule.smul_mem _ _
      (Submodule.subset_span ⟨m, rfl⟩))
  · intro fin
    let x := Module.finBasis K (LinearMap.range T)
    let f (m) : Dual K V := (x.coord m).comp T.rangeRestrict
    refine ⟨∑ m, tmul K (f m) (x m : W), LinearMap.ext fun y => ?_⟩
    simp only [map_sum, LinearMap.sum_apply, h _ _ _]
    have := congrArg Subtype.val (x.sum_repr (T.rangeRestrict y))
    rw [Submodule.coe_sum] at this
    exact this

/-- Step 5. `Φ` is onto exactly if one of the spaces has finite dimension. -/
lemma phi_surjective (h : IsPhi Φ) :
    Function.Surjective Φ ↔ FiniteDimensional K V ∨ FiniteDimensional K W := by
  classical
  rw [← LinearMap.range_eq_top]
  constructor
  · intro onto
    by_contra! no
    obtain ⟨nv, nw⟩ := no
    let v := Basis.ofVectorSpace K V
    let w := Basis.ofVectorSpace K W
    have : Infinite (Basis.ofVectorSpaceIndex K V) := by
      by_contra fin
      have := not_infinite_iff_finite.mp fin
      exact nv (Module.Finite.of_basis v)
    have : Infinite (Basis.ofVectorSpaceIndex K W) := by
      by_contra fin
      have := not_infinite_iff_finite.mp fin
      exact nw (Module.Finite.of_basis w)
    let i := Infinite.natEmbedding (Basis.ofVectorSpaceIndex K V)
    let j := Infinite.natEmbedding (Basis.ofVectorSpaceIndex K W)
    let T : V →ₗ[K] W := v.constr K fun a => if c : ∃ m, i m = a then w (j c.choose) else 0
    have val (m : ℕ) : T (v (i m)) = w (j m) := by
      have c : ∃ m', i m' = i m := ⟨m, rfl⟩
      rw [Basis.constr_basis, dite_eq_left c, i.injective c.choose_spec]
    have fin : FiniteDimensional K (LinearMap.range T) := (phi_image h T).mp (onto ▸ trivial)
    have ind : LinearIndependent K fun m : ℕ => (⟨w (j m), v (i m), val m⟩ : LinearMap.range T) :=
      LinearIndependent.of_comp (LinearMap.range T).subtype
        (w.linearIndependent.comp j j.injective)
    exact not_finite_iff_infinite.mpr inferInstance (LinearIndependent.finite ind)
  · intro fin
    refine eq_top_iff.mpr fun T _ => (phi_image h T).mpr ?_
    rcases fin with fin | fin <;> infer_instance

/-- lin.multilinear.tensor-basis.proof. Parts (a), (b), (c) for the quotient of the free space on
the pairs by the relations of bilinearity. -/
theorem tensorBasis (v : Basis I K V) (w : Basis J K W) :
    ((∃ b : Basis (I × J) K (Tensor K V W), ∀ i j, b (i, j) = tmul K (v i) (w j)) ∧
      (FiniteDimensional K V → FiniteDimensional K W →
        finrank K (Tensor K V W) = finrank K V * finrank K W)) ∧
    ∃ Φ : Tensor K (Dual K V) W →ₗ[K] V →ₗ[K] W, IsPhi Φ ∧ (∀ Ψ, IsPhi Ψ → Ψ = Φ) ∧
      Function.Injective Φ ∧
      (∀ T, T ∈ LinearMap.range Φ ↔ FiniteDimensional K (LinearMap.range T)) ∧
      (Function.Bijective Φ ↔ FiniteDimensional K V ∨ FiniteDimensional K W) := by
  refine ⟨⟨⟨basis v w, basis_apply v w⟩, fun _ _ => ?_⟩, ?_⟩
  · rw [finrank_eq_card_basis (basis (Module.finBasis K V) (Module.finBasis K W))]
    simp
  · obtain ⟨Φ, h, u⟩ := phi_exists (K := K) (V := V) (W := W)
    exact ⟨Φ, h, u, phi_injective h, phi_image h,
      ⟨fun b => (phi_surjective h).mp b.2, fun f => ⟨phi_injective h, (phi_surjective h).mpr f⟩⟩⟩

/-- The remark. For the usual bases `Φ` sends `e_j^* ⊗ e_i` to the matrix with a single `1`. -/
theorem remark {m n : ℕ} {Φ : Tensor K (Dual K (Fin n → K)) (Fin m → K) →ₗ[K]
    (Fin n → K) →ₗ[K] Fin m → K} (h : IsPhi Φ) (i : Fin m) (j : Fin n) :
    LinearMap.toMatrix' (Φ (tmul K (LinearMap.proj j) (Pi.single i 1))) = Matrix.single i j 1 := by
  ext a b
  rw [LinearMap.toMatrix'_apply, h]
  by_cases ha : i = a <;> by_cases hb : j = b <;>
    simp [ha, hb, eq_comm]

end
end Arche.Lessons.MissingAlgebra.Forms.TensorBasis
