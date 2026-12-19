import Mathlib

set_option autoImplicit false

noncomputable section

namespace Arche.Lessons.Linear.Tensor

universe k i j l w

variable (K : Type k) [Field K] (U : Type i) (V : Type j)
  [AddCommGroup U] [Module K U] [AddCommGroup V] [Module K V]

/-- lin.tensor.quotient: the two families of relations on formal pairs. -/
def relations : Set ((U × V) →₀ K) :=
  {z | (∃ (a b : K) (u u' : U) (v : V),
    z = Finsupp.single (a • u + b • u', v) 1 -
      a • Finsupp.single (u, v) 1 - b • Finsupp.single (u', v) 1) ∨
    (∃ (a b : K) (u : U) (v v' : V),
    z = Finsupp.single (u, a • v + b • v') 1 -
      a • Finsupp.single (u, v) 1 - b • Finsupp.single (u, v') 1)}

set_option linter.dupNamespace false in
/-- lin.tensor.quotient: divide the free space by the span of the relations. -/
abbrev Tensor := ((U × V) →₀ K) ⧸ Submodule.span K (relations K U V)

variable {U V} {X : Type l} [AddCommGroup X] [Module K X]
  {W : Type w} [AddCommGroup W] [Module K W]

/-- lin.tensor.quotient: the class of a basis label. -/
def tmul (u : U) (v : V) : Tensor K U V :=
  Submodule.Quotient.mk (Finsupp.single (u, v) 1)

/-- lin.tensor.universal: linearity in each argument separately. -/
def IsBilinear (f : U → V → W) : Prop :=
  (∀ (a b : K) (u u' : U) (v : V), f (a • u + b • u') v = a • f u v + b • f u' v) ∧
  (∀ (a b : K) (u : U) (v v' : V), f u (a • v + b • v') = a • f u v + b • f u v')

/-- lin.tensor.universal: the factorization equation for a linear map. -/
def IsLinearization {K : Type k} [Field K] [Module K X] [Module K W]
    (s : U → V → X) (f : U → V → W) (σ : X →ₗ[K] W) : Prop :=
  ∀ u v, σ (s u v) = f u v

/-- lin.tensor.universal: the pair must itself have a bilinear map. -/
def IsUniversal.{t} (s : U → V → X) : Prop :=
  IsBilinear K s ∧ ∀ (Y : Type t) [AddCommGroup Y] [Module K Y] (f : U → V → Y),
    IsBilinear K f → ∃! σ : X →ₗ[K] Y, IsLinearization s f σ

variable (U V)

/-- lin.tensor.quotient: each displayed generator dies in the quotient. -/
theorem tmul_bilinear : IsBilinear K (tmul K : U → V → Tensor K U V) := by
  let S := Submodule.span K (relations K U V)
  have kill (x y z : (U × V) →₀ K) (a b : K)
      (h : x - a • y - b • z ∈ relations K U V) :
      S.mkQ x = a • S.mkQ y + b • S.mkQ z := by
    have hz : S.mkQ (x - a • y - b • z) = 0 :=
      (Submodule.Quotient.mk_eq_zero S).mpr (Submodule.subset_span h)
    rw [map_sub, map_sub, map_smul, map_smul, sub_sub, sub_eq_zero] at hz
    exact hz
  constructor
  · intro a b u u' v
    exact kill (Finsupp.single (a • u + b • u', v) 1) (Finsupp.single (u, v) 1)
      (Finsupp.single (u', v) 1) a b (.inl ⟨a, b, u, u', v, rfl⟩)
  · intro a b u v v'
    exact kill (Finsupp.single (u, a • v + b • v') 1) (Finsupp.single (u, v) 1)
      (Finsupp.single (u, v') 1) a b (.inr ⟨a, b, u, v, v', rfl⟩)

/-- lin.tensor.quotient: scaling respects the difference test for equal cosets. -/
theorem scaling_well_defined (S : Submodule K X) (r : K) (z z' : X)
    (h : S.mkQ z = S.mkQ z') : S.mkQ (r • z) = S.mkQ (r • z') := by
  have diff : z - z' ∈ S := (Submodule.Quotient.eq S).mp h
  have scaled := S.smul_mem r diff
  rw [smul_sub] at scaled
  exact (Submodule.Quotient.eq S).mpr scaled

/-- lin.tensor.quotient: scaling on cosets and bilinearity of elementary tensors. -/
theorem construction :
    let S := Submodule.span K (relations K U V)
    (∀ (r : K) (z z' : (U × V) →₀ K), S.mkQ z = S.mkQ z' →
      S.mkQ (r • z) = S.mkQ (r • z')) ∧ IsBilinear K (tmul K : U → V → Tensor K U V) := by
  intro S
  exact ⟨scaling_well_defined K S, tmul_bilinear K U V⟩

omit [AddCommGroup U] [Module K U] [AddCommGroup V] [Module K V] in
/-- lin.tensor.spans.proof, steps 1 and 2: the relations are immaterial. -/
theorem spans_any_quotient (S : Submodule K ((U × V) →₀ K)) :
    ∀ x : ((U × V) →₀ K) ⧸ S, ∃ (n : ℕ) (r : Fin n → K) (u : Fin n → U) (v : Fin n → V),
      x = ∑ i, r i • S.mkQ (Finsupp.single (u i, v i) 1) := by
  -- Step 1 (lift): enumerate the finite support of a representative.
  have lift (x : ((U × V) →₀ K) ⧸ S) : ∃ (z : (U × V) →₀ K) (n : ℕ)
      (r : Fin n → K) (u : Fin n → U) (v : Fin n → V),
      S.mkQ z = x ∧ z = ∑ i, r i • Finsupp.single (u i, v i) 1 := by
    obtain ⟨z, hz⟩ := S.mkQ_surjective x
    let e := (Fintype.equivFin ↥z.support).symm
    refine ⟨z, _, fun i => z (e i), fun i => (e i).val.1, fun i => (e i).val.2, hz, ?_⟩
    calc
      z = ∑ p ∈ z.support, Finsupp.single p (z p) := z.sum_single.symm
      _ = ∑ p : ↥z.support, Finsupp.single p.val (z p) :=
        (Finset.sum_attach z.support (fun p => Finsupp.single p (z p))).symm
      _ = ∑ i, Finsupp.single (e i).val (z (e i)) :=
        (Equiv.sum_comp e (fun p => Finsupp.single p.val (z p))).symm
      _ = _ := by simp only [Finsupp.smul_single_one, Prod.mk.eta]
  -- Step 2 (project): take cosets term by term.
  have project (x : ((U × V) →₀ K) ⧸ S) : ∃ (n : ℕ) (r : Fin n → K) (u : Fin n → U)
      (v : Fin n → V), x = ∑ i, r i • S.mkQ (Finsupp.single (u i, v i) 1) := by
    obtain ⟨z, n, r, u, v, hx, hz⟩ := lift x
    refine ⟨n, r, u, v, ?_⟩
    rw [← hx, hz, map_sum]
    simp only [map_smul]
  exact project

/-- lin.tensor.spans and lin.tensor.spans.proof: finite expansions and zero factors. -/
theorem spans :
    (∀ x : Tensor K U V, ∃ (n : ℕ) (r : Fin n → K) (u : Fin n → U) (v : Fin n → V),
      x = ∑ i, r i • tmul K (u i) (v i)) ∧
    (((∀ u : U, u = 0) ∨ (∀ v : V, v = 0)) → ∀ x : Tensor K U V, x = 0) := by
  let S := Submodule.span K (relations K U V)
  -- lin.tensor.spans.proof, steps 1 and 2 with the specified relations.
  have project := spans_any_quotient K U V S
  -- Step 3 (zero): both zero-input identities follow by taking both scalars zero.
  have zero (h : (∀ u : U, u = 0) ∨ (∀ v : V, v = 0)) (x : Tensor K U V) : x = 0 := by
    have left (v : V) : tmul K (0 : U) v = 0 := by
      simpa only [zero_smul, add_zero] using (tmul_bilinear K U V).1 0 0 0 0 v
    have right (u : U) : tmul K u (0 : V) = 0 := by
      simpa only [zero_smul, add_zero] using (tmul_bilinear K U V).2 0 0 u 0 0
    obtain ⟨n, r, u, v, hx⟩ := project x
    change x = ∑ i, r i • tmul K (u i) (v i) at hx
    rw [hx]
    apply Finset.sum_eq_zero
    intro i _
    rcases h with hu | hv
    · rw [hu (u i), left, smul_zero]
    · rw [hv (v i), right, smul_zero]
  exact ⟨project, zero⟩

/-- lin.tensor.unique and lin.tensor.unique.proof: agreement, uniqueness for arbitrary
functions, and the reduction of universality to existence. -/
theorem unique.{t} :
    (∀ (Y : Type t) [AddCommGroup Y] [Module K Y],
      (∀ τ τ' : Tensor K U V →ₗ[K] Y,
        (∀ u v, τ (tmul K u v) = τ' (tmul K u v)) → τ = τ') ∧
      (∀ (f : U → V → Y) (τ τ' : Tensor K U V →ₗ[K] Y),
        IsLinearization (tmul K) f τ → IsLinearization (tmul K) f τ' → τ = τ')) ∧
    (IsUniversal.{k, i, j, max k i j, t} K (tmul K : U → V → Tensor K U V) ↔
      ∀ (Y : Type t) [AddCommGroup Y] [Module K Y] (f : U → V → Y),
        IsBilinear K f → ∃ τ : Tensor K U V →ₗ[K] Y, IsLinearization (tmul K) f τ) := by
  -- Step 1 (expand): use only the spanning clause.
  have expand (x : Tensor K U V) := (spans K U V).1 x
  -- Step 2 (compare): move both maps through the same finite sum.
  have compare {Y : Type t} [AddCommGroup Y] [Module K Y]
      (τ τ' : Tensor K U V →ₗ[K] Y)
      (h : ∀ u v, τ (tmul K u v) = τ' (tmul K u v)) : τ = τ' := by
    apply LinearMap.ext
    intro x
    obtain ⟨n, r, u, v, hx⟩ := expand x
    rw [hx, map_sum, map_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [map_smul, map_smul, h]
  -- Step 3 (linearize): both values are f u v, without any condition on f.
  have linearize {Y : Type t} [AddCommGroup Y] [Module K Y]
      (f : U → V → Y) (τ τ' : Tensor K U V →ₗ[K] Y)
      (hτ : IsLinearization (tmul K) f τ) (hτ' : IsLinearization (tmul K) f τ') :
      τ = τ' :=
    compare τ τ' fun u v => (hτ u v).trans (hτ' u v).symm
  -- Step 4 (universal): add uniqueness to a supplied witness, or forget it.
  have universal : IsUniversal.{k, i, j, max k i j, t} K (tmul K : U → V → Tensor K U V) ↔
      ∀ (Y : Type t) [AddCommGroup Y] [Module K Y] (f : U → V → Y),
        IsBilinear K f → ∃ τ : Tensor K U V →ₗ[K] Y, IsLinearization (tmul K) f τ := by
    constructor
    · intro h Y _ _ f hf
      exact (h.2 Y f hf).exists
    · intro h
      refine ⟨tmul_bilinear K U V, ?_⟩
      intro Y _ _ f hf
      obtain ⟨τ, hτ⟩ := h Y f hf
      exact ⟨τ, hτ, fun τ' hτ' => linearize f τ' τ hτ' hτ⟩
  exact ⟨fun _ _ _ => ⟨compare, linearize⟩, universal⟩

end Arche.Lessons.Linear.Tensor
