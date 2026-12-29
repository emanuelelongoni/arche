import Arche.Lessons.Exterior.Endomorphisms

/-!
Two proofs of `mod.first.rank`. Neither uses `InvariantBasisNumber` or `StrongRankCondition`
for the ring `R`. The first compares dimensions over a residue field, the second uses the
certified theorem that over a commutative ring a square matrix whose map on columns is surjective acts
injectively.
-/

set_option autoImplicit false

open Module Submodule Function

namespace Arche.Lessons.First.W6Modules.Rank

universe u v w x

/-! ### The steps that both proofs share word for word -/

section Generators

variable {S : Type u} [Ring S] {M : Type v} [AddCommGroup M] [Module S M]

/-- `m` generators give a surjective linear map `S^m → M` with `e_j ↦ v_j`. -/
lemma onto_of_generators {m : ℕ} (v : Fin m → M) (hv : span S (Set.range v) = ⊤) :
    ∃ T : (Fin m → S) →ₗ[S] M, (∀ j, T (Pi.single j 1) = v j) ∧ Surjective T := by
  refine ⟨(Pi.basisFun S (Fin m)).constr ℕ v, fun j => ?_, ?_⟩
  · simp
  · rw [← LinearMap.range_eq_top, Basis.constr_range, hv]

/-- A basis with `n` elements and `m` generators give a surjective linear map `S^m → S^n`. -/
lemma columns_onto {m n : ℕ} (b : Basis (Fin n) S M) (v : Fin m → M)
    (hv : span S (Set.range v) = ⊤) :
    ∃ f : (Fin m → S) →ₗ[S] (Fin n → S), Surjective f := by
  obtain ⟨T, -, hT⟩ := onto_of_generators v hv
  exact ⟨b.equivFun.toLinearMap ∘ₗ T, b.equivFun.surjective.comp hT⟩

/-- Part (c), over any ring with `1 ≠ 0`: a basis of a finitely generated module is finite. -/
theorem basis_finite [Nontrivial S] {I : Type w} (b : Basis I S M) {m : ℕ} (v : Fin m → M)
    (hv : span S (Set.range v) = ⊤) : Finite I := by
  classical
  -- finitely many `b_i` suffice to express the generators
  let J : Finset I := Finset.univ.biUnion fun j => (b.repr (v j)).support
  have gen : span S (b '' (J : Set I)) = ⊤ := by
    rw [eq_top_iff, ← hv, span_le]
    rintro _ ⟨j, rfl⟩
    exact b.mem_span_image.mpr fun i hi => Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ j, hi⟩
  -- a further member would satisfy a relation in which it has the coefficient `1`
  have all (k : I) : k ∈ J := by
    by_contra hk
    have hb : b k ∈ span S (b '' (J : Set I)) := gen ▸ mem_top
    obtain ⟨c, hc, e⟩ := (Finsupp.mem_span_image_iff_linearCombination S).mp hb
    have ck : c k = 0 := by
      by_contra h
      exact hk (hc (Finsupp.mem_support_iff.mpr h))
    have rel : Finsupp.linearCombination S b (Finsupp.single k 1 - c) = 0 := by
      rw [map_sub, e, Finsupp.linearCombination_single, one_smul, sub_self]
    have zero := DFunLike.congr_fun (linearIndependent_iff.mp b.linearIndependent _ rel) k
    simp [ck] at zero
  exact Set.finite_univ_iff.mp (J.finite_toSet.subset fun k _ => all k)

/-- Two finite bases: from the comparison with generators one gets both inequalities. -/
lemma same_size (h : ∀ (m n : ℕ) (_ : Basis (Fin n) S M) (v : Fin m → M),
      span S (Set.range v) = ⊤ → n ≤ m)
    {m n : ℕ} (b : Basis (Fin n) S M) (c : Basis (Fin m) S M) : n = m :=
  le_antisymm (h m n b c c.span_eq) (h n m c b b.span_eq)

end Generators

/-! ### First proof: pass to a field -/

section MaximalIdeal

variable {R : Type u} [CommRing R]

/-- Step 1: `P R^m` consists of the columns with all entries in `P`. -/
lemma mem_ideal_columns (P : Ideal R) {m : ℕ} (x : Fin m → R) :
    x ∈ P • (⊤ : Submodule R (Fin m → R)) ↔ ∀ i, x i ∈ P := by
  constructor
  · intro hx i
    refine smul_induction_on hx (fun a ha v _ => ?_) fun y z hy hz => ?_
    · exact P.mul_mem_right (v i) ha
    · exact P.add_mem hy hz
  · intro hx
    have e : x = ∑ j, x j • (Pi.single j 1 : Fin m → R) := by
      ext i
      simp [Finset.sum_apply, Pi.single_apply]
    rw [e]
    exact sum_mem fun j _ => smul_mem_smul (hx j) mem_top

/-- Step 1: taking the class of each entry. -/
def classes (P : Ideal R) (m : ℕ) : (Fin m → R) →ₗ[R] (Fin m → R ⧸ P) :=
  LinearMap.pi fun i => P.mkQ ∘ₗ LinearMap.proj i

lemma classes_onto (P : Ideal R) (m : ℕ) : Surjective (classes P m) := by
  intro y
  choose x hx using fun i => P.mkQ_surjective (y i)
  exact ⟨x, funext hx⟩

lemma classes_ker (P : Ideal R) (m : ℕ) :
    P • (⊤ : Submodule R (Fin m → R)) = LinearMap.ker (classes P m) := by
  ext x
  rw [mem_ideal_columns, LinearMap.mem_ker, funext_iff]
  exact forall_congr' fun i => (Submodule.Quotient.mk_eq_zero P).symm

/-- Step 1: the isomorphism `R^m / P R^m ≅ (R/P)^m`. -/
noncomputable def reduce (P : Ideal R) (m : ℕ) :
    ((Fin m → R) ⧸ P • (⊤ : Submodule R (Fin m → R))) ≃ₗ[R] (Fin m → R ⧸ P) :=
  (quotEquivOfEq _ _ (classes_ker P m)).trans
    ((classes P m).quotKerEquivOfSurjective (classes_onto P m))

/-- Step 1: for a commutative ring with `1 ≠ 0`, a surjective linear map `R^m → R^n` gives a surjective linear map
`k^m → k^n` for a field `k`. -/
theorem over_a_field (one : (1 : R) ≠ 0) {m n : ℕ} (f : (Fin m → R) →ₗ[R] (Fin n → R))
    (hf : Surjective f) :
    ∃ (k : Type u) (_ : Field k) (g : (Fin m → k) →ₗ[k] (Fin n → k)), Surjective g := by
  have : Nontrivial R := ⟨1, 0, one⟩
  obtain ⟨P, hP⟩ := Ideal.exists_maximal R
  -- the composite with the projection kills `P R^m`, so it factors
  let F : (Fin m → R) →ₗ[R] ((Fin n → R) ⧸ P • (⊤ : Submodule R (Fin n → R))) :=
    (P • (⊤ : Submodule R (Fin n → R))).mkQ ∘ₗ f
  have hF : Surjective F := (mkQ_surjective _).comp hf
  have kills : P • (⊤ : Submodule R (Fin m → R)) ≤ LinearMap.ker F := by
    rw [smul_le]
    intro a ha x _
    rw [LinearMap.mem_ker, map_smul]
    change a • (P • (⊤ : Submodule R (Fin n → R))).mkQ (f x) = 0
    rw [← map_smul, mkQ_apply, Submodule.Quotient.mk_eq_zero]
    exact smul_mem_smul ha mem_top
  let Fbar := (P • (⊤ : Submodule R (Fin m → R))).liftQ F kills
  have hFbar : Surjective Fbar := fun y => by
    obtain ⟨x, rfl⟩ := hF y
    exact ⟨mkQ _ x, liftQ_apply _ F x⟩
  let g : (Fin m → R ⧸ P) →ₗ[R] (Fin n → R ⧸ P) :=
    (reduce P n).toLinearMap ∘ₗ Fbar ∘ₗ (reduce P m).symm.toLinearMap
  have hg : Surjective g :=
    (reduce P n).surjective.comp (hFbar.comp (reduce P m).symm.surjective)
  -- it is linear over `R/P`, because `r` and its class act by the same map
  refine ⟨R ⧸ P, Ideal.Quotient.field P,
    { toFun := g, map_add' := g.map_add, map_smul' := fun c x => ?_ }, hg⟩
  obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective c
  exact g.map_smul r x

/-- Step 2: over a field the image `k^n` is a quotient of `k^m`. -/
lemma dimensions {k : Type u} [Field k] {m n : ℕ} (g : (Fin m → k) →ₗ[k] (Fin n → k))
    (hg : Surjective g) : n ≤ m := by
  have quot := (LinearMap.ker g).finrank_quotient_add_finrank
  rw [(g.quotKerEquivOfSurjective hg).finrank_eq, finrank_fin_fun, finrank_fin_fun] at quot
  omega

/-- Step 2: part (a). -/
theorem surjection_by_field (one : (1 : R) ≠ 0) {m n : ℕ}
    (f : (Fin m → R) →ₗ[R] (Fin n → R)) (hf : Surjective f) : n ≤ m := by
  obtain ⟨k, _, g, hg⟩ := over_a_field one f hf
  exact dimensions g hg

end MaximalIdeal

/-- mod.first.rank.proof-by-a-maximal-ideal: parts (a), (b) with the equality of the sizes of
finite bases, and (c) over an arbitrary ring `S` with `1 ≠ 0`. -/
theorem byMaximalIdeal {R : Type u} [CommRing R] (one : (1 : R) ≠ 0) :
    (∀ (m n : ℕ) (f : (Fin m → R) →ₗ[R] (Fin n → R)), Surjective f → n ≤ m) ∧
    (∀ (M : Type v) [AddCommGroup M] [Module R M],
      (∀ (m n : ℕ) (_ : Basis (Fin n) R M) (v : Fin m → M),
        span R (Set.range v) = ⊤ → n ≤ m) ∧
      ∀ (m n : ℕ) (_ : Basis (Fin n) R M) (_ : Basis (Fin m) R M), n = m) ∧
    (∀ (S : Type w) [Ring S] (_ : (1 : S) ≠ 0) (M : Type v) [AddCommGroup M] [Module S M]
      (I : Type x) (_ : Basis I S M) (m : ℕ) (v : Fin m → M),
        span S (Set.range v) = ⊤ → Finite I) := by
  refine ⟨fun m n f hf => surjection_by_field one f hf, fun M _ _ => ?_, ?_⟩
  · -- Step 3
    have gens (m n : ℕ) (b : Basis (Fin n) R M) (v : Fin m → M)
        (hv : span R (Set.range v) = ⊤) : n ≤ m := by
      obtain ⟨f, hf⟩ := columns_onto b v hv
      exact surjection_by_field one f hf
    exact ⟨gens, fun m n b c => same_size gens b c⟩
  · -- Step 4
    intro S _ oneS M _ _ I b m v hv
    have : Nontrivial S := ⟨1, 0, oneS⟩
    exact basis_finite b v hv

/-! ### Second proof: a map onto itself that loses a coordinate -/

section Surjections

variable {R : Type u} [CommRing R]

/-- lin.exterior.surjective-injective for linear maps, read off from the matrix of the map. -/
lemma injective_of_onto {n : ℕ} (T : (Fin n → R) →ₗ[R] (Fin n → R)) (hT : Surjective T) :
    Injective T := by
  have e : (LinearMap.toMatrix' T).mulVec = T := funext fun x => LinearMap.toMatrix'_mulVec T x
  rw [← e] at hT ⊢
  exact Exterior.Endomorphisms.byDet _ hT

/-- Step 1: part (a). If `m < n`, then `f ∘ q` is onto and kills `e_n`. -/
theorem surjection_by_loss (one : (1 : R) ≠ 0) {m n : ℕ}
    (f : (Fin m → R) →ₗ[R] (Fin n → R)) (hf : Surjective f) : n ≤ m := by
  by_contra! h
  -- `q` keeps the first `m` entries
  let q : (Fin n → R) →ₗ[R] (Fin m → R) := LinearMap.funLeft R R (Fin.castLE h.le)
  have hq : Surjective q :=
    LinearMap.funLeft_surjective_of_injective R R _ (Fin.castLE_injective h.le)
  have inj := injective_of_onto (f ∘ₗ q) (hf.comp hq)
  let last : Fin n := ⟨n - 1, by omega⟩
  have lost : q (Pi.single last 1) = 0 := by
    ext i
    have ne : Fin.castLE h.le i ≠ last := by
      intro e
      have := congrArg Fin.val e
      simp only [Fin.val_castLE, last] at this
      omega
    exact Pi.single_eq_of_ne ne 1
  have zero : (Pi.single last 1 : Fin n → R) = 0 := by
    apply inj
    rw [LinearMap.comp_apply, lost, map_zero, map_zero]
  apply one
  simpa using congrFun zero last

end Surjections

/-- mod.first.rank.proof-by-surjections: the same statement as `byMaximalIdeal`. -/
theorem bySurjections {R : Type u} [CommRing R] (one : (1 : R) ≠ 0) :
    (∀ (m n : ℕ) (f : (Fin m → R) →ₗ[R] (Fin n → R)), Surjective f → n ≤ m) ∧
    (∀ (M : Type v) [AddCommGroup M] [Module R M],
      (∀ (m n : ℕ) (_ : Basis (Fin n) R M) (v : Fin m → M),
        span R (Set.range v) = ⊤ → n ≤ m) ∧
      ∀ (m n : ℕ) (_ : Basis (Fin n) R M) (_ : Basis (Fin m) R M), n = m) ∧
    (∀ (S : Type w) [Ring S] (_ : (1 : S) ≠ 0) (M : Type v) [AddCommGroup M] [Module S M]
      (I : Type x) (_ : Basis I S M) (m : ℕ) (v : Fin m → M),
        span S (Set.range v) = ⊤ → Finite I) := by
  refine ⟨fun m n f hf => surjection_by_loss one f hf, fun M _ _ => ?_, ?_⟩
  · -- Step 2
    have gens (m n : ℕ) (b : Basis (Fin n) R M) (v : Fin m → M)
        (hv : span R (Set.range v) = ⊤) : n ≤ m := by
      obtain ⟨f, hf⟩ := columns_onto b v hv
      exact surjection_by_loss one f hf
    exact ⟨gens, fun m n b c => same_size gens b c⟩
  · -- Step 3
    intro S _ oneS M _ _ I b m v hv
    have : Nontrivial S := ⟨1, 0, oneS⟩
    exact basis_finite b v hv

end Arche.Lessons.First.W6Modules.Rank
