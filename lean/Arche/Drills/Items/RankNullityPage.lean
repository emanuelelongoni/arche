import Mathlib

set_option autoImplicit false

namespace Arche.Drills.Items.RankNullityPage

/-!
Certificates for the drills of `library/drills/grp.linear.rank-nullity.yaml`.

The kernel of `T` is `LinearMap.ker T`, the image is `LinearMap.range T`, and `Module.finrank` is the
dimension. Coordinates are counted from `0`.
-/

open Module LinearMap Submodule

/-! ### Two numbers give the third -/

/-- The map that sends the basis vector `e_i` to `e_i` for `i < r`, and the others to `0`. -/
noncomputable def keep (K : Type*) [Field K] {n m r : ℕ} (hr : r ≤ m) :
    (Fin n → K) →ₗ[K] (Fin m → K) :=
  (Pi.basisFun K (Fin n)).constr K fun i =>
    if h : (i : ℕ) < r then Pi.single (⟨i, h.trans_le hr⟩ : Fin m) 1 else 0

/-- What `keep` does with the basis vectors. -/
theorem keep_single (K : Type*) [Field K] {n m r : ℕ} (hr : r ≤ m) (i : Fin n) :
    keep K hr (Pi.single i 1) =
      if h : (i : ℕ) < r then Pi.single (⟨i, h.trans_le hr⟩ : Fin m) 1 else 0 := by
  have h := (Pi.basisFun K (Fin n)).constr_basis K (fun i : Fin n =>
    if h : (i : ℕ) < r then (Pi.single (⟨i, h.trans_le hr⟩ : Fin m) 1 : Fin m → K) else 0) i
  rwa [Pi.basisFun_apply] at h

/-- `keep` has the rank `r`. -/
theorem finrank_range_keep (K : Type*) [Field K] {n m r : ℕ} (hr : r ≤ m) (hn : r ≤ n) :
    finrank K (range (keep K hr : (Fin n → K) →ₗ[K] (Fin m → K))) = r := by
  have hli : LinearIndependent K
      (fun i : Fin r => (Pi.single (Fin.castLE hr i) 1 : Fin m → K)) := by
    have := (Pi.basisFun K (Fin m)).linearIndependent.comp _ (Fin.castLE_injective hr)
    simpa [Function.comp_def] using this
  have hs : range (keep K hr : (Fin n → K) →ₗ[K] (Fin m → K)) =
      span K (Set.range fun i : Fin r => (Pi.single (Fin.castLE hr i) 1 : Fin m → K)) := by
    rw [keep, Basis.constr_range]
    apply le_antisymm <;> rw [span_le]
    · rintro _ ⟨i, rfl⟩
      by_cases h : (i : ℕ) < r
      · simp only [h, dite_true]
        exact subset_span ⟨⟨i, h⟩, rfl⟩
      · simp [h]
    · rintro _ ⟨i, rfl⟩
      refine subset_span ⟨Fin.castLE hn i, ?_⟩
      simp [Fin.castLE]
  rw [hs, finrank_span_eq_card hli, Fintype.card_fin]

/-- Drill `grp.linear.rank-nullity/seven-unknowns`, over any field. If a matrix with `4` rows and `7`
columns has rank `3`, the solutions of `A v = 0` have dimension `4`, and one of the four rows is a
combination of the others. Such matrices exist. -/
theorem seven_unknowns (K : Type*) [Field K] :
    (∀ A : Matrix (Fin 4) (Fin 7) K, A.rank = 3 →
      (∀ v, v ∈ ker A.mulVecLin ↔ A.mulVec v = 0) ∧
      finrank K (ker A.mulVecLin) = 4 ∧
      ∃ i, A i ∈ span K (A '' {j | j ≠ i})) ∧
    ∃ A : Matrix (Fin 4) (Fin 7) K, A.rank = 3 := by
  refine ⟨fun A hA => ⟨fun v => by simp, ?_, ?_⟩, ?_⟩
  · have h := finrank_range_add_finrank_ker A.mulVecLin
    rw [A.finrank_range_mulVecLin, hA, finrank_fin_fun] at h
    omega
  · by_contra hc
    push Not at hc
    have hli : LinearIndependent K A.row := by
      rw [linearIndependent_iff_notMem_span]
      intro i hi
      refine hc i ?_
      have hs : A.row '' (Set.univ \ {i}) = A '' {j | j ≠ i} := by
        congr 1
        ext j; simp
      rwa [hs] at hi
    have := hli.rank_matrix
    simp [hA] at this
  · refine ⟨LinearMap.toMatrix' (keep K (show 3 ≤ 4 by norm_num)), ?_⟩
    rw [← Matrix.finrank_range_mulVecLin, LinearMap.mulVecLin_toMatrix']
    exact finrank_range_keep K _ (by norm_num)

/-- Drill `grp.linear.rank-nullity/not-reached`. If the kernel of `T : ℝ⁴ → ℝ⁶` has dimension `1`, the
image has dimension `3`. Every basis of the image can be completed to a basis of `ℝ⁶`, and every family
that completes it has exactly `3` members. Such maps exist. -/
theorem not_reached :
    (∀ T : (Fin 4 → ℝ) →ₗ[ℝ] (Fin 6 → ℝ), finrank ℝ (ker T) = 1 →
      finrank ℝ (range T) = 3 ∧
      ∀ {ι : Type} (b : Basis ι ℝ (range T)),
        (∃ w : Fin 3 → Fin 6 → ℝ,
          LinearIndependent ℝ (Sum.elim (fun i => (b i : Fin 6 → ℝ)) w) ∧
          span ℝ (Set.range (Sum.elim (fun i => (b i : Fin 6 → ℝ)) w)) = ⊤) ∧
        ∀ {κ : Type} (w : κ → Fin 6 → ℝ),
          LinearIndependent ℝ (Sum.elim (fun i => (b i : Fin 6 → ℝ)) w) →
          span ℝ (Set.range (Sum.elim (fun i => (b i : Fin 6 → ℝ)) w)) = ⊤ →
          Nat.card κ = 3) ∧
    ∃ T : (Fin 4 → ℝ) →ₗ[ℝ] (Fin 6 → ℝ), finrank ℝ (ker T) = 1 := by
  refine ⟨fun T hT => ?_, keep ℝ (show 3 ≤ 6 by norm_num), ?_⟩
  · have hr : finrank ℝ (range T) = 3 := by
      have h := finrank_range_add_finrank_ker T
      rw [hT, finrank_fin_fun] at h
      omega
    refine ⟨hr, fun {ι} b => ⟨?_, fun {κ} w hli hsp => ?_⟩⟩
    · obtain ⟨C, hC⟩ := Submodule.exists_isCompl (range T)
      have hd : finrank ℝ C = 3 := by
        have h := finrank_add_eq_of_isCompl hC
        rw [hr, finrank_fin_fun] at h
        omega
      let c := finBasisOfFinrankEq ℝ C hd
      let e := (b.prod c).map (prodEquivOfIsCompl _ _ hC)
      have he : (e : ι ⊕ Fin 3 → Fin 6 → ℝ) =
          Sum.elim (fun i => (b i : Fin 6 → ℝ)) (fun j => (c j : Fin 6 → ℝ)) := by
        funext x
        rcases x with i | j <;> simp [e]
      exact ⟨fun j => c j, he ▸ e.linearIndependent, he ▸ e.span_eq⟩
    · let e := Basis.mk hli hsp.ge
      have : Finite (ι ⊕ κ) := Module.Finite.finite_basis e
      have : Finite ι := Finite.sum_left κ
      have : Finite κ := Finite.sum_right ι
      have h1 := finrank_eq_nat_card_basis e
      have h2 := finrank_eq_nat_card_basis b
      rw [Nat.card_sum, finrank_fin_fun] at h1
      omega
  · have h := finrank_range_add_finrank_ker
      (keep ℝ (show 3 ≤ 6 by norm_num) : (Fin 4 → ℝ) →ₗ[ℝ] (Fin 6 → ℝ))
    rw [finrank_range_keep ℝ _ (by norm_num), finrank_fin_fun] at h
    omega

/-- Drill `grp.linear.rank-nullity/which-kernels`. The dimensions of the kernels of the linear maps
`ℝ⁵ → ℝ³` are exactly `2, 3, 4, 5`, and none of the other lists. The image has dimension `5 - k ≤ 3`; for
`k = 0` it would be `5`. The kernel has dimension `2` exactly when `T` reaches everything. Each `k` from
`2` to `5` occurs for the map that keeps `5 - k` basis vectors and sends the others to `0`. -/
theorem which_kernels :
    ({k | ∃ T : (Fin 5 → ℝ) →ₗ[ℝ] (Fin 3 → ℝ), finrank ℝ (ker T) = k} = ({2, 3, 4, 5} : Set ℕ) ∧
      ({2, 3, 4, 5} : Set ℕ) ≠ {0, 1, 2, 3, 4, 5} ∧ ({2, 3, 4, 5} : Set ℕ) ≠ {0, 1, 2, 3} ∧
      ({2, 3, 4, 5} : Set ℕ) ≠ {2}) ∧
    (∀ T : (Fin 5 → ℝ) →ₗ[ℝ] (Fin 3 → ℝ),
      finrank ℝ (range T) = 5 - finrank ℝ (ker T) ∧ finrank ℝ (range T) ≤ 3 ∧
      (finrank ℝ (ker T) = 0 → finrank ℝ (range T) = 5) ∧
      (finrank ℝ (ker T) = 2 ↔ Function.Surjective T)) ∧
    ∀ k, 2 ≤ k → k ≤ 5 → ∃ h : 5 - k ≤ 3,
      finrank ℝ (ker (keep ℝ h : (Fin 5 → ℝ) →ₗ[ℝ] (Fin 3 → ℝ))) = k := by
  have key (T : (Fin 5 → ℝ) →ₗ[ℝ] (Fin 3 → ℝ)) :
      finrank ℝ (range T) + finrank ℝ (ker T) = 5 ∧ finrank ℝ (range T) ≤ 3 := by
    have h := finrank_range_add_finrank_ker T
    have h' := finrank_le (range T)
    rw [finrank_fin_fun] at h h'
    exact ⟨h, h'⟩
  have ex : ∀ k, 2 ≤ k → k ≤ 5 → ∃ h : 5 - k ≤ 3,
      finrank ℝ (ker (keep ℝ h : (Fin 5 → ℝ) →ₗ[ℝ] (Fin 3 → ℝ))) = k := by
    intro k h2 h5
    have h : 5 - k ≤ 3 := by omega
    refine ⟨h, ?_⟩
    have h1 := (key (keep ℝ h)).1
    rw [finrank_range_keep ℝ h (by omega)] at h1
    omega
  refine ⟨⟨?_, fun h => ?_, fun h => ?_, fun h => ?_⟩, fun T => ?_, ex⟩
  · ext k
    simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨T, rfl⟩
      have := key T
      omega
    · intro hk
      obtain ⟨h, e⟩ := ex k (by omega) (by omega)
      exact ⟨_, e⟩
  · have := h.symm.subset (show 0 ∈ _ by simp)
    simp at this
  · have := h.symm.subset (show 0 ∈ _ by simp)
    simp at this
  · have := h.subset (show 3 ∈ _ by simp)
    simp at this
  · have := key T
    refine ⟨by omega, this.2, by omega, ?_⟩
    rw [← range_eq_top]
    constructor
    · intro h
      apply eq_top_of_finrank_eq
      rw [finrank_fin_fun]
      omega
    · intro h
      rw [h, finrank_top, finrank_fin_fun] at this
      omega

/-! ### What the numbers do not say -/

/-- The map `(x, y) ↦ (y, 0)`. -/
def slide (K : Type*) [Field K] : K × K →ₗ[K] K × K := (LinearMap.snd K K K).prod 0

/-- Drill `grp.linear.rank-nullity/same-line`. The dimensions always fit, but not every vector need be
the sum of one of the kernel and one of the image. For `T (x, y) = (y, 0)`, over any field, both are the
line of all `(x, 0)`, of dimension `1`, and the sums give only this line, not `(0, 1)`. -/
theorem same_line (K : Type*) [Field K] :
    (∀ (V : Type*) [AddCommGroup V] [Module K V] [FiniteDimensional K V] (T : V →ₗ[K] V),
      finrank K V = finrank K (ker T) + finrank K (range T)) ∧
    (¬ ∀ T : K × K →ₗ[K] K × K, ∀ v, ∃ k ∈ ker T, ∃ w ∈ range T, k + w = v) ∧
    (∀ x y : K, slide K (x, y) = (y, 0)) ∧
    (ker (slide K) : Set (K × K)) = {p | ∃ x, p = (x, 0)} ∧
    (range (slide K) : Set (K × K)) = {p | ∃ x, p = (x, 0)} ∧
    finrank K (ker (slide K)) = 1 ∧ finrank K (range (slide K)) = 1 ∧ finrank K (K × K) = 2 ∧
    {v | ∃ k ∈ ker (slide K), ∃ w ∈ range (slide K), k + w = v} = {p | ∃ x, p = (x, 0)} := by
  have hk : ∀ p : K × K, p ∈ ker (slide K) ↔ ∃ x, p = (x, 0) := by
    rintro ⟨x, y⟩
    simp [slide]
  have hr : ∀ p : K × K, p ∈ range (slide K) ↔ ∃ x, p = (x, 0) := by
    rintro ⟨x, y⟩
    simp [slide, eq_comm]
  have hs : {v | ∃ k ∈ ker (slide K), ∃ w ∈ range (slide K), k + w = v} =
      {p : K × K | ∃ x, p = (x, 0)} := by
    ext v
    constructor
    · rintro ⟨k, h, w, h', rfl⟩
      obtain ⟨x, rfl⟩ := (hk k).1 h
      obtain ⟨y, rfl⟩ := (hr w).1 h'
      exact ⟨x + y, by simp⟩
    · rintro ⟨x, rfl⟩
      exact ⟨(x, 0), (hk _).2 ⟨x, rfl⟩, 0, zero_mem _, by simp⟩
  have he : ker (slide K) = range (slide K) := by
    ext p
    rw [hk, hr]
  have h2 : finrank K (K × K) = 2 := by simp
  have hd := finrank_range_add_finrank_ker (slide K)
  rw [he, h2] at hd
  refine ⟨fun V _ _ _ T => ?_, fun h => ?_, fun x y => rfl, Set.ext hk, Set.ext hr, ?_, ?_, h2, hs⟩
  · rw [add_comm, finrank_range_add_finrank_ker]
  · obtain ⟨x, hx⟩ := hs.subset (h (slide K) (0, 1))
    simp at hx
  · rw [he]; omega
  · omega

/-- The map `(a₀, a₁, …) ↦ (0, a₀, a₁, …)` on sequences. -/
def shift (K : Type*) [Field K] : (ℕ → K) →ₗ[K] (ℕ → K) where
  toFun a n := Nat.casesOn n 0 a
  map_add' a b := by funext n; cases n <;> simp
  map_smul' c a := by funext n; cases n <;> simp

/-- Drill `grp.linear.rank-nullity/infinite`. For every injective linear map of a vector space to itself
the kernel is `0`, and `T` carries each basis of `V` to a basis of the image, with the same index set;
so the first three lines hold. The last does not follow: the shift of sequences is injective, its image
has a basis of the same size as one of the whole space, and `(1, 0, 0, …)` is not in it. -/
theorem infinite.{u} (K : Type u) [Field K] :
    (∀ (V : Type*) [AddCommGroup V] [Module K V] (T : V →ₗ[K] V), Function.Injective T →
      ker T = ⊥ ∧
      ∀ {ι : Type*} (b : Basis ι K V), ∃ c : Basis ι K (range T), ∀ i, (c i : V) = T (b i)) ∧
    (∀ (a : ℕ → K), shift K a 0 = 0 ∧ ∀ n, shift K a (n + 1) = a n) ∧
    Function.Injective (shift K) ∧
    (∃ (ι : Type u) (_ : Basis ι K (ℕ → K)) (_ : Basis ι K (range (shift K))), True) ∧
    (Pi.single 0 1 : ℕ → K) ∉ range (shift K) ∧
    range (shift K) ≠ ⊤ ∧ ¬ Function.Surjective (shift K) := by
  have hi : Function.Injective (shift K) := fun a b h => funext fun n => congrFun h (n + 1)
  have hn : (Pi.single 0 1 : ℕ → K) ∉ range (shift K) := by
    rintro ⟨a, h⟩
    have h0 : (0 : K) = (Pi.single 0 1 : ℕ → K) 0 := congrFun h 0
    simp at h0
  refine ⟨fun V _ _ T hT => ⟨ker_eq_bot.2 hT, fun {ι} b =>
      ⟨b.map (LinearEquiv.ofInjective T hT), fun i => by simp⟩⟩, fun a => ⟨rfl, fun n => rfl⟩, hi,
    ⟨_, Basis.ofVectorSpace K (ℕ → K),
      (Basis.ofVectorSpace K (ℕ → K)).map (LinearEquiv.ofInjective _ hi), trivial⟩,
    hn, fun h => hn (h ▸ mem_top), fun h => hn (h _)⟩

/-- If `T` sends each `b_i` to `a_i` and each `a_i` to `0`, for a basis `a_1, …, a_m, b_1, …, b_m`, then
kernel and image are equal. -/
theorem ker_eq_range_of_basis {K V ι : Type*} [Field K] [AddCommGroup V] [Module K V] [Fintype ι]
    (e : Basis (ι ⊕ ι) K V) (T : V →ₗ[K] V) (ha : ∀ i, T (e (.inl i)) = 0)
    (hb : ∀ i, T (e (.inr i)) = e (.inl i)) : ker T = range T := by
  have hs (v : V) : v =
      ∑ i, e.repr v (.inl i) • e (.inl i) + ∑ i, e.repr v (.inr i) • e (.inr i) := by
    rw [← Fintype.sum_sum_type (fun x => e.repr v x • e x), e.sum_repr]
  have hT (v : V) : T v = ∑ i, e.repr v (.inr i) • e (.inl i) := by
    conv_lhs => rw [hs v]
    simp only [map_add, map_sum, map_smul, ha, hb, smul_zero, Finset.sum_const_zero, zero_add]
  apply le_antisymm
  · intro v hv
    rw [mem_ker, hT] at hv
    have hli := e.linearIndependent.comp _ (Sum.inl_injective (α := ι) (β := ι))
    have h0 := Fintype.linearIndependent_iff.1 hli _ hv
    refine ⟨∑ i, e.repr v (.inl i) • e (.inr i), ?_⟩
    conv_rhs => rw [hs v]
    simp only [map_sum, map_smul, hb, h0, zero_smul, Finset.sum_const_zero, add_zero]
  · rintro _ ⟨v, rfl⟩
    rw [mem_ker, hT v]
    simp [ha]

/-- The general part of `kernel_is_image`, for one space. -/
theorem kernel_is_image_space (K V : Type*) [Field K] [AddCommGroup V] [Module K V]
    [FiniteDimensional K V] :
    (∀ T : V →ₗ[K] V, ker T = range T → finrank K V = 2 * finrank K (ker T)) ∧
    ((∃ T : V →ₗ[K] V, ker T = range T) ↔ Even (finrank K V)) ∧
    ∀ (m : ℕ) (e : Basis (Fin m ⊕ Fin m) K V), ∃ T : V →ₗ[K] V,
      (∀ i, T (e (.inr i)) = e (.inl i)) ∧ (∀ i, T (e (.inl i)) = 0) ∧ ker T = range T := by
  have h1 : ∀ T : V →ₗ[K] V, ker T = range T → finrank K V = 2 * finrank K (ker T) := by
    intro T h
    have := finrank_range_add_finrank_ker T
    rw [← h] at this
    omega
  have h3 : ∀ (m : ℕ) (e : Basis (Fin m ⊕ Fin m) K V), ∃ T : V →ₗ[K] V,
      (∀ i, T (e (.inr i)) = e (.inl i)) ∧ (∀ i, T (e (.inl i)) = 0) ∧ ker T = range T := by
    intro m e
    let T := e.constr K (Sum.elim (fun _ => 0) fun i => e (.inl i))
    have hb : ∀ i, T (e (.inr i)) = e (.inl i) := fun i => by simp [T]
    have ha : ∀ i, T (e (.inl i)) = 0 := fun i => by simp [T]
    exact ⟨T, hb, ha, ker_eq_range_of_basis e T ha hb⟩
  refine ⟨h1, ⟨?_, ?_⟩, h3⟩
  · rintro ⟨T, h⟩
    exact ⟨_, (h1 T h).trans (two_mul _)⟩
  · rintro ⟨m, hm⟩
    obtain ⟨T, -, -, h⟩ := h3 m ((finBasisOfFinrankEq K V hm).reindex finSumFinEquiv.symm)
    exact ⟨T, h⟩

/-- Drill `grp.linear.rank-nullity/kernel-is-image`, over any field. If `ker T = im T`, then
`dim V = 2 dim ker T`. A space of finite dimension has such a `T` exactly when its dimension is even; the
map of the explanation is one, for every basis `a_1, …, a_m, b_1, …, b_m`. So it happens, for example for
`T (x, y) = (y, 0)`, not only in dimension `2` and not only in the zero space. -/
theorem kernel_is_image (K : Type*) [Field K] :
    (∀ (V : Type*) [AddCommGroup V] [Module K V] [FiniteDimensional K V],
      (∀ T : V →ₗ[K] V, ker T = range T → finrank K V = 2 * finrank K (ker T)) ∧
      ((∃ T : V →ₗ[K] V, ker T = range T) ↔ Even (finrank K V)) ∧
      ∀ (m : ℕ) (e : Basis (Fin m ⊕ Fin m) K V), ∃ T : V →ₗ[K] V,
        (∀ i, T (e (.inr i)) = e (.inl i)) ∧ (∀ i, T (e (.inl i)) = 0) ∧ ker T = range T) ∧
    ker (slide K) = range (slide K) ∧
    (∃ T : (Fin 4 → K) →ₗ[K] (Fin 4 → K), ker T = range T) ∧ finrank K (Fin 4 → K) = 4 ∧
    ∃ T : (Fin 0 → K) →ₗ[K] (Fin 0 → K), ker T = range T := by
  have h4 : finrank K (Fin 4 → K) = 4 := finrank_fin_fun K
  have hs := same_line.{_, 0} K
  refine ⟨fun V _ _ _ => kernel_is_image_space K V,
    SetLike.coe_injective (hs.2.2.2.1.trans hs.2.2.2.2.1.symm), ?_, h4,
    0, Subsingleton.elim _ _⟩
  exact (kernel_is_image_space K (Fin 4 → K)).2.1.2 (by rw [h4]; decide)

/-! ### Find a partner -/

/-- Every vector is the sum of one vector of `N` and one of `C`, in exactly one way. -/
def IsPartner {K V : Type*} [Field K] [AddCommGroup V] [Module K V] (N C : Submodule K V) : Prop :=
  ∀ v, ∃! p : V × V, p.1 ∈ N ∧ p.2 ∈ C ∧ p.1 + p.2 = v

/-- Partners are what Mathlib calls complementary subspaces. -/
theorem isPartner_iff {K V : Type*} [Field K] [AddCommGroup V] [Module K V] (N C : Submodule K V) :
    IsPartner N C ↔ IsCompl N C := by
  constructor
  · intro h
    refine ⟨disjoint_def.2 fun x hN hC => ?_, codisjoint_iff.2 (eq_top_iff'.2 fun v => ?_)⟩
    · have := (h x).unique (y₁ := (x, 0)) (y₂ := (0, x)) ⟨hN, zero_mem _, by simp⟩
        ⟨zero_mem _, hC, by simp⟩
      exact congrArg Prod.fst this
    · obtain ⟨p, ⟨h1, h2, h3⟩, -⟩ := h v
      exact mem_sup.2 ⟨_, h1, _, h2, h3⟩
  · intro h v
    obtain ⟨n, hn, c, hc, e⟩ := mem_sup.1 (h.sup_eq_top.symm ▸ mem_top : v ∈ N ⊔ C)
    refine ⟨(n, c), ⟨hn, hc, e⟩, ?_⟩
    rintro ⟨n', c'⟩ ⟨hn', hc', e'⟩
    simp only at hn' hc' e'
    have e2 : n' - n = c - c' := by
      rw [sub_eq_sub_iff_add_eq_add, e', add_comm c n, e]
    have h0 : n' - n = 0 :=
      disjoint_def.1 h.disjoint _ (sub_mem hn' hn) (e2 ▸ sub_mem hc hc')
    exact Prod.ext (sub_eq_zero.1 h0) (sub_eq_zero.1 (e2 ▸ h0)).symm

/-- The map `(x, y, z) ↦ x + y + z`. -/
def total : (Fin 3 → ℝ) →ₗ[ℝ] ℝ where
  toFun v := v 0 + v 1 + v 2
  map_add' v w := by simp only [Pi.add_apply]; ring
  map_smul' c v := by simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; ring

/-- All `(x, y, 0)`. -/
def floor : Submodule ℝ (Fin 3 → ℝ) := ker (LinearMap.proj 2 : (Fin 3 → ℝ) →ₗ[ℝ] ℝ)

/-- Drill `grp.linear.rank-nullity/which-partner`. The multiples of `(1,0,0)` and those of `(1,1,1)` are
partners of the kernel of `x + y + z`, the multiples of `(1,-1,0)` and the plane of all `(x, y, 0)` are
not. The kernel has dimension `2`, and its partners are exactly the subspaces of dimension `1` on which
`T` is not everywhere `0`. The second line lies in the kernel. The kernel and the plane together reach
every vector, and `(1,-1,0)` lies in both. -/
theorem which_partner :
    (IsPartner (ker total) (span ℝ {![1, 0, 0]}) ∧
      ¬ IsPartner (ker total) (span ℝ {![1, -1, 0]}) ∧
      IsPartner (ker total) (span ℝ {![1, 1, 1]}) ∧
      ¬ IsPartner (ker total) floor) ∧
    finrank ℝ (ker total) = 2 ∧
    (∀ C, IsPartner (ker total) C ↔ finrank ℝ C = 1 ∧ ∃ c ∈ C, total c ≠ 0) ∧
    (total ![1, 0, 0] = 1 ∧ total ![1, -1, 0] = 0 ∧ total ![1, 1, 1] = 3) ∧
    span ℝ {![1, -1, 0]} ≤ ker total ∧
    (∀ v, v ∈ floor ↔ ∃ x y, v = ![x, y, 0]) ∧
    (∀ v, ∃ n ∈ ker total, ∃ c ∈ floor, n + c = v) ∧
    ![1, -1, 0] ∈ ker total ∧ ![1, -1, 0] ∈ floor := by
  have t1 : total ![1, 0, 0] = 1 := by simp [total]
  have t2 : total ![1, -1, 0] = 0 := by simp [total]
  have t3 : total ![1, 1, 1] = 3 := by simp [total]; norm_num
  have hsurj : range total = ⊤ := range_eq_top.2 fun r =>
    ⟨r • ![1, 0, 0], by rw [map_smul, t1, smul_eq_mul, mul_one]⟩
  have hk : finrank ℝ (ker total) = 2 := by
    have h := finrank_range_add_finrank_ker total
    rw [hsurj, finrank_top, finrank_self, finrank_fin_fun] at h
    omega
  have hall : ∀ C, IsPartner (ker total) C ↔ finrank ℝ C = 1 ∧ ∃ c ∈ C, total c ≠ 0 := by
    intro C
    rw [isPartner_iff]
    constructor
    · intro h
      have hd := finrank_add_eq_of_isCompl h
      rw [hk, finrank_fin_fun] at hd
      have h1 : finrank ℝ C = 1 := by omega
      refine ⟨h1, ?_⟩
      by_contra hc
      push Not at hc
      have : C = ⊥ := (h.disjoint.symm.eq_bot_of_le fun c hC => mem_ker.2 (hc c hC))
      rw [this, finrank_bot] at h1
      omega
    · rintro ⟨h1, c, hC, hc⟩
      refine (isCompl_iff_disjoint _ _ (by rw [hk, h1, finrank_fin_fun])).2 ?_
      refine disjoint_def.2 fun x hx hxC => ?_
      have hc0 : (⟨c, hC⟩ : C) ≠ 0 := fun h => hc (by
        rw [show c = 0 from congrArg Subtype.val h, map_zero])
      obtain ⟨r, hr⟩ := (finrank_eq_one_iff_of_ne_zero' _ hc0).1 h1 ⟨x, hxC⟩
      have hr' : r • c = x := congrArg Subtype.val hr
      rw [mem_ker, ← hr', map_smul, smul_eq_mul, mul_eq_zero] at hx
      rw [← hr', hx.resolve_right hc, zero_smul]
  have hle : span ℝ {![1, -1, 0]} ≤ ker total := by
    rw [span_singleton_le_iff_mem]
    exact t2
  have hne (v : Fin 3 → ℝ) (h : total v ≠ 0) : v ≠ 0 := fun h' => h (by rw [h', map_zero])
  have hf : ![1, -1, 0] ∈ floor := by simp [floor]
  refine ⟨⟨?_, ?_, ?_, ?_⟩, hk, hall, ⟨t1, t2, t3⟩, hle, ?_, ?_, t2, hf⟩
  · exact (hall _).2 ⟨finrank_span_singleton (hne _ (by rw [t1]; norm_num)), _,
      mem_span_singleton_self _, by rw [t1]; norm_num⟩
  · rw [hall]
    rintro ⟨-, c, hC, hc⟩
    exact hc (hle hC)
  · exact (hall _).2 ⟨finrank_span_singleton (hne _ (by rw [t3]; norm_num)), _,
      mem_span_singleton_self _, by rw [t3]; norm_num⟩
  · rw [isPartner_iff]
    intro h
    have := congrFun (disjoint_def.1 h.disjoint _ t2 hf) 0
    simp at this
  · intro v
    constructor
    · intro h
      refine ⟨v 0, v 1, ?_⟩
      have h2 : v 2 = 0 := h
      ext i; fin_cases i <;> simp [h2]
    · rintro ⟨x, y, rfl⟩
      simp [floor]
  · intro v
    refine ⟨![-v 2, 0, v 2], by simp [total], ![v 0 + v 2, v 1, 0], by simp [floor], ?_⟩
    ext i; fin_cases i <;> simp

/-- Drill `grp.linear.rank-nullity/count-the-values`. Over a field with `3` elements let `V` have `3⁵`
elements, and let exactly `9` vectors go to `0`. Then the kernel has dimension `2`, the rank is `3`, there
are `27` values, and each is taken by `9` vectors. Such maps exist. -/
theorem count_the_values :
    (∀ (K V Y : Type*) [Field K] [AddCommGroup V] [Module K V] [AddCommGroup Y] [Module K Y]
      (T : V →ₗ[K] Y), Nat.card K = 3 → Nat.card V = 3 ^ 5 → Nat.card {v // T v = 0} = 9 →
      finrank K (ker T) = 2 ∧ finrank K (range T) = 3 ∧ Nat.card (Set.range T) = 27 ∧
      ∀ y ∈ Set.range T, Nat.card {v // T v = y} = 9) ∧
    Nat.card (ZMod 3) = 3 ∧ Nat.card (Fin 5 → ZMod 3) = 3 ^ 5 ∧
    ∃ T : (Fin 5 → ZMod 3) →ₗ[ZMod 3] (Fin 3 → ZMod 3), Nat.card {v // T v = 0} = 9 := by
  refine ⟨?_, by simp, by simp, keep (ZMod 3) le_rfl, ?_⟩
  · intro K V Y _ _ _ _ _ T hK hV hT
    have : Finite K := Nat.finite_of_card_ne_zero (by omega)
    have : Finite V := Nat.finite_of_card_ne_zero (by rw [hV]; norm_num)
    have : Module.Finite K V := Module.Finite.of_finite
    have h3 : Function.Injective (fun n : ℕ => 3 ^ n) := Nat.pow_right_injective (by norm_num)
    have hv : finrank K V = 5 := by
      apply h3
      simp only
      rw [← hV, Module.natCard_eq_pow_finrank (K := K), hK]
    have hk : finrank K (ker T) = 2 := by
      apply h3
      have h : Nat.card (ker T) = 9 := hT
      rw [Module.natCard_eq_pow_finrank (K := K), hK] at h
      simpa using h
    have hr : finrank K (range T) = 3 := by
      have := finrank_range_add_finrank_ker T
      omega
    refine ⟨hk, hr, ?_, ?_⟩
    · change Nat.card (range T) = 27
      rw [Module.natCard_eq_pow_finrank (K := K), hK, hr]
      norm_num
    · rintro _ ⟨a, rfl⟩
      rw [← hT]
      refine Nat.card_congr ((Equiv.subRight a).subtypeEquiv fun v => ?_)
      simp [sub_eq_zero]
  · change Nat.card (ker (keep (ZMod 3) le_rfl : (Fin 5 → ZMod 3) →ₗ[ZMod 3] (Fin 3 → ZMod 3))) = 9
    have h := finrank_range_add_finrank_ker
      (keep (ZMod 3) le_rfl : (Fin 5 → ZMod 3) →ₗ[ZMod 3] (Fin 3 → ZMod 3))
    rw [finrank_range_keep _ _ (by norm_num), finrank_fin_fun] at h
    rw [Module.natCard_eq_pow_finrank (K := ZMod 3), Nat.card_zmod,
      show finrank (ZMod 3) (ker (keep (ZMod 3) le_rfl :
        (Fin 5 → ZMod 3) →ₗ[ZMod 3] (Fin 3 → ZMod 3))) = 2 by omega]
    norm_num

/-- Drill `grp.linear.rank-nullity/lift-two-ways`, over any field and also for `V` of infinite dimension.
If `y_1, …, y_m` is a basis of the image, every choice of `a_j` with `T a_j = y_j` is independent, so two
people never disagree. But the two choices may span different subspaces: for `T (x, y) = x` take `(1, 0)`
and `(1, 1)`. -/
theorem lift_two_ways (K : Type*) [Field K] :
    (∀ (V Y : Type*) [AddCommGroup V] [Module K V] [AddCommGroup Y] [Module K Y] (T : V →ₗ[K] Y)
      (m : ℕ) (y : Basis (Fin m) K (range T)),
      (∀ a : Fin m → V, (∀ j, T (a j) = y j) → LinearIndependent K a) ∧
      ¬ ∃ a a' : Fin m → V, (∀ j, T (a j) = y j) ∧ (∀ j, T (a' j) = y j) ∧
        LinearIndependent K a ∧ ¬ LinearIndependent K a') ∧
    ∃ (y : Basis (Fin 1) K (range (LinearMap.fst K K K))) (a a' : Fin 1 → K × K),
      (∀ j, LinearMap.fst K K K (a j) = y j) ∧ (∀ j, LinearMap.fst K K K (a' j) = y j) ∧
      span K (Set.range a) ≠ span K (Set.range a') := by
  constructor
  · intro V Y _ _ _ _ T m y
    have h : ∀ a : Fin m → V, (∀ j, T (a j) = y j) → LinearIndependent K a := by
      intro a ha
      apply LinearIndependent.of_comp T
      have hy := y.linearIndependent.map' (range T).subtype (ker_subtype _)
      convert hy using 1
      exact funext ha
    exact ⟨h, fun ⟨a, a', _, h', _, hn⟩ => hn (h a' h')⟩
  · have hr : range (LinearMap.fst K K K) = ⊤ := range_fst
    let y := (Basis.singleton (Fin 1) K).map
      ((LinearEquiv.ofTop _ hr).symm : K ≃ₗ[K] range (LinearMap.fst K K K))
    have hy : ∀ j, (y j : K) = 1 := fun j => by simp [y]
    refine ⟨y, fun _ => (1, 0), fun _ => (1, 1), fun j => by simp [hy], fun j => by simp [hy], ?_⟩
    intro h
    have h1 : ((1, 1) : K × K) ∈ span K (Set.range fun _ : Fin 1 => ((1, 0) : K × K)) :=
      h ▸ subset_span ⟨0, rfl⟩
    rw [Set.range_const, mem_span_singleton] at h1
    obtain ⟨r, hr⟩ := h1
    have := congrArg Prod.snd hr
    simp at this

end Arche.Drills.Items.RankNullityPage
