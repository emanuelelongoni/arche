import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Card
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.GroupTheory.PGroup
import Mathlib.Algebra.Module.ZMod
import Mathlib.Tactic

/-!
# How often a finite abelian `p`-group is a quotient of the lattice

For a finite abelian `p`-group `M` the subgroup `pM` is `mulBy p M`, and `rk p M` is the dimension
`r` of `M / pM` over the field with `p` elements.
-/

namespace Arche.Lessons.Next.N2Sums.Surjections

open Function

/-- The subgroup `pM`. -/
def mulBy (p : ℕ) (M : Type*) [AddCommGroup M] : AddSubgroup M :=
  (nsmulAddMonoidHom p : M →+ M).range

theorem nsmul_mem_mulBy (p : ℕ) {M : Type*} [AddCommGroup M] (x : M) : p • x ∈ mulBy p M :=
  ⟨x, rfl⟩

/-- `M / pM` is a vector space over the field with `p` elements. -/
noncomputable instance quotientModule (p : ℕ) (M : Type*) [AddCommGroup M] :
    Module (ZMod p) (M ⧸ mulBy p M) :=
  QuotientAddGroup.zmodModule (nsmul_mem_mulBy p)

/-- The dimension `r` of `M / pM` over the field with `p` elements. -/
noncomputable def rk (p : ℕ) (M : Type*) [AddCommGroup M] : ℕ :=
  Module.finrank (ZMod p) (M ⧸ mulBy p M)

/-- The elements `x i` generate the group. -/
def Generates {ι G : Type*} [AddCommGroup G] (x : ι → G) : Prop :=
  AddSubgroup.closure (Set.range x) = ⊤

/-! ### Step 1 -/

section
variable {p : ℕ} {M : Type*} [AddCommGroup M]

/-- From `M = K + pM` one gets `M = K + p ^ j M` for all `j`. -/
theorem add_pow (K : AddSubgroup M) (h : ∀ m : M, ∃ k ∈ K, ∃ y : M, m = k + p • y) (j : ℕ) :
    ∀ m : M, ∃ k ∈ K, ∃ y : M, m = k + p ^ j • y := by
  induction j with
  | zero => exact fun m => ⟨0, K.zero_mem, m, by simp⟩
  | succ j ih =>
    intro m
    obtain ⟨k, hk, y, rfl⟩ := ih m
    obtain ⟨k', hk', z, rfl⟩ := h y
    exact ⟨k + p ^ j • k', K.add_mem hk (K.nsmul_mem hk' _), z, by
      rw [smul_add, smul_smul, pow_succ, add_assoc]⟩

/-- In a finite `p`-group one power of `p` kills everything. -/
theorem killed [hp : Fact p.Prime] [Finite M] (hM : IsAddPGroup p M) :
    ∃ j, ∀ m : M, p ^ j • m = 0 := by
  obtain ⟨n, hn⟩ := IsAddPGroup.iff_card.1 hM
  exact ⟨n, fun m => by rw [← hn]; exact card_nsmul_eq_zero'⟩

/-- Part (a). -/
theorem generates_iff [hp : Fact p.Prime] [Finite M] (hM : IsAddPGroup p M) {ι : Type*}
    (x : ι → M) :
    Generates x ↔ Generates fun i => (QuotientAddGroup.mk (x i) : M ⧸ mulBy p M) := by
  have himg : AddSubgroup.closure (Set.range fun i => (QuotientAddGroup.mk (x i) : M ⧸ mulBy p M))
      = (AddSubgroup.closure (Set.range x)).map (QuotientAddGroup.mk' (mulBy p M)) := by
    rw [AddMonoidHom.map_closure, ← Set.range_comp]; rfl
  unfold Generates
  rw [himg]
  constructor
  · intro h
    rw [h, ← AddMonoidHom.range_eq_map, AddMonoidHom.range_eq_top]
    exact QuotientAddGroup.mk'_surjective _
  · intro h
    set K := AddSubgroup.closure (Set.range x)
    -- `M = K + pM`
    have h1 : ∀ m : M, ∃ k ∈ K, ∃ y : M, m = k + p • y := by
      intro m
      have hm : (QuotientAddGroup.mk m : M ⧸ mulBy p M) ∈ K.map (QuotientAddGroup.mk' _) := by
        rw [h]; trivial
      obtain ⟨k, hk, hkm⟩ := hm
      obtain ⟨y, hy⟩ := QuotientAddGroup.eq.1 hkm
      have hy : p • y = -k + m := hy
      exact ⟨k, hk, y, by rw [hy]; abel⟩
    obtain ⟨j, hj⟩ := killed hM
    refine (AddSubgroup.eq_top_iff' K).2 fun m => ?_
    obtain ⟨k, hk, y, rfl⟩ := add_pow K h1 j m
    rwa [hj, add_zero]

/-! ### Step 2 -/

/-- A homomorphism from `ℤ ^ k` is a choice of `k` elements, and it is onto exactly if they
generate. -/
theorem card_onto (k : ℕ) (M : Type*) [AddCommGroup M] :
    Nat.card {f : (Fin k → ℤ) →+ M // Surjective f} = Nat.card {x : Fin k → M // Generates x} := by
  let e : (Fin k → M) ≃ ((Fin k → ℤ) →+ M) :=
    ((Pi.basisFun ℤ (Fin k)).constr ℤ).toEquiv.trans (addMonoidHomLequivInt ℤ).symm.toEquiv
  have he (x : Fin k → M) (v : Fin k → ℤ) : e x v = ∑ i, v i • x i := by
    change (Pi.basisFun ℤ (Fin k)).constr ℤ x v = _
    simp [Module.Basis.constr_apply_fintype]
  refine (Nat.card_congr (Equiv.subtypeEquiv e fun x => ?_)).symm
  have hr : (e x).range = AddSubgroup.closure (Set.range x) := by
    apply le_antisymm
    · rintro _ ⟨v, rfl⟩
      rw [he]
      exact AddSubgroup.sum_mem _ fun i _ =>
        AddSubgroup.zsmul_mem _ (AddSubgroup.subset_closure (Set.mem_range_self i)) _
    · rw [AddSubgroup.closure_le]
      rintro _ ⟨i, rfl⟩
      exact ⟨Pi.single i 1, by rw [he]; simp [Pi.single_apply, ite_smul]⟩
  rw [← AddMonoidHom.range_eq_top, hr, Generates]

/-- The columns of an `r × k` matrix span exactly if its rows are independent. -/
theorem columns_span_iff {F : Type*} [Field F] {r k : ℕ} (A : Matrix (Fin r) (Fin k) F) :
    Submodule.span F (Set.range A.col) = ⊤ ↔ LinearIndependent F A.row := by
  rw [linearIndependent_iff_card_eq_finrank_span, Set.finrank, Matrix.finrank_span_range_row,
    ← Matrix.finrank_span_range_col, Fintype.card_fin]
  constructor
  · intro h; rw [h, finrank_top, Module.finrank_fin_fun]
  · intro h; exact Submodule.eq_top_of_finrank_eq (by rw [← h, Module.finrank_fin_fun])

/-- The lists of `k` vectors that span `F ^ r` are the columns of the matrices with independent
rows, and the rows are chosen one after the other. -/
theorem card_spanning (p : ℕ) [hp : Fact p.Prime] (r k : ℕ) :
    (Nat.card {x : Fin k → Fin r → ZMod p // Submodule.span (ZMod p) (Set.range x) = ⊤} : ℝ) =
      ∏ i ∈ Finset.range r, ((p : ℝ) ^ k - (p : ℝ) ^ i) := by
  have h1 : Nat.card {x : Fin k → Fin r → ZMod p // Submodule.span (ZMod p) (Set.range x) = ⊤} =
      Nat.card {y : Fin r → Fin k → ZMod p // LinearIndependent (ZMod p) y} :=
    Nat.card_congr (Equiv.subtypeEquiv (Equiv.piComm _) fun x =>
      columns_span_iff (Matrix.of fun i j => x j i))
  rw [h1]
  rcases le_or_gt r k with h | h
  · rw [card_linearIndependent (by simpa using h), Nat.cast_prod,
      ← Fin.prod_univ_eq_prod_range (fun i => (p : ℝ) ^ k - (p : ℝ) ^ i)]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [ZMod.card, Module.finrank_fin_fun,
      Nat.cast_sub (Nat.pow_le_pow_right hp.out.pos (i.2.le.trans h))]
    push_cast; rfl
  · -- For `k < r` there is no such list, and one factor is `0`.
    rw [Finset.prod_eq_zero (Finset.mem_range.2 h) (sub_self _), Nat.cast_eq_zero]
    refine Nat.card_eq_zero.2 (.inl ⟨fun y => ?_⟩)
    have := y.2.fintype_card_le_finrank
    rw [Fintype.card_fin, Module.finrank_fin_fun] at this
    omega

/-- The span over the field with `p` elements is the generated subgroup. -/
theorem generates_iff_span {V : Type*} [AddCommGroup V] [Module (ZMod p) V] {ι : Type*}
    (x : ι → V) : Generates x ↔ Submodule.span (ZMod p) (Set.range x) = ⊤ := by
  have h : (Submodule.span (ZMod p) (Set.range x)).toAddSubgroup =
      AddSubgroup.closure (Set.range x) := by
    apply le_antisymm
    · intro v hv
      have : Submodule.span (ZMod p) (Set.range x) ≤
          AddSubgroup.toZModSubmodule p (AddSubgroup.closure (Set.range x)) :=
        Submodule.span_le.2 AddSubgroup.subset_closure
      exact this hv
    · exact (AddSubgroup.closure_le _).2 Submodule.subset_span
  unfold Generates
  rw [← h]
  exact ⟨fun h => Submodule.toAddSubgroup_injective h, fun h => by rw [h]; rfl⟩

variable [hp : Fact p.Prime] [Finite M]

theorem card_quotient : Nat.card (M ⧸ mulBy p M) = p ^ rk p M := by
  have : Fintype (M ⧸ mulBy p M) := Fintype.ofFinite _
  rw [Nat.card_eq_fintype_card, Module.card_eq_pow_finrank (K := ZMod p), ZMod.card]; rfl

omit hp [Finite M] in
/-- Each class in `M / pM` contains `|pM|` elements. -/
theorem card_lists_lift (k : ℕ) (P : (Fin k → M ⧸ mulBy p M) → Prop) :
    Nat.card {x : Fin k → M // P fun i => QuotientAddGroup.mk (x i)} =
      Nat.card (mulBy p M) ^ k * Nat.card {y // P y} := by
  let s := mulBy p M
  let e : M ≃ (M ⧸ s) × s := AddSubgroup.addGroupEquivQuotientProdAddSubgroup
  have he (m : M) : (e m).1 = QuotientAddGroup.mk m := rfl
  let E : (Fin k → M) ≃ (Fin k → M ⧸ s) × (Fin k → s) :=
    (Equiv.arrowCongr (Equiv.refl _) e).trans (Equiv.arrowProdEquivProdArrow _ _ _)
  have h1 : {x : Fin k → M // P fun i => QuotientAddGroup.mk (x i)} ≃
      {z : (Fin k → M ⧸ s) × (Fin k → s) // P z.1} :=
    Equiv.subtypeEquiv E fun x => Iff.rfl
  have h2 : {z : (Fin k → M ⧸ s) × (Fin k → s) // P z.1} ≃ {y // P y} × (Fin k → s) :=
    { toFun := fun z => (⟨z.1.1, z.2⟩, z.1.2)
      invFun := fun z => ⟨(z.1.1, z.2), z.1.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [Nat.card_congr (h1.trans h2), Nat.card_prod, Nat.card_fun, Nat.card_fin, mul_comm]

/-- The number of the lists of `k` elements that generate `M`. -/
theorem card_generating (hM : IsAddPGroup p M) (k : ℕ) :
    (Nat.card {x : Fin k → M // Generates x} : ℝ) =
      (Nat.card M : ℝ) ^ k * ∏ i ∈ Finset.range (rk p M), (1 - (p : ℝ) ^ ((i : ℤ) - k)) := by
  have hp0 : (p : ℝ) ≠ 0 := by exact_mod_cast hp.out.ne_zero
  -- by (a) the classes are counted
  have h1 : Nat.card {x : Fin k → M // Generates x} = Nat.card (mulBy p M) ^ k *
      Nat.card {y : Fin k → M ⧸ mulBy p M // Generates y} := by
    rw [← card_lists_lift]
    exact Nat.card_congr (Equiv.subtypeEquivRight fun x => generates_iff hM x)
  -- in coordinates
  let b : (M ⧸ mulBy p M) ≃ₗ[ZMod p] (Fin (rk p M) → ZMod p) :=
    (Module.finBasis (ZMod p) (M ⧸ mulBy p M)).equivFun
  have h2 : Nat.card {y : Fin k → M ⧸ mulBy p M // Generates y} =
      Nat.card {x : Fin k → Fin (rk p M) → ZMod p //
        Submodule.span (ZMod p) (Set.range x) = ⊤} := by
    refine Nat.card_congr (Equiv.subtypeEquiv (Equiv.arrowCongr (Equiv.refl _) b.toEquiv)
      fun y => ?_)
    have h3 : Set.range (Equiv.arrowCongr (Equiv.refl _) b.toEquiv y) = b '' Set.range y := by
      rw [← Set.range_comp]; rfl
    rw [generates_iff_span (p := p), h3]
    have h6 : Submodule.span (ZMod p) (b '' Set.range y) =
        (Submodule.span (ZMod p) (Set.range y)).map (b : (M ⧸ mulBy p M) →ₗ[ZMod p] _) :=
      (Submodule.map_span _ _).symm
    rw [h6]
    exact (Submodule.map_eq_top_iff (e := b)).symm
  have h4 : (Nat.card M : ℝ) = (p : ℝ) ^ rk p M * Nat.card (mulBy p M) := by
    rw [AddSubgroup.card_eq_card_quotient_mul_card_addSubgroup (mulBy p M), card_quotient]
    push_cast; rfl
  rw [h1, h2, Nat.cast_mul, card_spanning, h4, mul_pow, Nat.cast_pow, mul_comm ((_ ^ _) ^ _),
    mul_assoc]
  congr 1
  have h5 : ((p : ℝ) ^ rk p M) ^ k = ∏ _i ∈ Finset.range (rk p M), (p : ℝ) ^ k := by
    rw [Finset.prod_const, Finset.card_range, ← pow_mul, ← pow_mul, mul_comm]
  rw [h5, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [zpow_sub₀ hp0, zpow_natCast, zpow_natCast]
  field_simp

end

/-! ### Step 3 -/

section
variable {G M : Type*} [AddCommGroup G] [AddCommGroup M]

/-- `N` has a quotient isomorphic to `M` exactly if it is the kernel of a homomorphism onto `M`. -/
theorem quotient_iff (N : AddSubgroup G) :
    Nonempty (G ⧸ N ≃+ M) ↔ ∃ f : G →+ M, Surjective f ∧ f.ker = N := by
  constructor
  · rintro ⟨e⟩
    refine ⟨e.toAddMonoidHom.comp (QuotientAddGroup.mk' N),
      e.surjective.comp (QuotientAddGroup.mk'_surjective N), ?_⟩
    ext x
    rw [AddMonoidHom.mem_ker]
    change e (QuotientAddGroup.mk x) = 0 ↔ _
    rw [map_eq_zero_iff e e.injective, QuotientAddGroup.eq_zero_iff]
  · rintro ⟨f, hf, rfl⟩
    exact ⟨QuotientAddGroup.quotientKerEquivOfSurjective f hf⟩

/-- Two homomorphisms onto `M` with the same kernel differ by exactly one automorphism. -/
theorem unique_aut {f g : G →+ M} (hf : Surjective f) (hg : Surjective g) (h : f.ker = g.ker) :
    ∃! α : M ≃+ M, ∀ x, g x = α (f x) := by
  let a := (QuotientAddGroup.quotientKerEquivOfSurjective f hf).symm.trans
    ((QuotientAddGroup.quotientAddEquivOfEq h).trans
      (QuotientAddGroup.quotientKerEquivOfSurjective g hg))
  have ha (x : G) : g x = a (f x) := by
    have h1 : (QuotientAddGroup.quotientKerEquivOfSurjective f hf).symm (f x) =
        QuotientAddGroup.mk x := by
      rw [AddEquiv.symm_apply_eq]; rfl
    change _ = QuotientAddGroup.quotientKerEquivOfSurjective g hg
      (QuotientAddGroup.quotientAddEquivOfEq h
        ((QuotientAddGroup.quotientKerEquivOfSurjective f hf).symm (f x)))
    rw [h1]; rfl
  refine ⟨a, ha, fun β hβ => AddEquiv.ext fun m => ?_⟩
  obtain ⟨x, rfl⟩ := hf m
  rw [← ha, ← hβ]

/-- `αf` is onto and has the same kernel as `f`. -/
theorem ker_aut (f : G →+ M) (α : M ≃+ M) : (α.toAddMonoidHom.comp f).ker = f.ker := by
  ext x
  rw [AddMonoidHom.mem_ker, AddMonoidHom.mem_ker]
  exact map_eq_zero_iff α α.injective

variable (G M) in
/-- Each `N` belongs to exactly `|Aut M|` homomorphisms. -/
theorem card_kernels : Nat.card {f : G →+ M // Surjective f} =
    Nat.card {N : AddSubgroup G // Nonempty (G ⧸ N ≃+ M)} * Nat.card (M ≃+ M) := by
  choose F hF hK using fun N : {N : AddSubgroup G // Nonempty (G ⧸ N ≃+ M)} =>
    (quotient_iff N.1).1 N.2
  rw [← Nat.card_prod]
  refine (Nat.card_congr (Equiv.ofBijective
    (fun z : {N : AddSubgroup G // Nonempty (G ⧸ N ≃+ M)} × (M ≃+ M) =>
      (⟨z.2.toAddMonoidHom.comp (F z.1), z.2.surjective.comp (hF z.1)⟩ :
        {f : G →+ M // Surjective f})) ⟨?_, ?_⟩)).symm
  · rintro ⟨N, α⟩ ⟨N', β⟩ h
    have h : α.toAddMonoidHom.comp (F N) = β.toAddMonoidHom.comp (F N') := congrArg Subtype.val h
    obtain rfl : N = N' := Subtype.ext (by rw [← hK N, ← hK N', ← ker_aut _ α, h, ker_aut])
    refine Prod.ext rfl ((unique_aut (hF N) (α.surjective.comp (hF N))
      (ker_aut (F N) α).symm).unique (fun _ => rfl) fun x => ?_)
    exact DFunLike.congr_fun h x
  · rintro ⟨f, hf⟩
    let N : {N : AddSubgroup G // Nonempty (G ⧸ N ≃+ M)} :=
      ⟨f.ker, (quotient_iff _).2 ⟨f, hf, rfl⟩⟩
    obtain ⟨α, hα, _⟩ := unique_aut (hF N) hf (hK N)
    exact ⟨(N, α), Subtype.ext (AddMonoidHom.ext fun x => (hα x).symm)⟩

end

/-- The number in (b). -/
theorem card_surjections {p : ℕ} [Fact p.Prime] {M : Type*} [AddCommGroup M] [Finite M]
    (hM : IsAddPGroup p M) (k : ℕ) :
    (Nat.card {f : (Fin k → ℤ) →+ M // Surjective f} : ℝ) =
      (Nat.card M : ℝ) ^ k * ∏ i ∈ Finset.range (rk p M), (1 - (p : ℝ) ^ ((i : ℤ) - k)) := by
  rw [card_onto, card_generating hM]

/-- The number in (c). -/
theorem card_subgroups {p : ℕ} [Fact p.Prime] {M : Type*} [AddCommGroup M] [Finite M]
    (hM : IsAddPGroup p M) (k : ℕ) :
    (Nat.card {N : AddSubgroup (Fin k → ℤ) // Nonempty ((Fin k → ℤ) ⧸ N ≃+ M)} : ℝ) =
      (Nat.card M : ℝ) ^ k * (∏ i ∈ Finset.range (rk p M), (1 - (p : ℝ) ^ ((i : ℤ) - k))) /
        Nat.card (M ≃+ M) := by
  have h0 : (Nat.card (M ≃+ M) : ℝ) ≠ 0 := by
    exact_mod_cast (Nat.card_pos_iff.2 ⟨⟨AddEquiv.refl M⟩, inferInstance⟩).ne'
  rw [eq_div_iff h0, ← card_surjections hM, card_kernels]
  push_cast; rfl

/-- Certifies `grp.sums.surjections.proof`. Let `M` be a finite abelian `p`-group, `r = rk p M` the
dimension of `M / pM` over the field with `p` elements and `k ≥ 0`. (a) Elements `x₁, …, x_k`
generate `M` exactly if their classes generate `M / pM`. (b) The number of homomorphisms from
`ℤ ^ k` onto `M` is `|M| ^ k ∏_{i < r} (1 - p ^ (i - k))`. (c) The number of subgroups `N` of
`ℤ ^ k` with `ℤ ^ k / N ≅ M` is the number in (b) divided by `|Aut M|`. For `k < r` one factor of
the product is `0`. -/
theorem surjections {p : ℕ} [Fact p.Prime] {M : Type*} [AddCommGroup M] [Finite M]
    (hM : IsAddPGroup p M) (k : ℕ) :
    (∀ x : Fin k → M, AddSubgroup.closure (Set.range x) = ⊤ ↔
      AddSubgroup.closure (Set.range fun i => (QuotientAddGroup.mk (x i) : M ⧸ mulBy p M)) = ⊤) ∧
    (Nat.card {f : (Fin k → ℤ) →+ M // Surjective f} : ℝ) =
      (Nat.card M : ℝ) ^ k * ∏ i ∈ Finset.range (rk p M), (1 - (p : ℝ) ^ ((i : ℤ) - k)) ∧
    (Nat.card {N : AddSubgroup (Fin k → ℤ) // Nonempty ((Fin k → ℤ) ⧸ N ≃+ M)} : ℝ) =
      (Nat.card {f : (Fin k → ℤ) →+ M // Surjective f} : ℝ) / Nat.card (M ≃+ M) ∧
    (k < rk p M → ∃ i ∈ Finset.range (rk p M), 1 - (p : ℝ) ^ ((i : ℤ) - k) = 0) :=
  ⟨fun x => generates_iff hM x, card_surjections hM k,
    by rw [card_subgroups hM, card_surjections hM],
    fun h => ⟨k, Finset.mem_range.2 h, by simp⟩⟩

end Arche.Lessons.Next.N2Sums.Surjections
