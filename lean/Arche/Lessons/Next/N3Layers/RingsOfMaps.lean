import Mathlib.FieldTheory.IntermediateField.Algebraic
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
import Mathlib.Tactic

/-! Subfields of `L` of finite degree correspond to rings of additive maps `L → L` that contain all
multiplications and have finite dimension over `L`. -/

open Module Finset

namespace Arche.Lessons.Next.N3Layers.RingsOfMaps

variable {L : Type*} [Field L]

/-- The multiplication `ℓ_a`. -/
def ell (a : L) : AddMonoid.End L := AddMonoidHom.mulLeft a

@[simp] theorem ell_apply (a y : L) : ell a y = a * y := rfl

/-- The ring `A` contains all multiplications. -/
def Contains (A : Subring (AddMonoid.End L)) : Prop := ∀ a : L, ell a ∈ A

/-- `A` as a vector space over `L`, with `aT = ℓ_a ∘ T`: the space of the functions `L → L` that are
elements of `A`. -/
def space (A : Subring (AddMonoid.End L)) (hA : Contains A) : Submodule L (L → L) where
  carrier := {f | ∃ T ∈ A, ⇑T = f}
  add_mem' := by rintro _ _ ⟨S, hS, rfl⟩ ⟨T, hT, rfl⟩; exact ⟨S + T, A.add_mem hS hT, rfl⟩
  zero_mem' := ⟨0, A.zero_mem, rfl⟩
  smul_mem' := by rintro a _ ⟨T, hT, rfl⟩; exact ⟨ell a * T, A.mul_mem (hA a) hT, rfl⟩

theorem coe_mem_space {A : Subring (AddMonoid.End L)} {hA : Contains A} {T : AddMonoid.End L} :
    ⇑T ∈ space A hA ↔ T ∈ A :=
  ⟨fun ⟨_, hS, h⟩ => DFunLike.coe_injective h ▸ hS, fun hT => ⟨T, hT, rfl⟩⟩

/-- The subfield `M = {m : T(my) = m T(y) for all T ∈ A, y ∈ L}`. -/
def fieldOf (A : Subring (AddMonoid.End L)) : Subfield L where
  carrier := {m | ∀ T ∈ A, ∀ y, T (m * y) = m * T y}
  mul_mem' := fun {a b} ha hb T hT y => by rw [mul_assoc, ha T hT, hb T hT, mul_assoc]
  one_mem' := fun T _ y => by rw [one_mul, one_mul]
  add_mem' := fun {a b} ha hb T hT y => by rw [add_mul, map_add, ha T hT, hb T hT, add_mul]
  zero_mem' := fun T _ y => by rw [zero_mul, map_zero, zero_mul]
  neg_mem' := fun {a} ha T hT y => by rw [neg_mul, map_neg, ha T hT, neg_mul]
  inv_mem' := fun m hm T hT y => by
    by_cases h : m = 0
    · simp [h]
    · have := hm T hT (m⁻¹ * y)
      rw [mul_inv_cancel_left₀ h] at this
      rw [this, inv_mul_cancel_left₀ h]

theorem mem_fieldOf {A : Subring (AddMonoid.End L)} {m : L} :
    m ∈ fieldOf A ↔ ∀ T ∈ A, ∀ y, T (m * y) = m * T y := Iff.rfl

/-- The ring of all maps that are linear over `M`. -/
def linearMaps (M : Subfield L) : Subring (AddMonoid.End L) where
  carrier := {T | ∀ m ∈ M, ∀ y, T (m * y) = m * T y}
  mul_mem' := fun {S T} hS hT m hm y => by
    change S (T (m * y)) = m * S (T y)
    rw [hT m hm, hS m hm]
  one_mem' := fun _ _ _ => rfl
  add_mem' := fun {S T} hS hT m hm y => by
    change S (m * y) + T (m * y) = m * (S y + T y)
    rw [hT m hm, hS m hm, mul_add]
  zero_mem' := fun m _ _ => (mul_zero m).symm
  neg_mem' := fun {S} hS m hm y => by
    change -S (m * y) = m * -S y
    rw [hS m hm, mul_neg]

theorem mem_linearMaps {M : Subfield L} {T : AddMonoid.End L} :
    T ∈ linearMaps M ↔ ∀ m ∈ M, ∀ y, T (m * y) = m * T y := Iff.rfl

/-- The elements of `linearMaps M` are the maps underlying the linear maps `L → L` over `M`. -/
theorem mem_linearMaps_iff_exists {M : Subfield L} {T : AddMonoid.End L} :
    T ∈ linearMaps M ↔ ∃ f : L →ₗ[M] L, ∀ y, f y = T y :=
  ⟨fun h => ⟨{ toFun := T, map_add' := map_add T, map_smul' := fun m y => h m m.2 y }, fun _ => rfl⟩,
    fun ⟨f, hf⟩ m hm y => by rw [← hf, ← hf]; exact f.map_smul ⟨m, hm⟩ y⟩

theorem contains_linearMaps (M : Subfield L) : Contains (linearMaps M) :=
  fun a m _ y => mul_left_comm a m y

/-- Step 1, the choice of the `x_j`: for independent `F_1, …, F_r` some matrix `F_i(x_j)` is
invertible, because the vectors `(F_1(x), …, F_r(x))` span `L^r`. -/
theorem exists_matrix {r : ℕ} (F : Fin r → L → L) (hF : LinearIndependent L F) :
    ∃ x : Fin r → L, IsUnit (Matrix.of fun i j => F i (x j)).det := by
  classical
  let v : L → Fin r → L := fun x i => F i x
  have hspan : Submodule.span L (Set.range v) = ⊤ := by
    by_contra hc
    obtain ⟨f, hf, hle⟩ := Submodule.exists_le_ker_of_lt_top _ (lt_top_iff_ne_top.2 hc)
    -- The coefficients `c_i` of the functional `f`.
    let c : Fin r → L := fun i => f (Pi.single i 1)
    have hval : ∀ w, f w = ∑ i, c i * w i := fun w => by
      conv_lhs => rw [pi_eq_sum_univ' w, map_sum]
      exact sum_congr rfl fun i _ => by rw [map_smul, smul_eq_mul, mul_comm]
    have h0 : ∑ i, c i • F i = 0 := funext fun x => by
      rw [Finset.sum_apply]
      exact (hval (v x)).symm.trans (hle (Submodule.subset_span ⟨x, rfl⟩))
    have hc0 := Fintype.linearIndependent_iff.1 hF c h0
    exact hf (LinearMap.ext fun w => by simp [hval, hc0])
  obtain ⟨g, hg, -, hli⟩ := Submodule.exists_fun_fin_finrank_span_eq L (Set.range v)
  have hr : finrank L (Submodule.span L (Set.range v)) = r := by
    rw [hspan, finrank_top, finrank_fin_fun]
  choose y hy using hg
  refine ⟨fun j => y (Fin.cast hr.symm j), isUnit_iff_ne_zero.2 fun h0 => ?_⟩
  obtain ⟨c, hc, he⟩ := Matrix.exists_mulVec_eq_zero_iff.2 h0
  have hli' := hli.comp (Fin.cast hr.symm) (Fin.cast_injective _)
  refine hc (funext fun j => Fintype.linearIndependent_iff.1 hli' c ?_ j)
  funext i
  have := congrFun he i
  simp only [Function.comp_apply, ← hy, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  simpa [Matrix.mulVec, dotProduct, mul_comm] using this

section Dual
variable {A : Subring (AddMonoid.End L)} {hA : Contains A} [FiniteDimensional L (space A hA)]

variable (A hA) in
/-- Step 1: a basis `E_i` of `A` over `L` and elements `x_j` with `E_i(x_j) = δ_ij`, and formula (1). -/
theorem dual_basis : ∃ (E : Basis (Fin (finrank L (space A hA))) L (space A hA))
    (x : Fin (finrank L (space A hA)) → L),
    (∀ i j, (E i).1 (x j) = if i = j then 1 else 0) ∧
    ∀ T ∈ A, ∀ y, T y = ∑ k, T (x k) * (E k).1 y := by
  classical
  let F := finBasis L (space A hA)
  obtain ⟨x, hx⟩ := exists_matrix (fun i => (F i).1)
    (F.linearIndependent.map' (space A hA).subtype (Submodule.ker_subtype _))
  let B := Matrix.of fun i j => (F i).1 (x j)
  -- Multiply the column of the `F_i` by the inverse matrix.
  let E' : Fin (finrank L (space A hA)) → space A hA := fun i => ∑ k, B⁻¹ i k • F k
  have hE' : ∀ (c : Fin (finrank L (space A hA)) → L) (G : _ → space A hA) y,
      (∑ k, c k • G k).1 y = ∑ k, c k * (G k).1 y := fun c G y => by
    rw [AddSubmonoidClass.coe_finsetSum, Finset.sum_apply]; rfl
  have hδ : ∀ i j, (E' i).1 (x j) = if i = j then 1 else 0 := fun i j => by
    have h1 : (B⁻¹ * B) i j = (E' i).1 (x j) := by rw [hE']; rfl
    rw [← h1, Matrix.nonsing_inv_mul _ hx, Matrix.one_apply]
  have hli : LinearIndependent L E' := Fintype.linearIndependent_iff.2 fun c hc j => by
    have := congrArg (fun G : space A hA => G.1 (x j)) hc
    rw [hE'] at this
    simpa [hδ] using this
  let E := basisOfLinearIndependentOfCardEqFinrank' _ hli (Fintype.card_fin _)
  have hE : ∀ i, E i = E' i := fun i => by simp [E]
  refine ⟨E, x, fun i j => by rw [hE, hδ], fun T hT y => ?_⟩
  let T' : space A hA := ⟨T, coe_mem_space.2 hT⟩
  have hT' := E.sum_repr T'
  have hT2 : ∀ y, T y = ∑ k, E.repr T' k * (E k).1 y := fun y => by
    rw [← hE', hT']
  -- The coefficient of `E_k` is found by inserting `x_k`.
  have hc : ∀ k, T (x k) = E.repr T' k := fun k => by
    rw [hT2]; simp [hE, hδ]
  rw [hT2 y]
  exact sum_congr rfl fun k _ => by rw [hc]

/-- Step 2: all values `E_i(y)` lie in `M`. -/
theorem value_mem {r : ℕ} {E : Fin r → L → L} {x : Fin r → L}
    (hA : Contains A) (hE : ∀ i, E i ∈ space A hA)
    (hδ : ∀ i j, E i (x j) = if i = j then 1 else 0)
    (h1 : ∀ T ∈ A, ∀ y, T y = ∑ k, T (x k) * E k y) (i : Fin r) (y : L) : E i y ∈ fieldOf A := by
  intro T hT w
  obtain ⟨S, hS, hSE⟩ := hE i
  -- The map `T ∘ ℓ_w ∘ E_i`.
  have h := h1 _ (A.mul_mem (A.mul_mem hT (hA w)) hS) y
  have hk : ∀ k, (T * ell w * S) (x k) = if i = k then T w else 0 := by
    intro k
    change T (w * S (x k)) = _
    rw [hSE, hδ]
    split_ifs
    · rw [mul_one]
    · rw [mul_zero, map_zero]
  simp only [hk, ite_mul, zero_mul, sum_ite_eq, mem_univ, ite_true] at h
  have h' : T (w * E i y) = T w * E i y := by rw [← hSE] at h ⊢; exact h
  rw [mul_comm (E i y) w, h', mul_comm]

variable (A hA) in
/-- Step 3: the elements `x_1, …, x_r` are a basis of `L` over `M`. -/
theorem basis_over : ∃ x : Basis (Fin (finrank L (space A hA))) (fieldOf A) L,
    ∀ T ∈ A, (∀ k, T (x k) = 0) → T = 0 := by
  classical
  obtain ⟨E, x, hδ, h1⟩ := dual_basis A hA
  have hv := value_mem (E := fun i => (E i).1) (x := x) hA (fun i => (E i).2) hδ h1
  have hli : LinearIndependent (fieldOf A) x := Fintype.linearIndependent_iff.2 fun m hm i => by
    obtain ⟨S, hS, hSE⟩ := (E i).2
    have h := congrArg S hm
    rw [map_sum, map_zero] at h
    have : ∀ k, S (m k • x k) = (m k : L) * if i = k then 1 else 0 := fun k => by
      rw [← hδ, ← hSE]; exact (m k).2 S hS (x k)
    simpa [this] using h
  refine ⟨Basis.mk hli fun y _ => ?_, fun T hT h0 => AddMonoidHom.ext fun y => ?_⟩
  · -- Formula (1) for the identity.
    have h : y = ∑ k, x k * (E k).1 y := h1 1 A.one_mem y
    rw [h]
    refine Submodule.sum_mem _ fun k _ => ?_
    rw [mul_comm]
    exact Submodule.smul_mem _ (⟨_, hv k y⟩ : fieldOf A) (Submodule.subset_span ⟨k, rfl⟩)
  · simp only [Basis.mk_apply] at h0
    exact (h1 T hT y).trans (sum_eq_zero fun k _ => by rw [h0, zero_mul])

end Dual

/-- Step 4: a map that is linear over `M` is determined by its values on a basis, and these are
arbitrary. -/
noncomputable def values (M : Subfield L) {ι : Type*} [Finite ι] (b : Basis ι M L) :
    space (linearMaps M) (contains_linearMaps M) ≃ₗ[L] (ι → L) :=
  LinearEquiv.ofBijective
    { toFun := fun T i => T.1 (b i)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
    ⟨by
      rintro ⟨_, S, hS, rfl⟩ ⟨_, T, hT, rfl⟩ h
      have h' : ∀ i, S (b i) = T (b i) := fun i => congrFun h i
      obtain ⟨f, hf⟩ := mem_linearMaps_iff_exists.1 hS
      obtain ⟨g, hg⟩ := mem_linearMaps_iff_exists.1 hT
      have : f = g := b.ext fun i => (hf _).trans ((h' i).trans (hg _).symm)
      exact Subtype.ext (funext fun y =>
        (hf y).symm.trans ((DFunLike.congr_fun this y).trans (hg y))),
      fun w => ⟨⟨b.constr ℕ w, (b.constr ℕ w).toAddMonoidHom,
        mem_linearMaps_iff_exists.2 ⟨b.constr ℕ w, fun _ => rfl⟩, rfl⟩, funext fun i => b.constr_basis ℕ w i⟩⟩

/-- Steps 4 and 5: the ring of the maps that are linear over `M` has the dimension `[L : M]`. -/
theorem dimension (M : Subfield L) [FiniteDimensional M L] :
    FiniteDimensional L (space (linearMaps M) (contains_linearMaps M)) ∧
      finrank L (space (linearMaps M) (contains_linearMaps M)) = finrank M L := by
  let e := values M (finBasis M L)
  exact ⟨e.symm.finiteDimensional, by rw [e.finrank_eq, finrank_fin_fun]⟩

theorem le_linearMaps (A : Subring (AddMonoid.End L)) : A ≤ linearMaps (fieldOf A) :=
  fun T hT _ hm y => hm T hT y

/-- Part (a). -/
theorem part_a (A : Subring (AddMonoid.End L)) (hA : Contains A) [FiniteDimensional L (space A hA)] :
    FiniteDimensional (fieldOf A) L ∧ finrank (fieldOf A) L = finrank L (space A hA) ∧
      linearMaps (fieldOf A) = A := by
  obtain ⟨x, -⟩ := basis_over A hA
  have hfin : FiniteDimensional (fieldOf A) L := x.finiteDimensional_of_finite
  have hr : finrank (fieldOf A) L = finrank L (space A hA) := by
    rw [finrank_eq_card_basis x, Fintype.card_fin]
  obtain ⟨hf, hd⟩ := dimension (fieldOf A)
  -- The space of the maps that are linear over `M` contains `A` and has the same dimension.
  have hle : space A hA ≤ space (linearMaps (fieldOf A)) (contains_linearMaps _) :=
    fun _ ⟨T, hT, h⟩ => ⟨T, le_linearMaps A hT, h⟩
  have he := Submodule.eq_of_le_of_finrank_eq hle (hr.symm.trans hd.symm)
  exact ⟨hfin, hr, le_antisymm (fun T hT => coe_mem_space.1 (he.symm.le (coe_mem_space.2 hT)))
    (le_linearMaps A)⟩

/-- Step 5: the field that belongs to the ring of `M` is `M`. -/
theorem fieldOf_linearMaps (M : Subfield L) [FiniteDimensional M L] :
    fieldOf (linearMaps M) = M := by
  obtain ⟨hf, hd⟩ := dimension M
  obtain ⟨-, hr, -⟩ := part_a (linearMaps M) (contains_linearMaps M)
  have hle : M ≤ fieldOf (linearMaps M) := fun m hm T hT y => hT m hm y
  let N : IntermediateField M L := Subfield.extendScalars hle
  have hN : finrank N L = finrank M L := hr.trans hd
  have h : (⊥ : IntermediateField M L) = N :=
    IntermediateField.eq_of_le_of_finrank_eq' bot_le (by rw [hN, IntermediateField.finrank_bot'])
  refine le_antisymm (fun m hm => ?_) hle
  have : m ∈ (⊥ : IntermediateField M L) := h.symm ▸ (show m ∈ N from hm)
  obtain ⟨m', rfl⟩ := IntermediateField.mem_bot.1 this
  exact m'.2

/-- `fld.layers.rings-of-maps.proof`. (a) For a ring `A` of additive maps that contains all
multiplications and has finite dimension over `L`, the subfield `M` has the degree `dim_L A` below `L`,
and `A` consists of the maps that are linear over `M`. (b) So `M ↦ {maps linear over M}` and
`A ↦ fieldOf A` are inverse bijections that reverse inclusions. -/
theorem ringsOfMaps (L : Type*) [Field L] :
    (∀ (A : Subring (AddMonoid.End L)) (hA : Contains A), FiniteDimensional L (space A hA) →
      (∀ m : L, m ∈ fieldOf A ↔ ∀ T ∈ A, ∀ y, T (m * y) = m * T y) ∧
      FiniteDimensional (fieldOf A) L ∧ finrank (fieldOf A) L = finrank L (space A hA) ∧
      ∀ T : AddMonoid.End L, T ∈ A ↔ ∃ f : L →ₗ[fieldOf A] L, ∀ y, f y = T y) ∧
    ∃ e : {M : Subfield L // FiniteDimensional M L} ≃o
        {A : Subring (AddMonoid.End L) // ∃ hA : Contains A, FiniteDimensional L (space A hA)}ᵒᵈ,
      (∀ M, (OrderDual.ofDual (e M)).1 = linearMaps M.1) ∧
      ∀ A, (e.symm (OrderDual.toDual A)).1 = fieldOf A.1 := by
  refine ⟨fun A hA _ => ?_, ?_⟩
  · obtain ⟨h1, h2, h3⟩ := part_a A hA
    exact ⟨fun _ => Iff.rfl, h1, h2, fun T => by rw [← mem_linearMaps_iff_exists, h3]⟩
  · have hback : ∀ M : {M : Subfield L // FiniteDimensional M L}, fieldOf (linearMaps M.1) = M.1 :=
      fun M => haveI := M.2; fieldOf_linearMaps M.1
    refine ⟨{ toFun := fun M => OrderDual.toDual ⟨linearMaps M.1, contains_linearMaps _,
                haveI := M.2; (dimension M.1).1⟩
              invFun := fun A => ⟨fieldOf (OrderDual.ofDual A).1, by
                obtain ⟨hA, h⟩ := (OrderDual.ofDual A).2
                exact (part_a _ hA).1⟩
              left_inv := fun M => Subtype.ext (hback M)
              right_inv := fun A => by
                obtain ⟨hA, h⟩ := (OrderDual.ofDual A).2
                exact congrArg OrderDual.toDual (Subtype.ext (part_a _ hA).2.2)
              map_rel_iff' := fun {M N} => ⟨fun h => ?_, fun h T hT m hm y => hT m (h hm) y⟩ },
      fun _ => rfl, fun _ => rfl⟩
    have h' : linearMaps N.1 ≤ linearMaps M.1 := h
    change M.1 ≤ N.1
    rw [← hback M, ← hback N]
    exact fun m hm T hT y => hm T (h' hT) y

end Arche.Lessons.Next.N3Layers.RingsOfMaps
