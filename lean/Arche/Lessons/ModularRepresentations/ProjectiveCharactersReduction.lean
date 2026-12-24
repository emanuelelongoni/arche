import Mathlib

/-! Reduction of a module over a discrete valuation ring modulo the maximal ideal, and the lift of
an idempotent. Auxiliary to ProjectiveCharacters.lean. -/

namespace Arche.Lessons.ModularRepresentations.ProjectiveCharactersReduction

open Module IsLocalRing Submodule
noncomputable section
set_option linter.unusedSectionVars false

/-! ### Coordinates and the submodules `I E` -/
section Coordinates
variable {O : Type*} [CommRing O] {E : Type*} [AddCommGroup E] [Module O E]

theorem map_mem {E' : Type*} [AddCommGroup E'] [Module O E'] (f : E →ₗ[O] E') {I : Ideal O} {x : E}
    (hx : x ∈ I • (⊤ : Submodule O E)) : f x ∈ I • (⊤ : Submodule O E') := by
  have : f x ∈ (I • (⊤ : Submodule O E)).map f := ⟨x, hx, rfl⟩
  rw [Submodule.map_smul''] at this
  exact Submodule.smul_mono le_rfl le_top this

theorem mem_ideal {I : Ideal O} {c : O} : c ∈ I • (⊤ : Submodule O O) ↔ c ∈ I := by
  rw [smul_eq_mul, Ideal.mul_top]

theorem mem_iff_coord {κ : Type*} [Fintype κ] (b : Basis κ O E) {I : Ideal O} {x : E} :
    x ∈ I • (⊤ : Submodule O E) ↔ ∀ i, b.repr x i ∈ I := by
  constructor
  · intro hx i
    exact mem_ideal.mp (map_mem (b.coord i) hx)
  · intro h
    rw [← b.sum_repr x]
    exact sum_mem fun i _ => smul_mem_smul (h i) trivial

/-- A free module of finite rank over a complete ring is complete. -/
theorem complete (I : Ideal O) [IsAdicComplete I O] [Module.Free O E] [Module.Finite O E] :
    IsAdicComplete I E := by
  let b := Module.Free.chooseBasis O E
  refine { haus' := fun x hx => ?_, prec' := fun f hf => ?_ }
  · rw [← b.repr.map_eq_zero_iff]
    ext i
    refine IsHausdorff.haus (I := I) inferInstance _ fun n => ?_
    rw [SModEq.zero, mem_ideal]
    exact (mem_iff_coord b).mp (SModEq.zero.mp (hx n)) i
  · have lim : ∀ i, ∃ L, ∀ n, b.repr (f n) i ≡ L [SMOD (I ^ n • ⊤ : Submodule O O)] := by
      intro i
      refine IsPrecomplete.prec inferInstance fun {m n} hmn => ?_
      rw [SModEq.sub_mem, mem_ideal]
      have := (mem_iff_coord b).mp (SModEq.sub_mem.mp (hf hmn)) i
      simpa using this
    choose L hL using lim
    refine ⟨∑ i, L i • b i, fun n => ?_⟩
    rw [SModEq.sub_mem, mem_iff_coord b]
    intro i
    have := mem_ideal.mp (SModEq.sub_mem.mp (hL i n))
    rw [map_sub, sub_apply, Basis.repr_sum_self]
    exact this

end Coordinates

/-! ### Step 1: lifting an idempotent -/
section Idempotents
variable {O : Type*} [CommRing O] {E : Type*} [Ring E] [Algebra O E] {I J : Ideal O}

theorem mul_mem {a b : E} (ha : a ∈ I • (⊤ : Submodule O E)) (hb : b ∈ J • (⊤ : Submodule O E)) :
    a * b ∈ (I * J) • (⊤ : Submodule O E) := by
  refine Submodule.smul_induction_on ha (fun r hr z _ => ?_) fun x y hx hy => ?_
  · rw [smul_mul_assoc, Submodule.mul_smul]
    exact smul_mem_smul hr (map_mem (LinearMap.mulLeft O z) hb)
  · rw [add_mul]; exact add_mem hx hy

theorem mul_mem_left (a : E) {b : E} (hb : b ∈ J • (⊤ : Submodule O E)) :
    a * b ∈ J • (⊤ : Submodule O E) := map_mem (LinearMap.mulLeft O a) hb

theorem mul_mem_right (a : E) {b : E} (hb : b ∈ J • (⊤ : Submodule O E)) :
    b * a ∈ J • (⊤ : Submodule O E) := map_mem (LinearMap.mulRight O a) hb

/-- Step 1. The sequence `x ↦ 3x² - 2x³` converges to an idempotent. -/
theorem lift_idempotent [IsAdicComplete I E] (x₀ : E) (h : x₀ * x₀ - x₀ ∈ I • (⊤ : Submodule O E)) :
    ∃ e : E, IsIdempotentElem e ∧ e - x₀ ∈ I • (⊤ : Submodule O E) := by
  let x : ℕ → E := fun k => Nat.rec x₀ (fun _ y => 3 * (y * y) - 2 * (y * y * y)) k
  have hx (k) : x (k + 1) = 3 * (x k * x k) - 2 * (x k * x k * x k) := rfl
  have diff (k) : x (k + 1) - x k = (x k * x k - x k) * (1 - 2 * x k) := by
    rw [hx]; noncomm_ring
  have next (k) : x (k + 1) * x (k + 1) - x (k + 1) =
      (x k * x k - x k) * (x k * x k - x k) * (4 * (x k * x k) - 4 * x k - 3) := by
    rw [hx]; noncomm_ring
  have small (k) : x k * x k - x k ∈ I ^ (k + 1) • (⊤ : Submodule O E) := by
    induction k with
    | zero => rw [zero_add, pow_one]; exact h
    | succ k ih =>
      rw [next]
      refine mul_mem_right _ (Submodule.smul_mono ?_ le_rfl (mul_mem ih ih))
      rw [← pow_add]
      exact Ideal.pow_le_pow_right (by omega)
  have step (k) : x (k + 1) - x k ∈ I ^ (k + 1) • (⊤ : Submodule O E) := by
    rw [diff]; exact mul_mem_right _ (small k)
  have cauchy {m n : ℕ} (hmn : m ≤ n) : x m ≡ x n [SMOD (I ^ m • ⊤ : Submodule O E)] := by
    induction n, hmn using Nat.le_induction with
    | base => rfl
    | succ n hn ih =>
      refine ih.trans (SModEq.symm (SModEq.sub_mem.mpr ?_))
      exact Submodule.smul_mono (Ideal.pow_le_pow_right (by omega)) le_rfl (step n)
  obtain ⟨e, he⟩ := IsPrecomplete.prec (I := I) (M := E) inferInstance cauchy
  have near (n) : e - x n ∈ I ^ n • (⊤ : Submodule O E) := SModEq.sub_mem.mp (he n).symm
  refine ⟨e, ?_, ?_⟩
  · rw [IsIdempotentElem, ← sub_eq_zero]
    refine IsHausdorff.haus (I := I) inferInstance _ fun n => SModEq.zero.mpr ?_
    have : e * e - e = e * (e - x n) + (e - x n) * x n + (x n * x n - x n) - (e - x n) := by
      noncomm_ring
    rw [this]
    refine sub_mem (add_mem (add_mem (mul_mem_left _ (near n)) (mul_mem_right _ (near n))) ?_)
      (near n)
    exact Submodule.smul_mono (Ideal.pow_le_pow_right (by omega)) le_rfl (small n)
  · have h1 := near 1
    have h2 := step 0
    rw [pow_one] at h1
    rw [zero_add, pow_one] at h2
    have := add_mem h1 h2
    rwa [sub_add_sub_cancel] at this

end Idempotents

/-! ### Reduction -/
section Reduction
variable {O K : Type*} [CommRing O] [IsLocalRing O] [Field K] {res : O →+* K}
  (hres : Function.Surjective res)
  {L M : Type*} [AddCommGroup L] [Module O L] [AddCommGroup M] [Module K M]

/-- The map `π : L → M` identifies `M` with `L/𝔪L`. -/
structure IsRed (π : L →ₛₗ[res] M) : Prop where
  surj : Function.Surjective π
  ker : ∀ x, π x = 0 → x ∈ maximalIdeal O • (⊤ : Submodule O L)

include hres in
theorem res_mem {c : O} : res c = 0 ↔ c ∈ maximalIdeal O := by
  have := RingHom.ker_isMaximal_of_surjective res hres
  rw [← IsLocalRing.eq_maximalIdeal this, RingHom.mem_ker]

include hres in
/-- `𝔪L` is the whole kernel. -/
theorem red_zero (π : L →ₛₗ[res] M) {x : L} (hx : x ∈ maximalIdeal O • (⊤ : Submodule O L)) :
    π x = 0 := by
  refine Submodule.smul_induction_on hx (fun r hr z _ => ?_) fun x y hx hy => ?_
  · rw [LinearMap.map_smulₛₗ, (res_mem hres).mpr hr, zero_smul]
  · rw [map_add, hx, hy, add_zero]

include hres in
/-- The images of a basis of `L` are a basis of `L/𝔪L`. -/
theorem IsRed.basis {π : L →ₛₗ[res] M} (h : IsRed π) {κ : Type*} [Fintype κ] (b : Basis κ O L) :
    ∃ c : Basis κ K M, ∀ i, c i = π (b i) := by
  have ind : LinearIndependent K fun i => π (b i) := by
    rw [Fintype.linearIndependent_iff]
    intro c hc i
    choose d hd using fun i => hres (c i)
    have : π (∑ i, d i • b i) = 0 := by
      rw [map_sum, ← hc]
      exact Finset.sum_congr rfl fun i _ => by rw [LinearMap.map_smulₛₗ, hd]
    have := (mem_iff_coord b).mp (h.ker _ this) i
    rw [Basis.repr_sum_self] at this
    rw [← hd, (res_mem hres).mpr this]
  have spans : ⊤ ≤ span K (Set.range fun i => π (b i)) := by
    intro x _
    obtain ⟨x, rfl⟩ := h.surj x
    rw [← b.sum_repr x, map_sum]
    refine sum_mem fun i _ => ?_
    rw [LinearMap.map_smulₛₗ]
    exact smul_mem _ _ (subset_span ⟨i, rfl⟩)
  exact ⟨Basis.mk ind spans, fun i => Basis.mk_apply ind spans i⟩

include hres in
theorem IsRed.finrank {π : L →ₛₗ[res] M} (h : IsRed π) [Module.Free O L] [Module.Finite O L] :
    finrank K M = finrank O L := by
  obtain ⟨c, -⟩ := h.basis hres (Module.Free.chooseBasis O L)
  rw [finrank_eq_card_basis c, finrank_eq_card_chooseBasisIndex]

include hres in
theorem IsRed.finite {π : L →ₛₗ[res] M} (h : IsRed π) [Module.Free O L] [Module.Finite O L] :
    FiniteDimensional K M := by
  obtain ⟨c, -⟩ := h.basis hres (Module.Free.chooseBasis O L)
  exact Module.Finite.of_basis c

include hres in
/-- Elements that reduce to a basis are a basis: the determinant is a unit. -/
theorem IsRed.lift_basis {π : L →ₛₗ[res] M} (h : IsRed π) [Module.Free O L] [Module.Finite O L]
    {κ : Type*} [Fintype κ] (c : Basis κ K M) (w : κ → L) (hw : ∀ i, π (w i) = c i) :
    ∃ b : Basis κ O L, ∀ i, b i = w i := by
  classical
  have card : Fintype.card (Module.Free.ChooseBasisIndex O L) = Fintype.card κ := by
    rw [← finrank_eq_card_chooseBasisIndex, ← h.finrank hres, finrank_eq_card_basis c]
  let b := (Module.Free.chooseBasis O L).reindex (Fintype.equivOfCardEq card)
  obtain ⟨d, hd⟩ := h.basis hres b
  have e : (d.toMatrix c) = (b.toMatrix w).map res := by
    ext i j
    rw [Basis.toMatrix_apply, Matrix.map_apply, Basis.toMatrix_apply, ← hw]
    have : π (w j) = ∑ i, res (b.repr (w j) i) • d i := by
      conv_lhs => rw [← b.sum_repr (w j), map_sum]
      exact Finset.sum_congr rfl fun i _ => by rw [LinearMap.map_smulₛₗ, hd]
    rw [this, Basis.repr_sum_self]
  have u : IsUnit (b.det w) := by
    by_contra hu
    have h0 : res (b.det w) = 0 := (res_mem hres).mpr ((mem_maximalIdeal _).mpr hu)
    have h1 : d.det c = res (b.det w) := by
      rw [Basis.det_apply, Basis.det_apply, e, RingHom.map_det]; rfl
    exact (d.isUnit_det c).ne_zero (h1.trans h0)
  obtain ⟨li, sp⟩ := (b.is_basis_iff_det).mpr u
  exact ⟨Basis.mk li sp.ge, fun i => Basis.mk_apply li sp.ge i⟩

end Reduction
end
end Arche.Lessons.ModularRepresentations.ProjectiveCharactersReduction
