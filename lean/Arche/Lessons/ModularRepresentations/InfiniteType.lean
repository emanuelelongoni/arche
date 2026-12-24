import Arche.Lessons.ModularRepresentations.PGroups

namespace Arche.Lessons.ModularRepresentations.InfiniteType

open MonoidAlgebra Module Shared Matrix
noncomputable section
universe u v w

variable (p : ℕ) [Fact p.Prime] (K : Type u) [Field K] [CharP K p]

/-- The nilpotent matrix. -/
def N : Matrix (Fin 2) (Fin 2) K := !![0, 1; 0, 0]

theorem N_sq : N K * N K = 0 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [N, Matrix.mul_apply]

variable {K}
theorem mul_unipotent (c d : K) : (1 + c • N K) * (1 + d • N K) = 1 + (c + d) • N K := by
  rw [mul_add, add_mul, add_mul, smul_mul_smul_comm, N_sq, smul_zero, add_smul]
  simp [add_assoc]

/-- The matrix `1 + c N`, with the inverse `1 - c N`. -/
def unip (c : K) : (Matrix (Fin 2) (Fin 2) K)ˣ :=
  ⟨1 + c • N K, 1 + (-c) • N K, by rw [mul_unipotent, add_neg_cancel, zero_smul, add_zero],
    by rw [mul_unipotent, neg_add_cancel, zero_smul, add_zero]⟩

omit [Fact p.Prime] in
/-- `(1 + c N)^p = 1 + p c N = 1`. -/
theorem unip_pow (c : K) : unip c ^ p = 1 := by
  have h (n : ℕ) : ((unip c ^ n : (Matrix (Fin 2) (Fin 2) K)ˣ) : Matrix _ _ K) =
      1 + ((n : K) * c) • N K := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ, Units.val_mul, ih]
      change _ * (1 + c • N K) = _
      rw [mul_unipotent, Nat.cast_succ, add_mul, one_mul]
  ext1
  rw [h, CharP.cast_eq_zero, zero_mul, zero_smul, add_zero, Units.val_one]

theorem unip_comm (c d : K) : Commute (unip c) (unip d) := by
  ext1
  change (1 + c • N K) * (1 + d • N K) = (1 + d • N K) * (1 + c • N K)
  rw [mul_unipotent, mul_unipotent, add_comm c d]

variable {C : Type v} {D : Type w} [Group C] [Group D] {a : C} {b : D}
  (ha : ∀ x, x ∈ Subgroup.zpowers a) (hb : ∀ x, x ∈ Subgroup.zpowers b)
  (oa : Nat.card C = p) (ob : Nat.card D = p)

omit [Fact p.Prime] in
include ha oa in
theorem order_gen : orderOf a = p := by rw [orderOf_eq_card_of_forall_mem_zpowers ha, oa]

/-- Step 1: the action of the product on `K²`, where `a` acts as `1 + N` and `b` as `1 + λ N`. -/
def hom (l : K) : C × D →* (Matrix (Fin 2) (Fin 2) K)ˣ :=
  MonoidHom.noncommCoprod
    (monoidHomOfForallMemZpowers ha (g' := unip (1 : K))
      (by rw [order_gen p ha oa]; exact orderOf_dvd_of_pow_eq_one (unip_pow p 1)))
    (monoidHomOfForallMemZpowers hb (g' := unip l)
      (by rw [order_gen p hb ob]; exact orderOf_dvd_of_pow_eq_one (unip_pow p l)))
    (fun x y => by
      obtain ⟨n, rfl⟩ := ha x
      obtain ⟨m, rfl⟩ := hb y
      simp only [map_zpow, monoidHomOfForallMemZpowers_apply_gen]
      exact ((unip_comm 1 l).zpow_left n).zpow_right m)

/-- `M_λ` as a representation on `K²`. -/
def rep (l : K) : Representation K (C × D) (Fin 2 → K) :=
  (Matrix.toLinAlgEquiv' : Matrix (Fin 2) (Fin 2) K ≃ₐ[K] _).toMonoidHom.comp
    ((Units.coeHom _).comp (hom p ha hb oa ob l))

omit [Fact p.Prime] in
theorem rep_a (l : K) (v : Fin 2 → K) :
    rep p ha hb oa ob l (a, 1) v = v + ![v 1, 0] := by
  have : hom p ha hb oa ob l (a, 1) = unip 1 := by
    simp [hom, monoidHomOfForallMemZpowers_apply_gen]
  change (Matrix.mulVecLin (hom p ha hb oa ob l (a, 1)).val) v = _
  rw [this, Matrix.mulVecLin_apply]
  ext i
  fin_cases i <;> simp [unip, N, Matrix.mulVec, dotProduct, Fin.sum_univ_two]

omit [Fact p.Prime] in
theorem rep_b (l : K) (v : Fin 2 → K) :
    rep p ha hb oa ob l (1, b) v = v + ![l * v 1, 0] := by
  have : hom p ha hb oa ob l (1, b) = unip l := by
    simp [hom, monoidHomOfForallMemZpowers_apply_gen]
  change (Matrix.mulVecLin (hom p ha hb oa ob l (1, b)).val) v = _
  rw [this, Matrix.mulVecLin_apply]
  ext i
  fin_cases i <;> simp [unip, N, Matrix.mulVec, dotProduct, Fin.sum_univ_two]

include oa ob in
theorem isPGroup : IsPGroup p (C × D) := by
  have : Finite C := Nat.finite_of_card_ne_zero (oa ▸ (Fact.out : p.Prime).ne_zero)
  exact IsPGroup.of_card (n := 2) (by rw [Nat.card_prod, oa, ob, sq])

/-- Step 2: `M_λ` is indecomposable. -/
theorem indecomposable (l : K) :
    Indecomposable K[C × D] (rep p ha hb oa ob l).asModule := by
  have hp := (Fact.out : p.Prime)
  have : Finite C := Nat.finite_of_card_ne_zero (oa ▸ hp.ne_zero)
  have : Finite D := Nat.finite_of_card_ne_zero (ob ▸ hp.ne_zero)
  let ρ := rep p ha hb oa ob l
  let e : ρ.asModule ≃ₗ[K] (Fin 2 → K) := ρ.asModuleEquiv
  have act (g : C × D) (v : ρ.asModule) : e ((single g 1 : K[C × D]) • v) = ρ g (e v) := by
    have := ρ.asModuleEquiv_map_smul (single g 1) v
    rwa [Representation.asAlgebraHom_single_one] at this
  refine ⟨e.toEquiv.nontrivial, fun X Y h => ?_⟩
  by_contra! hne
  -- a nonzero submodule contains a fixed vector, and this lies in the kernel of `N`
  have fixed (X : Submodule K[C × D] ρ.asModule) (hX : X ≠ ⊥) :
      ∃ x ∈ X, x ≠ 0 ∧ e x 1 = 0 := by
    have : Nontrivial X := Submodule.nontrivial_iff_ne_bot.mpr hX
    obtain ⟨x, hx, fx⟩ := PGroups.fixedVector p K (isPGroup p oa ob) X
    refine ⟨x.1, x.2, fun h => hx (Subtype.ext h), ?_⟩
    have h1 := congrArg e (congrArg Subtype.val (fx (a, 1)))
    change e ((single (a, 1) 1 : K[C × D]) • x.1) = e x.1 at h1
    rw [act, rep_a] at h1
    simpa using congrFun h1 0
  obtain ⟨x, xX, x0, hx⟩ := fixed X hne.1
  obtain ⟨y, yY, y0, hy⟩ := fixed Y hne.2
  -- so `x` and `y` are proportional
  have coord (z : ρ.asModule) (hz : z ≠ 0) (h1 : e z 1 = 0) : e z 0 ≠ 0 := fun h0 => hz (by
    apply e.injective
    rw [map_zero]
    ext i; fin_cases i <;> assumption)
  have prop : (e y 0) • x = (e x 0) • y := by
    apply e.injective
    rw [map_smul, map_smul]
    ext i; fin_cases i
    · simp [mul_comm]
    · simp [hx, hy]
  have stab (X : Submodule K[C × D] ρ.asModule) (c : K) (z) (hz : z ∈ X) : c • z ∈ X :=
    X.smul_of_tower_mem c hz
  have zero := Submodule.disjoint_def.mp h.disjoint _ (stab X _ _ xX) (prop ▸ stab Y _ _ yY)
  exact (smul_ne_zero (coord y y0 hy) x0) zero

omit [Fact p.Prime] in
/-- Step 3: an isomorphism `M_λ ≅ M_μ` commutes with `N`, so `λ = μ`. -/
theorem eq_of_iso (l m : K)
    (h : Nonempty ((rep p ha hb oa ob l).asModule ≃ₗ[K[C × D]] (rep p ha hb oa ob m).asModule)) :
    l = m := by
  obtain ⟨t⟩ := h
  let e := (rep p ha hb oa ob l).asModuleEquiv
  let f := (rep p ha hb oa ob m).asModuleEquiv
  let T : (Fin 2 → K) ≃ₗ[K] (Fin 2 → K) := (e.symm.trans (t.restrictScalars K)).trans f
  have int (g : C × D) (v : Fin 2 → K) :
      T (rep p ha hb oa ob l g v) = rep p ha hb oa ob m g (T v) := by
    have h1 : e ((single g 1 : K[C × D]) • e.symm v) = rep p ha hb oa ob l g v := by
      have := (rep p ha hb oa ob l).asModuleEquiv_map_smul (single g 1) (e.symm v)
      rw [Representation.asAlgebraHom_single_one] at this
      exact this.trans (by rw [LinearEquiv.apply_symm_apply])
    have h2 := (rep p ha hb oa ob m).asModuleEquiv_map_smul (single g 1) (t (e.symm v))
    rw [Representation.asAlgebraHom_single_one] at h2
    change f (t (e.symm _)) = _
    rw [← h1, LinearEquiv.symm_apply_apply, map_smul]
    exact h2
  -- `T N = N T` and `T (λ N) = (μ N) T`, applied to the second unit vector
  let v : Fin 2 → K := ![0, 1]
  have hN : T ![1, 0] = ![T v 1, 0] := by
    have := int (a, 1) v
    rw [rep_a, rep_a, map_add] at this
    simpa [v] using add_left_cancel this
  have hL : T ![l, 0] = ![m * T v 1, 0] := by
    have := int (1, b) v
    rw [rep_b, rep_b, map_add] at this
    simpa [v] using add_left_cancel this
  have sc : (![l, 0] : Fin 2 → K) = l • ![1, 0] := by simp
  rw [sc, map_smul, hN] at hL
  have h0 : l * T v 1 = m * T v 1 := by simpa using congrFun hL 0
  have ne : T v 1 ≠ 0 := fun h => by
    have z : T ![1, 0] = 0 := by rw [hN, h]; simp
    have := T.injective (z.trans (map_zero T).symm)
    simpa using congrFun this 0
  exact mul_right_cancel₀ ne h0

/-- x.grp.modular-representations.infinite-type.solution: for an infinite field `K` of
characteristic `p` and the product of two cyclic groups of order `p` with the generators `a`, `b`,
the modules `M_λ` form an infinite family of indecomposable modules of dimension 2, no two of them
isomorphic. -/
theorem infiniteType (K : Type u) [Field K] [CharP K p] [Infinite K] (C : Type v) (D : Type w)
    [Group C] [Group D] (oa : Nat.card C = p) (ob : Nat.card D = p) (a : C) (b : D)
    (ha : ∀ x, x ∈ Subgroup.zpowers a) (hb : ∀ x, x ∈ Subgroup.zpowers b) :
    ∃ ρ : K → Representation K (C × D) (Fin 2 → K),
      (∀ l v, ρ l (a, 1) v = (1 + N K) *ᵥ v ∧ ρ l (1, b) v = (1 + l • N K) *ᵥ v) ∧
      Infinite K ∧
      (∀ l, finrank K (ρ l).asModule = 2 ∧ Indecomposable K[C × D] (ρ l).asModule) ∧
      ∀ l m, Nonempty ((ρ l).asModule ≃ₗ[K[C × D]] (ρ m).asModule) → l = m := by
  refine ⟨rep p ha hb oa ob, fun l v => ⟨?_, ?_⟩, inferInstance, fun l =>
    ⟨by rw [(rep p ha hb oa ob l).asModuleEquiv.finrank_eq, finrank_fin_fun],
      indecomposable p ha hb oa ob l⟩, eq_of_iso p ha hb oa ob⟩
  · rw [rep_a]
    ext i; fin_cases i <;> simp [N, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  · rw [rep_b]
    ext i; fin_cases i <;> simp [N, Matrix.mulVec, dotProduct, Fin.sum_univ_two]

end
end Arche.Lessons.ModularRepresentations.InfiniteType
