import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Topology.Algebra.Module.FiniteDimension
import Mathlib.Tactic

/-!
Von Neumann's bicommutant theorem. The inner product `⟨x, y⟩` of the atom, linear in the first
place, is `inner ℂ y x` here.
-/

namespace Arche.Lessons.CStarAlgebras.Bicommutant

open Set

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- The hypotheses on `M`: it contains `1` and is closed under sums, products, adjoints and
multiples. -/
structure OperatorAlgebra (M : Set (H →L[ℂ] H)) : Prop where
  one : 1 ∈ M
  add : ∀ S ∈ M, ∀ T ∈ M, S + T ∈ M
  mul : ∀ S ∈ M, ∀ T ∈ M, S * T ∈ M
  star : ∀ S ∈ M, star S ∈ M
  smul : ∀ (c : ℂ), ∀ S ∈ M, c • S ∈ M

/-- The commutant: all bounded operators that commute with all elements of `M`. -/
def commutant (M : Set (H →L[ℂ] H)) : Set (H →L[ℂ] H) := {R | ∀ S ∈ M, S * R = R * S}

/-- `M` as a linear subspace. -/
def OperatorAlgebra.space {M : Set (H →L[ℂ] H)} (hM : OperatorAlgebra M) :
    Submodule ℂ (H →L[ℂ] H) where
  carrier := M
  add_mem' {S T} hS hT := hM.add S hS T hT
  zero_mem' := by simpa using hM.smul 0 1 hM.one
  smul_mem' c S hS := hM.smul c S hS

/-- Step 1. `T x` lies in the closure of `{S x : S ∈ M}`. -/
theorem oneVector {M : Set (H →L[ℂ] H)} (hM : OperatorAlgebra M) {T : H →L[ℂ] H}
    (hT : T ∈ commutant (commutant M)) (x : H) :
    T x ∈ closure ((fun S : H →L[ℂ] H => S x) '' M) := by
  let O : Submodule ℂ H := hM.space.map (ContinuousLinearMap.apply ℂ H x).toLinearMap
  have hO : (O : Set H) = (fun S : H →L[ℂ] H => S x) '' M := rfl
  let E := O.topologicalClosure
  have : CompleteSpace E := O.isClosed_topologicalClosure.completeSpace_coe
  -- every `S ∈ M` maps `E` into `E`
  have inv : ∀ S ∈ M, ∀ y ∈ E, S y ∈ E := by
    intro S hS y hy
    refine map_mem_closure S.continuous hy ?_
    rintro _ ⟨R, hR, rfl⟩
    exact ⟨S * R, hM.mul S hS R hR, rfl⟩
  -- and the orthogonal complement into itself
  have perp : ∀ S ∈ M, ∀ y ∈ Eᗮ, S y ∈ Eᗮ := by
    intro S hS y hy
    rw [Submodule.mem_orthogonal] at hy ⊢
    intro z hz
    rw [← ContinuousLinearMap.adjoint_inner_left]
    exact hy _ (inv _ (hM.star S hS) z hz)
  -- so the projection is in `M'`
  have hP : E.starProjection ∈ commutant M := by
    intro S hS
    ext y
    change S (E.starProjection y) = E.starProjection (S y)
    have split : S y = S (E.starProjection y) + S (y - E.starProjection y) := by
      rw [← map_add]; congr 1; abel
    rw [split, map_add, E.starProjection_eq_self_iff.mpr
        (inv S hS _ (E.starProjection_apply_mem y)),
      E.starProjection_apply_eq_zero_iff.mpr
        (perp S hS _ (E.sub_starProjection_mem_orthogonal y)), add_zero]
  have hx : x ∈ E := O.le_topologicalClosure ⟨1, hM.one, rfl⟩
  have e : T x = E.starProjection (T x) := by
    have c := DFunLike.congr_fun (hT _ hP) x
    change E.starProjection (T x) = T (E.starProjection x) at c
    rw [c, E.starProjection_eq_self_iff.mpr hx]
  rw [← hO]
  change T x ∈ E
  rw [e]
  exact E.starProjection_apply_mem _

/-- The operator `Ŝ (y₁,…,yₙ) = (S y₁,…,S yₙ)` on `Hⁿ`. -/
noncomputable def hat (n : ℕ) (S : H →L[ℂ] H) :
    PiLp 2 (fun _ : Fin n => H) →L[ℂ] PiLp 2 (fun _ : Fin n => H) :=
  (PiLp.continuousLinearEquiv 2 ℂ (fun _ : Fin n => H)).symm.toContinuousLinearMap ∘L
    ContinuousLinearMap.pi (fun i => S ∘L PiLp.proj 2 (fun _ : Fin n => H) i)

omit [CompleteSpace H] in
@[simp] theorem hat_apply (n : ℕ) (S : H →L[ℂ] H) (y : PiLp 2 (fun _ : Fin n => H)) (i : Fin n) :
    hat n S y i = S (y i) := rfl

theorem hat_star (n : ℕ) (S : H →L[ℂ] H) : star (hat n S) = hat n (star S) := by
  refine (ContinuousLinearMap.eq_adjoint_iff _ _).mpr (fun x y => ?_) |>.symm
  simp only [PiLp.inner_apply, hat_apply]
  exact Finset.sum_congr rfl fun i _ => ContinuousLinearMap.adjoint_inner_left _ _ _

/-- The set `M̂` satisfies the hypotheses of the theorem. -/
theorem hatAlgebra {M : Set (H →L[ℂ] H)} (hM : OperatorAlgebra M) (n : ℕ) :
    OperatorAlgebra (hat n '' M) where
  one := ⟨1, hM.one, by ext y i; rfl⟩
  add := by
    rintro _ ⟨S, hS, rfl⟩ _ ⟨T, hT, rfl⟩
    exact ⟨S + T, hM.add S hS T hT, by ext y i; rfl⟩
  mul := by
    rintro _ ⟨S, hS, rfl⟩ _ ⟨T, hT, rfl⟩
    exact ⟨S * T, hM.mul S hS T hT, by ext y i; rfl⟩
  star := by
    rintro _ ⟨S, hS, rfl⟩
    exact ⟨star S, hM.star S hS, (hat_star n S).symm⟩
  smul := by
    rintro c _ ⟨S, hS, rfl⟩
    exact ⟨c • S, hM.smul c S hS, by ext y i; rfl⟩

/-- The embedding of `H` at the place `j`. -/
noncomputable def place (n : ℕ) (j : Fin n) : H →L[ℂ] PiLp 2 (fun _ : Fin n => H) :=
  (PiLp.continuousLinearEquiv 2 ℂ (fun _ : Fin n => H)).symm.toContinuousLinearMap ∘L
    ContinuousLinearMap.single ℂ (fun _ : Fin n => H) j

/-- The entry `R i j` of the matrix of an operator on `Hⁿ`. -/
noncomputable def entry (n : ℕ)
    (R : PiLp 2 (fun _ : Fin n => H) →L[ℂ] PiLp 2 (fun _ : Fin n => H)) (i j : Fin n) :
    H →L[ℂ] H := PiLp.proj 2 (fun _ : Fin n => H) i ∘L R ∘L place n j

omit [CompleteSpace H] in
theorem hat_place (n : ℕ) (S : H →L[ℂ] H) (j : Fin n) (x : H) :
    hat n S (place n j x) = place n j (S x) := by
  ext i
  change S ((Pi.single j x : Fin n → H) i) = (Pi.single j (S x) : Fin n → H) i
  by_cases h : i = j
  · subst h; simp
  · simp [h]

omit [CompleteSpace H] in
theorem sum_place (n : ℕ) (y : PiLp 2 (fun _ : Fin n => H)) : ∑ j, place n j (y j) = y := by
  ext i
  rw [WithLp.ofLp_sum, Finset.sum_apply]
  exact Finset.sum_eq_single i (fun j _ h => Pi.single_eq_of_ne h.symm _)
    (fun h => absurd (Finset.mem_univ i) h) |>.trans (Pi.single_eq_same i _)

omit [CompleteSpace H] in
theorem apply_entries (n : ℕ)
    (R : PiLp 2 (fun _ : Fin n => H) →L[ℂ] PiLp 2 (fun _ : Fin n => H))
    (y : PiLp 2 (fun _ : Fin n => H)) (i : Fin n) : R y i = ∑ j, entry n R i j (y j) := by
  conv_lhs => rw [← sum_place n y, map_sum, WithLp.ofLp_sum, Finset.sum_apply]
  rfl

omit [CompleteSpace H] in
/-- `R` commutes with `Ŝ` if and only if all entries of `R` commute with `S`. -/
theorem commute_iff_entries (n : ℕ)
    (R : PiLp 2 (fun _ : Fin n => H) →L[ℂ] PiLp 2 (fun _ : Fin n => H)) (S : H →L[ℂ] H) :
    hat n S * R = R * hat n S ↔ ∀ i j, S * entry n R i j = entry n R i j * S := by
  constructor
  · intro h i j
    ext x
    have e := congrArg (fun z : PiLp 2 (fun _ : Fin n => H) => z i)
      (DFunLike.congr_fun h (place n j x))
    change S (R (place n j x) i) = R (hat n S (place n j x)) i at e
    rw [hat_place] at e
    exact e
  · intro h
    ext y i
    change S (R y i) = R (hat n S y) i
    rw [apply_entries, apply_entries, map_sum]
    exact Finset.sum_congr rfl fun j _ => DFunLike.congr_fun (h i j) (y j)

/-- Condition (b): `T` is approximated by `M` on finitely many vectors. -/
def Strong (M : Set (H →L[ℂ] H)) (T : H →L[ℂ] H) : Prop :=
  ∀ (n : ℕ) (x : Fin n → H) (ε : ℝ), 0 < ε → ∃ S ∈ M, ∀ i, ‖T (x i) - S (x i)‖ < ε

/-- Condition (c): the same for finitely many matrix coefficients. -/
def Weak (M : Set (H →L[ℂ] H)) (T : H →L[ℂ] H) : Prop :=
  ∀ (n : ℕ) (x y : Fin n → H) (ε : ℝ), 0 < ε →
    ∃ S ∈ M, ∀ i, ‖inner ℂ (y i) (T (x i) - S (x i))‖ < ε

/-- Step 2. (a) implies (b). -/
theorem strong {M : Set (H →L[ℂ] H)} (hM : OperatorAlgebra M) {T : H →L[ℂ] H}
    (hT : T ∈ commutant (commutant M)) : Strong M T := by
  intro n x ε hε
  have hh : hat n T ∈ commutant (commutant (hat n '' M)) := by
    intro R hR
    refine ((commute_iff_entries n R T).mpr fun i j => ?_).symm
    refine (hT _ fun S hS => ?_).symm
    exact (commute_iff_entries n R S).mp (hR _ ⟨S, hS, rfl⟩) i j
  obtain ⟨_, ⟨_, ⟨S, hS, rfl⟩, rfl⟩, hd⟩ :=
    Metric.mem_closure_iff.mp (oneVector (hatAlgebra hM n) hh (WithLp.toLp 2 x)) ε hε
  rw [dist_eq_norm] at hd
  refine ⟨S, hS, fun i => lt_of_le_of_lt ?_ hd⟩
  exact PiLp.norm_apply_le (hat n T (WithLp.toLp 2 x) - hat n S (WithLp.toLp 2 x)) i

omit [CompleteSpace H] in
/-- Step 3. (b) implies (c). -/
theorem weak_of_strong {M : Set (H →L[ℂ] H)} {T : H →L[ℂ] H} (h : Strong M T) : Weak M T := by
  intro n x y ε hε
  let C := ∑ i, ‖y i‖
  have hC : 0 ≤ C := Finset.sum_nonneg fun i _ => norm_nonneg _
  obtain ⟨S, hS, hd⟩ := h n x (ε / (C + 1)) (by positivity)
  refine ⟨S, hS, fun i => (norm_inner_le_norm _ _).trans_lt ?_⟩
  have hy : ‖y i‖ ≤ C := Finset.single_le_sum (f := fun i => ‖y i‖)
    (fun i _ => norm_nonneg _) (Finset.mem_univ i)
  calc ‖y i‖ * ‖T (x i) - S (x i)‖ ≤ C * (ε / (C + 1)) :=
        mul_le_mul hy (hd i).le (norm_nonneg _) hC
    _ < (C + 1) * (ε / (C + 1)) := by gcongr; linarith
    _ = ε := by field_simp

/-- Step 3. (c) implies (a). -/
theorem mem_of_weak {M : Set (H →L[ℂ] H)} {T : H →L[ℂ] H} (h : Weak M T) :
    T ∈ commutant (commutant M) := by
  intro R hR
  ext x
  refine ext_inner_left ℂ fun y => ?_
  rw [← sub_eq_zero, ← norm_eq_zero]
  refine le_antisymm (le_of_forall_pos_lt_add fun ε hε => ?_) (norm_nonneg _)
  obtain ⟨S, hS, hd⟩ := h 2 ![R x, x] ![y, star R y] (ε / 2) (by positivity)
  have h0 := hd 0
  have h1 := hd 1
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at h0 h1
  have key : inner ℂ y ((R * T) x) - inner ℂ y ((T * R) x) =
      inner ℂ (star R y) (T x - S x) - inner ℂ y (T (R x) - S (R x)) := by
    have c : S (R x) = R (S x) := DFunLike.congr_fun (hR S hS) x
    have a : ∀ z, inner ℂ (star R y) z = inner ℂ y (R z) := fun z =>
      ContinuousLinearMap.adjoint_inner_left R z y
    rw [a, map_sub, inner_sub_right, inner_sub_right, c]
    change inner ℂ y (R (T x)) - inner ℂ y (T (R x)) = _
    ring
  rw [key]
  linarith [norm_sub_le (inner ℂ (star R y) (T x - S x)) (inner ℂ y (T (R x) - S (R x)))]

/-- Step 4. In finite dimension the bicommutant is `M`. -/
theorem finite [FiniteDimensional ℂ H] {M : Set (H →L[ℂ] H)} (hM : OperatorAlgebra M) :
    commutant (commutant M) = M := by
  refine Subset.antisymm (fun T hT => ?_) (fun T hT R hR => (hR T hT).symm)
  let b := Module.finBasis ℂ H
  let ev : (H →L[ℂ] H) →ₗ[ℂ] (Fin (Module.finrank ℂ H) → H) :=
    { toFun := fun S i => S (b i)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have inj : Function.Injective ev := fun S R h =>
    ContinuousLinearMap.coe_injective (b.ext fun i => congrFun h i)
  let N := hM.space.map ev
  have closed : IsClosed (N : Set (Fin (Module.finrank ℂ H) → H)) :=
    Submodule.isClosed_of_finiteDimensional (hM.space.map ev)
  have mem : ev T ∈ closure (N : Set (Fin (Module.finrank ℂ H) → H)) := by
    refine Metric.mem_closure_iff.mpr fun ε hε => ?_
    obtain ⟨S, hS, hd⟩ := strong hM hT _ b ε hε
    exact ⟨ev S, ⟨S, hS, rfl⟩, (dist_pi_lt_iff hε).mpr fun i => (dist_eq_norm _ _).trans_lt (hd i)⟩
  rw [closed.closure_eq] at mem
  obtain ⟨S, hS, e⟩ := mem
  exact inj e ▸ hS

/-- ana.cstar.bicommutant.proof. The three conditions are equivalent, and in finite dimension
`M'' = M`. -/
theorem bicommutant {M : Set (H →L[ℂ] H)} (hM : OperatorAlgebra M) :
    (∀ T, List.TFAE [T ∈ commutant (commutant M), Strong M T, Weak M T]) ∧
      (FiniteDimensional ℂ H → commutant (commutant M) = M) := by
  refine ⟨fun T => ?_, fun _ => finite hM⟩
  tfae_have 1 → 2 := strong hM
  tfae_have 2 → 3 := weak_of_strong
  tfae_have 3 → 1 := mem_of_weak
  tfae_finish

omit [CompleteSpace H] in
/-- The remark in the statement: for `M = {0}` the bicommutant contains the identity. -/
theorem zeroSet : (1 : H →L[ℂ] H) ∈ commutant (commutant {0}) := fun R _ => by simp

end Arche.Lessons.CStarAlgebras.Bicommutant
