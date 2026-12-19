import Mathlib
import Arche.Lessons.Modules.FreeCoordinates

set_option autoImplicit false

namespace Arche.Lessons.Modules.DualSum

noncomputable section
open scoped Classical DirectSum
open FreeCoordinates
open DirectSum (lof component)

universe u t w v
variable {R : Type u} [CommRing R] {I : Type t}

/-- mod.free.dual-module, operations and scalar compatibility. -/
theorem pointwise {M : Type v} [AddCommGroup M] [Module R M]
    (f g : Module.Dual R M) (r s : R) (m : M) :
    (f + g) m = f m + g m ∧ (r • f) m = r * f m ∧
    (0 : Module.Dual R M) m = 0 ∧ r * f (s • m) = s * (r * f m) := by
  refine ⟨rfl, rfl, rfl, ?_⟩
  rw [map_smul, smul_eq_mul, ← mul_assoc, mul_comm r s, mul_assoc]

section Family
variable {M : I → Type w} [∀ i, AddCommGroup (M i)] [∀ i, Module R (M i)]

/-- mod.free.dual-sum.proof step 1, restriction acts pointwise. -/
def restrict : Module.Dual R (⨁ i, M i) →ₗ[R] (∀ i, Module.Dual R (M i)) where
  toFun f i := f.comp (lof R I M i)
  map_add' _ _ := by funext i; apply LinearMap.ext; intro a; rfl
  map_smul' _ _ := by funext i; apply LinearMap.ext; intro a; rfl

variable (g : ∀ i, Module.Dual R (M i))

/-- mod.free.dual-sum.proof step 2, only the input needs finite support. -/
theorem finite_terms (m : ⨁ i, M i) : {i | g i (m i) ≠ 0}.Finite := by
  apply m.support.finite_toSet.subset
  intro i hi
  exact DFinsupp.mem_support_iff.mpr fun h => hi (by rw [h, map_zero])

/-- mod.free.dual-sum.proof step 2, pad by zero terms. -/
theorem pad (m : ⨁ i, M i) (F : Finset I) (h : m.support ⊆ F) :
    ∑ i ∈ m.support, g i (m i) = ∑ i ∈ F, g i (m i) := by
  apply Finset.sum_subset h
  intro i _ hi
  rw [DFinsupp.notMem_support_iff.mp hi, map_zero]

/-- mod.free.dual-sum.proof step 3, distribute on the union of supports. -/
def glue : Module.Dual R (⨁ i, M i) := by
  let p := fun m : ⨁ i, M i => ∑ i ∈ m.support, g i (m i)
  have law (m n : ⨁ i, M i) (r s : R) :
      p (r • m + s • n) = r • p m + s • p n := by
    let F := m.support ∪ n.support
    have hm : m.support ⊆ F := Finset.subset_union_left
    have hn : n.support ⊆ F := Finset.subset_union_right
    have h : (r • m + s • n).support ⊆ F := by
      intro i hi
      by_contra ho
      apply DFinsupp.mem_support_iff.mp hi
      change r • m i + s • n i = 0
      simp [DFinsupp.notMem_support_iff.mp (mt (@hm i) ho),
        DFinsupp.notMem_support_iff.mp (mt (@hn i) ho)]
    unfold p
    rw [pad g _ F h, pad g m F hm, pad g n F hn, Finset.smul_sum,
      Finset.smul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    change g i (r • m i + s • n i) = _
    rw [map_add, map_smul, map_smul]
  exact { toFun := p
          map_add' := fun x y => by simpa using law x y 1 1
          map_smul' := fun r x => by simpa using law x 0 r 0 }

/-- mod.free.dual-sum.proof step 4, off-diagonal entries vanish. -/
theorem off {i j : I} (a : M j) (h : j ≠ i) : lof R I M j a i = 0 := by
  change component R I M i (lof R I M j a) = 0
  rw [DirectSum.component.of, dite_eq_right h]

/-- mod.free.dual-sum.proof step 4, pad even the zero input to a singleton. -/
theorem restrict_glue : restrict (glue g) = g := by
  funext j
  apply LinearMap.ext
  intro a
  let m := lof R I M j a
  have h : m.support ⊆ {j} := by
    intro i hi
    apply Finset.mem_singleton.mpr
    by_contra hn
    exact DFinsupp.mem_support_iff.mp hi (off (R := R) a (Ne.symm hn))
  change ∑ i ∈ m.support, g i (m i) = g j a
  rw [pad g m _ h, Finset.sum_singleton]
  exact congrArg (g j) (DirectSum.lof_apply R j a)

/-- mod.free.dual-sum.proof step 5, compare entries of the expansion. -/
theorem expand (m : ⨁ i, M i) : m = ∑ i ∈ m.support, lof R I M i (m i) := by
  apply DFinsupp.ext
  intro j
  change m j = component R I M j _
  rw [map_sum, Finset.sum_eq_single j]
  · exact (DirectSum.lof_apply R j (m j)).symm
  · intro i _ h
    exact off (R := R) (m i) h
  · intro h
    rw [DFinsupp.notMem_support_iff.mp h, map_zero, map_zero]

/-- mod.free.dual-sum.proof step 5, apply the functional to the expansion. -/
theorem glue_restrict (f : Module.Dual R (⨁ i, M i)) : glue (restrict f) = f := by
  apply LinearMap.ext
  intro m
  have h := congrArg f (expand (R := R) m)
  rw [map_sum] at h
  exact h.symm

/-- mod.free.dual-sum.proof steps 1–5, assemble the inverse maps. -/
def equiv : Module.Dual R (⨁ i, M i) ≃ₗ[R] (∀ i, Module.Dual R (M i)) where
  toLinearMap := restrict
  invFun := glue
  left_inv := glue_restrict
  right_inv := restrict_glue

/-- mod.free.dual-sum via mod.free.dual-sum.proof steps 1–6. -/
theorem dualSum (R : Type u) [CommRing R] (M : I → Type w)
    [∀ i, AddCommGroup (M i)] [∀ i, Module R (M i)] :
    (∀ (f : Module.Dual R (⨁ i, M i)) i a, equiv f i a = f (lof R I M i a)) ∧
    (∀ (g : ∀ i, Module.Dual R (M i)) (m : ⨁ i, M i),
      {i | g i (m i) ≠ 0}.Finite ∧ equiv.symm g m = ∑ i ∈ m.support, g i (m i)) ∧
    (∀ g : ∀ i, Module.Dual R (M i), equiv (equiv.symm g) = g) ∧
    (∀ f : Module.Dual R (⨁ i, M i), equiv.symm (equiv f) = f) ∧
    (IsEmpty I → (∀ m : ⨁ i, M i, m = 0) ∧
      (∃! _f : Module.Dual R (⨁ i, M i), True) ∧ ∃! _g : ∀ i, Module.Dual R (M i), True) := by
  refine ⟨fun _ _ _ => rfl, fun g m => ⟨finite_terms g m, rfl⟩,
    restrict_glue, glue_restrict, fun h => ?_⟩
  have z (m : ⨁ i, M i) : m = 0 := DFinsupp.ext fun i => isEmptyElim i
  refine ⟨z, ⟨0, trivial, fun f _ => ?_⟩, ⟨0, trivial, fun _ _ => funext fun i => isEmptyElim i⟩⟩
  apply LinearMap.ext
  intro m
  rw [z m, map_zero, map_zero]

end Family

variable {M : Type v} [AddCommGroup M] [Module R M] {b : I → M} (hb : IsBasis R b)

/-- mod.free.dual.proof step 1, linear coordinates before changing encoding. -/
def coeff : M ≃ₗ[R] (I →₀ R) where
  toFun := coords hb
  invFun := combination b
  left_inv := combination_coords hb
  right_inv c := (coords_unique hb _ c rfl).symm
  map_add' x y := by simpa using coords_common hb x y 1 1
  map_smul' r x := by simpa using coords_common hb x 0 r 0

/-- mod.free.dual.proof step 1, κ with inverse S. -/
def kappa : M ≃ₗ[R] (⨁ _ : I, R) :=
  (coeff hb).trans (finsuppLEquivDirectSum R R I)

/-- mod.free.dual.proof step 1, S takes unit families to basis members. -/
theorem S_unit (i : I) : (kappa hb).symm (lof R I (fun _ => R) i 1) = b i := by
  apply (kappa hb).injective
  rw [LinearEquiv.apply_symm_apply]
  change _ = finsuppLEquivDirectSum R R I (coords hb (b i))
  rw [coords_basis, finsuppLEquivDirectSum_single]

/-- mod.free.dual.proof step 1, transport by precomposition with S and κ. -/
def transport : Module.Dual R M ≃ₗ[R] Module.Dual R (⨁ _ : I, R) where
  toFun f := f.comp (kappa hb).symm.toLinearMap
  invFun h := h.comp (kappa hb).toLinearMap
  left_inv f := by apply LinearMap.ext; intro x; simp
  right_inv h := by apply LinearMap.ext; intro c; simp
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- mod.free.dual.proof step 2, recover a functional from its value at one. -/
def atOne : Module.Dual R R ≃ₗ[R] R where
  toFun h := h 1
  invFun a :=
    { toFun := fun r => r * a
      map_add' := fun r s => add_mul r s a
      map_smul' := fun r s => mul_assoc r s a }
  left_inv h := by
    apply LinearMap.ext
    intro r
    change r • h 1 = h r
    rw [← map_smul, smul_eq_mul, mul_one]
  right_inv a := one_mul a
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- mod.free.dual.proof step 3, compose transport, restriction and evaluation at one. -/
def evaluate : Module.Dual R M ≃ₗ[R] (I → R) :=
  ((transport hb).trans equiv).trans (LinearEquiv.piCongrRight fun _ => atOne)

/-- mod.free.dual.proof step 3, forward formula. -/
theorem evaluate_apply (f : Module.Dual R M) (i : I) : evaluate hb f i = f (b i) := by
  change f ((kappa hb).symm (lof R I (fun _ => R) i 1)) = _
  rw [S_unit]

/-- mod.free.dual.proof step 3, read the composite backwards. -/
theorem evaluate_symm_apply (u : I → R) (x : M) :
    (evaluate hb).symm u x = ∑ i ∈ (coords hb x).support, coords hb x i * u i := by
  have e (i : I) : kappa hb x i = coords hb x i :=
    finsuppLEquivDirectSum_apply R R I (coords hb x) i
  have h : (kappa hb x).support = (coords hb x).support := by
    ext i
    rw [DFinsupp.mem_support_iff, Finsupp.mem_support_iff, e]
  change ∑ i ∈ (kappa hb x).support, kappa hb x i * u i = _
  simp only [h, e]

/-- mod.free.dual.proof step 3, extract one coordinate. -/
def coordinate (i : I) : Module.Dual R M :=
  (Finsupp.lapply i).comp (coeff hb).toLinearMap

/-- mod.free.dual.proof step 4, the image of a coordinate functional. -/
theorem evaluate_coordinate (i : I) :
    evaluate hb (coordinate hb i) = fun j => if i = j then 1 else 0 := by
  funext j
  rw [evaluate_apply]
  change coords hb (b j) i = _
  simp [coords_basis, Finsupp.single_apply, eq_comm]

/-- mod.free.dual.proof step 4, distribute evaluation over the finite sum. -/
theorem evaluate_combination (c : I →₀ R) :
    evaluate hb (combination (coordinate hb) c) = c := by
  change evaluate hb (∑ i ∈ c.support, c i • coordinate hb i) = _
  rw [map_sum]
  funext j
  rw [Finset.sum_apply, Finset.sum_eq_single j]
  · simp [evaluate_coordinate]
  · intro i _ h
    simp [evaluate_coordinate, h]
  · intro h
    simp [Finsupp.notMem_support_iff.mp h]

/-- mod.free.dual.proof step 4, every representing family has these entries. -/
theorem entries (f : Module.Dual R M) (c : I →₀ R)
    (h : combination (coordinate hb) c = f) (i : I) : c i = f (b i) := by
  rw [← evaluate_apply hb, ← h, evaluate_combination]

/-- mod.free.dual.proof step 4, independence. -/
theorem independent : Independent R (coordinate hb) := by
  intro c hc
  ext i
  exact entries hb 0 c hc i

/-- mod.free.dual.proof step 4, bundle the finitely supported values. -/
def values (f : Module.Dual R M) (h : {i | f (b i) ≠ 0}.Finite) : I →₀ R :=
  ⟨h.toFinset, fun i => f (b i), fun i => by simp⟩

/-- mod.free.dual.proof step 4, injectivity gives the converse. -/
theorem recover (f : Module.Dual R M) (h : {i | f (b i) ≠ 0}.Finite) :
    combination (coordinate hb) (values f h) = f := by
  apply (evaluate hb).injective
  rw [evaluate_combination]
  funext i
  exact (evaluate_apply hb f i).symm

/-- mod.free.dual.proof step 4, exact image criterion. -/
theorem criterion (f : Module.Dual R M) :
    (∃ c : I →₀ R, combination (coordinate hb) c = f) ↔ {i | f (b i) ≠ 0}.Finite := by
  constructor
  · rintro ⟨c, hc⟩
    apply c.support.finite_toSet.subset
    intro i hi
    exact Finsupp.mem_support_iff.mpr (by rw [entries hb f c hc]; exact hi)
  · exact fun h => ⟨_, recover hb f h⟩

section FiniteBasis
variable [Finite I]

/-- mod.free.dual.proof step 5, every set of indices is finite. -/
theorem dual_basis : IsBasis R (coordinate hb) :=
  ⟨fun f => (criterion hb f).mpr (Set.toFinite _), independent hb⟩

/-- mod.free.dual.proof step 5, combine the coordinates with the dual basis. -/
def J : M →ₗ[R] Module.Dual R M :=
  (coeff (dual_basis hb)).symm.toLinearMap.comp (coeff hb).toLinearMap

/-- mod.free.dual.proof step 5, combine the values on the original basis. -/
def K (_hb : IsBasis R b) : Module.Dual R M →ₗ[R] M := by
  let k := fun f : Module.Dual R M => combination b (values (b := b) f (Set.toFinite _))
  have law (f g : Module.Dual R M) (r s : R) :
      k (r • f + s • g) = r • k f + s • k g := by
    unfold k
    rw [← combination_common]
    apply congrArg (combination b)
    ext i
    rfl
  exact { toFun := k
          map_add' := fun f g => by simpa using law f g 1 1
          map_smul' := fun r f => by simpa using law f 0 r 0 }

/-- mod.free.dual.proof step 5, the sum for K padded to all indices. -/
theorem K_sum (f : Module.Dual R M) :
    K hb f = ∑ i ∈ (Set.finite_univ (α := I)).toFinset, f (b i) • b i := by
  exact padded b (values (b := b) f (Set.toFinite _)) _ (by intro i _; simp)

/-- mod.free.dual.proof step 5, K reads the coordinates back from J. -/
theorem K_J (x : M) : K hb (J hb x) = x := by
  have e : values (b := b) (J hb x) (Set.toFinite _) = coords hb x := by
    ext i
    exact (entries hb (J hb x) (coords hb x) rfl i).symm
  change combination b (values (b := b) (J hb x) (Set.toFinite _)) = _
  rw [e, combination_coords]

/-- mod.free.dual.proof step 5, the coordinates of K are the original values. -/
theorem J_K (f : Module.Dual R M) : J hb (K hb f) = f := by
  have e := coords_unique hb (K hb f) (values (b := b) f (Set.toFinite _)) rfl
  change combination (coordinate hb) (coords hb (K hb f)) = _
  rw [← e, recover]

/-- mod.free.dual.proof step 5, the specified isomorphism. -/
def matching : M ≃ₗ[R] Module.Dual R M where
  toLinearMap := J hb
  invFun := K hb
  left_inv := K_J hb
  right_inv := J_K hb

end FiniteBasis

/-- mod.free.dual via mod.free.dual.proof steps 1–5 and the empty case. -/
theorem freeDual :
    (∀ f i, evaluate hb f i = f (b i)) ∧
    (∀ u x, (evaluate hb).symm u x = ∑ i ∈ (coords hb x).support, coords hb x i * u i) ∧
    (∀ f, (evaluate hb).symm (evaluate hb f) = f) ∧
    (∀ u, evaluate hb ((evaluate hb).symm u) = u) ∧
    (∀ i x, coordinate hb i x = coords hb x i) ∧ Independent R (coordinate hb) ∧
    (∀ f, (∃ c : I →₀ R, combination (coordinate hb) c = f) ↔ {i | f (b i) ≠ 0}.Finite) ∧
    (∀ f (c : I →₀ R), combination (coordinate hb) c = f → ∀ i, c i = f (b i)) ∧
    (∀ (f : Module.Dual R M) (h : {i | f (b i) ≠ 0}.Finite),
      f = ∑ i ∈ h.toFinset, f (b i) • coordinate hb i) ∧
    (Finite I → IsBasis R (coordinate hb) ∧ ∃ J : M ≃ₗ[R] Module.Dual R M,
      (∀ x, J x = combination (coordinate hb) (coords hb x)) ∧
      (∀ f (c : I →₀ R), (∀ i, c i = f (b i)) → J.symm f = combination b c) ∧
      ∀ i, J (b i) = coordinate hb i) ∧
    (IsEmpty I → (∀ x : M, x = 0) ∧ (∀ f : Module.Dual R M, f = 0) ∧ ∀ u : I → R, u = 0) := by
  refine ⟨evaluate_apply hb, evaluate_symm_apply hb, (evaluate hb).symm_apply_apply,
    (evaluate hb).apply_symm_apply, fun _ _ => rfl, independent hb, criterion hb,
    entries hb, fun f h => (recover hb f h).symm, ?_, ?_⟩
  · intro h
    refine ⟨dual_basis hb, matching hb, fun _ => rfl, ?_, ?_⟩
    · intro f c hc
      exact congrArg (combination b) (show values (b := b) f (Set.toFinite _) = c from
        Finsupp.ext fun i => (hc i).symm)
    · intro i
      change combination (coordinate hb) (coords hb (b i)) = _
      rw [coords_basis, combination_unit]
  · intro h
    exact ⟨fun _ => (coeff hb).injective (Finsupp.ext fun i => isEmptyElim i),
      fun _ => (evaluate hb).injective (funext fun i => isEmptyElim i),
      fun _ => funext fun i => isEmptyElim i⟩

/-- mod.free.false-dual-basis.witness step 1, combine the unit families. -/
theorem unit_combination (c : I →₀ R) :
    combination (fun i => Finsupp.single i (1 : R)) c = c := by
  simp only [combination, Finsupp.smul_single, smul_eq_mul, mul_one]
  exact Finsupp.sum_single c

/-- mod.free.false-dual-basis.witness step 1, uniqueness gives a basis. -/
theorem unit_basis : IsBasis R (fun i : I => Finsupp.single i (1 : R)) := by
  apply (coordinates _).2.2.1.mpr
  intro x
  exact ⟨x, unit_combination x, fun c hc => (unit_combination c).symm.trans hc⟩

/-- mod.free.false-dual-basis.witness step 1, coordinates are entries. -/
theorem unit_coords (x : I →₀ R) : coords unit_basis x = x :=
  (coords_unique unit_basis x x (unit_combination x)).symm

/-- mod.free.false-dual-basis.witness step 2, pull back the constant one function. -/
def addEntries : Module.Dual R M := (evaluate hb).symm (fun _ => 1)

/-- mod.free.false-dual-basis.witness step 2, sum over the coordinates. -/
theorem addEntries_apply (x : M) :
    addEntries hb x = ∑ i ∈ (coords hb x).support, coords hb x i := by
  simp only [addEntries, evaluate_symm_apply, mul_one]

/-- mod.free.false-dual-basis.witness step 2, all basis values are one. -/
theorem addEntries_basis (i : I) : addEntries hb (b i) = 1 := by
  rw [← evaluate_apply hb, addEntries, LinearEquiv.apply_symm_apply]

/-- mod.free.false-dual-basis.witness step 3, the support test excludes the sum. -/
theorem missed [Infinite I] (h : (1 : R) ≠ 0) :
    ¬ ∃ c : I →₀ R, combination (coordinate hb) c = addEntries hb := by
  intro hc
  have hf := ((freeDual hb).2.2.2.2.2.2.1 (addEntries hb)).mp hc
  apply Set.infinite_univ (α := I)
  exact hf.subset fun i _ => by change addEntries hb (b i) ≠ 0; rw [addEntries_basis]; exact h

/-- mod.free.false-dual-basis.witness step 3, the zero ring boundary. -/
theorem zero_ring (h : (1 : R) = 0) (hb : IsBasis R b) :
    (∀ f : Module.Dual R M, f = 0) ∧ Generates R (coordinate hb) := by
  have z (f : Module.Dual R M) : f = 0 := by
    apply LinearMap.ext
    intro x
    change f x = 0
    rw [← one_mul (f x), h, zero_mul]
  exact ⟨z, fun f => ⟨0, (z _).trans (z f).symm⟩⟩

/-- mod.free.false-dual-basis.witness steps 1–3, the concrete example. -/
theorem example_sum (R : Type u) [CommRing R] (I : Type t) [Infinite I] (h : (1 : R) ≠ 0) :
    IsBasis R (fun i : I => Finsupp.single i (1 : R)) ∧
    (∀ x : I →₀ R, addEntries unit_basis x = ∑ i ∈ x.support, x i) ∧
    (∀ i : I, addEntries unit_basis (Finsupp.single i (1 : R)) = 1) ∧
    ¬ ∃ c : I →₀ R, combination (coordinate (unit_basis (R := R) (I := I))) c = addEntries (unit_basis (R := R) (I := I)) := by
  refine ⟨unit_basis, ?_, addEntries_basis unit_basis, missed unit_basis h⟩
  intro x
  rw [addEntries_apply, unit_coords]

/-- mod.free.false-dual-basis refuted by mod.free.false-dual-basis.witness steps 1–3,
including arbitrary bases, both boundaries and a counterexample in every universe pair. -/
theorem false_dual_basis :
    (∀ (R : Type u) [CommRing R] (I : Type t) [Infinite I], (1 : R) ≠ 0 →
      IsBasis R (fun i : I => Finsupp.single i (1 : R)) ∧
      (∀ x : I →₀ R, addEntries unit_basis x = ∑ i ∈ x.support, x i) ∧
      (∀ i : I, addEntries unit_basis (Finsupp.single i (1 : R)) = 1) ∧
      ¬ ∃ c : I →₀ R, combination (coordinate (unit_basis (R := R) (I := I))) c = addEntries (unit_basis (R := R) (I := I))) ∧
    (∀ (R : Type u) [CommRing R] (I : Type t) (M : Type v) [AddCommGroup M] [Module R M]
      (b : I → M) (hb : IsBasis R b),
      (Infinite I → (1 : R) ≠ 0 →
        ¬ ∃ c : I →₀ R, combination (coordinate hb) c = addEntries hb) ∧
      ((1 : R) = 0 → (∀ f : Module.Dual R M, f = 0) ∧ Generates R (coordinate hb)) ∧
      (Finite I → Generates R (coordinate hb))) ∧
    ¬ ∀ (R : Type u) [CommRing R] (I : Type t) (M : Type (max u t))
      [AddCommGroup M] [Module R M] (b : I → M) (hb : IsBasis R b),
      Generates R (coordinate hb) := by
  refine ⟨example_sum, ?_, ?_⟩
  · intro R _ I M _ _ b hb
    exact ⟨fun _ h => missed hb h, fun h => zero_ring h hb, fun _ => (dual_basis hb).1⟩
  · intro all
    have ex := example_sum (ULift.{u} ℤ) (ULift.{t} ℕ) one_ne_zero
    exact ex.2.2.2 (all (ULift.{u} ℤ) (ULift.{t} ℕ) _ _ ex.1 (addEntries ex.1))

end
end Arche.Lessons.Modules.DualSum
