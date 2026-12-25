import Mathlib.Tactic
import Arche.Lessons.Modules.FreeCoordinates

set_option autoImplicit false

namespace Arche.Lessons.First.W6Modules.Sum

open Arche.Lessons.Modules.FreeCoordinates (combination combination_common combination_unit
  IsBasis coordinates map_combination)

noncomputable section

universe u v w t

variable {R : Type u} [Ring R] {I : Type t} {M : I → Type v}
  [∀ i, AddCommGroup (M i)] [∀ i, Module R (M i)] {N : Type w} [AddCommGroup N] [Module R N]

variable (R M) in
/-- mod.first.sum, the direct sum: the submodule of the families in the product with only
finitely many entries different from `0`. -/
def directSum : Submodule R (∀ i, M i) where
  carrier := {m | {i | m i ≠ 0}.Finite}
  zero_mem' := by simp
  add_mem' {m n} hm hn := (hm.union hn).subset fun i hi => by
    by_contra h
    simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_not] at h
    exact hi (by simp [h.1, h.2])
  smul_mem' r m hm := hm.subset fun i hi h => hi (by simp [h])

/-- mod.first.sum, for a finite index set the direct sum is the product. -/
theorem directSum_eq_top [Finite I] : directSum R M = ⊤ :=
  top_unique fun _ _ => Set.toFinite _

variable (R M) in
/-- mod.first.sum, the entry `p_j`. -/
def entry (j : I) : (∀ i, M i) →ₗ[R] M j where
  toFun m := m j
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

open scoped Classical in
variable (R M) in
/-- mod.first.sum, the family `e_j(m)` with the entry `m` at `j` and `0` elsewhere. -/
def unit (j : I) : M j →ₗ[R] directSum R M where
  toFun m := ⟨Pi.single j m, (Set.finite_singleton j).subset fun i hi => by
    by_contra h
    exact hi (Pi.single_eq_of_ne h m)⟩
  map_add' m n := Subtype.ext (Pi.single_add j m n)
  map_smul' r m := Subtype.ext (Pi.single_smul j r m)

theorem unit_same (j : I) (m : M j) : (unit R M j m).1 j = m := by
  simp [unit]

theorem unit_ne {i j : I} (h : i ≠ j) (m : M j) : (unit R M j m).1 i = 0 := by
  simp [unit, h]

/-- mod.first.sum.proof step 1, the map given by its entries. -/
def into (f : ∀ i, N →ₗ[R] M i) : N →ₗ[R] ∀ i, M i where
  toFun n i := f i n
  map_add' m n := funext fun i => map_add (f i) m n
  map_smul' r n := funext fun i => map_smul (f i) r n

/-- mod.first.sum.proof step 1. The condition says what each entry is. -/
theorem into_unique (f : ∀ i, N →ₗ[R] M i) :
    ∃! F : N →ₗ[R] ∀ i, M i, ∀ i, entry R M i ∘ₗ F = f i := by
  refine ⟨into f, fun i => rfl, fun F hF => LinearMap.ext fun n => funext fun i => ?_⟩
  exact LinearMap.congr_fun (hF i) n

/-- mod.first.sum.proof step 2, only finitely many terms are not `0`. -/
theorem terms_finite (g : ∀ i, M i →ₗ[R] N) (m : directSum R M) :
    (Function.support fun i => g i (m.1 i)).Finite :=
  m.2.subset fun i hi h => hi (by simp [h])

/-- mod.first.sum.proof step 2, the formula defines a linear map. -/
def out (g : ∀ i, M i →ₗ[R] N) : directSum R M →ₗ[R] N where
  toFun m := ∑ᶠ i, g i (m.1 i)
  map_add' m n := by
    rw [← finsum_add_distrib (terms_finite g m) (terms_finite g n)]
    exact finsum_congr fun i => map_add (g i) _ _
  map_smul' r m := by
    rw [RingHom.id_apply, smul_finsum' r (terms_finite g m)]
    exact finsum_congr fun i => map_smul (g i) _ _

/-- mod.first.sum.proof step 2, a family is the sum of its entries where they are not `0`. -/
theorem sum_entries (m : directSum R M) :
    m = ∑ i ∈ m.2.toFinset, unit R M i (m.1 i) := by
  apply Subtype.ext
  funext j
  have push : (∑ i ∈ m.2.toFinset, unit R M i (m.1 i)).1 j =
      ∑ i ∈ m.2.toFinset, (unit R M i (m.1 i)).1 j :=
    map_sum (entry R M j ∘ₗ (directSum R M).subtype) _ _
  rw [push]
  by_cases hj : m.1 j = 0
  · rw [hj]
    refine (Finset.sum_eq_zero fun i hi => unit_ne ?_ _).symm
    rintro rfl
    exact (m.2.mem_toFinset.mp hi) hj
  · rw [Finset.sum_eq_single_of_mem j (m.2.mem_toFinset.mpr hj)
      fun i _ hi => unit_ne hi.symm _, unit_same]

/-- mod.first.sum.proof step 2, the conditions force the formula. -/
theorem out_forced (g : ∀ i, M i →ₗ[R] N) (G : directSum R M →ₗ[R] N)
    (hG : ∀ i, G ∘ₗ unit R M i = g i) (m : directSum R M) : G m = ∑ᶠ i, g i (m.1 i) := by
  have hs : (Function.support fun i => g i (m.1 i)) ⊆ m.2.toFinset := fun i hi =>
    m.2.mem_toFinset.mpr fun h => hi (by simp [h])
  conv_lhs => rw [sum_entries m, map_sum]
  rw [finsum_eq_sum_of_support_subset _ hs]
  exact Finset.sum_congr rfl fun i _ => LinearMap.congr_fun (hG i) _

/-- mod.first.sum.proof step 2, the formula takes the value `g_j(m)` at `e_j(m)`. -/
theorem out_unit (g : ∀ i, M i →ₗ[R] N) (j : I) (m : M j) : out g (unit R M j m) = g j m := by
  change ∑ᶠ i, g i ((unit R M j m).1 i) = g j m
  rw [finsum_eq_single _ j fun i hi => by rw [unit_ne hi, map_zero], unit_same]

/-- mod.first.sum.proof step 2, existence and uniqueness. -/
theorem out_unique (g : ∀ i, M i →ₗ[R] N) :
    ∃! G : directSum R M →ₗ[R] N, ∀ i, G ∘ₗ unit R M i = g i :=
  ⟨out g, fun i => LinearMap.ext (out_unit g i),
    fun G hG => LinearMap.ext (out_forced g G hG)⟩

section Two

variable (A B : Submodule R N)

/-- mod.first.sum.proof step 3, the map `(a, b) ↦ a + b`. -/
def add : (A × B) →ₗ[R] N where
  toFun p := p.1 + p.2
  map_add' p q := by simp only [Prod.fst_add, Prod.snd_add, Submodule.coe_add]; abel
  map_smul' r p := by simp

/-- mod.first.sum.proof step 3, the image is `A + B`. -/
theorem add_range : LinearMap.range (add A B) = A ⊔ B := by
  ext x
  rw [LinearMap.mem_range, Submodule.mem_sup]
  constructor
  · rintro ⟨p, rfl⟩
    exact ⟨p.1, p.1.2, p.2, p.2.2, rfl⟩
  · rintro ⟨a, ha, b, hb, rfl⟩
    exact ⟨(⟨a, ha⟩, ⟨b, hb⟩), rfl⟩

/-- mod.first.sum.proof step 3, the kernel consists of the pairs `(c, -c)` with `c ∈ A ∩ B`. -/
theorem add_kernel (p : A × B) :
    add A B p = 0 ↔ ∃ c ∈ A ⊓ B, (p.1 : N) = c ∧ (p.2 : N) = -c := by
  constructor
  · intro h
    have e : (p.1 : N) = -p.2 := eq_neg_of_add_eq_zero_left h
    exact ⟨p.1, ⟨p.1.2, e ▸ B.neg_mem p.2.2⟩, rfl, by rw [e, neg_neg]⟩
  · rintro ⟨c, _, h1, h2⟩
    change (p.1 : N) + p.2 = 0
    rw [h1, h2, add_neg_cancel]

/-- mod.first.sum.proof step 3, the kernel is `0` exactly if `A ∩ B = 0`. -/
theorem add_kernel_zero : LinearMap.ker (add A B) = ⊥ ↔ A ⊓ B = ⊥ := by
  rw [Submodule.eq_bot_iff, Submodule.eq_bot_iff]
  constructor
  · intro h c hc
    have := h (⟨c, hc.1⟩, ⟨-c, B.neg_mem hc.2⟩) ((add_kernel A B _).mpr ⟨c, hc, rfl, rfl⟩)
    exact congrArg (fun p : A × B => (p.1 : N)) this
  · intro h p hp
    obtain ⟨c, hc, h1, h2⟩ := (add_kernel A B p).mp hp
    rw [h c hc] at h1 h2
    exact Prod.ext (Subtype.ext h1) (Subtype.ext (h2.trans neg_zero))

/-- mod.first.sum.proof step 3. -/
theorem add_bijective : Function.Bijective (add A B) ↔ A ⊔ B = ⊤ ∧ A ⊓ B = ⊥ := by
  rw [Function.Bijective, ← LinearMap.ker_eq_bot, ← LinearMap.range_eq_top, add_range,
    add_kernel_zero, and_comm]

end Two

/-- mod.first.sum.proof step 4, a member of `R^(I)` is a coefficient family. -/
def coefficients : directSum R (fun _ : I => R) ≃ₗ[R] (I →₀ R) where
  toFun c := Finsupp.ofSupportFinite c.1 c.2
  invFun c := ⟨c, c.support.finite_toSet.subset fun _ hi => Finsupp.mem_support_iff.mpr hi⟩
  left_inv _ := rfl
  right_inv _ := Finsupp.ext fun _ => rfl
  map_add' _ _ := Finsupp.ext fun _ => rfl
  map_smul' _ _ := Finsupp.ext fun _ => rfl

theorem coefficients_unit (i : I) :
    coefficients (unit R (fun _ : I => R) i 1) = Finsupp.single i (1 : R) := by
  classical
  ext j
  change (unit R (fun _ : I => R) i 1).1 j = _
  by_cases h : j = i
  · subst h
    rw [unit_same, Finsupp.single_eq_same]
  · rw [unit_ne h, Finsupp.single_eq_of_ne h]

/-- mod.first.sum.proof step 4, the map `c ↦ ∑ c_i b_i`. -/
def combine (b : I → N) : directSum R (fun _ : I => R) →ₗ[R] N where
  toFun c := combination b (coefficients c)
  map_add' c d := by
    rw [map_add]
    simpa using combination_common b (coefficients c) (coefficients d) 1 1
  map_smul' r c := by
    rw [map_smul]
    simpa using combination_common b (coefficients c) 0 r 0

/-- mod.first.sum.proof step 4, the map is bijective exactly if the family is a basis. -/
theorem combine_bijective (b : I → N) :
    Function.Bijective (combine (R := R) b) ↔ IsBasis R b := by
  rw [(coordinates b).2.2.1, ← Function.bijective_iff_existsUnique]
  exact Function.Bijective.of_comp_iff (combination b) coefficients.bijective

/-- mod.first.sum.proof step 4, a map out of `R^(I)` is `c ↦ ∑ c_i b_i` with `b_i = θ(e_i(1))`. -/
theorem eq_combine (θ : directSum R (fun _ : I => R) →ₗ[R] N) :
    θ = combine fun i => θ (unit R (fun _ : I => R) i 1) := by
  apply LinearMap.ext
  intro c
  have hc : c = combination (fun i => unit R (fun _ : I => R) i 1) (coefficients c) := by
    apply coefficients.injective
    have h := map_combination (b := fun i => unit R (fun _ : I => R) i 1)
      (coefficients (R := R) (I := I)).toLinearMap (coefficients c)
    refine Eq.trans ?_ h.symm
    have e : (coefficients (R := R) (I := I)).toLinearMap ∘
        (fun i => unit R (fun _ : I => R) i 1) = fun i => Finsupp.single i (1 : R) :=
      funext coefficients_unit
    rw [e]
    simp [combination]
  conv_lhs => rw [hc, map_combination]
  rfl

/-- mod.first.sum.proof step 4. -/
theorem free_iff : (∃ b : I → N, IsBasis R b) ↔
    Nonempty (directSum R (fun _ : I => R) ≃ₗ[R] N) := by
  constructor
  · rintro ⟨b, hb⟩
    exact ⟨LinearEquiv.ofBijective (combine b) ((combine_bijective b).mpr hb)⟩
  · rintro ⟨θ⟩
    refine ⟨fun i => θ (unit R (fun _ : I => R) i 1), (combine_bijective _).mp ?_⟩
    have h := eq_combine θ.toLinearMap
    change θ.toLinearMap = combine fun i => θ (unit R (fun _ : I => R) i 1) at h
    rw [← h]
    exact θ.bijective

/-- mod.first.sum via mod.first.sum.proof steps 1–4: parts (a), (b), (c), (d), with the formulas
of the proof, preceded by the remark on finite index sets. -/
theorem maps (R : Type u) [Ring R] {I : Type t} (M : I → Type v) [∀ i, AddCommGroup (M i)]
    [∀ i, Module R (M i)] (N : Type w) [AddCommGroup N] [Module R N] :
    (Finite I → directSum R M = ⊤) ∧
    (∀ f : ∀ i, N →ₗ[R] M i,
      (∃! F : N →ₗ[R] ∀ i, M i, ∀ i, entry R M i ∘ₗ F = f i) ∧
      ∀ F : N →ₗ[R] ∀ i, M i, (∀ i, entry R M i ∘ₗ F = f i) → ∀ n i, F n i = f i n) ∧
    (∀ g : ∀ i, M i →ₗ[R] N,
      (∃! G : directSum R M →ₗ[R] N, ∀ i, G ∘ₗ unit R M i = g i) ∧
      ∀ G : directSum R M →ₗ[R] N, (∀ i, G ∘ₗ unit R M i = g i) →
        ∀ m, G m = ∑ᶠ i, g i (m.1 i)) ∧
    (∀ A B : Submodule R N, (∀ p : A × B, add A B p = p.1 + p.2) ∧
      (Function.Bijective (add A B) ↔ A ⊔ B = ⊤ ∧ A ⊓ B = ⊥)) ∧
    ((∃ b : I → N, IsBasis R b) ↔ Nonempty (directSum R (fun _ : I => R) ≃ₗ[R] N)) :=
  ⟨fun _ => directSum_eq_top,
    fun f => ⟨into_unique f, fun _ hF n i => LinearMap.congr_fun (hF i) n⟩,
    fun g => ⟨out_unique g, out_forced g⟩,
    fun A B => ⟨fun _ => rfl, add_bijective A B⟩, free_iff⟩

end

end Arche.Lessons.First.W6Modules.Sum
