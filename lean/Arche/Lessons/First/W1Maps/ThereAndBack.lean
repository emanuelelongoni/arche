import Mathlib.Data.Set.Image
import Mathlib.Tactic

/-! Certificates for `set.maps.there-and-back.proof` and `set.maps.subsets-as-maps.proof`. -/

namespace Arche.Lessons.First.W1Maps.ThereAndBack

open Function

universe u v
variable {X : Type u} {Y : Type v}

/-! ### Images and preimages answer each other -/

/-- set.maps.there-and-back.proof, step 1. Both sides say that `f a ∈ B` for every `a ∈ A`. -/
theorem image_sub_iff (f : X → Y) (A : Set X) (B : Set Y) : f '' A ⊆ B ↔ A ⊆ f ⁻¹' B := by
  have h1 : f '' A ⊆ B ↔ ∀ a ∈ A, f a ∈ B := by
    constructor
    · intro h a ha
      exact h ⟨a, ha, rfl⟩
    · rintro h _ ⟨a, ha, rfl⟩
      exact h a ha
  have h2 : A ⊆ f ⁻¹' B ↔ ∀ a ∈ A, f a ∈ B := Iff.rfl
  exact h1.trans h2.symm

/-- set.maps.there-and-back.proof, step 2, the inclusion: step 1 for `B = f(A)`. -/
theorem sub_back (f : X → Y) (A : Set X) : A ⊆ f ⁻¹' (f '' A) :=
  (image_sub_iff f A (f '' A)).1 fun _ h => h

/-- set.maps.there-and-back.proof, step 2, the case of equality. -/
theorem back_eq_iff (f : X → Y) : (∀ A : Set X, f ⁻¹' (f '' A) = A) ↔ Injective f := by
  constructor
  · intro h x x' e
    have h1 : x' ∈ f ⁻¹' (f '' {x}) := ⟨x, rfl, e⟩
    rw [h {x}] at h1
    exact h1.symm
  · intro hf A
    refine Set.Subset.antisymm ?_ (sub_back f A)
    rintro x ⟨a, ha, e⟩
    have h1 : a = x := hf e
    exact h1 ▸ ha

/-- set.maps.there-and-back.proof, step 3, the formula. -/
theorem forth (f : X → Y) (B : Set Y) : f '' (f ⁻¹' B) = B ∩ f '' Set.univ := by
  apply Set.Subset.antisymm
  · rintro _ ⟨x, hx, rfl⟩
    exact ⟨hx, x, trivial, rfl⟩
  · rintro _ ⟨hy, x, _, rfl⟩
    exact ⟨x, hy, rfl⟩

/-- set.maps.there-and-back.proof, step 3, the case of equality. -/
theorem forth_eq_iff (f : X → Y) : (∀ B : Set Y, f '' (f ⁻¹' B) = B) ↔ Surjective f := by
  constructor
  · intro h y
    have h1 : f '' (f ⁻¹' Set.univ) = Set.univ ∩ f '' Set.univ := forth f Set.univ
    rw [h Set.univ] at h1
    have h2 : y ∈ Set.univ ∩ f '' Set.univ := h1 ▸ Set.mem_univ y
    obtain ⟨_, x, _, hx⟩ := h2
    exact ⟨x, hx⟩
  · intro hf B
    have h1 : f '' Set.univ = Set.univ :=
      Set.eq_univ_of_forall fun y => (hf y).imp fun _ hx => ⟨trivial, hx⟩
    rw [forth, h1, Set.inter_univ]

/-- **set.maps.there-and-back.proof.** Parts (a), (b) and (c), for one map `f`. -/
theorem there_and_back (f : X → Y) :
    -- (a)
    (∀ (A : Set X) (B : Set Y), f '' A ⊆ B ↔ A ⊆ f ⁻¹' B) ∧
    -- (b)
    ((∀ A : Set X, A ⊆ f ⁻¹' (f '' A)) ∧
      ((∀ A : Set X, f ⁻¹' (f '' A) = A) ↔ Injective f)) ∧
    -- (c)
    ((∀ B : Set Y, f '' (f ⁻¹' B) = B ∩ f '' Set.univ) ∧
      (∀ B : Set Y, f '' (f ⁻¹' B) ⊆ B) ∧
      ((∀ B : Set Y, f '' (f ⁻¹' B) = B) ↔ Surjective f)) :=
  ⟨image_sub_iff f, ⟨sub_back f, back_eq_iff f⟩,
    ⟨forth f, fun B => by rw [forth]; exact fun _ h => h.1, forth_eq_iff f⟩⟩

/-! ### Subsets are maps to a set with two elements -/

open Classical in
/-- The characteristic function of `A`, with values in `{0, 1}`. -/
noncomputable def chi (A : Set X) : X → Fin 2 := fun x => if x ∈ A then 1 else 0

theorem chi_of_mem {A : Set X} {x : X} (hx : x ∈ A) : chi A x = 1 := ite_eq_left hx

theorem chi_of_notMem {A : Set X} {x : X} (hx : x ∉ A) : chi A x = 0 := ite_eq_right hx

theorem chi_eq_one (A : Set X) (x : X) : chi A x = 1 ↔ x ∈ A := by
  constructor
  · intro h
    by_contra hx
    rw [chi_of_notMem hx] at h
    exact absurd h (by decide)
  · exact chi_of_mem

/-- There are only two values. -/
theorem two_values (a : Fin 2) (h : a ≠ 1) : a = 0 := by omega

/-- set.maps.subsets-as-maps.proof, step 1. -/
theorem from_subset (A : Set X) : chi A ⁻¹' {1} = A := Set.ext fun x => chi_eq_one A x

/-- set.maps.subsets-as-maps.proof, step 2. -/
theorem from_map (h : X → Fin 2) : chi (h ⁻¹' {1}) = h := by
  funext x
  by_cases hx : h x = 1
  · have h1 : x ∈ h ⁻¹' {1} := hx
    rw [chi_of_mem h1, hx]
  · have h0 : h x = 0 := two_values _ hx
    have h1 : x ∉ h ⁻¹' {1} := hx
    rw [chi_of_notMem h1, h0]

/-- set.maps.subsets-as-maps.proof, step 3. Both sides are `1` exactly when `f x ∈ B`. -/
theorem chi_preimage (f : X → Y) (B : Set Y) (x : X) : chi (f ⁻¹' B) x = chi B (f x) := by
  have h1 : chi (f ⁻¹' B) x = 1 ↔ f x ∈ B := chi_eq_one _ x
  have h2 : chi B (f x) = 1 ↔ f x ∈ B := chi_eq_one _ _
  by_cases h : f x ∈ B
  · rw [h1.2 h, h2.2 h]
  · rw [two_values _ (mt h1.1 h), two_values _ (mt h2.1 h)]

/-- **set.maps.subsets-as-maps.proof.** Part (a): `A ↦ χ_A` is a bijection, and `h ↦ h⁻¹({1})` is
its inverse on both sides. Part (b): the characteristic function of a preimage is a composite. -/
theorem subsets_as_maps (X : Type u) :
    (Bijective (chi : Set X → X → Fin 2) ∧
      (∀ A : Set X, chi A ⁻¹' {1} = A) ∧ ∀ h : X → Fin 2, chi (h ⁻¹' {1}) = h) ∧
    ∀ (Y : Type v) (f : X → Y) (B : Set Y), chi (f ⁻¹' B) = chi B ∘ f := by
  refine ⟨⟨⟨?_, ?_⟩, from_subset, from_map⟩, fun Y f B => funext (chi_preimage f B)⟩
  · intro A A' h
    rw [← from_subset A, h, from_subset]
  · exact fun h => ⟨h ⁻¹' {1}, from_map h⟩

end Arche.Lessons.First.W1Maps.ThereAndBack
