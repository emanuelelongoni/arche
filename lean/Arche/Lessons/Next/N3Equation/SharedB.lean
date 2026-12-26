import Mathlib

/-!
# Shared by group B: whole cubics without a rational root, and the table of a group

For a number `V` that generates `k(α₁, …, αₙ)`, `group k V α` is the set of the permutations `π` with
`σ(αᵢ) = α_{π(i)}` for an automorphism `σ` of `k(V)` over `k`. If `αᵢ = Aᵢ(V)`, these permutations
belong to the lists `A₁(V'), …, Aₙ(V')`, where `V'` runs through the roots of the minimal polynomial.
-/

namespace Arche.Lessons.Next.N3Equation.SharedB

open Polynomial IntermediateField Module
open Equiv (Perm)

/-- A cubic with whole coefficients has only whole rational roots, and these divide `q`. If no divisor
is a root, then it is irreducible. -/
theorem irreducible_cubic (p q : ℤ) (h : ∀ n : ℤ, n ∣ q → n ^ 3 + p * n + q ≠ 0) :
    Irreducible (X ^ 3 + C (p : ℚ) * X + C (q : ℚ) : ℚ[X]) := by
  apply irreducible_of_degree_le_three_of_not_isRoot
    (by rw [show (X ^ 3 + C (p : ℚ) * X + C (q : ℚ) : ℚ[X]).natDegree = 3 by compute_degree!]; decide)
  intro x hx
  let g : ℤ[X] := X ^ 3 + C p * X + C q
  have hx' : x ^ 3 + p * x + q = 0 := by simpa [IsRoot] using hx
  have hg : aeval x g = 0 := by simpa [g] using hx'
  obtain ⟨z, rfl, hz⟩ := exists_integer_of_is_root_of_monic (p := g) (by unfold g; monicity!) hg
  refine h z (by simpa [g, coeff_X_pow] using hz) ?_
  have : (z : ℚ) ^ 3 + p * z + q = 0 := by simpa using hx'
  exact_mod_cast this

variable {k E : Type*} [Field k] [Field E] [Algebra k E] {n : ℕ}

/-- The permutations that belong to the automorphisms of `k(V)` over `k`. -/
def group (k : Type*) {E : Type*} [Field k] [Field E] [Algebra k E] {n : ℕ} (V : E)
    (α : Fin n → E) : Set (Perm (Fin n)) :=
  {π | ∃ σ : k⟮V⟯ ≃ₐ[k] k⟮V⟯, ∀ i, ∀ x : k⟮V⟯, (x : E) = α i → (σ x : E) = α (π i)}

/-- The automorphisms of `k(V)` over `k`. -/
abbrev Aut (k : Type*) {E : Type*} [Field k] [Field E] [Algebra k E] (V : E) :=
  k⟮V⟯ ≃ₐ[k] k⟮V⟯

theorem one_mem (V : E) (α : Fin n → E) : 1 ∈ group k V α := ⟨1, fun _ _ h => h⟩

theorem mul_mem {V : E} {α : Fin n → E} {π ρ : Perm (Fin n)} (hπ : π ∈ group k V α)
    (hρ : ρ ∈ group k V α) : π * ρ ∈ group k V α := by
  obtain ⟨σ, hσ⟩ := hπ
  obtain ⟨τ, hτ⟩ := hρ
  exact ⟨σ * τ, fun i x hx => hσ _ _ (hτ i x hx)⟩

/-- A root of the minimal polynomial of `V` is a root of each polynomial with the root `V`. -/
theorem transport {V V' : E} (h : aeval V' (minpoly k V) = 0) {P : k[X]} (hP : aeval V P = 0) :
    aeval V' P = 0 := by
  obtain ⟨Q, rfl⟩ := minpoly.dvd k V hP
  rw [map_mul, h, zero_mul]

theorem exists_aut {V V' : E} (hV : IsIntegral k V) (h : aeval V' (minpoly k V) = 0)
    (hm : V' ∈ k⟮V⟯) :
    ∃ σ : k⟮V⟯ ≃ₐ[k] k⟮V⟯, (σ (AdjoinSimple.gen k V) : E) = V' := by
  have := adjoin.finiteDimensional hV
  have hr : (⟨V', hm⟩ : k⟮V⟯) ∈ (minpoly k V).aroots k⟮V⟯ := by
    rw [mem_aroots]
    refine ⟨minpoly.ne_zero hV, Subtype.ext ?_⟩
    have := aeval_algHom_apply (k⟮V⟯).val (⟨V', hm⟩ : k⟮V⟯) (minpoly k V)
    exact this.symm.trans h
  let φ : k⟮V⟯ →ₐ[k] k⟮V⟯ := (algHomAdjoinIntegralEquiv k (K := k⟮V⟯) hV).symm ⟨⟨V', hm⟩, hr⟩
  refine ⟨AlgEquiv.ofBijective φ (Algebra.IsAlgebraic.algHom_bijective φ), ?_⟩
  exact congrArg Subtype.val (algHomAdjoinIntegralEquiv_symm_apply_gen k (K := k⟮V⟯) hV ⟨⟨V', hm⟩, hr⟩)

theorem aeval_image {V : E} (σ : k⟮V⟯ ≃ₐ[k] k⟮V⟯) (P : k[X]) (x : k⟮V⟯)
    (hx : (x : E) = aeval V P) :
    (σ x : E) = aeval (σ (AdjoinSimple.gen k V) : E) P := by
  have h1 := aeval_algHom_apply ((k⟮V⟯).val.comp σ.toAlgHom) (AdjoinSimple.gen k V) P
  have h2 := aeval_algHom_apply (k⟮V⟯).val (AdjoinSimple.gen k V) P
  have : x = aeval (AdjoinSimple.gen k V) P := Subtype.ext (hx.trans h2)
  rw [this]
  exact h1.symm

section Table
variable {V : E} {α : Fin n → E} (hV : IsIntegral k V) (A : Fin n → k[X])
  (hA : ∀ i, aeval V (A i) = α i) (c : Fin n → k) (hc : V = ∑ i, c i • α i)
include hA

include hc in
/-- `V'` is the same combination of the `Aᵢ(V')` as `V` of the `αᵢ`. -/
theorem combination {V' : E} (h : aeval V' (minpoly k V) = 0) : V' = ∑ i, c i • aeval V' (A i) := by
  have := transport h (P := X - ∑ i, c i • A i) (by simp [hA, ← hc])
  simpa [sub_eq_zero] using this

include hV hc in
/-- The rows of the table belong to the elements of the group. -/
theorem mem_group_iff (π : Perm (Fin n)) : π ∈ group k V α ↔
    ∃ V', aeval V' (minpoly k V) = 0 ∧ ∀ i, aeval V' (A i) = α (π i) := by
  have mem (i) : α i ∈ k⟮V⟯ := by
    rw [← hA i]
    exact (aeval_algHom_apply (k⟮V⟯).val (AdjoinSimple.gen k V) (A i)) ▸ Subtype.property _
  constructor
  · rintro ⟨σ, hσ⟩
    refine ⟨σ (AdjoinSimple.gen k V), ?_, fun i => ?_⟩
    · rw [← aeval_image σ _ 0 (by rw [minpoly.aeval]; rfl), map_zero]
      rfl
    · rw [← hσ i ⟨α i, mem i⟩ rfl]
      exact (aeval_image σ (A i) ⟨α i, mem i⟩ (hA i).symm).symm
  · rintro ⟨V', h, hr⟩
    have hm : V' ∈ k⟮V⟯ := by
      rw [combination A hA c hc h]
      exact sum_mem fun i _ => (k⟮V⟯).smul_mem (hr i ▸ mem _)
    obtain ⟨σ, hσ⟩ := exists_aut hV h hm
    refine ⟨σ, fun i x hx => ?_⟩
    rw [aeval_image σ (A i) x (hx.trans (hA i).symm), hσ, hr]

variable (inj : Function.Injective α) (f : k[X]) (hf : ∀ x : E, aeval x f = 0 ↔ x ∈ Set.range α)
include inj hf

include hV in
/-- Each root of the minimal polynomial of `V` gives an arrangement of the `αᵢ`. -/
theorem row_of_root {V' : E} (h : aeval V' (minpoly k V) = 0) :
    ∃ π : Perm (Fin n), ∀ i, aeval V' (A i) = α (π i) := by
  have hg (i) : ∃ j, α j = aeval V' (A i) := by
    refine (hf _).mp ?_
    rw [← aeval_comp]
    refine transport h ?_
    rw [aeval_comp, hA]
    exact (hf _).mpr ⟨i, rfl⟩
  choose g hg using hg
  have same : minpoly k V = minpoly k V' :=
    minpoly.eq_of_irreducible_of_monic (minpoly.irreducible hV) h (minpoly.monic hV)
  have gi : Function.Injective g := fun i j e => inj <| by
    have h1 : aeval V' (A i - A j) = 0 := by rw [map_sub, ← hg, ← hg, e, sub_self]
    have h2 := transport (V := V') (V' := V) (by rw [← same, minpoly.aeval]) h1
    rwa [map_sub, hA, hA, sub_eq_zero] at h2
  exact ⟨Equiv.ofBijective g (Finite.injective_iff_bijective.mp gi), fun i => (hg i).symm⟩

include hV hc

/-- There are as many elements as roots of the minimal polynomial. -/
theorem ncard_group : (group k V α).ncard = {V' : E | aeval V' (minpoly k V) = 0}.ncard := by
  have key (π) (hπ : π ∈ group k V α) : aeval (∑ i, c i • α (π i)) (minpoly k V) = 0 ∧
      ∀ i, aeval (∑ i, c i • α (π i)) (A i) = α (π i) := by
    obtain ⟨V', h, hr⟩ := (mem_group_iff hV A hA c hc π).mp hπ
    have := combination A hA c hc h
    simp only [hr] at this
    rw [← this]
    exact ⟨h, hr⟩
  refine Set.ncard_congr (fun π _ => ∑ i, c i • α (π i)) (fun π hπ => (key π hπ).1) ?_ ?_
  · intro π ρ hπ hρ e
    refine Equiv.ext fun i => inj ?_
    rw [← (key π hπ).2 i, ← (key ρ hρ).2 i]
    exact congrArg (fun x => aeval x (A i)) e
  · intro V' h
    obtain ⟨π, hπ⟩ := row_of_root hV A hA inj f hf h
    refine ⟨π, (mem_group_iff hV A hA c hc π).mpr ⟨V', h, hπ⟩, ?_⟩
    simpa only [hπ] using (combination A hA c hc h).symm

/-- Different automorphisms give different permutations. -/
theorem card_aut : Nat.card (k⟮V⟯ ≃ₐ[k] k⟮V⟯) = (group k V α).ncard := by
  rw [ncard_group hV A hA c hc inj f hf, ← Nat.card_coe_set_eq]
  have mem (i) : α i ∈ k⟮V⟯ := by
    rw [← hA i]
    exact (aeval_algHom_apply (k⟮V⟯).val (AdjoinSimple.gen k V) (A i)) ▸ Subtype.property _
  have root (σ : k⟮V⟯ ≃ₐ[k] k⟮V⟯) :
      aeval (σ (AdjoinSimple.gen k V) : E) (minpoly k V) = 0 := by
    rw [← aeval_image σ _ 0 (by rw [minpoly.aeval]; rfl), map_zero]
    rfl
  refine Nat.card_congr (Equiv.ofBijective (fun σ => ⟨(σ (AdjoinSimple.gen k V) : E), root σ⟩)
    ⟨fun σ τ e => ?_, ?_⟩)
  · have e : (σ (AdjoinSimple.gen k V) : E) = τ (AdjoinSimple.gen k V) :=
      congrArg (fun x : {V' : E | aeval V' (minpoly k V) = 0} => (x : E)) e
    have h : σ.toAlgHom = τ.toAlgHom := algHom_ext_of_eq_adjoin k rfl fun x hx => by
      obtain rfl : x = V := by simpa using hx
      exact Subtype.ext e
    exact AlgEquiv.ext fun x => DFunLike.congr_fun h x
  · rintro ⟨V', h⟩
    obtain ⟨π, hπ⟩ := row_of_root hV A hA inj f hf h
    obtain ⟨σ, hσ⟩ := exists_aut hV h (by
      rw [combination A hA c hc h]
      exact sum_mem fun i _ => (k⟮V⟯).smul_mem (hπ i ▸ mem _))
    exact ⟨σ, Subtype.ext hσ⟩

omit inj f hf in
/-- The lists `A₁(V'), …, Aₙ(V')` are the arrangements that belong to the group. -/
theorem table (inj : Function.Injective α) (f : k[X])
    (hf : ∀ x : E, aeval x f = 0 ↔ x ∈ Set.range α) :
    {r : Fin n → E | ∃ V', aeval V' (minpoly k V) = 0 ∧ r = fun i => aeval V' (A i)} =
      (fun π : Perm (Fin n) => α ∘ π) '' group k V α := by
  ext r
  constructor
  · rintro ⟨V', h, rfl⟩
    obtain ⟨π, hπ⟩ := row_of_root hV A hA inj f hf h
    exact ⟨π, (mem_group_iff hV A hA c hc π).mpr ⟨V', h, hπ⟩, funext fun i => (hπ i).symm⟩
  · rintro ⟨π, hπ, rfl⟩
    obtain ⟨V', h, hr⟩ := (mem_group_iff hV A hA c hc π).mp hπ
    exact ⟨V', h, funext fun i => (hr i).symm⟩

end Table

theorem three_fin : ∀ T ∈ (Finset.univ : Finset (Perm (Fin 3))).powerset, 1 ∈ T →
    (∀ π ∈ T, ∀ ρ ∈ T, π * ρ ∈ T) → T.card = 3 → T = {1, finRotate 3, finRotate 3 ^ 2} := by
  decide +kernel

/-- A group of three elements in `S₃` consists of the identity and the two cycles of length 3. -/
theorem three (S : Set (Perm (Fin 3))) (h1 : 1 ∈ S) (hm : ∀ π ∈ S, ∀ ρ ∈ S, π * ρ ∈ S)
    (h3 : S.ncard = 3) : S = {1, finRotate 3, finRotate 3 ^ 2} := by
  classical
  have := three_fin S.toFinset (by simp) (by simpa using h1) (by simpa using hm)
    ((Set.ncard_eq_toFinset_card' S).symm.trans h3)
  rw [← Set.coe_toFinset S, this]
  simp

end Arche.Lessons.Next.N3Equation.SharedB
