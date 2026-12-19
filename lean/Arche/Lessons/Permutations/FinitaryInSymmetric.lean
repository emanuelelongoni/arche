import Arche.Lessons.Permutations.FinitaryAlternating
import Mathlib.Algebra.GroupWithZero.Units.Fintype
import Mathlib.GroupTheory.Index
import Mathlib.GroupTheory.Perm.Sign
import Mathlib.Tactic.Group
import Mathlib.Tactic.Ring

set_option autoImplicit false

/-! The finitary and the even finitary permutations inside the group of all permutations of a set. -/

namespace Arche.Lessons.Permutations.FinitaryInSymmetric

open Equiv Equiv.Perm

universe u

/-- The points that a permutation moves. -/
def moved {X : Type u} (σ : Perm X) : Set X := {x | σ x ≠ x}

/-- `FSym(X)`: the permutations that move only finitely many points. -/
def finitary (X : Type u) : Subgroup (Perm X) where
  carrier := {σ | (moved σ).Finite}
  one_mem' := by simp [moved]
  mul_mem' {σ τ} hσ hτ := by
    refine (hσ.union hτ).subset fun x hx => ?_
    by_contra h
    simp only [Set.mem_union, not_or, moved, Set.mem_ofPred_eq, not_not] at h
    exact hx (by rw [mul_apply, h.2, h.1])
  inv_mem' {σ} hσ := by
    refine hσ.subset fun x hx e => hx ?_
    rw [inv_eq_iff_eq, e]

section Sign

/-! The sign on `FSym(X)`, as in `grp.permutations.finitary-sign`: read it on any finite set that
contains the moved points. -/

variable {X : Type u} [DecidableEq X]

/-- The support of a finitary permutation, as a finite set. -/
noncomputable def supp {σ : Perm X} (h : σ ∈ finitary X) : Finset X :=
  Set.Finite.toFinset (s := moved σ) h

omit [DecidableEq X] in
theorem coe_supp {σ : Perm X} (h : σ ∈ finitary X) : (supp h : Set X) = moved σ :=
  Set.Finite.coe_toFinset _

theorem stable {σ : Perm X} {Y : Finset X} (h : moved σ ⊆ Y) (x : X) : σ x ∈ Y ↔ x ∈ Y := by
  by_cases e : σ x = x
  · rw [e]
  · exact ⟨fun _ => h e, fun _ => h fun e' => e (σ.injective e')⟩

/-- The sign of the restriction of `σ` to a finite set that contains every moved point. -/
def signOn (σ : Perm X) (Y : Finset X) (h : moved σ ⊆ Y) : ℤˣ :=
  sign (σ.subtypePerm (p := (· ∈ Y)) (stable h))

theorem signOn_mono {σ : Perm X} {Y Z : Finset X} (YZ : Y ⊆ Z) (h : moved σ ⊆ Y) :
    signOn σ Y h = signOn σ Z (h.trans (Finset.coe_subset.mpr YZ)) := by
  let ρ := σ.subtypePerm (p := (· ∈ Z)) (stable (h.trans (Finset.coe_subset.mpr YZ)))
  have inner : sign (ρ.subtypePerm (p := fun z : Z => z.val ∈ Y) fun z => stable h z.val) = sign ρ :=
    sign_subtypePerm ρ _ fun z hz => h fun e => hz (Subtype.ext e)
  refine Eq.trans ?_ inner
  let e : Y ≃ {z : Z // z.val ∈ Y} :=
    { toFun := fun y => ⟨⟨y.val, YZ y.property⟩, y.property⟩
      invFun := fun z => ⟨z.val.val, z.property⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  exact sign_eq_sign_of_equiv _ _ e fun _ => rfl

theorem signOn_eq {σ : Perm X} {Y Z : Finset X} (hY : moved σ ⊆ Y) (hZ : moved σ ⊆ Z) :
    signOn σ Y hY = signOn σ Z hZ :=
  (signOn_mono Finset.subset_union_left hY).trans (signOn_mono Finset.subset_union_right hZ).symm

/-- The sign homomorphism on the finitary permutations. -/
noncomputable def finSign : finitary X →* ℤˣ where
  toFun σ := signOn σ.val (supp σ.property) (coe_supp _).ge
  map_one' := by
    refine Eq.trans (congrArg sign ?_) sign_one
    ext; rfl
  map_mul' σ τ := by
    let A := supp σ.property
    let B := supp τ.property
    have hσ : moved σ.val ⊆ (A ∪ B : Finset X) := fun x hx =>
      Finset.mem_union_left _ ((coe_supp σ.property).ge hx)
    have hτ : moved τ.val ⊆ (A ∪ B : Finset X) := fun x hx =>
      Finset.mem_union_right _ ((coe_supp τ.property).ge hx)
    have hστ : moved (σ * τ).val ⊆ (A ∪ B : Finset X) := fun x hx => by
      by_contra h
      have s : σ.val x = x := by_contra fun e => h (hσ e)
      have t : τ.val x = x := by_contra fun e => h (hτ e)
      exact hx (by rw [Subgroup.coe_mul, Perm.mul_apply, t, s])
    rw [signOn_eq _ hστ, signOn_eq _ hσ, signOn_eq _ hτ]
    unfold signOn
    rw [← map_mul]
    rfl

theorem finSign_eq (σ : finitary X) {Y : Finset X} (h : moved σ.val ⊆ Y) :
    finSign σ = signOn σ.val Y h := signOn_eq (coe_supp σ.property).ge h

theorem moved_swap (x y : X) : moved (swap x y) ⊆ ({x, y} : Finset X) := by
  intro z hz
  by_contra h
  simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff, Set.mem_singleton_iff,
    not_or] at h
  exact hz (swap_apply_of_ne_of_ne h.1 h.2)

theorem swap_mem {τ : Perm X} (h : τ.IsSwap) : τ ∈ finitary X := by
  obtain ⟨x, y, -, rfl⟩ := h
  exact (Finset.finite_toSet _).subset (moved_swap x y)

/-- A transposition is odd. -/
theorem finSign_swap {τ : Perm X} (h : τ.IsSwap) : finSign ⟨τ, swap_mem h⟩ = -1 := by
  obtain ⟨x, y, xy, rfl⟩ := h
  rw [finSign_eq _ (moved_swap x y)]
  let x' : ({x, y} : Finset X) := ⟨x, by simp⟩
  let y' : ({x, y} : Finset X) := ⟨y, by simp⟩
  have restrict : (swap x y).subtypePerm (p := (· ∈ ({x, y} : Finset X)))
      (stable (moved_swap x y)) = swap x' y' := by
    ext z
    by_cases zx : z = x'
    · rw [zx]; simp [x', y']
    by_cases zy : z = y'
    · rw [zy]; simp [x', y']
    rw [swap_apply_of_ne_of_ne zx zy]
    exact swap_apply_of_ne_of_ne (fun e => zx (Subtype.ext e)) fun e => zy (Subtype.ext e)
  unfold signOn
  rw [restrict]
  exact sign_swap fun e => xy (congrArg Subtype.val e)

/-- A list of transpositions has a finitary product of sign `(-1)` to the number of factors. -/
theorem finSign_list (l : List (Perm X)) (h : ∀ τ ∈ l, τ.IsSwap) :
    ∃ m : l.prod ∈ finitary X, finSign ⟨l.prod, m⟩ = (-1) ^ l.length := by
  induction l with
  | nil => exact ⟨one_mem _, map_one finSign⟩
  | cons τ l ih =>
    obtain ⟨m, e⟩ := ih fun ρ hρ => h ρ (List.mem_cons_of_mem _ hρ)
    have hτ := h τ List.mem_cons_self
    refine ⟨mul_mem (swap_mem hτ) m, ?_⟩
    change finSign (⟨τ, swap_mem hτ⟩ * ⟨l.prod, m⟩) = _
    rw [map_mul, finSign_swap hτ, e, List.length_cons, pow_succ']

/-- Every finitary permutation is a product of transpositions. -/
theorem exists_swaps {σ : Perm X} (hσ : σ ∈ finitary X) :
    ∃ l : List (Perm X), (∀ τ ∈ l, τ.IsSwap) ∧ l.prod = σ := by
  let Y := supp hσ
  have hY : moved σ ⊆ Y := (coe_supp hσ).ge
  obtain ⟨l, prod, swaps⟩ := (truncSwapFactors (σ.subtypePerm (p := (· ∈ Y)) (stable hY))).out
  refine ⟨l.map ofSubtype, ?_, ?_⟩
  · intro τ hτ
    obtain ⟨ρ, hρ, rfl⟩ := List.mem_map.mp hτ
    obtain ⟨x, y, xy, rfl⟩ := swaps ρ hρ
    exact ⟨x, y, fun e => xy (Subtype.ext e), ofSubtype_swap_eq x y⟩
  · rw [← map_list_prod, prod]
    exact ofSubtype_subtypePerm _ fun x hx => hY hx

end Sign

open scoped Classical in
/-- `FAlt(X)`, the kernel of the sign on `FSym(X)`, as a subgroup of `Sym(X)`. -/
noncomputable def evenFinitary (X : Type u) : Subgroup (Perm X) :=
  (finSign (X := X)).ker.map (finitary X).subtype

theorem evenFinitary_le (X : Type u) : evenFinitary X ≤ finitary X :=
  Subgroup.map_subtype_le _

/-- `grp.permutations.finitary-alternating-group`: the even finitary permutations are the products
of an even number of transpositions. -/
theorem mem_evenFinitary {X : Type u} [DecidableEq X] {σ : Perm X} : σ ∈ evenFinitary X ↔
    ∃ l : List (Perm X), (∀ τ ∈ l, τ.IsSwap) ∧ Even l.length ∧ l.prod = σ := by
  obtain rfl : ‹DecidableEq X› = fun a b => Classical.propDecidable (a = b) :=
    Subsingleton.elim _ _
  let _ : DecidableEq X := fun a b => Classical.propDecidable (a = b)
  constructor
  · rintro ⟨⟨σ, hσ⟩, even, rfl⟩
    obtain ⟨l, swaps, rfl⟩ := exists_swaps hσ
    refine ⟨l, swaps, ?_, rfl⟩
    obtain ⟨_, e⟩ := finSign_list l swaps
    have one : (-1 : ℤˣ) ^ l.length = 1 := e.symm.trans even
    by_contra odd
    rw [(Nat.not_even_iff_odd.mp odd).neg_one_pow] at one
    exact absurd one (by decide)
  · rintro ⟨l, swaps, even, rfl⟩
    obtain ⟨m, e⟩ := finSign_list l swaps
    exact ⟨⟨l.prod, m⟩, e.trans even.neg_one_pow, rfl⟩

/-- The group defined by the sign is the union of the finite alternating groups used for the
simplicity of `FAlt(X)`. -/
theorem evenFinitary_eq_finitaryAlt (X : Type u) [DecidableEq X] :
    evenFinitary X = FinitaryAlternating.finitaryAlt X := by
  obtain rfl : ‹DecidableEq X› = fun a b => Classical.propDecidable (a = b) :=
    Subsingleton.elim _ _
  let _ : DecidableEq X := fun a b => Classical.propDecidable (a = b)
  ext σ
  rw [FinitaryAlternating.mem_finitaryAlt]
  constructor
  · rintro ⟨⟨σ, hσ⟩, even, rfl⟩
    have h : moved σ ⊆ supp hσ := (coe_supp hσ).ge
    refine ⟨supp hσ, σ.subtypePerm (p := (· ∈ supp hσ)) (stable h), ?_, ?_⟩
    · exact mem_alternatingGroup.mpr ((finSign_eq ⟨σ, hσ⟩ h).symm.trans even)
    · exact ofSubtype_subtypePerm (stable h) fun x hx => h hx
  · rintro ⟨s, g, hg, rfl⟩
    have h : moved (ofSubtype g) ⊆ s := fun x hx => by
      by_contra outside
      exact hx (ofSubtype_apply_of_not_mem g outside)
    have m : ofSubtype g ∈ finitary X := s.finite_toSet.subset h
    refine ⟨⟨_, m⟩, ?_, rfl⟩
    refine (finSign_eq ⟨_, m⟩ h).trans ?_
    have e : (ofSubtype g).subtypePerm (p := (· ∈ s)) (stable h) = g := by
      ext x
      simp
    unfold signOn
    rw [e]
    exact mem_alternatingGroup.mp hg

/-- Step 1: the points moved by `gσg⁻¹` are the images of the points moved by `σ`. -/
theorem moved_conj {X : Type u} (g σ : Perm X) : moved (g * σ * g⁻¹) = g '' moved σ := by
  have value (x : X) : (g * σ * g⁻¹) (g x) = g (σ x) := by simp [mul_apply]
  have exactly (x : X) : g x ∈ moved (g * σ * g⁻¹) ↔ x ∈ moved σ := by
    change (g * σ * g⁻¹) (g x) ≠ g x ↔ σ x ≠ x
    rw [value, g.injective.ne_iff]
  ext y
  obtain ⟨x, rfl⟩ := g.surjective y
  rw [exactly, g.injective.mem_set_image]

theorem finitary_normal (X : Type u) : (finitary X).Normal where
  conj_mem σ hσ g := by
    change (moved (g * σ * g⁻¹)).Finite
    rw [moved_conj]
    exact Set.Finite.image g hσ

/-- Step 2: conjugation by `g` carries `(x y)` to `(g(x) g(y))`. -/
theorem conj_swap {X : Type u} [DecidableEq X] (g : Perm X) (x y : X) :
    g * swap x y * g⁻¹ = swap (g x) (g y) := by
  ext z
  by_cases zx : z = g x
  · rw [zx]; simp [mul_apply]
  by_cases zy : z = g y
  · rw [zy]; simp [mul_apply]
  -- every other point is fixed, by step 1
  rw [swap_apply_of_ne_of_ne zx zy]
  by_contra h
  have : z ∈ moved (g * swap x y * g⁻¹) := h
  rw [moved_conj] at this
  obtain ⟨w, hw, rfl⟩ := this
  exact hw (swap_apply_of_ne_of_ne (fun e => zx (e ▸ rfl)) fun e => zy (e ▸ rfl))

theorem conj_list {X : Type u} (g : Perm X) (l : List (Perm X)) :
    g * l.prod * g⁻¹ = (l.map fun τ => g * τ * g⁻¹).prod := by
  induction l with
  | nil => simp
  | cons τ l ih => rw [List.map_cons, List.prod_cons, List.prod_cons, ← ih]; group

theorem evenFinitary_normal (X : Type u) : (evenFinitary X).Normal where
  conj_mem σ hσ g := by
    classical
    obtain ⟨l, swaps, even, rfl⟩ := mem_evenFinitary.mp hσ
    refine mem_evenFinitary.mpr
      ⟨l.map fun τ => g * τ * g⁻¹, ?_, by rwa [List.length_map], (conj_list g l).symm⟩
    intro τ hτ
    obtain ⟨ρ, hρ, rfl⟩ := List.mem_map.mp hτ
    obtain ⟨x, y, xy, rfl⟩ := swaps ρ hρ
    exact ⟨g x, g y, g.injective.ne xy, conj_swap g x y⟩

/-- Step 3: a shift along distinct points `x k`, for `k : ℤ`, of an infinite set. -/
theorem exists_shift (X : Type u) [Infinite X] : ∃ (x : ℤ → X) (s : Perm X),
    Function.Injective x ∧ (∀ k, s (x k) = x (k + 1)) ∧ (∀ y, y ∉ Set.range x → s y = y) ∧
      (∀ k m : ℤ, (s ^ m) (x k) = x (k + m)) ∧ ∀ m : ℤ, m ≠ 0 → s ^ m ∉ finitary X := by
  classical
  let x : ℤ ↪ X := Equiv.intEquivNat.toEmbedding.trans (Infinite.natEmbedding X)
  let s : Perm X := (Equiv.addRight (1 : ℤ)).extendDomain (Equiv.ofInjective x x.injective)
  have next (k : ℤ) : s (x k) = x (k + 1) :=
    extendDomain_apply_image (Equiv.addRight (1 : ℤ)) (Equiv.ofInjective x x.injective) k
  have fixes (y : X) (hy : y ∉ Set.range x) : s y = y :=
    extendDomain_apply_not_subtype _ _ hy
  have back (k : ℤ) : s⁻¹ (x k) = x (k - 1) := by
    rw [inv_eq_iff_eq, next, sub_add_cancel]
  have powers (k m : ℤ) : (s ^ m) (x k) = x (k + m) := by
    induction m using Int.induction_on with
    | zero => simp
    | succ m ih => rw [add_comm (m : ℤ) 1, zpow_add, zpow_one, mul_apply, ih, next]; congr 1; ring
    | pred m ih =>
      rw [sub_eq_add_neg, add_comm (-(m : ℤ)) (-1), zpow_add, zpow_neg_one, mul_apply, ih, back]
      congr 1; ring
  refine ⟨x, s, x.injective, next, fixes, powers, fun m hm finite => ?_⟩
  have moves : Set.range x ⊆ moved (s ^ m) := by
    rintro _ ⟨k, rfl⟩ e
    rw [powers] at e
    exact hm (by have := x.injective e; omega)
  exact Set.infinite_range_of_injective x.injective (Set.Finite.subset finite moves)

/-- Step 4: the powers of the shift lie in pairwise different cosets of a group of finitary
permutations. -/
theorem infinite_quotient {X : Type u} [Infinite X] (H : Subgroup (Perm X)) (hH : H ≤ finitary X) :
    Infinite (Perm X ⧸ H) := by
  obtain ⟨-, s, -, -, -, -, notFinitary⟩ := exists_shift X
  refine Infinite.of_injective (fun m : ℤ => (QuotientGroup.mk (s ^ m) : Perm X ⧸ H)) ?_
  intro l m same
  have inside : s ^ (m - l) ∈ H := by
    have h : (s ^ l)⁻¹ * s ^ m ∈ H := QuotientGroup.eq.mp same
    rwa [← zpow_neg, ← zpow_add, neg_add_eq_sub] at h
  by_contra ne
  exact notFinitary (m - l) (by omega) (hH inside)

/-- `grp.permutations.finitary-groups-in-the-symmetric-group`. -/
theorem finitary_groups (X : Type u) [Nonempty X] :
    ((finitary X).Normal ∧ (evenFinitary X).Normal) ∧
      (Infinite X → Infinite (Perm X ⧸ finitary X) ∧ Infinite (Perm X ⧸ evenFinitary X)) :=
  ⟨⟨finitary_normal X, evenFinitary_normal X⟩, fun _ =>
    ⟨infinite_quotient _ le_rfl, infinite_quotient _ (evenFinitary_le X)⟩⟩

/-- On a finite set every permutation is finitary. -/
theorem finitary_eq_top (X : Type u) [Finite X] : finitary X = ⊤ :=
  (Subgroup.eq_top_iff' _).mpr fun σ => Set.toFinite (moved σ)

/-- The index of `FAlt(X)` in `FSym(X)` is 2 as soon as `X` has two points: the sign takes both
values, and `FAlt(X)` is its kernel. -/
theorem index_two (X : Type u) [Nontrivial X] : (evenFinitary X).relIndex (finitary X) = 2 := by
  classical
  have kernel : (evenFinitary X).subgroupOf (finitary X) = (finSign (X := X)).ker := by
    unfold evenFinitary
    rw [Subgroup.subgroupOf, Subgroup.comap_map_eq_self_of_injective (Subgroup.subtype_injective _)]
  have onto : (finSign (X := X)).range = ⊤ := by
    obtain ⟨x, y, xy⟩ := exists_pair_ne X
    refine (Subgroup.eq_top_iff' _).mpr fun e => ?_
    rcases Int.units_eq_one_or e with rfl | rfl
    · exact one_mem _
    · exact ⟨_, finSign_swap ⟨x, y, xy, rfl⟩⟩
  rw [Subgroup.relIndex, kernel, Subgroup.index_ker, onto, Subgroup.card_top]
  exact Nat.card_eq_fintype_card (α := ℤˣ)

/-- `x.grp.permutations.finitary-groups-compared.solution`. The first clause says that
`evenFinitary X` is the group `A_X` of the problem. -/
theorem groups_compared (X : Type u) [Infinite X] [DecidableEq X] :
    (∀ σ, σ ∈ evenFinitary X ↔
      ∃ l : List (Perm X), (∀ τ ∈ l, τ.IsSwap) ∧ Even l.length ∧ l.prod = σ) ∧
    (evenFinitary X < finitary X ∧ finitary X < ⊤ ∧ evenFinitary X < ⊤) ∧
    ((finitary X).Normal ∧ (evenFinitary X).Normal ∧
      ((evenFinitary X).subgroupOf (finitary X)).Normal) ∧
    ((evenFinitary X).relIndex (finitary X) = 2 ∧
      Infinite (Perm X ⧸ finitary X) ∧ Infinite (Perm X ⧸ evenFinitary X)) := by
  obtain ⟨⟨nF, nA⟩, infinite⟩ := finitary_groups X
  obtain ⟨iF, iA⟩ := infinite ‹_›
  have two := index_two X
  -- The containments are proper, because the indices are not 1.
  have properA : evenFinitary X < finitary X :=
    lt_of_le_of_ne (evenFinitary_le X) fun e => by rw [e, Subgroup.relIndex_self] at two; omega
  have properF : finitary X < ⊤ := by
    refine lt_top_iff_ne_top.mpr fun e => ?_
    have := Subgroup.index_eq_zero_iff_infinite.mpr iF
    rw [e, Subgroup.index_top] at this
    omega
  exact ⟨fun _ => mem_evenFinitary, ⟨properA, properF, properA.trans properF⟩,
    ⟨nF, nA, nA.subgroupOf _⟩, two, iF, iA⟩

end Arche.Lessons.Permutations.FinitaryInSymmetric
