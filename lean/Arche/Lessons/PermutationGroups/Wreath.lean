import Arche.Lessons.PermutationGroups.SharedB
import Mathlib.Order.Setoid.Partition

/-!
# Transitive groups with an invariant partition (`grp.permutation-groups.wreath`)
-/
noncomputable section
namespace Arche.Lessons.PermutationGroups.Wreath
open MulAction SharedB Equiv
open scoped Pointwise

/-- The set `{i} × Y`. -/
def part {I Y : Type*} (i : I) : Set (Copies I Y) := {a | a.1 = i}

section PartA
variable {K H I Y : Type*} [Group K] [Group H] [MulAction H I] [MulAction K Y]

/-- `{i} × Y` is carried onto `{h i} × Y`. -/
lemma smul_part (w : Wreath K H I) (i : I) :
    w • (part i : Set (Copies I Y)) = part (w.right • i) := by
  have le (w : Wreath K H I) (i : I) : w • (part i : Set (Copies I Y)) ⊆ part (w.right • i) := by
    rintro _ ⟨a, rfl, rfl⟩
    rfl
  refine (le w i).antisymm fun a ha => ?_
  rw [Set.mem_smul_set_iff_inv_smul_mem]
  have h := le w⁻¹ _ (Set.smul_mem_smul_set ha)
  rwa [SemidirectProduct.inv_right, inv_smul_smul] at h

lemma partition [Nonempty Y] :
    Setoid.IsPartition (Set.range (part : I → Set (Copies I Y))) := by
  constructor
  · rintro ⟨i, hi⟩
    have : pt i (Classical.arbitrary Y) ∈ (part i : Set (Copies I Y)) := rfl
    rw [hi] at this
    exact this
  · intro a
    refine ⟨part a.1, ⟨⟨a.1, rfl⟩, rfl⟩, ?_⟩
    rintro _ ⟨⟨i, rfl⟩, h⟩
    rw [show a.1 = i from h]

/-- Step 1. -/
lemma transitive_iff [Nonempty I] [Nonempty Y] : IsPretransitive (Wreath K H I) (Copies I Y) ↔
    IsPretransitive K Y ∧ IsPretransitive H I := by
  constructor
  · intro tr
    obtain ⟨i⟩ := ‹Nonempty I›
    obtain ⟨y₀⟩ := ‹Nonempty Y›
    refine ⟨⟨fun y y' => ?_⟩, ⟨fun i j => ?_⟩⟩
    · -- some `(f, h)` carries `(i, y)` to `(i, y')`
      obtain ⟨⟨f, h⟩, e⟩ := tr.exists_smul_eq (pt i y) (pt i y')
      rw [imprimitive_rule] at e
      have e1 : h • i = i := congrArg Prod.fst e
      have e2 : f (h • i) • y = y' := congrArg Prod.snd e
      exact ⟨f i, by rwa [e1] at e2⟩
    · obtain ⟨⟨f, h⟩, e⟩ := tr.exists_smul_eq (pt i y₀) (pt j y₀)
      exact ⟨h, congrArg Prod.fst e⟩
  · rintro ⟨tK, tH⟩
    refine ⟨fun a b => ?_⟩
    obtain ⟨h, hh⟩ := tH.exists_smul_eq a.1 b.1
    obtain ⟨k, hk⟩ := tK.exists_smul_eq a.2 b.2
    exact ⟨⟨fun _ => k, h⟩, Prod.ext hh hk⟩
end PartA

section PartB
variable {G X : Type*} [Group G] [MulAction G X]

variable (G) in
/-- The group `H` of the permutations of the parts that are induced by `G`. -/
def onParts (P : Set (Set X)) : Subgroup (Perm P) where
  carrier := {τ | ∃ g : G, ∀ B : P, (τ B : Set X) = g • (B : Set X)}
  one_mem' := ⟨1, fun B => (one_smul G (B : Set X)).symm⟩
  mul_mem' := by
    rintro σ τ ⟨g, hg⟩ ⟨h, hh⟩
    exact ⟨g * h, fun B => by rw [Perm.mul_apply, hg, hh, mul_smul]⟩
  inv_mem' := by
    rintro σ ⟨g, hg⟩
    exact ⟨g⁻¹, fun B => by
      rw [eq_inv_smul_iff, ← hg]; exact congrArg Subtype.val (σ.apply_symm_apply B)⟩

variable (G) in
/-- The group `K` of the permutations of `Y` that are induced by the `g ∈ G` with `g Y = Y`. -/
def onPart (Y : Set X) : Subgroup (Perm Y) where
  carrier := {τ | ∃ g : G, g • Y = Y ∧ ∀ y : Y, (τ y : X) = g • (y : X)}
  one_mem' := ⟨1, one_smul G Y, fun y => (one_smul G (y : X)).symm⟩
  mul_mem' := by
    rintro σ τ ⟨g, hY, hg⟩ ⟨h, hY', hh⟩
    exact ⟨g * h, by rw [mul_smul, hY', hY], fun y => by rw [Perm.mul_apply, hg, hh, mul_smul]⟩
  inv_mem' := by
    rintro σ ⟨g, hY, hg⟩
    exact ⟨g⁻¹, by rw [inv_smul_eq_iff, hY], fun y => by
      rw [eq_inv_smul_iff, ← hg]; exact congrArg Subtype.val (σ.apply_symm_apply y)⟩

/-- The permutation of the parts induced by `g`. -/
def permParts {P : Set (Set X)} (inv : ∀ g : G, ∀ B ∈ P, g • B ∈ P) (g : G) : onParts G P :=
  ⟨⟨fun B => ⟨g • B.1, inv g _ B.2⟩, fun B => ⟨g⁻¹ • B.1, inv g⁻¹ _ B.2⟩,
    fun B => Subtype.ext (inv_smul_smul g B.1), fun B => Subtype.ext (smul_inv_smul g B.1)⟩,
    g, fun _ => rfl⟩

/-- The permutation of `Y` induced by `g` with `g Y = Y`. -/
def permPart {Y : Set X} (g : G) (h : g • Y = Y) : onPart G Y :=
  ⟨⟨fun y => ⟨g • y.1, h.subset (Set.smul_mem_smul_set y.2)⟩,
    fun y => ⟨g⁻¹ • y.1, (inv_smul_eq_iff.mpr h.symm).subset (Set.smul_mem_smul_set y.2)⟩,
    fun y => Subtype.ext (inv_smul_smul g y.1), fun y => Subtype.ext (smul_inv_smul g y.1)⟩,
    g, h, fun _ => rfl⟩

/-- An element of the wreath product of two groups of permutations is known from its action on
`I × Y`, if `Y` is not empty. -/
lemma faithful {I Y : Type*} [Nonempty Y] {K : Subgroup (Perm Y)} {H : Subgroup (Perm I)}
    {w w' : Wreath K H I} (h : ∀ a : Copies I Y, w • a = w' • a) : w = w' := by
  obtain ⟨y₀⟩ := ‹Nonempty Y›
  have r : w.right = w'.right := Subtype.ext (Equiv.ext fun i => congrArg Prod.fst (h (pt i y₀)))
  refine SemidirectProduct.ext (funext fun j => ?_) r
  refine Subtype.ext (Equiv.ext fun y => ?_)
  have e : w.left (w.right • w.right⁻¹ • j) • y = w'.left (w'.right • w.right⁻¹ • j) • y :=
    congrArg Prod.snd (h (pt (w.right⁻¹ • j) y))
  rw [← r, smul_inv_smul] at e
  exact e

variable [IsPretransitive G X] {P : Set (Set X)} (hP : Setoid.IsPartition P)
  (inv : ∀ g : G, ∀ B ∈ P, g • B ∈ P) {Y : Set X} (hY : Y ∈ P)
include hP inv hY

omit [IsPretransitive G X] inv hY in
/-- Two parts with a common point are equal. -/
lemma part_unique {B C : Set X} (hB : B ∈ P) (hC : C ∈ P) {x : X} (xB : x ∈ B) (xC : x ∈ C) :
    B = C := (hP.2 x).unique ⟨hB, xB⟩ ⟨hC, xC⟩

/-- Step 2. Some `t_i ∈ G` carries `Y` to the part `i`. -/
lemma exists_t (i : P) : ∃ t : G, t • Y = i := by
  obtain ⟨y, hy⟩ := Setoid.nonempty_of_mem_partition hP hY
  obtain ⟨x, hx⟩ := Setoid.nonempty_of_mem_partition hP i.2
  obtain ⟨t, rfl⟩ := exists_smul_eq G y x
  exact ⟨t, part_unique hP (inv t Y hY) i.2 (Set.smul_mem_smul_set hy) hx⟩

/-- Steps 2 and 3, part (b). -/
theorem partB : ∃ (β : Copies P Y ≃ X) (α : G →* Wreath (onPart G Y) (onParts G P) P),
    (∀ (g : G) (i : P) (y : Y), β (α g • pt i y) = g • β (pt i y)) ∧
    (∀ i : P, β '' part i = i) ∧ ∀ g : G, g ∈ α.ker ↔ ∀ x : X, g • x = x := by
  choose t ht using exists_t hP inv hY
  have : Nonempty Y := (Setoid.nonempty_of_mem_partition hP hY).to_subtype
  -- Step 2: `β (i, y) = t_i y` is a bijection
  let b : Copies P Y → X := fun a => t a.1 • (a.2 : X)
  have hb (a : Copies P Y) : b a ∈ (a.1 : Set X) := ht a.1 ▸ Set.smul_mem_smul_set a.2.2
  have onto (i : P) (x : X) (hx : x ∈ (i : Set X)) : ∃ y : Y, b (pt i y) = x := by
    rw [← ht i] at hx
    obtain ⟨y, hy, rfl⟩ := hx
    exact ⟨⟨y, hy⟩, rfl⟩
  have bij : Function.Bijective b := by
    constructor
    · rintro ⟨i, y⟩ ⟨j, z⟩ e
      have h1 := hb (i, y)
      rw [e] at h1
      obtain rfl : i = j := Subtype.ext (part_unique hP i.2 j.2 h1 (hb (j, z)))
      exact congrArg (Prod.mk i) (Subtype.ext (MulAction.injective (t i) e))
    · intro x
      obtain ⟨B, ⟨hB, hx⟩, -⟩ := hP.2 x
      obtain ⟨y, hy⟩ := onto ⟨B, hB⟩ x hx
      exact ⟨_, hy⟩
  let β : Copies P Y ≃ X := Equiv.ofBijective b bij
  -- Step 3: `t_j⁻¹ g t_i` carries `Y` to `Y`, where `i = g⁻¹ j`
  let h := permParts (G := G) inv
  have back (g : G) (j : P) : (t j)⁻¹ * g * t ((h g)⁻¹ • j) ∈ stabilizer G Y := by
    rw [mem_stabilizer_iff, mul_smul, mul_smul, ht]
    change (t j)⁻¹ • g • g⁻¹ • (j : Set X) = Y
    rw [smul_inv_smul, inv_smul_eq_iff, ht]
  let a : G → Wreath (onPart G Y) (onParts G P) P := fun g =>
    ⟨fun j => permPart _ (back g j), h g⟩
  have eqv (g : G) (c : Copies P Y) : b (a g • c) = g • b c := by
    obtain ⟨i, y⟩ := c
    change t (h g • i) • ((t (h g • i))⁻¹ * g * t ((h g)⁻¹ • h g • i)) • (y : X) = g • t i • (y : X)
    rw [inv_smul_smul, mul_smul, mul_smul, smul_inv_smul]
  -- `α(g)` is determined by the permutation of `X`, so `α` is a homomorphism
  have same {g g' : G} (e : ∀ x : X, g • x = g' • x) : a g = a g' :=
    faithful fun c => bij.1 (by rw [eqv, eqv, e])
  have mul (g g' : G) : a (g * g') = a g * a g' :=
    faithful fun c => bij.1 (by rw [eqv, mul_smul (a g), eqv, eqv, mul_smul])
  let α : G →* Wreath (onPart G Y) (onParts G P) P := MonoidHom.mk' a mul
  refine ⟨β, α, fun g i y => eqv g (pt i y), fun i => ?_, fun g => ?_⟩
  · ext x
    constructor
    · rintro ⟨c, rfl, rfl⟩
      exact hb c
    · intro hx
      obtain ⟨y, hy⟩ := onto i x hx
      exact ⟨pt i y, rfl, hy⟩
  · have a1 : a 1 = 1 := α.map_one
    constructor
    · intro hg x
      obtain ⟨c, rfl⟩ := bij.2 x
      rw [← eqv, show a g = 1 from hg, one_smul]
    · intro hg
      change a g = 1
      rw [← a1]
      exact same fun x => by rw [hg, one_smul]
end PartB

/-- The bound for groups of permutations. -/
theorem bound {X : Type*} [Finite X] (G : Subgroup (Perm X)) [IsPretransitive G X]
    {P : Set (Set X)} (hP : Setoid.IsPartition P) (inv : ∀ g : G, ∀ B ∈ P, g • B ∈ P) {r q : ℕ}
    (hr : P.ncard = r) (hq : ∀ B ∈ P, B.ncard = q) :
    Nat.card G ≤ q.factorial ^ r * r.factorial := by
  rcases isEmpty_or_nonempty X with hX | ⟨⟨x⟩⟩
  · exact Finite.card_le_one_iff_subsingleton.mpr inferInstance |>.trans
      (Nat.one_le_iff_ne_zero.mpr (by positivity))
  obtain ⟨Y, ⟨hY, -⟩, -⟩ := hP.2 x
  obtain ⟨-, α, -, -, ker⟩ := partB hP inv hY
  have inj : Function.Injective α := (injective_iff_map_eq_one α).mpr fun g hg =>
    Subtype.ext (Equiv.ext fun x => (ker g).mp hg x)
  have cK : Nat.card (onPart G Y) ≤ q.factorial := by
    refine (Subgroup.card_le_card_group _).trans (le_of_eq ?_)
    rw [Nat.card_perm, Nat.card_coe_set_eq, hq Y hY]
  have cH : Nat.card (onParts G P) ≤ r.factorial := by
    refine (Subgroup.card_le_card_group _).trans (le_of_eq ?_)
    rw [Nat.card_perm, Nat.card_coe_set_eq, hr]
  have : Finite (Wreath (onPart G Y) (onParts G P) P) :=
    Finite.of_equiv _ SemidirectProduct.equivProd.symm
  calc Nat.card G ≤ Nat.card (Wreath (onPart G Y) (onParts G P) P) :=
        Nat.card_le_card_of_injective α inj
    _ = Nat.card (onPart G Y) ^ r * Nat.card (onParts G P) := by
        rw [Nat.card_congr SemidirectProduct.equivProd, Nat.card_prod, Nat.card_fun,
          Nat.card_coe_set_eq P, hr]
    _ ≤ _ := Nat.mul_le_mul (Nat.pow_le_pow_left cK r) cH

/-- `grp.permutation-groups.wreath.proof`. Part (a), part (b), and the bound. -/
theorem wreath :
    (∀ (K H I Y : Type*) [Group K] [Group H] [MulAction H I] [MulAction K Y] [Nonempty I]
      [Nonempty Y], Setoid.IsPartition (Set.range (part : I → Set (Copies I Y))) ∧
      (∀ (w : Wreath K H I) (i : I), w • (part i : Set (Copies I Y)) = part (w.right • i)) ∧
      (IsPretransitive (Wreath K H I) (Copies I Y) ↔
        IsPretransitive K Y ∧ IsPretransitive H I)) ∧
    (∀ (G X : Type*) [Group G] [MulAction G X] [IsPretransitive G X] (P : Set (Set X)),
      Setoid.IsPartition P → (∀ g : G, ∀ B ∈ P, g • B ∈ P) → ∀ Y ∈ P,
      ∃ (β : Copies P Y ≃ X) (α : G →* Wreath (onPart G Y) (onParts G P) P),
        (∀ (g : G) (i : P) (y : Y), β (α g • pt i y) = g • β (pt i y)) ∧
        (∀ i : P, β '' part i = i) ∧ ∀ g : G, g ∈ α.ker ↔ ∀ x : X, g • x = x) ∧
    (∀ (X : Type*) [Finite X] (G : Subgroup (Perm X)) [IsPretransitive G X] (P : Set (Set X)),
      Setoid.IsPartition P → (∀ g : G, ∀ B ∈ P, g • B ∈ P) → ∀ r q : ℕ, P.ncard = r →
      (∀ B ∈ P, B.ncard = q) → Nat.card G ≤ q.factorial ^ r * r.factorial) :=
  ⟨fun _ _ _ _ _ _ _ _ _ _ => ⟨partition, smul_part, transitive_iff⟩,
    fun _ _ _ _ _ _ hP inv _ hY => partB hP inv hY,
    fun _ _ G _ _ hP inv _ _ hr hq => bound G hP inv hr hq⟩
end Arche.Lessons.PermutationGroups.Wreath
