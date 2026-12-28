import Mathlib.GroupTheory.GroupAction.Transitive
import Mathlib.Algebra.Group.End
import Mathlib.Tactic

/-!
# Relabellings of a group of permutations

The definition `grp.portrait.relabelling` and the theorem that decides which automorphisms of a
transitive group of permutations are visible on the points.
-/

namespace Arche.Lessons.Next.N11Portraits.Relabelling

open Equiv MulAction

variable {X : Type*} {G : Subgroup (Perm X)}

/-- `grp.portrait.relabelling` (a): a permutation `π` of the points with `π G π⁻¹ = G`. -/
def IsRelabelling (G : Subgroup (Perm X)) (π : Perm X) : Prop :=
  G.map (MulAut.conj π).toMonoidHom = G

lemma IsRelabelling.conj_mem {π : Perm X} (h : IsRelabelling G π) (g : G) :
    π * (g : Perm X) * π⁻¹ ∈ G := by
  have : π * (g : Perm X) * π⁻¹ ∈ G.map (MulAut.conj π).toMonoidHom := ⟨g, g.2, rfl⟩
  rwa [h] at this

/-- `grp.portrait.relabelling` (b): the automorphism `α_π(g) = π g π⁻¹` of `G`. -/
noncomputable def autOf (π : Perm X) (h : IsRelabelling G π) : MulAut G :=
  MulEquiv.ofBijective
    ({ toFun := fun g => ⟨π * (g : Perm X) * π⁻¹, h.conj_mem g⟩
       map_one' := by ext; simp
       map_mul' := fun a b => by ext; simp } : G →* G)
    ⟨fun a b hab => by
        have := congrArg (Subtype.val) hab
        simpa using this,
      fun b => by
        have hb : (b : Perm X) ∈ G.map (MulAut.conj π).toMonoidHom := by rw [h]; exact b.2
        obtain ⟨g, hg, e⟩ := hb
        exact ⟨⟨g, hg⟩, Subtype.ext e⟩⟩

@[simp] lemma autOf_coe (π : Perm X) (h : IsRelabelling G π) (g : G) :
    ((autOf π h g : G) : Perm X) = π * g * π⁻¹ := rfl

/-- `π` is a relabelling and it gives the automorphism `α`. -/
def Gives (π : Perm X) (α : MulAut G) : Prop := ∃ h : IsRelabelling G π, autOf π h = α

/-- `grp.portrait.relabelling` (c): `α` is visible on the points. -/
def Visible (α : MulAut G) : Prop := ∃ π : Perm X, Gives π α

/-- If `π h π⁻¹ = α(h)` for all `h`, then `π G π⁻¹ = α(G) = G`. -/
lemma gives_of_conj {π : Perm X} {α : MulAut G}
    (h : ∀ g : G, π * (g : Perm X) * π⁻¹ = (α g : Perm X)) : Gives π α := by
  have hr : IsRelabelling G π := by
    ext k
    constructor
    · rintro ⟨g, hg, rfl⟩
      have := h ⟨g, hg⟩
      change π * g * π⁻¹ ∈ G
      rw [this]
      exact (α ⟨g, hg⟩).2
    · intro hk
      obtain ⟨g, hg⟩ := α.surjective ⟨k, hk⟩
      exact ⟨g, g.2, (h g).trans (congrArg Subtype.val hg)⟩
  exact ⟨hr, MulEquiv.ext fun g => Subtype.ext (h g)⟩

/-- The formula in (c): `π(g(x)) = α(g)(π(x))` for all `g` and `x`. -/
lemma gives_iff {π : Perm X} {α : MulAut G} :
    Gives π α ↔ ∀ (g : G) (x : X), π ((g : Perm X) x) = (α g : Perm X) (π x) := by
  constructor
  · rintro ⟨h, rfl⟩ g x
    simp
  · intro h
    refine gives_of_conj fun g => ?_
    ext x
    have := h g (π⁻¹ x)
    simpa using this

lemma visible_iff {α : MulAut G} :
    Visible α ↔ ∃ π : Perm X, ∀ (g : G) (x : X), π ((g : Perm X) x) = (α g : Perm X) (π x) :=
  exists_congr fun _ => gives_iff

/-- Products of relabellings are relabellings, and they give the products of the automorphisms. -/
lemma Gives.mul {π τ : Perm X} {α β : MulAut G} (h : Gives π α) (k : Gives τ β) :
    Gives (π * τ) (α * β) := by
  rw [gives_iff] at *
  intro g x
  simp [h, k]

lemma Gives.inv {π : Perm X} {α : MulAut G} (h : Gives π α) : Gives π⁻¹ α⁻¹ := by
  rw [gives_iff] at *
  intro g x
  apply π.injective
  rw [h]
  simp

lemma gives_one : Gives (1 : Perm X) (1 : MulAut G) := by
  rw [gives_iff]; simp

/-- The visible automorphisms form a subgroup of `Aut(G)`. -/
def visibleSubgroup (G : Subgroup (Perm X)) : Subgroup (MulAut G) where
  carrier := {α | Visible α}
  mul_mem' := fun ⟨_, h⟩ ⟨_, k⟩ => ⟨_, h.mul k⟩
  one_mem' := ⟨1, gives_one⟩
  inv_mem' := fun ⟨_, h⟩ => ⟨_, h.inv⟩

/-- The subgroup `α(G_x)`. -/
abbrev image (α : MulAut G) (x : X) : Subgroup G := (stabilizer G x).map α.toMonoidHom

/-- Step 1. If `π` gives `α`, then `α(G_x) = G_{π(x)}`. -/
theorem step1 {π : Perm X} {α : MulAut G} (h : Gives π α) (x : X) :
    image α x = stabilizer G (π x) := by
  rw [gives_iff] at h
  -- `α(g)` fixes `π(x)` exactly if `g` fixes `x`
  have key : ∀ g : G, α g ∈ stabilizer G (π x) ↔ g ∈ stabilizer G x := fun g => by
    rw [mem_stabilizer_iff, mem_stabilizer_iff]
    change (α g : Perm X) (π x) = π x ↔ (g : Perm X) x = x
    rw [← h g x]
    exact π.injective.eq_iff
  ext k
  constructor
  · rintro ⟨g, hg, rfl⟩
    exact (key g).2 hg
  · intro hk
    -- `α` is onto
    obtain ⟨g, rfl⟩ := α.surjective k
    exact ⟨g, (key g).1 hk, rfl⟩

/-- Step 2. If `α(G_x) = G_y`, exactly one relabelling gives `α` and carries `x` to `y`. -/
theorem step2 [IsPretransitive G X] {α : MulAut G} {x y : X}
    (h : image α x = stabilizer G y) : ∃! π : Perm X, Gives π α ∧ π x = y := by
  -- every point has the form `g(x)`
  have onto : ∀ z : X, ∃ g : G, (g : Perm X) x = z := fun z => exists_smul_eq G x z
  have ontoY : ∀ z : X, ∃ g : G, (g : Perm X) y = z := fun z => exists_smul_eq G y z
  have mem : ∀ g : G, g ∈ stabilizer G x ↔ α g ∈ stabilizer G y := fun g => by
    rw [← h]
    constructor
    · exact fun hg => ⟨g, hg, rfl⟩
    · rintro ⟨k, hk, e⟩
      rwa [← α.injective e]
  -- the chain of equivalences
  have chain : ∀ g k : G, (g : Perm X) x = (k : Perm X) x ↔
      (α g : Perm X) y = (α k : Perm X) y := fun g k => by
    have move : ∀ (a b : G) (z : X), (a : Perm X) z = (b : Perm X) z ↔
        b⁻¹ * a ∈ stabilizer G z := fun a b z => by
      rw [mem_stabilizer_iff, mul_smul, inv_smul_eq_iff]; rfl
    rw [move, mem, map_mul, map_inv, ← move]
  choose c hc using onto
  -- the rule `g(x) ↦ α(g)(y)`
  let f : X → X := fun z => (α (c z) : Perm X) y
  have rule : ∀ g : G, f ((g : Perm X) x) = (α g : Perm X) y := fun g =>
    (chain _ _).1 (hc _)
  have bij : Function.Bijective f := by
    constructor
    · intro a b hab
      have := (chain (c a) (c b)).2 hab
      rwa [hc, hc] at this
    · intro z
      obtain ⟨k, hk⟩ := ontoY z
      obtain ⟨g, rfl⟩ := α.surjective k
      exact ⟨(g : Perm X) x, (rule g).trans hk⟩
  refine ⟨Equiv.ofBijective f bij, ⟨?_, ?_⟩, ?_⟩
  · -- `π(h(g(x))) = α(h)α(g)(y) = α(h)(π(g(x)))`
    rw [gives_iff]
    intro k z
    obtain ⟨g, rfl⟩ : ∃ g : G, (g : Perm X) x = z := ⟨c z, hc z⟩
    change f ((k : Perm X) ((g : Perm X) x)) = (α k : Perm X) (f ((g : Perm X) x))
    have := rule (k * g)
    rw [rule g]
    simpa using this
  · have := rule 1
    simpa using this
  · -- there is at most one
    rintro τ ⟨hτ, hx⟩
    rw [gives_iff] at hτ
    ext z
    obtain ⟨g, rfl⟩ : ∃ g : G, (g : Perm X) x = z := ⟨c z, hc z⟩
    change _ = f _
    rw [hτ, hx, rule]

/-- Step 4. For fixed `x` the map `π ↦ π(x)` is a bijection from the relabellings that give `α`
to the points `y` with `G_y = α(G_x)`. -/
theorem step4 [IsPretransitive G X] (α : MulAut G) (x : X) :
    Set.BijOn (fun π : Perm X => π x) {π | Gives π α} {y | stabilizer G y = image α x} := by
  refine ⟨fun π hπ => (step1 hπ x).symm, ?_, ?_⟩
  · intro π hπ τ hτ e
    exact (step2 (step1 hπ x)).unique ⟨hπ, rfl⟩ ⟨hτ, e.symm⟩
  · intro y hy
    obtain ⟨π, ⟨h, e⟩, -⟩ := step2 (α := α) (x := x) (y := y) (Eq.symm hy)
    exact ⟨π, h, e⟩

/-- **`grp.portrait.visible-automorphisms.proof`.** For a transitive group `G` of permutations of
a non-empty set, (a), (b) and (c) are equivalent, and `π ↦ π(x)` is a bijection from the
relabellings that give `α` to the points with stabiliser `α(G_x)`. -/
theorem visibleAutomorphisms [Nonempty X] [IsPretransitive G X] (α : MulAut G) :
    List.TFAE [Visible α,
      ∀ x : X, ∃ y : X, image α x = stabilizer G y,
      ∃ x : X, ∃ y : X, image α x = stabilizer G y] ∧
    ∀ x : X, Set.BijOn (fun π : Perm X => π x) {π | Gives π α}
      {y | stabilizer G y = image α x} := by
  refine ⟨?_, step4 α⟩
  -- Step 3
  tfae_have 1 → 2 := fun ⟨π, h⟩ x => ⟨π x, step1 h x⟩
  tfae_have 2 → 3 := fun h => ⟨Classical.arbitrary X, h _⟩
  tfae_have 3 → 1 := fun ⟨_, _, h⟩ =>
    let ⟨π, hπ, _⟩ := step2 h
    ⟨π, hπ.1⟩
  tfae_finish

/-- The equivalence of (a) and (b), for use in the examples. -/
theorem visible_iff_stabilisers [Nonempty X] [IsPretransitive G X] (α : MulAut G) :
    Visible α ↔ ∀ x : X, ∃ y : X, image α x = stabilizer G y := by
  have h := (visibleAutomorphisms α).1.out 1 2 rfl rfl
  exact h

/-- If all stabilisers are trivial, every automorphism carries stabilisers to stabilisers. -/
lemma image_of_trivial (h : ∀ x : X, stabilizer G x = ⊥) (α : MulAut G) (x y : X) :
    image α x = stabilizer G y := by
  rw [image, h x, h y, Subgroup.map_bot]

end Arche.Lessons.Next.N11Portraits.Relabelling

