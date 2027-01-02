import Arche.Lessons.CertFour.PermSign.OrderOfSn

set_option autoImplicit false

/-! The group laws for bijections, the isomorphism given by a bijection of the points, and when the
symmetric group is abelian. -/

namespace Arche.Lessons.CertFour.PermSign.SymmetricGroup

open Equiv Equiv.Perm
open scoped Nat

universe u v

/-! ### `grp.permutations.symmetric-group-group-laws` -/

/-- The bijections of `X`, as a set of maps. -/
def Bij (X : Type u) : Set (X → X) := {f | Function.Bijective f}

/-- The composite of two bijections is undone on both sides by the composite of the inverses in the
other order. -/
lemma closed {X : Type u} {f g : X → X} (hf : f ∈ Bij X) (hg : g ∈ Bij X) : f ∘ g ∈ Bij X := by
  obtain ⟨f', lf, rf⟩ := Function.bijective_iff_has_inverse.mp hf
  obtain ⟨g', lg, rg⟩ := Function.bijective_iff_has_inverse.mp hg
  refine Function.bijective_iff_has_inverse.mpr ⟨g' ∘ f', fun x => ?_, fun x => ?_⟩
  · change g' (f' (f (g x))) = x
    rw [lf, lg]
  · change f (g (g' (f' x))) = x
    rw [rg, rf]

lemma inverse {X : Type u} {f : X → X} (hf : f ∈ Bij X) :
    ∃ f' ∈ Bij X, f' ∘ f = id ∧ f ∘ f' = id := by
  obtain ⟨f', l, r⟩ := Function.bijective_iff_has_inverse.mp hf
  exact ⟨f', Function.bijective_iff_has_inverse.mpr ⟨f, r, l⟩, funext l, funext r⟩

/-- Source: grp.permutations.symmetric-group.proof-check-the-axioms.
The bijections of any set form a group under composition; its identity is the identity map and its
inverses are the inverse maps. -/
theorem groupLaws (X : Type u) :
    ∃ G : Group (Bij X), (∀ f g : Bij X, (G.mul f g : X → X) = (f : X → X) ∘ g) ∧
      (G.one : X → X) = id ∧
      ∀ f : Bij X, (G.inv f : X → X) ∘ f = id ∧ (f : X → X) ∘ (G.inv f : X → X) = id := by
  choose! i hi l r using fun f (hf : f ∈ Bij X) => inverse hf
  let G : Group (Bij X) :=
    { mul := fun f g => ⟨(f : X → X) ∘ g, closed f.property g.property⟩
      one := ⟨id, Function.bijective_id⟩
      inv := fun f => ⟨i f, hi f f.property⟩
      mul_assoc := fun _ _ _ => Subtype.ext rfl
      one_mul := fun _ => Subtype.ext rfl
      mul_one := fun _ => Subtype.ext rfl
      inv_mul_cancel := fun f => Subtype.ext (l f f.property) }
  exact ⟨G, fun _ _ => rfl, rfl, fun f => ⟨l f f.property, r f f.property⟩⟩

/-! ### `grp.permutations.sym-depends-only-on-cardinality` -/

variable {X Y : Type*}

/-- `Φ_f(σ) = f σ f⁻¹`. -/
def Φ (f : X ≃ Y) : Perm X ≃* Perm Y where
  toFun σ := (f.symm.trans σ).trans f
  invFun ρ := (f.trans ρ).trans f.symm
  left_inv σ := by ext x; simp only [Equiv.trans_apply, Equiv.symm_apply_apply]
  right_inv ρ := by ext y; simp only [Equiv.trans_apply, Equiv.apply_symm_apply]
  map_mul' σ τ := by
    ext y; simp only [Equiv.trans_apply, Perm.mul_apply, Equiv.symm_apply_apply]

lemma Φ_apply (f : X ≃ Y) (σ : Perm X) (x : X) : Φ f σ (f x) = f (σ x) := by
  change f (σ (f.symm (f x))) = _
  rw [Equiv.symm_apply_apply]

/-- Source: grp.permutations.sym-depends-only-on-cardinality.proof-relabel. -/
theorem relabel :
    (∀ {X : Type u} {Y : Type v} (f : X ≃ Y), ∃ F : Perm X ≃* Perm Y,
      (∀ σ, (F σ : Y → Y) = f ∘ σ ∘ f.symm) ∧ ∀ σ x, F σ (f x) = f (σ x)) ∧
    (∀ {X : Type u} (n : ℕ), 1 ≤ n → Nat.card X = n →
      Nonempty (Perm X ≃* Perm (Fin n)) ∧ Nat.card (Perm X) = n !) ∧
    (∀ {X : Type u} [IsEmpty X], Nat.card (Perm X) = 1) := by
  refine ⟨fun f => ⟨Φ f, fun σ => rfl, Φ_apply f⟩, ?_, ?_⟩
  · intro X n hn card
    have : Finite X := Nat.finite_of_card_ne_zero (by omega)
    let e := Φ (Finite.equivFinOfCardEq card)
    exact ⟨⟨e⟩, (Nat.card_congr e.toEquiv).trans (OrderOfSn.byChoosingImages n hn)⟩
  · intro X _
    exact Nat.card_eq_one_iff_unique.mpr ⟨inferInstance, inferInstance⟩

/-! ### `grp.permutations.sn-nonabelian` -/

/-- Two transpositions sharing a point do not commute: compare the images of `x`. -/
lemma two_transpositions [DecidableEq X] {x y z : X} (xy : x ≠ y) (xz : x ≠ z) (yz : y ≠ z) :
    swap x y * swap x z ≠ swap x z * swap x y := by
  intro h
  have := DFunLike.congr_fun h x
  rw [Perm.mul_apply, Perm.mul_apply, swap_apply_left, swap_apply_left,
    swap_apply_of_ne_of_ne xz.symm yz.symm, swap_apply_of_ne_of_ne xy.symm yz] at this
  exact yz this.symm

/-- A group with at most two elements is abelian. -/
lemma comm_of_card_le_two {G : Type*} [Group G] [Finite G] (h : Nat.card G ≤ 2) (a b : G) :
    a * b = b * a := by
  by_cases ha : a = 1
  · rw [ha, one_mul, mul_one]
  by_cases hb : b = 1
  · rw [hb, one_mul, mul_one]
  by_cases ab : a = b
  · rw [ab]
  exfalso
  have : Fintype G := Fintype.ofFinite G
  classical
  have three : ({1, a, b} : Finset G).card = 3 := by
    rw [Finset.card_eq_three]
    exact ⟨1, a, b, Ne.symm ha, Ne.symm hb, ab, rfl⟩
  have := Finset.card_le_univ ({1, a, b} : Finset G)
  rw [three, ← Nat.card_eq_fintype_card] at this
  omega

/-- Source: grp.permutations.sn-nonabelian.proof-two-transpositions-sharing-a-point. -/
theorem abelianIffAtMostTwoPoints :
    (∀ X : Type u, (∀ σ τ : Perm X, σ * τ = τ * σ) ↔ (Finite X ∧ Nat.card X ≤ 2)) ∧
    (∀ n : ℕ, (∀ σ τ : Perm (Fin n), σ * τ = τ * σ) ↔ n ≤ 2) := by
  have general : ∀ X : Type u, (∀ σ τ : Perm X, σ * τ = τ * σ) ↔ (Finite X ∧ Nat.card X ≤ 2) := by
    intro X
    constructor
    · intro comm
      by_contra big
      classical
      have three : ∃ s : Finset X, s.card = 3 := by
        rcases finite_or_infinite X with fin | inf
        · have : Fintype X := Fintype.ofFinite X
          have : 3 ≤ (Finset.univ : Finset X).card := by
            rw [Finset.card_univ, ← Nat.card_eq_fintype_card]
            exact not_le.mp fun k => big ⟨fin, k⟩
          obtain ⟨s, -, hs⟩ := Finset.exists_subset_card_eq this
          exact ⟨s, hs⟩
        · exact Infinite.exists_subset_card_eq X 3
      obtain ⟨s, hs⟩ := three
      obtain ⟨x, y, z, xy, xz, yz, -⟩ := Finset.card_eq_three.mp hs
      exact two_transpositions xy xz yz (comm _ _)
    · rintro ⟨fin, card⟩
      apply comm_of_card_le_two
      rcases Nat.eq_zero_or_pos (Nat.card X) with h | h
      · have : IsEmpty X := (Nat.card_eq_zero.mp h).resolve_right fun k => k.not_finite fin
        rw [relabel.{_, 0}.2.2]; omega
      · rw [(relabel.{_, 0}.2.1 _ h rfl).2]
        exact (Nat.factorial_le card).trans le_rfl
  refine ⟨general, fun n => ?_⟩
  constructor
  · intro comm
    by_contra! big
    exact two_transpositions (X := Fin n) (x := ⟨0, by omega⟩) (y := ⟨1, by omega⟩)
      (z := ⟨2, by omega⟩) (by simp) (by simp) (by simp) (comm _ _)
  · intro small
    apply comm_of_card_le_two
    rcases Nat.eq_zero_or_pos n with rfl | h
    · rw [relabel.{_, 0}.2.2]; omega
    · rw [OrderOfSn.byChoosingImages n h]
      exact (Nat.factorial_le small).trans le_rfl

end Arche.Lessons.CertFour.PermSign.SymmetricGroup
