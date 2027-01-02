import Arche.Lessons.Nilpotent.FrattiniOfNormalSubgroups
import Arche.Lessons.Nilpotent.FrattiniSubgroup
import Mathlib.Algebra.Group.Subgroup.Finite
import Mathlib.Tactic

/-! The Frattini subgroup of a direct product of finite groups, with two proofs of the inclusion
`Φ(G) × Φ(H) ≤ Φ(G × H)`. In Lean `Φ(G) × Φ(H)` is `(frattini G).prod (frattini H)`. -/

set_option autoImplicit false

namespace Arche.Lessons.Nilpotent.FrattiniOfProduct

open Subgroup FrattiniSubgroup FrattiniOfNormalSubgroups

section TwoFactors

variable {G H : Type*} [Group G] [Group H]

/-- `M × H` is maximal in `G × H` if `M` is maximal in `G`. -/
theorem isCoatom_prod_top {M : Subgroup G} (hM : IsCoatom M) :
    IsCoatom (M.prod (⊤ : Subgroup H)) := by
  refine ⟨fun h => hM.1 (eq_top_iff.2 fun g _ => ?_), fun L hL => ?_⟩
  · exact (mem_prod.1 (h ▸ mem_top (g, (1 : H)))).1
  · -- `L` contains `1 × H`, so `L = p(L) × H`
    have shape (g : G) (h : H) : (g, h) ∈ L ↔ g ∈ L.map (MonoidHom.fst G H) := by
      refine ⟨fun hg => ⟨(g, h), hg, rfl⟩, ?_⟩
      rintro ⟨⟨g', h'⟩, hg, rfl⟩
      have : ((1 : G), h'⁻¹ * h) ∈ L := hL.le (mem_prod.2 ⟨M.one_mem, mem_top _⟩)
      simpa using L.mul_mem hg this
    have lt : M < L.map (MonoidHom.fst G H) := by
      refine lt_of_le_of_ne (fun m hm => (shape m 1).1 (hL.le (mem_prod.2 ⟨hm, mem_top _⟩))) ?_
      intro e
      refine hL.not_ge fun x hx => mem_prod.2 ⟨?_, mem_top _⟩
      rw [e]
      exact (shape x.1 x.2).1 hx
    refine eq_top_iff.2 fun x _ => (shape x.1 x.2).2 ?_
    rw [hM.2 _ lt]
    exact mem_top _

/-- An isomorphism carries the Frattini subgroup into the Frattini subgroup. -/
theorem equiv_mem_frattini (e : G ≃* H) {x : G} (hx : x ∈ frattini G) : e x ∈ frattini H :=
  frattini_le_comap_frattini_of_surjective (φ := e.toMonoidHom) e.surjective hx

/-- `Φ(G × H) ≤ Φ(G) × H`. -/
theorem fst_mem_frattini {x : G × H} (hx : x ∈ frattini (G × H)) : x.1 ∈ frattini G :=
  mem_frattini.2 fun _ hM => (mem_prod.1 (mem_frattini.1 hx _ (isCoatom_prod_top hM))).1

/-- `Φ(G × H) ≤ Φ(G) × Φ(H)` for all groups. -/
theorem frattini_prod_le : frattini (G × H) ≤ (frattini G).prod (frattini H) :=
  fun _ hx => mem_prod.2 ⟨fst_mem_frattini hx,
    fst_mem_frattini (equiv_mem_frattini (MulEquiv.prodComm (M := G) (N := H)) hx)⟩

/-- `Φ(G) × 1 ≤ Φ(G × H)` through the normal subgroup `G × 1`. -/
theorem inl_mem_frattini [Finite G] [Finite H] {f : G} (hf : f ∈ frattini G) :
    (f, (1 : H)) ∈ frattini (G × H) := by
  let N : Subgroup (G × H) := (MonoidHom.inl G H).range
  have normal : N.Normal := by
    refine ⟨?_⟩
    rintro _ ⟨a, rfl⟩ g
    exact ⟨g.1 * a * g.1⁻¹, by ext <;> simp⟩
  -- `g ↦ (g, 1)` is an isomorphism from `G` onto `G × 1`
  have inj : Function.Injective (MonoidHom.inl G H) := fun a b h => congrArg Prod.fst h
  have := equiv_mem_frattini (MonoidHom.ofInjective inj) hf
  exact frattini_normal_le N (mem_map_of_mem N.subtype this)

theorem prod_le_frattini (left : ∀ f ∈ frattini G, (f, (1 : H)) ∈ frattini (G × H))
    (right : ∀ f ∈ frattini H, ((1 : G), f) ∈ frattini (G × H)) :
    (frattini G).prod (frattini H) ≤ frattini (G × H) := by
  rintro ⟨f, f'⟩ h
  obtain ⟨hf, hf'⟩ := mem_prod.1 h
  simpa using mul_mem (left f hf) (right f' hf')

theorem swap_mem {x : G × H} (hx : x.swap ∈ frattini (H × G)) : x ∈ frattini (G × H) :=
  equiv_mem_frattini (MulEquiv.prodComm (M := H) (N := G)) hx

/-- `Φ(G × H) = Φ(G) × Φ(H)` for finite groups. -/
theorem frattini_prod [Finite G] [Finite H] :
    frattini (G × H) = (frattini G).prod (frattini H) :=
  le_antisymm frattini_prod_le
    (prod_le_frattini (fun _ => inl_mem_frattini) fun _ hf => swap_mem (inl_mem_frattini hf))

/-- `Φ(G) × 1` lies in `Φ(G × H)`, because it has no proper supplement. -/
theorem inl_mem_frattini' [Finite G] [Finite H] {f : G} (hf : f ∈ frattini G) :
    (f, (1 : H)) ∈ frattini (G × H) := by
  have normal : ((frattini G).prod (⊥ : Subgroup H)).Normal := inferInstance
  refine le_frattini_of_no_supplement normal (fun L hL => ?_) (mem_prod.2 ⟨hf, mem_bot.2 rfl⟩)
  -- the part of `L` inside `G × 1` supplements `Φ(G)`
  have supplement : Supplements (frattini G) (L.comap (MonoidHom.inl G H)) := by
    intro g
    obtain ⟨⟨f, u⟩, hfu, ⟨l₁, l₂⟩, hl, e⟩ := hL (g, 1)
    obtain ⟨hf, hu⟩ := mem_prod.1 hfu
    obtain rfl : u = 1 := mem_bot.1 hu
    obtain ⟨e₁, e₂⟩ := Prod.mk.inj e
    obtain rfl : l₂ = 1 := by simpa using e₂
    exact ⟨f, hf, l₁, hl, e₁⟩
  have full := eq_top_of_supplements properInMaximal_of_isCoatomic supplement
  -- so `L` contains `G × 1`, hence `Φ(G) × 1`, hence everything
  refine eq_top_iff.2 fun x _ => ?_
  obtain ⟨k, hk, l, hl, rfl⟩ := hL x
  refine L.mul_mem ?_ hl
  have : k.1 ∈ L.comap (MonoidHom.inl G H) := full ▸ mem_top _
  have e : k = (k.1, 1) := Prod.ext rfl (mem_bot.1 (mem_prod.1 hk).2)
  rw [e]
  exact this

end TwoFactors

/-- Several finite factors, by induction on their number. -/
theorem mem_frattini_pi (k : ℕ) (K : Fin k → Type*) [∀ i, Group (K i)] [∀ i, Finite (K i)]
    (x : ∀ i, K i) : x ∈ frattini (∀ i, K i) ↔ ∀ i, x i ∈ frattini (K i) := by
  induction k with
  | zero =>
    refine ⟨fun _ i => i.elim0, fun _ => ?_⟩
    rw [Subsingleton.elim x 1]
    exact one_mem _
  | succ k ih =>
    let e : (∀ i, K i) ≃* K 0 × ∀ i : Fin k, K i.succ :=
      { toFun := fun x => (x 0, fun i => x i.succ)
        invFun := fun y => Fin.cons y.1 y.2
        left_inv := fun x => Fin.cons_self_tail x
        right_inv := fun y => by simp
        map_mul' := fun _ _ => rfl }
    have : x ∈ frattini (∀ i, K i) ↔ e x ∈ frattini (K 0 × ∀ i : Fin k, K i.succ) :=
      ⟨equiv_mem_frattini e, fun h => by simpa using equiv_mem_frattini e.symm h⟩
    rw [this, frattini_prod, mem_prod, ih (fun i => K i.succ), Fin.forall_fin_succ]
    rfl

/-- grp.nilpotent.frattini-of-product.proof-two-inclusions.
`Φ(G × H) ≤ Φ(G) × Φ(H)` for all groups, equality for finite groups, and the same equality for any
finite number of finite factors. -/
theorem twoInclusions :
    (∀ (G H : Type*) [Group G] [Group H],
      frattini (G × H) ≤ (frattini G).prod (frattini H)) ∧
    (∀ (G H : Type*) [Group G] [Group H] [Finite G] [Finite H],
      frattini (G × H) = (frattini G).prod (frattini H)) ∧
    ∀ (k : ℕ) (K : Fin k → Type*) [∀ i, Group (K i)] [∀ i, Finite (K i)],
      frattini (∀ i, K i) = Subgroup.pi Set.univ fun i => frattini (K i) :=
  ⟨fun _ _ _ _ => frattini_prod_le, fun _ _ _ _ _ _ => frattini_prod, fun k K _ _ => by
    ext x
    simpa [Subgroup.mem_pi] using mem_frattini_pi k K x⟩

/-- grp.nilpotent.frattini-of-product.proof-no-proper-supplement-in-the-product.
`Φ(G) × Φ(H) ≤ Φ(G × H)` for finite groups, through supplements of `Φ(G) × 1`. -/
theorem noProperSupplementInTheProduct (G H : Type*) [Group G] [Group H] [Finite G] [Finite H] :
    (frattini G).prod (frattini H) ≤ frattini (G × H) :=
  prod_le_frattini (fun _ => inl_mem_frattini') fun _ hf => swap_mem (inl_mem_frattini' hf)

end Arche.Lessons.Nilpotent.FrattiniOfProduct
