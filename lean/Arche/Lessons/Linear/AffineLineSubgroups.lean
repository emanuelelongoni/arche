import Mathlib
import Arche.Lessons.Linear.AffineTwoTransitive

namespace Arche.Lessons.Linear.AffineLineSubgroups

open SemidirectProduct Multiplicative AffineTwoTransitive
noncomputable section

variable {p : ℕ} [Fact p.Prime]

/-- grp.linear.subgroups-of-affine-line-containing-translations. The scalar action as in Products.OrderPQ.unitAut. -/
def scalar (p : ℕ) : (ZMod p)ˣ →* MulAut (Multiplicative (ZMod p)) :=
  ((MulAutMultiplicative (ZMod p)).trans
    (ZMod.AddAutEquivUnits p).toMultiplicative).symm.toMonoidHom

/-- grp.linear.subgroups-of-affine-line-containing-translations. Coordinates are (constant, multiplier). -/
abbrev G (p : ℕ) := Multiplicative (ZMod p) ⋊[scalar p] (ZMod p)ˣ

/-- grp.linear.subgroups-of-affine-line-containing-translations. Finiteness from the coordinate pair. -/
local instance finiteG : Finite (G p) :=
  Finite.of_equiv _ (equivProd (φ := scalar p)).symm

/-- grp.linear.subgroups-of-affine-line-containing-translations. The multiplier λ. -/
abbrev mult : G p →* (ZMod p)ˣ := rightHom

/-- grp.linear.subgroups-of-affine-line-containing-translations. The translations. -/
abbrev T (p : ℕ) [Fact p.Prime] := (mult (p := p)).ker

/-- grp.linear.subgroups-of-affine-line-containing-translations. Translation by s. -/
abbrev tr (s : ZMod p) : G p := inl (ofAdd s)

/-- grp.linear.subgroups-of-affine-line-containing-translations. Full preimage. -/
abbrev liftU (U : Subgroup (ZMod p)ˣ) := U.comap mult

/-- grp.linear.subgroups-of-affine-line-containing-translations. Evaluation on the line. -/
def act (g : G p) (x : ZMod p) := (g.right : ZMod p) * x + g.left.toAdd

/-- grp.linear.subgroups-of-affine-line-containing-translations. Identification with the affine maps through zero
followed by translation in AffineTwoTransitive.throughZero_apply. -/
theorem affine_model (g : G p) :
    ∃ f ∈ affineGroup (⊤ : Subgroup (ZMod p ≃ₗ[ZMod p] ZMod p)), ∀ x, f x = act g x := by
  let h : ZMod p ≃ₗ[ZMod p] ZMod p := LinearEquiv.smulOfUnit g.right
  refine ⟨throughZero h 0 g.left.toAdd, throughZero_mem _ (Subgroup.mem_top h) _ _, fun x => ?_⟩
  rw [throughZero_apply, sub_zero]
  rfl

/-- grp.linear.subgroups-of-affine-line-containing-translations. Composition multiplies the multipliers
and sends the second constant k' to c k' + k. -/
theorem compose (g h : G p) (x : ZMod p) : act (g * h) x = act g (act h x) := by
  change ((g.right : ZMod p) * h.right) * x +
    (g.left.toAdd + (g.right : ZMod p) * h.left.toAdd) = _
  unfold act
  ring

/-- grp.linear.subgroups-of-affine-line-containing-translations. One translation per field element. -/
theorem cardT : Nat.card (T p) = p := by
  let e : T p ≃ ZMod p :=
    { toFun := fun g => g.val.left.toAdd
      invFun := fun s => ⟨tr s, rfl⟩
      left_inv := fun g => Subtype.ext (SemidirectProduct.ext rfl
        (show g.val.right = 1 from g.property).symm)
      right_inv := fun _ => rfl }
  exact (Nat.card_congr e).trans (Nat.card_zmod p)

/-- grp.linear.subgroups-of-affine-line-containing-translations.proof-read-off-the-multipliers
Step order-p-elements. Use pow_card_eq_one', exists_prime_orderOf_dvd_card
and Subgroup.card_dvd_of_le for the order bound, Cauchy and Lagrange. -/
theorem order_p_elements (K : Subgroup (G p)) : T p ≤ K ↔ p ∣ Nat.card K := by
  have generates (g : G p) (hg : orderOf g = p) : Subgroup.zpowers g = T p := by
    have hp : mult g ^ p = 1 := by
      have h := pow_orderOf_eq_one g
      rw [hg] at h
      rw [← map_pow, h, map_one]
    have hm : mult g ^ (p - 1) = 1 := by
      simpa only [Nat.card_eq_fintype_card, ZMod.card_units] using
        (pow_card_eq_one' (x := mult g))
    have hc : mult g = 1 := by
      have h := (Fact.out : p.Prime).pos
      calc
        mult g = mult g ^ (p - 1) * mult g := by rw [hm, one_mul]
        _ = 1 := by rw [← pow_succ, Nat.sub_add_cancel h, hp]
    let s := g.left.toAdd
    have ht : g = tr s := SemidirectProduct.ext rfl hc
    have hs : s ≠ 0 := by
      intro hz
      rw [ht, hz, show tr (0 : ZMod p) = 1 from rfl, orderOf_one] at hg
      exact (Fact.out : p.Prime).ne_one hg.symm
    refine le_antisymm (Subgroup.zpowers_le.mpr hc) ?_
    intro a ha
    let j := (a.left.toAdd / s).val
    have hj : (j : ZMod p) * s = a.left.toAdd := by
      unfold j
      rw [ZMod.natCast_zmod_val, div_mul_cancel₀ _ hs]
    have powers (i : ℕ) : g ^ i = tr ((i : ZMod p) * s) := by
      rw [ht]
      change (inl (ofAdd s) : G p) ^ i = _
      rw [← map_pow, ← ofAdd_nsmul, nsmul_eq_mul]
    have he : g ^ j = a := by
      rw [powers, hj]
      exact SemidirectProduct.ext rfl (show a.right = 1 from ha).symm
    exact he ▸ (Subgroup.zpowers g).pow_mem (Subgroup.mem_zpowers g) j
  constructor
  · intro h
    simpa only [cardT] using Subgroup.card_dvd_of_le h
  · intro h
    let _ := Fintype.ofFinite K
    rw [Nat.card_eq_fintype_card] at h
    obtain ⟨g, hg⟩ := exists_prime_orderOf_dvd_card p h
    rw [← generates g.val ((Subgroup.orderOf_coe g).trans hg)]
    exact Subgroup.zpowers_le.mpr g.property

/-- grp.linear.subgroups-of-affine-line-containing-translations.proof-read-off-the-multipliers
Step preimage. Correct the constant by left multiplication by t_(k-k'). -/
theorem preimage :
    (∀ K : Subgroup (G p), T p ≤ K → K = liftU (K.map mult)) ∧
    (∀ U : Subgroup (ZMod p)ˣ, T p ≤ liftU U ∧ (liftU U).map mult = U) := by
  constructor
  · intro K h
    refine le_antisymm (fun g hg => ⟨g, hg, rfl⟩) ?_
    intro g hg
    obtain ⟨a, ha, he⟩ := (show mult g ∈ K.map mult from hg)
    let s := g.left.toAdd - a.left.toAdd
    have eq : tr s * a = g := by
      apply SemidirectProduct.ext
      · rw [mul_left, tr, right_inl, map_one, MulAut.one_apply, left_inl]
        change ofAdd (s + a.left.toAdd) = _
        exact congrArg ofAdd (sub_add_cancel g.left.toAdd a.left.toAdd)
      · exact (one_mul a.right).trans he
    rw [← eq]
    exact K.mul_mem (h (show tr s ∈ T p from rfl)) ha
  · intro U
    constructor
    · intro g hg
      change mult g ∈ U
      rw [show mult g = 1 from hg]
      exact U.one_mem
    · exact le_antisymm (by rintro c ⟨g, hg, rfl⟩; exact hg)
        (fun c hc => ⟨inr c, hc, rfl⟩)

/-- grp.linear.subgroups-of-affine-line-containing-translations.proof-read-off-the-multipliers
Step transitive. Count the orbit of zero with MulAction.orbitProdStabilizerEquivGroup. -/
theorem transitive (K : Subgroup (G p)) :
    T p ≤ K ↔ ∀ x y : ZMod p, ∃ g ∈ K, act g x = y := by
  constructor
  · intro h x y
    refine ⟨tr (y - x), h (show tr (y - x) ∈ T p from rfl), ?_⟩
    change 1 * x + (y - x) = y
    rw [one_mul, add_sub_cancel]
  · intro h
    let _ : MulAction K (ZMod p) :=
      { smul := fun g x => act g.val x
        one_smul := fun x => by change 1 * x + 0 = x; simp
        mul_smul := fun g a x => compose g.val a.val x }
    have full : MulAction.orbit K (0 : ZMod p) = Set.univ := by
      apply Set.eq_univ_of_forall
      intro y
      obtain ⟨g, hg, hy⟩ := h 0 y
      exact MulAction.mem_orbit_iff.mpr ⟨⟨g, hg⟩, hy⟩
    have size := Nat.card_congr (MulAction.orbitProdStabilizerEquivGroup K (0 : ZMod p))
    rw [Nat.card_prod, full, Nat.card_congr (Equiv.Set.univ _), Nat.card_zmod] at size
    exact (order_p_elements K).mpr ⟨_, size.symm⟩

/-- grp.linear.subgroups-of-affine-line-containing-translations.proof-read-off-the-multipliers
Step correspondence. Recover U by taking multipliers and compute conjugation. -/
theorem correspondence :
    Function.Injective (liftU (p := p)) ∧
    (∀ U V : Subgroup (ZMod p)ˣ, liftU U ≤ liftU V ↔ U ≤ V) ∧
    (∀ U : Subgroup (ZMod p)ˣ, (liftU U).Normal) := by
  have inv := fun U => ((preimage (p := p)).2 U).2
  refine ⟨Function.LeftInverse.injective (g := fun K : Subgroup (G p) => K.map mult) inv, ?_, ?_⟩
  · intro U V
    constructor
    · intro h
      simpa only [inv] using Subgroup.map_mono (f := mult) h
    · exact fun h _ hg => h hg
  · intro U
    constructor
    intro f hf g
    change mult (g * f * g⁻¹) ∈ U
    rw [map_mul, map_mul, map_inv, mul_comm (mult g), mul_inv_cancel_right]
    exact hf

/-- grp.linear.subgroups-of-affine-line-containing-translations. The units satisfying c^d = 1. -/
abbrev rootsU (p d : ℕ) [Fact p.Prime] := (powMonoidHom d : (ZMod p)ˣ →* (ZMod p)ˣ).ker

/-- grp.linear.subgroups-of-affine-line-containing-translations. Pure multiplications f_(c,0). -/
abbrev M (U : Subgroup (ZMod p)ˣ) := U.map (inr : (ZMod p)ˣ →* G p)

/-- grp.linear.subgroups-of-affine-line-containing-translations. Internal semidirect product data.
Normality in the ambient group implies normality in every lift. -/
def Split (U : Subgroup (ZMod p)ˣ) (d : ℕ) : Prop :=
  Nat.card (T p) = p ∧ IsCyclic (T p) ∧ (T p).Normal ∧ T p ≤ liftU U ∧ M U ≤ liftU U ∧ IsCyclic (M U) ∧ Nat.card (M U) = d ∧
  (∀ g ∈ M U, g ∈ T p → g = 1) ∧
  (∀ g ∈ liftU U, ∃ t ∈ T p, ∃ m ∈ M U, t * m = g)

/-- grp.linear.subgroups-of-affine-line-containing-translations. Part 3, including existence and uniqueness
expressed as an iff for every candidate subgroup. -/
def Count (p : ℕ) [Fact p.Prime] : Prop :=
  (∀ U : Subgroup (ZMod p)ˣ, Nat.card (liftU U) = p * Nat.card U) ∧
  (∀ K : Subgroup (G p), p ∣ Nat.card K → ∃ d : ℕ, d ∣ p - 1 ∧ K = liftU (rootsU p d)) ∧
  ∀ d : ℕ, d ∣ p - 1 →
    (∀ U : Subgroup (ZMod p)ˣ, Nat.card U = d ↔ U = rootsU p d) ∧
    (∀ K : Subgroup (G p), Nat.card K = p * d ↔ K = liftU (rootsU p d)) ∧
    (∀ e : ℕ, e ∣ p - 1 → (liftU (rootsU p d) ≤ liftU (rootsU p e) ↔ d ∣ e)) ∧
    Split (rootsU p d) d

/-- grp.linear.subgroups-of-affine-line-containing-translations.proof-read-off-the-multipliers
Step count. Use ZMod.card_units and the cyclic units instance from
isCyclic_of_injective_ringHom, IsCyclic.card_powMonoidHom_ker and
IsCyclic.subgroup_eq_iff_card_eq. Subgroup.isCyclic gives the cyclic second factor. -/
theorem count : Count p := by
  have units : Nat.card (ZMod p)ˣ = p - 1 := by
    rw [Nat.card_eq_fintype_card, ZMod.card_units]
  have size (d : ℕ) (hd : d ∣ p - 1) : Nat.card (rootsU p d) = d := by
    rw [rootsU, IsCyclic.card_powMonoidHom_ker, units, Nat.gcd_eq_right hd]
  have unique (d : ℕ) (hd : d ∣ p - 1) (U : Subgroup (ZMod p)ˣ) :
      Nat.card U = d ↔ U = rootsU p d := by
    rw [IsCyclic.subgroup_eq_iff_card_eq, size d hd]
  have incl (d e : ℕ) (hd : d ∣ p - 1) (he : e ∣ p - 1) :
      rootsU p d ≤ rootsU p e ↔ d ∣ e := by
    constructor
    · intro h
      simpa only [size d hd, size e he] using Subgroup.card_dvd_of_le h
    · rintro ⟨i, rfl⟩ c hc
      change c ^ (d * i) = 1
      rw [pow_mul, show c ^ d = 1 from hc, one_pow]
  have card (U : Subgroup (ZMod p)ˣ) : Nat.card (liftU U) = p * Nat.card U := by
    let e : liftU U ≃ ZMod p × U :=
      { toFun := fun g => (g.val.left.toAdd, ⟨g.val.right, g.property⟩)
        invFun := fun z => ⟨⟨ofAdd z.1, z.2.val⟩, z.2.property⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    rw [Nat.card_congr e, Nat.card_prod, Nat.card_zmod]
  refine ⟨card, ?_, ?_⟩
  · intro K h
    let U := K.map mult
    have hd := U.card_subgroup_dvd_card
    rw [units] at hd
    refine ⟨Nat.card U, hd, (preimage.1 K ((order_p_elements K).mpr h)).trans ?_⟩
    exact congrArg liftU ((unique _ hd U).mp rfl)
  intro d hd
  refine ⟨unique d hd, ?_, ?_, ?_⟩
  · intro K
    constructor
    · intro h
      have hk := preimage.1 K ((order_p_elements K).mpr ⟨d,h⟩)
      have hu : Nat.card (K.map mult) = d := by
        apply Nat.eq_of_mul_eq_mul_left (Fact.out : p.Prime).pos
        exact (card _).symm.trans ((congrArg (fun L : Subgroup (G p) => Nat.card L) hk.symm).trans h)
      exact hk.trans (congrArg liftU ((unique d hd _).mp hu))
    · rintro rfl
      rw [card, size d hd]
  · intro e he
    exact (correspondence.2.1 _ _).trans (incl d e hd he)
  · let U := rootsU p d
    let iso : U ≃* M U := U.equivMapOfInjective _ inr_injective
    -- The known cyclic translation factor from grp.zoo.affine-group-of-fp,
    -- explicitly generated by t_1 as in order-p-elements.
    have cyclicT : IsCyclic (T p) := by
      apply (T p).isCyclic_iff_exists_zpowers_eq.mpr
      refine ⟨tr 1, le_antisymm (Subgroup.zpowers_le.mpr rfl) ?_⟩
      intro g hg
      let i := g.left.toAdd.val
      have eq : tr (1 : ZMod p) ^ i = g := by
        unfold tr
        rw [← map_pow, ← ofAdd_nsmul, nsmul_one, ZMod.natCast_zmod_val]
        exact SemidirectProduct.ext rfl (show g.right = 1 from hg).symm
      exact eq ▸ (Subgroup.zpowers (tr (1 : ZMod p))).pow_mem (Subgroup.mem_zpowers _) i
    refine ⟨cardT, cyclicT, inferInstance, (preimage.2 U).1, ?_, isCyclic_of_surjective iso iso.surjective,
      (Nat.card_congr iso.symm.toEquiv).trans (size d hd), ?_, ?_⟩
    · rintro _ ⟨c, hc, rfl⟩
      exact hc
    · rintro _ ⟨c, _, rfl⟩ ht
      exact SemidirectProduct.ext rfl (show c = 1 from ht)
    · intro g hg
      exact ⟨inl g.left, rfl, inr g.right, ⟨g.right, hg, rfl⟩, inl_left_mul_inr_right g⟩

/-- grp.linear.subgroups-of-affine-line-containing-translations. The three numbered conclusions. -/
def Classification (p : ℕ) [Fact p.Prime] : Prop :=
  (∀ K : Subgroup (G p),
    (T p ≤ K ↔ p ∣ Nat.card K) ∧
    (T p ≤ K ↔ ∀ x y : ZMod p, ∃ g ∈ K, act g x = y) ∧
    (T p ≤ K ↔ ∃ U, K = liftU U) ∧
    (T p ≤ K → K = liftU (K.map mult))) ∧
  Function.Injective (liftU (p := p)) ∧
  (∀ U : Subgroup (ZMod p)ˣ, (liftU U).map mult = U) ∧
  (∀ U V : Subgroup (ZMod p)ˣ, liftU U ≤ liftU V ↔ U ≤ V) ∧
  (∀ U : Subgroup (ZMod p)ˣ, (liftU U).Normal) ∧
  Count p

/-- grp.linear.subgroups-of-affine-line-containing-translations.proof-read-off-the-multipliers.
The five lemmas above carry the named steps in order. -/
theorem readOffTheMultipliers (p : ℕ) [Fact p.Prime] : Classification p := by
  -- order-p-elements
  have orders := order_p_elements (p := p)
  -- preimage
  obtain ⟨image, inverse⟩ := preimage (p := p)
  have lifts (K : Subgroup (G p)) : T p ≤ K ↔ ∃ U, K = liftU U := by
    refine ⟨fun h => ⟨_, image K h⟩, ?_⟩
    rintro ⟨U, rfl⟩
    exact (inverse U).1
  -- transitive
  have orbits := transitive (p := p)
  -- correspondence
  obtain ⟨inj, incl, normal⟩ := correspondence (p := p)
  -- count
  exact ⟨fun K => ⟨orders K, orbits K, lifts K, image K⟩, inj, fun U => (inverse U).2,
    incl, normal, count⟩

/-- grp.linear.subgroups-of-affine-line-containing-translations. Classification over every prime field. -/
theorem affineLineSubgroups (p : ℕ) [Fact p.Prime] : Classification p :=
  readOffTheMultipliers p

end
end Arche.Lessons.Linear.AffineLineSubgroups
