import Arche.Developments.BurnsideCountingOrbits.Claim1
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Group.TypeTags.Finite
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.NormNum

set_option autoImplicit false

namespace Arche.Drills.Items.CountingOrbits

open MulAction Arche.Developments.BurnsideCountingOrbits

/-!
Certificates for the drills of `library/drills/dev.grp.actions.burnside.counting-orbits.yaml`.

`fixedBy X g` is the set of the points that `g` leaves alone, `stabilizer G x` is the group of the
elements that leave `x` alone, and `Nat.card (orbitRel.Quotient G X)` is the number of orbits.
-/

/-! ### General facts -/

section General

variable {G X : Type*} [Group G] [MulAction G X]

/-- The size of the orbit of `x` times the number of elements that leave `x` alone is the order. -/
theorem orbit_mul_stabilizer [Finite G] (x : X) :
    Nat.card (orbit G x) * Nat.card (stabilizer G x) = Nat.card G := by
  rw [Nat.card_congr (orbitEquivQuotientStabilizer G x), mul_comm]
  exact (stabilizer G x).card_mul_index

/-- The numbers `|G_y|` for the points `y` of one orbit add up to the order of the group. -/
theorem sum_orbit [Finite G] (x : X) [Fintype (orbit G x)] :
    ∑ y : orbit G x, Nat.card (stabilizer G (y : X)) = Nat.card G := by
  have hpos : 0 < Nat.card (orbit G x) := by
    have : Nonempty (orbit G x) := ⟨⟨x, mem_orbit_self x⟩⟩
    exact Nat.card_pos
  have same (y : orbit G x) :
      Nat.card (stabilizer G (y : X)) = Nat.card (stabilizer G x) := by
    have h := orbit_mul_stabilizer (G := G) (y : X)
    rw [orbit_eq_iff.mpr y.property, ← orbit_mul_stabilizer (G := G) x] at h
    exact Nat.eq_of_mul_eq_mul_left hpos h
  rw [Finset.sum_congr rfl fun y _ => same y, Finset.sum_const, Finset.card_univ, smul_eq_mul,
    ← Nat.card_eq_fintype_card, orbit_mul_stabilizer]

/-- With `N` orbits the numbers `|G_x|` for all points add up to `N * |G|`. -/
theorem sum_all [Finite G] [Fintype X] :
    ∑ x : X, Nat.card (stabilizer G x) = Nat.card (orbitRel.Quotient G X) * Nat.card G := by
  have := Fintype.ofFinite G
  rw [← Arche.OrbitCounting.columns G X, Claim1.marks]

/-- For a finite set with decidable equality the points left alone can be counted in a list. -/
theorem card_fixedBy [Fintype X] [DecidableEq X] (g : G) :
    Nat.card (fixedBy X g) = (Finset.univ.filter fun x : X => g • x = x).card := by
  rw [Nat.card_eq_fintype_card]
  exact Fintype.card_subtype _

/-- The points of an orbit can be counted in a list. -/
theorem card_orbit [Fintype G] [DecidableEq X] (x : X) :
    Nat.card (orbit G x) = (Finset.univ.image fun g : G => g • x).card := by
  rw [show orbit G x = ↑(Finset.univ.image fun g : G => g • x) by ext y; simp [mem_orbit_iff],
    Nat.card_coe_set_eq, Set.ncard_coe_finset]

/-- The number of orbits, from the list of the points left alone. -/
theorem card_orbits [Fintype G] [Fintype X] [DecidableEq X] {N : ℕ}
    (h : ∑ g : G, (Finset.univ.filter fun x : X => g • x = x).card = N * Fintype.card G) :
    Nat.card (orbitRel.Quotient G X) = N := by
  have e := Claim1.orbits_mul_card G X
  rw [Finset.sum_congr rfl fun g _ => card_fixedBy g, h, Nat.card_eq_fintype_card (α := G)] at e
  exact Nat.eq_of_mul_eq_mul_right Fintype.card_pos e

end General

/-! ### A column and an orbit -/

/-- Thirteen points in five pieces, with `4`, `6`, `1`, `1` and `1` points. -/
abbrev FivePieces := ZMod 4 ⊕ ZMod 6 ⊕ Fin 3

/-- The residues modulo `12` move the first piece modulo `4` and the second modulo `6` and leave the
last three points alone. -/
instance : MulAction (Multiplicative (ZMod 12)) FivePieces where
  smul g x := match x with
    | .inl a => .inl (ZMod.castHom (by decide : 4 ∣ 12) (ZMod 4) g.toAdd + a)
    | .inr (.inl a) => .inr (.inl (ZMod.castHom (by decide : 6 ∣ 12) (ZMod 6) g.toAdd + a))
    | .inr (.inr a) => .inr (.inr a)
  one_smul x := by
    rcases x with a | a | a
    · exact congrArg Sum.inl ((congrArg (· + a) (map_zero _)).trans (zero_add a))
    · exact congrArg (fun a => Sum.inr (Sum.inl a))
        ((congrArg (· + a) (map_zero _)).trans (zero_add a))
    · rfl
  mul_smul g h x := by
    rcases x with a | a | a
    · exact congrArg Sum.inl ((congrArg (· + a) (map_add _ _ _)).trans (add_assoc _ _ a))
    · exact congrArg (fun a => Sum.inr (Sum.inl a))
        ((congrArg (· + a) (map_add _ _ _)).trans (add_assoc _ _ a))
    · rfl

/-- Drill `dev.grp.actions.burnside.counting-orbits/weigh-an-orbit`. A group with `12` elements acts
on a finite set. In an orbit with `4` points `|G_y|` is `3` for every point, and the sum is `12`. In an
orbit with `6` points it is `2`, and the sum is `12`. For an orbit of any size `|G_x|` is `12` divided
by the size, and the sum is `12`. With `5` orbits the sum over the whole set is `60`. The last part says
that there is such an action, with `5` orbits, one with `4` points and one with `6`. -/
theorem weigh_an_orbit :
    (∀ (G X : Type*) [Group G] [MulAction G X] [Fintype X], Nat.card G = 12 →
      (∀ x : X, Nat.card (orbit G x) = 4 → (∀ y ∈ orbit G x, Nat.card (stabilizer G y) = 3) ∧
        ∀ [Fintype (orbit G x)], ∑ y : orbit G x, Nat.card (stabilizer G (y : X)) = 12) ∧
      (∀ x : X, Nat.card (orbit G x) = 6 → (∀ y ∈ orbit G x, Nat.card (stabilizer G y) = 2) ∧
        ∀ [Fintype (orbit G x)], ∑ y : orbit G x, Nat.card (stabilizer G (y : X)) = 12) ∧
      (∀ x : X, Nat.card (stabilizer G x) = 12 / Nat.card (orbit G x) ∧
        ∀ [Fintype (orbit G x)], ∑ y : orbit G x, Nat.card (stabilizer G (y : X)) = 12) ∧
      (Nat.card (orbitRel.Quotient G X) = 5 → ∑ x : X, Nat.card (stabilizer G x) = 60)) ∧
    ∃ (G X : Type) (_ : Group G) (_ : MulAction G X), Finite X ∧ Nat.card G = 12 ∧
      Nat.card (orbitRel.Quotient G X) = 5 ∧ (∃ x : X, Nat.card (orbit G x) = 4) ∧
      ∃ x : X, Nat.card (orbit G x) = 6 := by
  constructor
  · intro G X _ _ _ hG
    have : Finite G := Nat.finite_of_card_ne_zero (by omega)
    have key (x : X) := orbit_mul_stabilizer (G := G) x
    have sum (x : X) [Fintype (orbit G x)] :
        ∑ y : orbit G x, Nat.card (stabilizer G (y : X)) = 12 := (sum_orbit x).trans hG
    refine ⟨fun x hx => ⟨fun y hy => ?_, sum x⟩, fun x hx => ⟨fun y hy => ?_, sum x⟩,
      fun x => ⟨?_, sum x⟩, fun h => ?_⟩
    · have := key y
      rw [orbit_eq_iff.mpr hy, hx, hG] at this
      omega
    · have := key y
      rw [orbit_eq_iff.mpr hy, hx, hG] at this
      omega
    · have hpos : 0 < Nat.card (orbit G x) := by
        have : Nonempty (orbit G x) := ⟨⟨x, mem_orbit_self x⟩⟩
        exact Nat.card_pos
      rw [← hG, ← key x, Nat.mul_div_cancel_left _ hpos]
    · rw [sum_all, h, hG]
  · refine ⟨Multiplicative (ZMod 12), FivePieces, inferInstance, inferInstance, inferInstance,
      Nat.card_zmod 12, card_orbits (by decide), ⟨.inl 0, ?_⟩, ⟨.inr (.inl 0), ?_⟩⟩
    · rw [card_orbit]; decide
    · rw [card_orbit]; decide

/-! ### Check the numbers -/

/-- A colouring of the corners `0, 1, 2, 3` of a square, numbered in order around it, in two
colours. -/
abbrev Colouring := ZMod 4 → Bool

/-- The turn through `k` quarter turns moves the colour at corner `i` to corner `i + k`. -/
instance : MulAction (Multiplicative (ZMod 4)) Colouring where
  smul g c := fun i => c (i - g.toAdd)
  one_smul c := funext fun i => congrArg c (sub_zero i)
  mul_smul g h c := funext fun i => congrArg c (sub_add_eq_sub_sub i g.toAdd h.toAdd)

/-- Two points that every element of a group with two elements leaves alone. -/
abbrev TwoPoints := Fin 2

/-- The action that moves nothing. -/
instance : MulAction (Multiplicative (ZMod 2)) TwoPoints where
  smul _ x := x
  one_smul _ := rfl
  mul_smul _ _ _ := rfl

/-- "The number of orbits is `|X| / |G|`", as an equation of rational numbers. -/
def DivideAtOnce (G X : Type*) [Group G] [MulAction G X] : Prop :=
  (Nat.card (orbitRel.Quotient G X) : ℚ) = Nat.card X / Nat.card G

section Divide

variable {G X : Type*} [Group G] [MulAction G X] [Finite G] [Finite X]

omit [Finite X] in
/-- Without the quotient. -/
theorem divide_iff_mul :
    DivideAtOnce G X ↔ Nat.card (orbitRel.Quotient G X) * Nat.card G = Nat.card X := by
  rw [DivideAtOnce, eq_div_iff (Nat.cast_ne_zero.mpr Nat.card_pos.ne')]
  exact_mod_cast Iff.rfl

/-- Option 0: only the identity leaves any point alone. -/
theorem divide_iff_identity :
    DivideAtOnce G X ↔ ∀ g : G, (∃ x : X, g • x = x) → g = 1 := by
  rw [divide_iff_mul]
  constructor
  · intro h g hx
    by_contra hg
    exact (Claim1.other_fixes G X ⟨g, hg, hx⟩).ne' h
  · intro h
    exact Claim1.no_other_fixes G X fun g hg x hx => hg (h g ⟨x, hx⟩)

/-- Option 2: every point has the stabiliser `{e}`. -/
theorem divide_iff_stabilizer : DivideAtOnce G X ↔ ∀ x : X, stabilizer G x = ⊥ := by
  rw [divide_iff_identity]
  constructor
  · intro h x
    exact (Subgroup.eq_bot_iff_forall _).mpr fun g hg => h g ⟨x, hg⟩
  · rintro h g ⟨x, hx⟩
    exact (Subgroup.eq_bot_iff_forall _).mp (h x) g hx

/-- Option 3: every orbit has `|G|` points. -/
theorem divide_iff_orbit : DivideAtOnce G X ↔ ∀ x : X, Nat.card (orbit G x) = Nat.card G := by
  rw [divide_iff_stabilizer]
  refine forall_congr' fun x => ?_
  have h := orbit_mul_stabilizer (G := G) x
  rw [← Subgroup.card_eq_one]
  constructor
  · intro h1
    rw [h1, mul_one] at h
    exact h
  · intro h1
    rw [h1] at h
    exact Nat.eq_of_mul_eq_mul_left (Nat.card_pos (α := G)) (h.trans (mul_one _).symm)

end Divide

/-- The four turns of a square have `6` orbits on the `16` colourings of its corners. -/
theorem square :
    Nat.card (Multiplicative (ZMod 4)) = 4 ∧ Nat.card Colouring = 16 ∧
      Nat.card (orbitRel.Quotient (Multiplicative (ZMod 4)) Colouring) = 6 :=
  ⟨Nat.card_zmod 4, by rw [Nat.card_eq_fintype_card]; decide, card_orbits (by decide)⟩

/-- A group with two elements that moves neither of two points has two orbits with one point. -/
theorem two_points :
    Nat.card (Multiplicative (ZMod 2)) = 2 ∧ Nat.card TwoPoints = 2 ∧
      Nat.card (orbitRel.Quotient (Multiplicative (ZMod 2)) TwoPoints) = 2 ∧
      ∀ x : TwoPoints, Nat.card (orbit (Multiplicative (ZMod 2)) x) = 1 :=
  ⟨Nat.card_zmod 2, Nat.card_fin 2, card_orbits (by decide), fun x => by
    rw [card_orbit]; revert x; decide⟩

/-- Drill `dev.grp.actions.burnside.counting-orbits/exactly-when-to-divide`, for every finite group and
every finite set, also the empty one.
Options 0, 2 and 3 are each necessary and sufficient for the number of orbits to be `|X| / |G|`.
Option 1, `|G|` divides `|X|`, is necessary and not sufficient: the four turns of a square act on `16`
colourings with `6` orbits. Option 4, all orbits have the same size, is necessary and not sufficient: a
group with two elements that leaves both of two points alone has two orbits with one point, and
`2 / 2 = 1`.
The second part is the reason given: the number of orbits is the average of the numbers of points left
alone, and the identity leaves all points alone. -/
theorem exactly_when_to_divide :
    (∀ (G X : Type*) [Group G] [MulAction G X] [Finite G] [Finite X],
      ((∀ g : G, (∃ x : X, g • x = x) → g = 1) ↔ DivideAtOnce G X) ∧
      (DivideAtOnce G X → Nat.card G ∣ Nat.card X) ∧
      ((∀ x : X, stabilizer G x = ⊥) ↔ DivideAtOnce G X) ∧
      ((∀ x : X, Nat.card (orbit G x) = Nat.card G) ↔ DivideAtOnce G X) ∧
      (DivideAtOnce G X → ∀ x y : X, Nat.card (orbit G x) = Nat.card (orbit G y))) ∧
    (∀ (G X : Type*) [Group G] [MulAction G X] [Fintype G] [Fintype X],
      (Nat.card (orbitRel.Quotient G X) : ℚ) =
        (1 / (Nat.card G : ℚ)) * ∑ g : G, (Nat.card (fixedBy X g) : ℚ) ∧
      Nat.card (fixedBy X (1 : G)) = Nat.card X) ∧
    (¬ ∀ (G X : Type) [Group G] [MulAction G X] [Finite G] [Finite X],
      Nat.card G ∣ Nat.card X → DivideAtOnce G X) ∧
    (¬ ∀ (G X : Type) [Group G] [MulAction G X] [Finite G] [Finite X],
      (∀ x y : X, Nat.card (orbit G x) = Nat.card (orbit G y)) → DivideAtOnce G X) ∧
    (Nat.card (Multiplicative (ZMod 4)) = 4 ∧ Nat.card Colouring = 16 ∧
      Nat.card (orbitRel.Quotient (Multiplicative (ZMod 4)) Colouring) = 6) ∧
    (Nat.card (Multiplicative (ZMod 2)) = 2 ∧ Nat.card TwoPoints = 2 ∧
      Nat.card (orbitRel.Quotient (Multiplicative (ZMod 2)) TwoPoints) = 2 ∧
      ∀ x : TwoPoints, Nat.card (orbit (Multiplicative (ZMod 2)) x) = 1) := by
  refine ⟨fun G X _ _ _ _ => ⟨divide_iff_identity.symm, fun h => ?_, divide_iff_stabilizer.symm,
    divide_iff_orbit.symm, fun h x y => ?_⟩, fun G X _ _ _ _ =>
    ⟨Arche.OrbitCounting.countFirst G X, Claim1.term_one G X⟩, fun h => ?_, fun h => ?_, square,
    two_points⟩
  · exact Dvd.intro_left _ (divide_iff_mul.mp h)
  · rw [divide_iff_orbit.mp h x, divide_iff_orbit.mp h y]
  · obtain ⟨h1, h2, h3⟩ := square
    have := divide_iff_mul.mp (h (Multiplicative (ZMod 4)) Colouring (by rw [h1, h2]; decide))
    rw [h1, h2, h3] at this
    omega
  · obtain ⟨h1, h2, h3, h4⟩ := two_points
    have := divide_iff_mul.mp (h (Multiplicative (ZMod 2)) TwoPoints fun x y => by rw [h4, h4])
    rw [h1, h2, h3] at this
    omega

/-- The numbers of points that `e, g, g², g³` leave alone, in this order. -/
noncomputable def counts {G : Type*} (X : Type*) [Group G] [MulAction G X] (g : G) : List ℕ :=
  [Nat.card (fixedBy X (1 : G)), Nat.card (fixedBy X g), Nat.card (fixedBy X (g ^ 2)),
    Nat.card (fixedBy X (g ^ 3))]

/-- What the numbers must obey: the sum is `4` times the number of orbits, `g³` leaves the same points
alone as `g`, and `g²` leaves alone what `g` leaves alone. -/
theorem counts_obey {G X : Type*} [Group G] [MulAction G X] [Finite X] (g : G)
    (h4 : Nat.card G = 4) (hg : ∀ h : G, h = 1 ∨ h = g ∨ h = g ^ 2 ∨ h = g ^ 3) :
    (Nat.card (fixedBy X (1 : G)) + Nat.card (fixedBy X g) + Nat.card (fixedBy X (g ^ 2)) +
      Nat.card (fixedBy X (g ^ 3)) = Nat.card (orbitRel.Quotient G X) * 4) ∧
    g ^ 3 = g⁻¹ ∧ fixedBy X (g ^ 3) = fixedBy X g ∧ fixedBy X g ⊆ fixedBy X (g ^ 2) ∧
    Nat.card (fixedBy X g) ≤ Nat.card (fixedBy X (g ^ 2)) := by
  have : Finite G := Nat.finite_of_card_ne_zero (by omega)
  have := Fintype.ofFinite G
  have := Fintype.ofFinite X
  have inv : g ^ 3 = g⁻¹ := by
    rw [eq_inv_iff_mul_eq_one, ← pow_succ]
    have h := pow_card_eq_one' (x := g)
    rwa [h4] at h
  have bij : Function.Bijective fun i : Fin 4 => g ^ (i : ℕ) := by
    rw [Fintype.bijective_iff_surjective_and_card]
    refine ⟨fun h => ?_, by rw [Fintype.card_fin, ← Nat.card_eq_fintype_card, h4]⟩
    rcases hg h with h | h | h | h
    exacts [⟨0, by simp [h]⟩, ⟨1, by simp [h]⟩, ⟨2, by simp [h]⟩, ⟨3, by simp [h]⟩]
  have sub : fixedBy X g ⊆ fixedBy X (g ^ 2) := fun x hx => by
    have hx' : g • x = x := hx
    change g ^ 2 • x = x
    rw [pow_two, mul_smul, hx', hx']
  refine ⟨?_, inv, by rw [inv, fixedBy_inv], sub, Nat.card_mono (Set.toFinite _) sub⟩
  rw [← h4, Claim1.orbits_mul_card G X, ← bij.sum_comp, Fin.sum_univ_four]
  simp

/-- An orbit with four points and one with two. -/
abbrev FourTwo := ZMod 4 ⊕ ZMod 2

/-- The turn `k` moves four points in a circle by `k` and two points by `k` modulo `2`. -/
instance : MulAction (Multiplicative (ZMod 4)) FourTwo where
  smul g x := match x with
    | .inl a => .inl (g.toAdd + a)
    | .inr a => .inr (ZMod.castHom (by decide : 2 ∣ 4) (ZMod 2) g.toAdd + a)
  one_smul x := by
    rcases x with a | a
    · exact congrArg _ (zero_add a)
    · exact congrArg Sum.inr ((congrArg (· + a) (map_zero _)).trans (zero_add a))
  mul_smul g h x := by
    rcases x with a | a
    · exact congrArg _ (add_assoc _ _ a)
    · exact congrArg Sum.inr ((congrArg (· + a) (map_add _ _ _)).trans (add_assoc _ _ a))

/-- An orbit with four points, one with two and one with one. -/
abbrev FourTwoOne := Option FourTwo

/-- The added point is left alone by all. -/
instance : MulAction (Multiplicative (ZMod 4)) FourTwoOne where
  smul g x := x.map (g • ·)
  one_smul x := by
    rcases x with _ | x
    · rfl
    · exact congrArg some (one_smul _ x)
  mul_smul g h x := by
    rcases x with _ | x
    · rfl
    · exact congrArg some (mul_smul g h x)

/-- Drill `dev.grp.actions.burnside.counting-orbits/possible-lists`. Whenever a group with the four
elements `e, g, g², g³` acts on a finite set, the list of the numbers of points left alone is none of
the options 1, 2 and 4. Options 0 and 3 occur, the first with one orbit of `4` points and one of `2`,
the other with orbits of `4`, `2` and `1` points. The part in the middle gives the reasons. -/
theorem possible_lists :
    (∀ (G X : Type*) [Group G] [MulAction G X] [Finite X] (g : G), Nat.card G = 4 →
      (∀ h : G, h = 1 ∨ h = g ∨ h = g ^ 2 ∨ h = g ^ 3) →
      (counts X g ≠ [5, 1, 3, 1] ∧ counts X g ≠ [8, 3, 2, 3] ∧ counts X g ≠ [6, 2, 3, 1]) ∧
      (4 ∣ (counts X g).sum ∧ g ^ 3 = g⁻¹ ∧ fixedBy X (g ^ 3) = fixedBy X g ∧
        fixedBy X g ⊆ fixedBy X (g ^ 2))) ∧
    (5 + 1 + 3 + 1 = 10 ∧ ¬ 4 ∣ 10) ∧
    (∃ (G X : Type) (_ : Group G) (_ : MulAction G X) (g : G), Finite X ∧ Nat.card G = 4 ∧
      (∀ h : G, h = 1 ∨ h = g ∨ h = g ^ 2 ∨ h = g ^ 3) ∧ counts X g = [6, 0, 2, 0] ∧
      Nat.card (orbitRel.Quotient G X) = 2 ∧
      ∃ x y : X, Nat.card (orbit G x) = 4 ∧ Nat.card (orbit G y) = 2) ∧
    (∃ (G X : Type) (_ : Group G) (_ : MulAction G X) (g : G), Finite X ∧ Nat.card G = 4 ∧
      (∀ h : G, h = 1 ∨ h = g ∨ h = g ^ 2 ∨ h = g ^ 3) ∧ counts X g = [7, 1, 3, 1] ∧
      Nat.card (orbitRel.Quotient G X) = 3 ∧
      ∃ x y z : X, Nat.card (orbit G x) = 4 ∧ Nat.card (orbit G y) = 2 ∧
        Nat.card (orbit G z) = 1) := by
  refine ⟨fun G X _ _ _ g h4 hg => ?_, by decide, ?_, ?_⟩
  · obtain ⟨sum, inv, same, sub, le⟩ := counts_obey (X := X) g h4 hg
    have same' : Nat.card (fixedBy X (g ^ 3)) = Nat.card (fixedBy X g) := by rw [same]
    refine ⟨⟨fun h => ?_, fun h => ?_, fun h => ?_⟩, ?_, inv, same, sub⟩
    · simp only [counts, List.cons.injEq] at h
      omega
    · simp only [counts, List.cons.injEq] at h
      omega
    · simp only [counts, List.cons.injEq] at h
      omega
    · simp only [counts, List.sum_cons, List.sum_nil]
      omega
  · refine ⟨Multiplicative (ZMod 4), FourTwo, inferInstance, inferInstance, .ofAdd 1, inferInstance,
      Nat.card_zmod 4, by decide, ?_, card_orbits (by decide), .inl 0, .inr 0, ?_, ?_⟩
    · simp only [counts, card_fixedBy]; decide
    · rw [card_orbit]; decide
    · rw [card_orbit]; decide
  · refine ⟨Multiplicative (ZMod 4), FourTwoOne, inferInstance, inferInstance, .ofAdd 1,
      inferInstance, Nat.card_zmod 4, by decide, ?_, card_orbits (by decide), some (.inl 0),
      some (.inr 0), none, ?_, ?_, ?_⟩
    · simp only [counts, card_fixedBy]; decide
    · rw [card_orbit]; decide
    · rw [card_orbit]; decide
    · rw [card_orbit]; decide

/-! ### Without a finite group -/

/-- An integer `n` turns the four corners of a square by `n` quarter turns. -/
instance : MulAction (Multiplicative ℤ) (ZMod 4) where
  smul n i := (n.toAdd : ZMod 4) + i
  one_smul i := by
    change ((0 : ℤ) : ZMod 4) + i = i
    rw [Int.cast_zero, zero_add]
  mul_smul m n i := by
    change ((m.toAdd + n.toAdd : ℤ) : ZMod 4) + i = m.toAdd + (n.toAdd + i)
    rw [Int.cast_add, add_assoc]

/-- The turns that occur are the four turns by a residue modulo `4`. -/
theorem four_turns :
    Nat.card (toPermHom (Multiplicative ℤ) (ZMod 4)).range = 4 := by
  have h : ((toPermHom (Multiplicative ℤ) (ZMod 4)).range : Set (Equiv.Perm (ZMod 4))) =
      Set.range fun a : ZMod 4 => Equiv.addLeft a := by
    ext p
    constructor
    · rintro ⟨n, rfl⟩
      exact ⟨(n.toAdd : ZMod 4), Equiv.ext fun _ => rfl⟩
    · rintro ⟨a, rfl⟩
      obtain ⟨n, rfl⟩ := ZMod.intCast_surjective a
      exact ⟨.ofAdd n, Equiv.ext fun _ => rfl⟩
  have inj : Function.Injective fun a : ZMod 4 => Equiv.addLeft a := fun a b hab => by
    simpa using congrArg (fun p : Equiv.Perm (ZMod 4) => p 0) hab
  change Nat.card ((toPermHom (Multiplicative ℤ) (ZMod 4)).range : Set (Equiv.Perm (ZMod 4))) = 4
  rw [h, Nat.card_range_of_injective inj, Nat.card_zmod]

/-- Drill `dev.grp.actions.burnside.counting-orbits/an-infinite-group`. For every infinite group `G` that
acts on a finite set `X` there is a finite group `H` of permutations of `X` with the same orbits. It
consists of the permutations by which the elements of `G` act, and the number of orbits of `G` is the
average number of points that an element of `H` leaves alone. The last part is the example: the
integers, an infinite group, turn a square by quarter turns, and only four different turns occur. -/
theorem an_infinite_group :
    (∀ (G X : Type*) [Group G] [Infinite G] [MulAction G X] [Finite X],
      ∃ H : Subgroup (Equiv.Perm X), Finite H ∧ (∀ x : X, orbit H x = orbit G x) ∧
        (∀ p : Equiv.Perm X, p ∈ H ↔ ∃ g : G, ∀ x, p x = g • x) ∧
        ∀ [Fintype H], (Nat.card (orbitRel.Quotient G X) : ℚ) =
          (1 / (Nat.card H : ℚ)) * ∑ h : H, (Nat.card (fixedBy X h) : ℚ)) ∧
    (Infinite (Multiplicative ℤ) ∧
      (∀ (n : ℤ) (i : ZMod 4), Multiplicative.ofAdd n • i = (n : ZMod 4) + i) ∧
      Nat.card (toPermHom (Multiplicative ℤ) (ZMod 4)).range = 4) := by
  refine ⟨fun G X _ _ _ _ => ?_, inferInstance, fun _ _ => rfl, four_turns⟩
  have orb (x : X) : orbit (toPermHom G X).range x = orbit G x := by
    ext y
    constructor
    · rintro ⟨⟨_, g, rfl⟩, rfl⟩
      exact ⟨g, rfl⟩
    · rintro ⟨g, rfl⟩
      exact ⟨⟨_, g, rfl⟩, rfl⟩
  refine ⟨(toPermHom G X).range, inferInstance, orb, fun p => ?_, ?_⟩
  · constructor
    · rintro ⟨g, rfl⟩
      exact ⟨g, fun _ => rfl⟩
    · rintro ⟨g, hg⟩
      exact ⟨g, Equiv.ext fun x => (hg x).symm⟩
  · intro _
    have := Fintype.ofFinite X
    rw [← Arche.OrbitCounting.countFirst (toPermHom G X).range X]
    congr 1
    refine Nat.card_congr (Quotient.congrRight fun x y => ?_)
    rw [orbitRel_apply, orbitRel_apply, orb]

end Arche.Drills.Items.CountingOrbits
