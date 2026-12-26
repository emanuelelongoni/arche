import Mathlib

/-!
Certificates for the essay `docs/proposals/narrative/pages/fixed-points.md`, one theorem for each entry
of `docs/proposals/narrative/mathematics/fixed-points.yaml`.
-/

namespace Arche.Developments.Levels.FixedPoints

open AddAction

/-! ### The objects -/

/-- The colourings of a ring of `n` beads as one sees them: the beads lie at the places `0, 1, …, n-1`
round the ring, and after the last place comes the first again. -/
def Ring (n : ℕ) (C : Type) := ZMod n → C

/-- Turning by `k` places: the bead that was at the place `i + k` is now at the place `i`. -/
instance (n : ℕ) (C : Type) : AddAction (ZMod n) (Ring n C) where
  vadd k c := fun i => c (i + k)
  zero_vadd c := funext fun i => congrArg c (add_zero i)
  add_vadd a b c := funext fun i => congrArg c (by rw [add_assoc])

instance (n : ℕ) [NeZero n] (C : Type) [Fintype C] : Fintype (Ring n C) :=
  inferInstanceAs (Fintype (ZMod n → C))

instance (n : ℕ) [NeZero n] (C : Type) [DecidableEq C] : DecidableEq (Ring n C) :=
  inferInstanceAs (DecidableEq (ZMod n → C))

/-- The ways to put the numbers `0, 1, 2, 3, 4` on the five places of a ring, each number once. -/
def Threading : Type := Equiv.Perm (ZMod 5)

instance : Fintype Threading := inferInstanceAs (Fintype (Equiv.Perm (ZMod 5)))

instance : DecidableEq Threading := inferInstanceAs (DecidableEq (Equiv.Perm (ZMod 5)))

/-- The number at the place `i`. -/
def Threading.at (t : Threading) (i : ZMod 5) : ZMod 5 := Equiv.toFun t i

/-- Turning by `k` places, as for colourings. -/
instance : AddAction (ZMod 5) Threading where
  vadd k t := (Equiv.addRight k).trans t
  zero_vadd t := Equiv.ext fun i => congrArg t.at (add_zero i : i + 0 = i)
  add_vadd a b t := Equiv.ext fun i => congrArg t.at (add_assoc i a b).symm

/-- The rings with the numbers `0, 1, 2, 3, 4`, two being the same if one can be turned into the
other. -/
abbrev NumberRing := orbitRel.Quotient (ZMod 5) Threading

/-- Adding `1` modulo `5` to every number on the beads. -/
def Threading.addOne (t : Threading) : Threading := Equiv.trans t (Equiv.addRight (1 : ZMod 5))

/-- Adding `1` to every number, on rings up to turning. -/
def NumberRing.addOne : NumberRing → NumberRing :=
  Quotient.map' Threading.addOne (by
    rintro _ t ⟨k, rfl⟩
    exact ⟨k, rfl⟩)

/-! ### Counting orbits of a given size -/

/-- The orbits with a property `P`, if they all have `k` members, contain together `k` times as many
points as there are such orbits. -/
theorem points_in_orbits {G X : Type} [AddGroup G] [AddAction G X] [Finite X]
    (P : orbitRel.Quotient G X → Prop) (k : ℕ)
    (size : ∀ x : X, P (Quotient.mk'' x) → (orbit G x).ncard = k) :
    Nat.card {x : X // P (Quotient.mk'' x)} = Nat.card {o // P o} * k := by
  classical
  have := Fintype.ofFinite {o : orbitRel.Quotient G X // P o}
  let e : {x : X // P (Quotient.mk'' x)} ≃ Σ o : {o // P o}, o.1.orbit :=
    { toFun := fun x => ⟨⟨_, x.2⟩, x.1, orbitRel.Quotient.mem_orbit.mpr rfl⟩
      invFun := fun y => ⟨y.2.1, (orbitRel.Quotient.mem_orbit.mp y.2.2).symm ▸ y.1.2⟩
      left_inv := fun _ => rfl
      right_inv := by
        rintro ⟨⟨o, ho⟩, x, hx⟩
        obtain rfl := orbitRel.Quotient.mem_orbit.mp hx
        rfl }
  rw [Nat.card_congr e, Nat.card_sigma, Finset.sum_congr rfl (g := fun _ => k), Finset.sum_const,
    Finset.card_univ, smul_eq_mul, Nat.card_eq_fintype_card]
  rintro ⟨o, ho⟩ _
  induction o using Quotient.inductionOn with
  | h x => exact size x ho

/-- The size of an orbit, as a number that can be computed. -/
theorem orbit_size {G X : Type} [AddGroup G] [Fintype G] [AddAction G X] [DecidableEq X] (x : X) :
    (orbit G x).ncard = (Finset.univ.image fun g : G => g +ᵥ x).card := by
  rw [← Set.ncard_coe_finset]
  congr 1
  ext y
  simp [mem_orbit_iff]

/-! ### The passages -/

/-- "Opening": five beads, three colours. -/
theorem m1 :
    Nat.card (Ring 5 (Fin 3)) = 243 ∧
    Nat.card {c : Ring 5 (Fin 3) // (1 : ZMod 5) +ᵥ c = c} = 3 ∧
    ∀ c : Ring 5 (Fin 3), (1 : ZMod 5) +ᵥ c ≠ c → (orbit (ZMod 5) c).ncard = 5 := by
  refine ⟨by rw [Nat.card_eq_fintype_card]; decide +kernel,
    by rw [Nat.card_eq_fintype_card]; decide +kernel, fun c moved => ?_⟩
  have dvd := (stabilizer (ZMod 5) c).index_dvd_card
  rw [Nat.card_zmod] at dvd
  rcases (Nat.dvd_prime Nat.prime_five).mp dvd with one | five
  · have : (1 : ZMod 5) ∈ stabilizer (ZMod 5) c :=
      AddSubgroup.index_eq_one.mp one ▸ AddSubgroup.mem_top _
    exact absurd this moved
  · rw [← index_stabilizer]; exact five

/-- "Five beads and four": four beads, three colours. -/
theorem m2 :
    Nat.card (Ring 4 (Fin 3)) = 81 ∧
    Nat.card {o : orbitRel.Quotient (ZMod 4) (Ring 4 (Fin 3)) // o.orbit.ncard = 1} = 3 ∧
    Nat.card {o : orbitRel.Quotient (ZMod 4) (Ring 4 (Fin 3)) // o.orbit.ncard = 2} = 3 ∧
    Nat.card {o : orbitRel.Quotient (ZMod 4) (Ring 4 (Fin 3)) // o.orbit.ncard = 4} = 18 ∧
    (∀ o : orbitRel.Quotient (ZMod 4) (Ring 4 (Fin 3)),
      o.orbit.ncard = 1 ∨ o.orbit.ncard = 2 ∨ o.orbit.ncard = 4) ∧
    3 ^ 4 - 3 = 78 ∧ 2 ∣ 78 ∧ ¬ 4 ∣ 78 := by
  have count : ∀ k n : ℕ, 0 < k →
      (Finset.univ.filter fun c : Ring 4 (Fin 3) =>
        (Finset.univ.image fun g : ZMod 4 => g +ᵥ c).card = k).card = n * k →
      Nat.card {o : orbitRel.Quotient (ZMod 4) (Ring 4 (Fin 3)) // o.orbit.ncard = k} = n := by
    intro k n pos h
    have p := points_in_orbits (G := ZMod 4) (X := Ring 4 (Fin 3)) (fun o => o.orbit.ncard = k) k
      fun x hx => hx
    have q : Nat.card {c : Ring 4 (Fin 3) // (orbit (ZMod 4) c).ncard = k} = n * k := by
      simp only [orbit_size]
      rw [Nat.card_eq_fintype_card, Fintype.card_subtype, h]
    exact (Nat.eq_of_mul_eq_mul_right pos (q.symm.trans p)).symm
  refine ⟨by rw [Nat.card_eq_fintype_card]; decide +kernel, count 1 3 (by decide) (by decide +kernel),
    count 2 3 (by decide) (by decide +kernel), count 4 18 (by decide) (by decide +kernel),
    fun o => ?_, by decide, by decide, by decide⟩
  induction o using Quotient.inductionOn with
  | h c =>
    change (orbit (ZMod 4) c).ncard = 1 ∨ (orbit (ZMod 4) c).ncard = 2 ∨ (orbit (ZMod 4) c).ncard = 4
    simp only [orbit_size]
    revert c
    decide +kernel

/-- The rings of five beads from a group whose product is `e`. -/
abbrev Closed (G : Type*) [Group G] :=
  {t : G × G × G × G × G // t.1 * t.2.1 * t.2.2.1 * t.2.2.2.1 * t.2.2.2.2 = 1}

/-- The product may be read from the next bead. -/
theorem next_bead {G : Type*} [Group G] {a b c d f : G} (h : a * b * c * d * f = 1) :
    b * c * d * f * a = 1 := by
  have : a * (b * c * d * f) = 1 := by simpa only [mul_assoc] using h
  exact mul_eq_one_comm.mp this

/-- Turning a ring by one place. -/
def turn {G : Type*} [Group G] (t : Closed G) : Closed G :=
  ⟨(t.1.2.1, t.1.2.2.1, t.1.2.2.2.1, t.1.2.2.2.2, t.1.1), next_bead t.2⟩

/-- "Beads from a group": the number of rings, the turning, and the number of solutions of `a⁵ = e`. -/
theorem m3 {G : Type*} [Group G] [Finite G] :
    Nat.card {t : G × G × G × G × G // t.1 * t.2.1 * t.2.2.1 * t.2.2.2.1 * t.2.2.2.2 = 1} =
      Nat.card G ^ 4 ∧
    (∀ a b c d f : G, a * b * c * d * f = 1 → b * c * d * f * a = 1) ∧
    (5 ∣ Nat.card G → 5 ∣ Nat.card {a : G // a ^ 5 = 1}) := by
  classical
  -- four beads are free and the fifth is determined
  have number : Nat.card (Closed G) = Nat.card G ^ 4 := by
    let e : Closed G ≃ G × G × G × G :=
      { toFun := fun t => (t.1.1, t.1.2.1, t.1.2.2.1, t.1.2.2.2.1)
        invFun := fun s => ⟨(s.1, s.2.1, s.2.2.1, s.2.2.2, (s.1 * s.2.1 * s.2.2.1 * s.2.2.2)⁻¹),
          mul_inv_cancel _⟩
        left_inv := by
          rintro ⟨⟨a, b, c, d, f⟩, h⟩
          have : (a * b * c * d)⁻¹ = f := inv_eq_of_mul_eq_one_right h
          simp [this]
        right_inv := fun _ => rfl }
    rw [Nat.card_congr e, Nat.card_prod, Nat.card_prod, Nat.card_prod]
    ring
  refine ⟨number, fun a b c d f => next_bead, fun five => ?_⟩
  have := Fintype.ofFinite G
  have : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
  -- a ring that never moves has five equal beads
  let e : Function.fixedPoints (turn (G := G)) ≃ {a : G // a ^ 5 = 1} :=
    { toFun := fun t => ⟨t.1.1.1, by
        obtain ⟨⟨⟨a, b, c, d, f⟩, h⟩, fixed⟩ := t
        have fixed' := congrArg Subtype.val fixed
        simp only [turn, Prod.mk.injEq] at fixed'
        obtain ⟨rfl, rfl, rfl, rfl, _⟩ := fixed'
        simpa only [pow_succ, pow_zero, one_mul] using h⟩
      invFun := fun a => ⟨⟨(a.1, a.1, a.1, a.1, a.1), by
        simpa only [pow_succ, pow_zero, one_mul] using a.2⟩, rfl⟩
      left_inv := by
        rintro ⟨⟨⟨a, b, c, d, f⟩, h⟩, fixed⟩
        have fixed' := congrArg Subtype.val fixed
        simp only [turn, Prod.mk.injEq] at fixed'
        obtain ⟨rfl, rfl, rfl, rfl, _⟩ := fixed'
        rfl
      right_inv := fun _ => rfl }
  have same := Equiv.Perm.card_fixedPoints_modEq (f := turn (G := G)) (p := 5) (n := 1) rfl
  simp only [← Nat.card_eq_fintype_card] at same
  rw [number, Nat.card_congr e] at same
  exact (same.dvd_iff dvd_rfl).mp (five.trans (dvd_pow_self _ (by decide)))

/-- "Reading from another bead". The second half is the atom on the centre of a group of prime power
order (in Mathlib `IsPGroup.center_nontrivial`); here it is proved as the passage does, by the group
moving its own elements by conjugation, with `e` as the known fixed point. -/
theorem m4 :
    (∀ (G : Type*) [Group G] (a b c d f x : G),
      a * b * c * d * f = x → b * c * d * f * a = a⁻¹ * x * a) ∧
    ∀ (G : Type*) [Group G] (p n : ℕ), p.Prime → 1 ≤ n → Nat.card G = p ^ n →
      ∃ x : G, x ≠ 1 ∧ ∀ g : G, g * x = x * g := by
  constructor
  · rintro G _ a b c d f _ rfl
    group
  · intro G _ p n hp hn order
    have : Fact p.Prime := ⟨hp⟩
    have : Finite G := Nat.finite_of_card_ne_zero (order ▸ pow_ne_zero n hp.ne_zero)
    have hG : IsPGroup p (ConjAct G) := IsPGroup.of_card (n := n) order
    have one : (1 : G) ∈ MulAction.fixedPoints (ConjAct G) G := fun g => smul_one g
    obtain ⟨x, hx, ne⟩ := hG.exists_fixed_point_of_prime_dvd_card_of_fixed_point G
      (order ▸ dvd_pow_self p (by omega)) one
    refine ⟨x, ne.symm, fun g => ?_⟩
    have h := hx (ConjAct.toConjAct g)
    rw [ConjAct.toConjAct_smul] at h
    exact mul_inv_eq_iff_eq_mul.mp h

/-- "Numbers on the beads": the rings with `0, 1, 2, 3, 4`, and adding `1` to every number. -/
theorem m5 :
    Nat.card NumberRing = 24 ∧
    Nat.card {R : NumberRing // R.addOne = R} = 4 ∧
    ∀ t : Threading, NumberRing.addOne (Quotient.mk'' t) = Quotient.mk'' t ↔
      ∃ s : ZMod 5, ∀ i, t.at (i + 1) = t.at i + s := by
  have five : ∀ t : Threading, (orbit (ZMod 5) t).ncard = 5 := by
    simp only [orbit_size]; decide +kernel
  have steps : ∀ t : Threading, NumberRing.addOne (Quotient.mk'' t) = Quotient.mk'' t ↔
      ∃ s : ZMod 5, ∀ i, t.at (i + 1) = t.at i + s := by
    intro t
    have h : NumberRing.addOne (Quotient.mk'' t) = Quotient.mk'' t ↔
        ∃ k : ZMod 5, k +ᵥ t = t.addOne := Quotient.eq''
    rw [h]
    clear h
    revert t
    decide +kernel
  refine ⟨?_, ?_, steps⟩
  · have h := points_in_orbits (G := ZMod 5) (X := Threading) (fun _ => True) 5 fun t _ => five t
    have a : Nat.card {t : Threading // True} = Nat.card Threading :=
      Nat.card_congr (Equiv.subtypeUnivEquiv fun _ => trivial)
    have b : Nat.card {R : NumberRing // True} = Nat.card NumberRing :=
      Nat.card_congr (Equiv.subtypeUnivEquiv fun _ => trivial)
    change Nat.card {t : Threading // True} = Nat.card {R : NumberRing // True} * 5 at h
    rw [a, b] at h
    have all : Nat.card Threading = 120 := by
      rw [Nat.card_eq_fintype_card]; decide +kernel
    omega
  · have h := points_in_orbits (G := ZMod 5) (X := Threading) 
      (fun R => NumberRing.addOne R = R) 5
      fun t _ => five t
    have all : Nat.card {t : Threading // ∃ s : ZMod 5, ∀ i, t.at (i + 1) = t.at i + s} = 20 := by
      rw [Nat.card_eq_fintype_card]; decide +kernel
    have twenty := (Nat.card_congr (Equiv.subtypeEquivRight steps)).trans all
    exact (Nat.eq_of_mul_eq_mul_right (by decide : 0 < 5) (twenty.symm.trans h)).symm

end Arche.Developments.Levels.FixedPoints
