import Mathlib.GroupTheory.Sylow
import Mathlib.SetTheory.Cardinal.NatCard
import Arche.Lessons.Rings.Centralisers
import Arche.Lessons.Rings.WittConventions

set_option autoImplicit false

namespace Arche.Witt

/-- The Sylow argument for x.ring.witt.sixty-four.sylow.solution. -/
theorem nineUnits {R : Type*} [Ring R] (card : Nat.card R = 64)
    (inv : ∀ x : R, x ≠ 0 → IsUnit x) :
    Nat.card Rˣ = 63 ∧
    ∃ G : Subgroup Rˣ, Nat.card G = 9 ∧ ∀ a ∈ G, ∀ b ∈ G, (a : R) * b = b * a := by
  have : Finite R := Nat.finite_of_card_ne_zero (by rw [card]; exact Nat.succ_ne_zero _)
  -- A nonzero element would vanish if zero were the identity.
  have distinct : (0 : R) ≠ 1 := by
    have : Nontrivial R := Finite.one_lt_card_iff_nontrivial.mp (by rw [card]; omega)
    obtain ⟨x, hx⟩ := exists_ne (0 : R)
    intro h
    apply hx
    calc
      x = x * 1 := (mul_one x).symm
      _ = x * 0 := congrArg (x * ·) h.symm
      _ = 0 := mul_zero x
  -- Forget the inverse to identify units with the complement of zero.
  have count : Nat.card Rˣ = 63 := by
    classical
    let := Fintype.ofFinite R
    let e : Rˣ ≃ {x : R // x ≠ 0} :=
      { toFun := fun u => ⟨u, (unitsIff distinct inv u).mp u.isUnit⟩
        invFun := fun x => ((unitsIff distinct inv x).mpr x.property).unit
        left_inv := fun _ => Units.ext rfl
        right_inv := fun _ => Subtype.ext rfl }
    calc
      Nat.card Rˣ = Nat.card {x : R // x ≠ 0} := Nat.card_congr e
      _ = Nat.card R - 1 := by
        rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card,
          Fintype.card_subtype_compl (fun x : R => x = 0), Fintype.card_subtype_eq]
      _ = 63 := by rw [card]
  have prime : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  -- The full power of three in the unit group order is nine.
  have subgroup : ∃ G : Subgroup Rˣ, Nat.card G = 3 ^ 2 := by
    have factor : 63 = 3 ^ 2 * 7 := rfl
    have _coprime : ¬ 3 ∣ 7 := by omega
    have : Finite Rˣ := Nat.finite_of_card_ne_zero (by rw [count]; exact Nat.succ_ne_zero _)
    exact Sylow.exists_subgroup_card_pow_prime 3 ⟨7, count.trans factor⟩
  obtain ⟨G, hG⟩ := subgroup
  -- Prime-square order gives commutativity, which descends to ring products.
  have abelian : IsMulCommutative G :=
    IsPGroup.isMulCommutative_of_card_eq_prime_sq hG
  refine ⟨count, G, hG, ?_⟩
  intro a ha b hb
  exact congrArg (fun g : G => ((g : Rˣ) : R)) (abelian.is_comm.comm ⟨a, ha⟩ ⟨b, hb⟩)

/-- Distinct constants for x.ring.witt.sixty-four.unique.solution,
x.ring.witt.sixty-four.centraliser.solution, x.ring.witt.sixty-four.centre.solution,
ring.witt.sixty-four.proof and x.ring.witt.sixty-four.solution. -/
private theorem distinct64 {R : Type*} [Ring R] (card : Nat.card R = 64) : (0 : R) ≠ 1 := by
  have : Finite R := Nat.finite_of_card_ne_zero (by rw [card]; decide)
  have : Nontrivial R := Finite.one_lt_card_iff_nontrivial.mp (by rw [card]; decide)
  exact zero_ne_one

/-- Two applications of Lagrange for x.ring.witt.sixty-four.unique.solution. -/
theorem onlyWholeRing {R : Type*} [Ring R] (card : Nat.card R = 64)
    (_inv : ∀ x : R, x ≠ 0 → IsUnit x)
    (G : Subgroup Rˣ) (order : Nat.card G = 9)
    (D : Subring R) (division : ∀ x : D, x ≠ 0 → IsUnit x)
    (contains : ∀ g ∈ G, (g : R) ∈ D) : D = ⊤ := by
  have : Finite R := Nat.finite_of_card_ne_zero (by rw [card]; decide)
  have additive : Nat.card D ∣ 64 := by
    rw [← card]
    exact D.toAddSubgroup.card_addSubgroup_dvd_card
  have distinct := distinct64 card
  let f : G → D := fun g => ⟨g.val, contains g.val g.property⟩
  have inj : Function.Injective f :=
    fun _ _ h => Subtype.ext (Units.ext (congrArg (fun d : D => (d : R)) h))
  have nonzero (g : G) : f g ≠ 0 := by
    intro h
    have eq : (g.val : R) = 0 := congrArg (fun d : D => (d : R)) h
    exact distinct ((zero_mul _).symm.trans (eq ▸ g.val.val_inv : 0 * (↑(g.val⁻¹) : R) = 1))
  have room : 10 ≤ Nat.card D := by
    by_contra small
    obtain ⟨g, hg⟩ := (inj.bijective_of_nat_card_le (by omega)).2 0
    exact nonzero g hg
  have multiplicative : 9 ∣ Nat.card D - 1 := by
    classical
    have hD : (0 : D) ≠ 1 := fun h => distinct (congrArg (fun d : D => (d : R)) h)
    let e : Dˣ ≃ {x : D // x ≠ 0} :=
      { toFun := fun u => ⟨u, (unitsIff hD division u).mp u.isUnit⟩
        invFun := fun x => ((unitsIff hD division x).mpr x.property).unit
        left_inv := fun _ => Units.ext rfl
        right_inv := fun _ => Subtype.ext rfl }
    have count : Nat.card Dˣ = Nat.card D - 1 := by
      let := Fintype.ofFinite D
      rw [Nat.card_congr e, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card,
        Fintype.card_subtype_compl (fun x : D => x = 0), Fintype.card_subtype_eq]
    let lift : G →* Dˣ :=
      { toFun := fun g => e.symm ⟨f g, nonzero g⟩
        map_one' := Units.ext (Subtype.ext rfl)
        map_mul' := fun _ _ => Units.ext (Subtype.ext rfl) }
    have faithful : Function.Injective lift :=
      fun _ _ h => inj (congrArg (fun u : Dˣ => (u : D)) h)
    have size : Nat.card G = Nat.card lift.range :=
      Nat.card_congr (MonoidHom.ofInjective faithful).toEquiv
    rw [← count, ← order, size]
    exact lift.range.card_subgroup_dvd_card
  have whole : Nat.card D = 64 := by
    change Nat.card D ∣ 2 ^ 6 at additive
    obtain ⟨k, hk, eq⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp additive
    have large : 4 ≤ k := by
      by_contra h
      have bound : 2 ^ k ≤ 2 ^ 3 := Nat.pow_le_pow_right (by decide) (by omega)
      omega
    have choices : Nat.card D = 16 ∨ Nat.card D = 32 ∨ Nat.card D = 64 := by
      rcases (by omega : k = 4 ∨ k = 5 ∨ k = 6) with h | h | h
      · exact Or.inl (eq.trans (by rw [h]; rfl))
      · exact Or.inr (Or.inl (eq.trans (by rw [h]; rfl)))
      · exact Or.inr (Or.inr (eq.trans (by rw [h]; rfl)))
    omega
  have inclusion : Function.Injective (fun d : D => (d : R)) := Subtype.val_injective
  apply top_unique
  intro r _
  obtain ⟨d, hd⟩ := (inclusion.bijective_of_nat_card_le (whole.trans card.symm).ge).2 r
  exact hd ▸ d.property

/-- The common centraliser in x.ring.witt.sixty-four.centraliser.solution. -/
theorem nineCentraliser {R : Type*} [Ring R] (card : Nat.card R = 64)
    (inv : ∀ x : R, x ≠ 0 → IsUnit x)
    (G : Subgroup Rˣ) (_order : Nat.card G = 9)
    (commutative : ∀ a ∈ G, ∀ b ∈ G, (a : R) * b = b * a) :
    ∃ Z : Subring R, (∀ r : R, r ∈ Z ↔ ∀ g ∈ G, (g : R) * r = r * g) ∧
      (∀ y : Z, y ≠ 0 → IsUnit y) ∧ (0 : Z) ≠ 1 ∧ ∀ g ∈ G, (g : R) ∈ Z := by
  have subring : ∃ Z : Subring R, ∀ r : R, r ∈ Z ↔ ∀ g ∈ G, (g : R) * r = r * g := by
    obtain ⟨S, hS⟩ := Classical.axiomOfChoice (fun g : G => centraliserSubring (g.val : R))
    refine ⟨⨅ g : G, S g, fun r => ?_⟩
    rw [Subring.mem_iInf]
    exact ⟨fun h g hg => (hS ⟨g, hg⟩ r).mp (h ⟨g, hg⟩),
      fun h g => (hS g r).mpr (h g.val g.property)⟩
  obtain ⟨Z, hZ⟩ := subring
  have inverse_commutes : ∀ y : R, y ∈ Z → y ≠ 0 →
      ∃ u : R, u * y = 1 ∧ y * u = 1 ∧ u ∈ Z := by
    intro y hy hne
    obtain ⟨v, hv⟩ := inv y hne
    let u : R := ↑(v⁻¹)
    have uy : u * y = 1 := hv ▸ v.inv_val
    have yu : y * u = 1 := hv ▸ v.val_inv
    refine ⟨u, uy, yu, (hZ u).mpr ?_⟩
    intro g hg
    exact centraliserInverse ((hZ y).mp hy g hg) uy yu
  have division : (∀ y : Z, y ≠ 0 → IsUnit y) ∧ (0 : Z) ≠ 1 := by
    refine ⟨?_, fun h => distinct64 card (congrArg (fun z : Z => (z : R)) h)⟩
    intro y hne
    obtain ⟨u, uy, yu, hu⟩ := inverse_commutes y y.property (fun h => hne (Subtype.ext h))
    exact ⟨⟨y, ⟨u, hu⟩, Subtype.ext yu, Subtype.ext uy⟩, rfl⟩
  have contains : ∀ g ∈ G, (g : R) ∈ Z :=
    fun g hg => (hZ g).mpr fun a ha => commutative a ha g hg
  exact ⟨Z, hZ, division.1, division.2, contains⟩

/-- Units in the centre for x.ring.witt.sixty-four.centre.solution and ring.witt.sixty-four.proof. -/
private theorem centreUnits64 {R : Type*} [Ring R] (card : Nat.card R = 64)
    (inv : ∀ x : R, x ≠ 0 → IsUnit x) :
    ∃ C : Subring R, (∀ c : R, c ∈ C ↔ ∀ r : R, c * r = r * c) ∧
      ∀ c : C, c ≠ 0 → IsUnit c := by
  obtain ⟨C, hC⟩ := centreSubring R
  have field := centreField (distinct64 card) inv C hC
  refine ⟨C, hC, ?_⟩
  intro c hc
  obtain ⟨u, cu⟩ := field.mul_inv_cancel hc
  exact ⟨⟨c, u, cu, (field.mul_comm u c).trans cu⟩, rfl⟩

/-- Both conclusions of x.ring.witt.sixty-four.centre.solution. -/
theorem nineCentral {R : Type*} [Ring R] (card : Nat.card R = 64)
    (inv : ∀ x : R, x ≠ 0 → IsUnit x)
    (G : Subgroup Rˣ) (order : Nat.card G = 9)
    (commutative : ∀ a ∈ G, ∀ b ∈ G, (a : R) * b = b * a) :
    (∀ g ∈ G, ∀ r : R, (g : R) * r = r * g) ∧ ∀ a b : R, a * b = b * a := by
  have central : ∀ g ∈ G, ∀ r : R, (g : R) * r = r * g := by
    obtain ⟨Z, hZ, division, _, contains⟩ := nineCentraliser card inv G order commutative
    have topZ : Z = ⊤ := onlyWholeRing card inv G order Z division contains
    intro g hg r
    have hr : r ∈ Z := topZ.symm ▸ (Subring.mem_top r)
    exact (hZ r).mp hr g hg
  have centre_division := centreUnits64 card inv
  obtain ⟨C, hC, division⟩ := centre_division
  have contains : ∀ g ∈ G, (g : R) ∈ C := fun g hg => (hC g).mpr (central g hg)
  have whole : C = ⊤ := onlyWholeRing card inv G order C division contains
  refine ⟨central, ?_⟩
  intro a b
  have ha : a ∈ C := whole.symm ▸ (Subring.mem_top a)
  exact (hC a).mp ha b

/-- The four steps of ring.witt.sixty-four.proof. -/
theorem sixtyFourCommutative {R : Type*} [Ring R] (card : Nat.card R = 64)
    (inv : ∀ x : R, x ≠ 0 → IsUnit x) : ∀ a b : R, a * b = b * a := by
  have nine : Nat.card Rˣ = 63 ∧
      ∃ G : Subgroup Rˣ, Nat.card G = 9 ∧ ∀ a ∈ G, ∀ b ∈ G, (a : R) * b = b * a :=
    nineUnits card inv
  obtain ⟨_, G, order, commutative⟩ := nine
  have unique : ∀ D : Subring R, (∀ x : D, x ≠ 0 → IsUnit x) →
      (∀ g ∈ G, (g : R) ∈ D) → D = ⊤ :=
    onlyWholeRing card inv G order
  have central : ∀ g ∈ G, ∀ r : R, (g : R) * r = r * g := by
    obtain ⟨Z, hZ, division, _, contains⟩ := nineCentraliser card inv G order commutative
    have topZ : Z = ⊤ := unique Z division contains
    intro g hg r
    have hr : r ∈ Z := topZ.symm ▸ (Subring.mem_top r)
    exact (hZ r).mp hr g hg
  have centre : ∀ a b : R, a * b = b * a := by
    have centre_division := centreUnits64 card inv
    obtain ⟨C, hC, division⟩ := centre_division
    have contains : ∀ g ∈ G, (g : R) ∈ C := fun g hg => (hC g).mpr (central g hg)
    have whole : C = ⊤ := unique C division contains
    intro a b
    have ha : a ∈ C := whole.symm ▸ (Subring.mem_top a)
    exact (hC a).mp ha b
  exact centre

/-- The field conclusion of x.ring.witt.sixty-four.solution. -/
theorem sixtyFourField {R : Type*} [Ring R] (card : Nat.card R = 64)
    (inv : ∀ x : R, x ≠ 0 → IsUnit x) : IsField R := by
  have commutative := sixtyFourCommutative card inv
  have distinct := distinct64 card
  have inverses : ∀ x : R, x ≠ 0 → ∃ y : R, x * y = 1 := by
    intro x hx
    obtain ⟨u, hu⟩ := inv x hx
    exact ⟨↑(u⁻¹), hu ▸ u.val_inv⟩
  exact ⟨⟨0, 1, distinct⟩, commutative, fun {x} => inverses x⟩

end Arche.Witt
