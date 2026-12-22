import Mathlib.GroupTheory.Sylow
import Mathlib.GroupTheory.ClassEquation

namespace Arche.Lessons.Actions.CentralCongruence

open MulAction Subgroup
open scoped Classical
universe u v
variable {G : Type u} [Group G] [Finite G] {p n : ℕ}

/-- Supply s2 by the class equation, independently of the fixed-point congruence. -/
private theorem centralElement (hp : p.Prime) (h : Nat.card G = p ^ (n+1)) :
    ∃ a : G, a ∈ center G ∧ a ≠ 1 := by
  let _ := Fintype.ofFinite G
  have eq := Group.nat_card_center_add_sum_card_noncenter_eq_card G
  rw [← finsum_set_coe_eq_finsum_mem, finsum_eq_sum_of_fintype, h] at eq
  have d : p ∣ ∑ c : ConjClasses.noncenter G, Nat.card c.val.carrier := by
    refine Finset.dvd_sum fun c _ => ?_
    have big : 1 < c.val.carrier.ncard := Set.one_lt_ncard_iff_nontrivial.mpr c.property
    obtain ⟨⟨x⟩, _⟩ := c
    change 1 < Nat.card (ConjClasses.mk x).carrier at big
    change p ∣ Nat.card (ConjClasses.mk x).carrier
    have div : Nat.card (ConjClasses.mk x).carrier ∣ p ^ (n+1) := by
      rw [← ConjAct.orbit_eq_carrier_conjClasses, ← h]
      have order : Nat.card (ConjAct G) = Nat.card G := Nat.card_congr ConjAct.ofConjAct.toEquiv
      rw [Nat.card_congr (orbitEquivQuotientStabilizer (ConjAct G) x), ← order]
      exact index_dvd_card _
    obtain ⟨k, _, hk⟩ := (Nat.dvd_prime_pow hp).mp div
    rw [hk] at big ⊢
    exact dvd_pow_self _ fun e => by simp [e] at big
  have dc : p ∣ Nat.card (center G) := (Nat.dvd_add_iff_left d).mpr
    (eq.symm ▸ (dvd_pow_self p (Nat.succ_ne_zero n)))
  obtain ⟨a, ha⟩ := Subgroup.ne_bot_iff_exists_ne_one.mp
    ((center G).one_lt_card_iff_ne_bot.mp (hp.one_lt.trans_le (Nat.le_of_dvd Nat.card_pos dc)))
  exact ⟨a, a.property, fun e => ha (Subtype.ext e)⟩

section Prime
variable (Z : Type u) [Group Z] (X : Type v) [MulAction Z X] [Finite X]
local notation "Ω" => orbitRel.Quotient Z X

/-- s3. Separate singleton orbits as in FixedPoints.removeOnce, then count p-blocks. -/
private theorem primeCount (hp : p.Prime) (hz : Nat.card Z = p) :
    Nat.card (fixedPoints Z X) ≡ Nat.card X [MOD p] := by
  let _ := Fintype.ofFinite X
  have one (x : X) : Nat.card (orbit Z x) = 1 ↔ x ∈ fixedPoints Z X := by
    rw [Nat.card_eq_fintype_card, mem_fixedPoints_iff_card_orbit_eq_one]
  have singles : (∑ w : Ω with Nat.card w.orbit = 1, Nat.card w.orbit) =
      Nat.card (fixedPoints Z X) := by
    rw [Nat.card_eq_fintype_card (α := ↥(fixedPoints Z X)), ← Finset.card_univ, Finset.card_eq_sum_ones]
    symm
    refine Finset.sum_bij (fun x _ => ⟦x.val⟧) ?_ ?_ ?_ ?_
    · intro x _
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (one x.val).mpr x.property⟩
    · intro x _ y _ same
      exact Subtype.ext (mem_fixedPoints'.mp y.property x.val (Quotient.exact same))
    · intro w hw
      obtain ⟨x, rfl⟩ := Quotient.exists_rep w
      exact ⟨⟨x, (one x).mp (Finset.mem_filter.mp hw).2⟩, Finset.mem_univ _, rfl⟩
    · intro x _
      exact ((one x.val).mpr x.property).symm
  have partition := (Nat.card_congr (selfEquivSigmaOrbits' Z X)).trans Nat.card_sigma
  rw [← Finset.sum_filter_add_sum_filter_not _ (fun w : Ω => Nat.card w.orbit = 1),
    singles] at partition
  let T := Finset.univ.filter (fun w : Ω => Nat.card w.orbit ≠ 1)
  have blocks : (∑ w ∈ T, Nat.card w.orbit) = T.card * p := by
    rw [← smul_eq_mul, ← Finset.sum_const]
    refine Finset.sum_congr rfl fun w hw => ?_
    have ne := (Finset.mem_filter.mp hw).2
    obtain ⟨x, rfl⟩ := Quotient.exists_rep w
    have div : Nat.card (orbit Z x) ∣ p := by
      rw [← hz, Nat.card_congr (orbitEquivQuotientStabilizer Z x)]
      exact index_dvd_card _
    exact (Nat.dvd_prime hp |>.mp div).resolve_left ne
  rw [partition, blocks]
  simpa only [add_zero] using
    ((dvd_mul_left p T.card).modEq_zero_nat.add_left (Nat.card (fixedPoints Z X))).symm
end Prime

theorem byCentre (hp : p.Prime) (h : Nat.card G = p ^ n)
    (X : Type v) [MulAction G X] [Finite X] :
    Nat.card (fixedPoints G X) ≡ Nat.card X [MOD p] := by
  induction n generalizing G X with
  | zero =>
    -- s1
    rw [pow_zero] at h
    have : Subsingleton G := (Nat.card_eq_one_iff_unique.mp h).1
    have all : fixedPoints G X = Set.univ := Set.eq_univ_of_forall fun x g => by
      rw [Subsingleton.elim g 1, one_smul]
    rw [all, Nat.card_congr (Equiv.Set.univ X)]
  | succ n ih =>
    -- s2
    obtain ⟨a, ha, ne⟩ := centralElement hp h
    obtain ⟨j, _, hj⟩ := (Nat.dvd_prime_pow hp).mp
      (show orderOf a ∣ p ^ (n+1) by rw [← h]; exact orderOf_dvd_natCard a)
    cases j with
    | zero => exact (ne (orderOf_eq_one_iff.mp (by simpa using hj))).elim
    | succ k =>
      let Z := zpowers (a ^ (p ^ k))
      have hz : Nat.card Z = p := by
        have dvd : p ^ k ∣ orderOf a := by rw [hj, pow_succ]; exact dvd_mul_right _ _
        rw [show Z = zpowers (a ^ (p ^ k)) from rfl, Nat.card_zpowers,
          orderOf_pow' a (pow_ne_zero k hp.ne_zero), Nat.gcd_eq_right dvd, hj,
          pow_succ', Nat.mul_div_cancel _ (pow_pos hp.pos _)]
      have central : Z ≤ center G := zpowers_le.mpr ((center G).pow_mem ha _)
      let _ : Z.Normal := normal_of_le_center central
      -- s3
      have s3 := primeCount Z X hp hz
      -- s4
      have stable (g : G) (y : fixedPoints Z X) : g • y.val ∈ fixedPoints Z X := by
        intro w
        change w.val • (g • y.val) = _
        rw [← mul_smul, ← mem_center_iff.mp (central w.property) g, mul_smul,
          show w.val • y.val = y.val from y.property w]
      -- s5. Lift the action by representatives, checking independence and both laws.
      let act (q : G ⧸ Z) (y : fixedPoints Z X) : fixedPoints Z X :=
        Quotient.liftOn q (fun g => ⟨g • y.val, stable g y⟩) (by
          intro g b rel
          have hw : g⁻¹ * b ∈ Z := QuotientGroup.eq.mp (Quotient.sound rel)
          apply Subtype.ext
          change g • y.val = b • y.val
          have fix : (g⁻¹ * b) • y.val = y.val := y.property ⟨_, hw⟩
          simpa [← mul_smul] using (congrArg (g • ·) fix).symm)
      let _ : MulAction (G ⧸ Z) (fixedPoints Z X) :=
        { smul := act
          one_smul := fun y => Subtype.ext (one_smul G y.val)
          mul_smul := fun q r y => Quotient.inductionOn₂ q r fun g b =>
            Subtype.ext (mul_smul g b y.val) }
      have size : Nat.card (G ⧸ Z) = p ^ n := by
        have e := Z.card_eq_card_quotient_mul_card_subgroup
        rw [hz, h, pow_succ] at e
        exact Nat.eq_of_mul_eq_mul_right hp.pos e.symm
      -- s6
      let same : fixedPoints (G ⧸ Z) (fixedPoints Z X) ≃ fixedPoints G X :=
        { toFun := fun y => ⟨y.val.val, fun g => congrArg Subtype.val
            (y.property (g : G ⧸ Z))⟩
          invFun := fun x => ⟨⟨x.val, fun w => x.property w.val⟩,
            fun q => Quotient.inductionOn q fun g => Subtype.ext (x.property g)⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl }
      -- s7
      rw [← Nat.card_congr same]
      exact (ih size (fixedPoints Z X)).trans s3

end Arche.Lessons.Actions.CentralCongruence
