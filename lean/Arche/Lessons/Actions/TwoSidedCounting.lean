import Arche.Lessons.Actions.GraphStabiliser

namespace Arche.Lessons.Actions.TwoSidedCounting
open MulAction GraphStabiliser
open scoped Classical
variable {G : Type*} [Group G] (H K : Subgroup G)
local instance : MulAction (H × K) G := twoSided H K
local notation "Ω" => orbitRel.Quotient (H × K) G
local notation "Δ" => DoubleCoset.Quotient (H : Set G) (K : Set G)

theorem labels (a b : G) : (⟦a⟧ : Ω) = ⟦b⟧ ↔ DoubleCoset.mk H K a = DoubleCoset.mk H K b := by
  rw [eq_comm (a := (⟦a⟧ : Ω)), Quotient.eq, orbitRel_apply, mem_orbit_iff, DoubleCoset.eq]
  constructor
  · rintro ⟨p, rfl⟩
    exact ⟨_, p.1.property, _, K.inv_mem p.2.property, rfl⟩
  · rintro ⟨h, hh, k, hk, rfl⟩
    refine ⟨(⟨h, hh⟩, ⟨k⁻¹, K.inv_mem hk⟩), ?_⟩
    change h * a * (k⁻¹)⁻¹ = _
    rw [inv_inv]

def orbits : Ω ≃ Δ where
  toFun := Quotient.lift (fun g => DoubleCoset.mk H K g)
    (fun a b r => (labels H K a b).mp (Quotient.sound r))
  invFun := Quotient.lift (fun g => (⟦g⟧ : Ω))
    (fun a b r => (labels H K a b).mpr (Quotient.sound r))
  left_inv o := Quotient.inductionOn o (fun _ => rfl)
  right_inv d := Quotient.inductionOn d (fun _ => rfl)

abbrev Good := {p : H × G // p.2⁻¹ * p.1.val * p.2 ∈ K}

def discard : (Σ p : H × K, fixedBy G p) ≃ Good H K where
  toFun u := by
    have mem : u.1 ∈ fixed H K u.2.val := u.2.property
    exact ⟨(u.1.1, u.2.val), ((graph H K _ _).mp mem).1.2⟩
  invFun u := by
    let k : K := ⟨u.val.2⁻¹ * u.val.1.val * u.val.2, u.property⟩
    exact ⟨(u.val.1, k), u.val.2, (graph H K u.val.2 (u.val.1, k)).mpr
      ⟨⟨u.val.1.property, u.property⟩, rfl⟩⟩
  left_inv := by
    rintro ⟨⟨h, k⟩, ⟨g, hg⟩⟩
    have eq := ((graph H K g (h, k)).mp hg).2
    have he : (⟨g⁻¹ * h.val * g, ((graph H K g (h, k)).mp hg).1.2⟩ : K) = k := Subtype.ext eq
    have aux {p q : H × K} (e : p = q) {u : fixedBy G p} {v : fixedBy G q}
        (same : u.val = v.val) : HEq u v := by
      subst q
      exact heq_of_eq (Subtype.ext same)
    refine Sigma.ext (Prod.ext rfl he) ?_
    apply aux
    · exact Prod.ext rfl he
    · rfl
  right_inv _ := rfl

theorem burnside [Finite G] :
    (Nat.card Δ : ℚ) = (Nat.card (Good H K) : ℚ) / ((Nat.card H : ℚ) * Nat.card K) := by
  let : Fintype (H × K) := Fintype.ofFinite _
  let : Fintype Ω := Fintype.ofFinite _
  let (p : H × K) : Fintype (fixedBy G p) := Fintype.ofFinite _
  have h := sum_card_fixedBy_eq_card_orbits_mul_card_group (H × K) G
  rw [← Fintype.card_sigma, ← Nat.card_eq_fintype_card, Nat.card_congr (discard H K),
    ← Nat.card_eq_fintype_card, Nat.card_congr (orbits H K), ← Nat.card_eq_fintype_card,
    Nat.card_prod] at h
  rw [eq_div_iff (mul_ne_zero (Nat.cast_ne_zero.mpr Nat.card_pos.ne') (Nat.cast_ne_zero.mpr Nat.card_pos.ne'))]
  exact_mod_cast h.symm

end Arche.Lessons.Actions.TwoSidedCounting
