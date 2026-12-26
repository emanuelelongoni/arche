import Mathlib

set_option autoImplicit false

namespace Arche.Lessons.Astra.ClassificationOrders2pPqAndPSquared1.Units

open Subgroup

variable {G : Type*} [Group G]

noncomputable section

def gen (a : G) : zpowers a := ⟨a, mem_zpowers a⟩

private theorem powers (a : G) (x : zpowers a) : ∃ t : ℤ, x = gen a ^ t := by
  obtain ⟨t,h⟩ := mem_zpowers_iff.mp x.property
  exact ⟨t, Subtype.ext h.symm⟩

def exponent (a : G) (ψ : MulAut (zpowers a)) : ℤ :=
  (powers a (ψ (gen a))).choose

theorem action (a : G) (ψ : MulAut (zpowers a)) : ψ (gen a) = gen a ^ exponent a ψ :=
  (powers a (ψ (gen a))).choose_spec

theorem exponent_eq (a : G) (ψ : MulAut (zpowers a)) (t : ℤ) :
    (exponent a ψ : ZMod (orderOf a)) = t ↔ ψ (gen a) = gen a ^ t := by
  rw [ZMod.intCast_eq_intCast_iff, ← zpow_eq_zpow_iff_modEq, action]
  exact ⟨fun h => Subtype.ext h, fun h => congrArg Subtype.val h⟩

/-- An automorphism is recorded by the exponent of the generator's image. -/
def residue (a : G) : MulAut (zpowers a) →* ZMod (orderOf a) where
  toFun ψ := exponent a ψ
  map_one' := by
    simpa using (exponent_eq a 1 1).mpr (by simp)
  map_mul' ψ φ := by
    rw [← Int.cast_mul, exponent_eq]
    change ψ (φ (gen a)) = _
    rw [action, map_zpow, action, zpow_mul]

/-- Evaluation gives the usual isomorphism to units, with the chosen generator. -/
def autUnits (a : G) (ha : IsOfFinOrder a) :
    MulAut (zpowers a) ≃* (ZMod (orderOf a))ˣ := by
  letI : Finite (zpowers a) := ha.finite_zpowers
  refine MulEquiv.ofBijective (residue a).toHomUnits
    ((Nat.bijective_iff_injective_and_card _).mpr ⟨?_, ?_⟩)
  · intro ψ φ h
    have e : (exponent a ψ : ZMod (orderOf a)) = exponent a φ :=
      congrArg (fun u : (ZMod (orderOf a))ˣ => u.val) h
    have hg := ((exponent_eq a ψ _).mp e).trans (action a φ).symm
    apply MulEquiv.ext
    intro x
    obtain ⟨k,rfl⟩ := powers a x
    rw [map_zpow, map_zpow, hg]
  · have h := Nat.card_congr (IsCyclic.mulAutMulEquiv (zpowers a)).toEquiv
    rw [Nat.card_zpowers] at h
    exact h

variable {a b : G} {t : ℤ}

/-- The inclusion by conjugation is onto, since the subgroup is finite. -/
theorem normalizes (ha : IsOfFinOrder a) (h : b * a * b⁻¹ = a ^ t) :
    zpowers b ≤ normalizer (zpowers a : Set G) := by
  letI : Finite (zpowers a) := ha.finite_zpowers
  apply zpowers_le.mpr
  rw [mem_normalizer_iff_map_conj_eq]
  apply Subgroup.eq_of_le_of_card_ge
  · rw [MonoidHom.map_zpowers, zpowers_le]
    change b * a * b⁻¹ ∈ zpowers a
    rw [h]
    exact zpow_mem_zpowers _ _
  · exact (Subgroup.card_map_of_injective (MulAut.conj b).injective).ge

def rho (ha : IsOfFinOrder a) (h : b * a * b⁻¹ = a ^ t) :
    zpowers b →* MulAut (zpowers a) :=
  (zpowers a).normalizerMonoidHom.comp (Subgroup.inclusion (normalizes ha h))

def twist (ha : IsOfFinOrder a) (h : b * a * b⁻¹ = a ^ t) :
    zpowers b →* (ZMod (orderOf a))ˣ :=
  (autUnits a ha).toMonoidHom.comp (rho ha h)

theorem twist_gen (ha : IsOfFinOrder a) (h : b * a * b⁻¹ = a ^ t) :
    (twist ha h (gen b)).val = (t : ZMod (orderOf a)) := by
  apply (exponent_eq a (rho ha h (gen b)) t).mpr
  exact Subtype.ext h

/-- A twist gives a unit even when b has infinite order. Any relation b^n = 1
descends to the unit via the conjugation homomorphism. -/
theorem unit_and_congruence (ha : IsOfFinOrder a) (h : b * a * b⁻¹ = a ^ t) :
    IsUnit (t : ZMod (orderOf a)) ∧ IsCoprime t (orderOf a : ℤ) ∧
    ∀ n : ℕ, b ^ n = 1 → t ^ n ≡ 1 [ZMOD (orderOf a : ℤ)] := by
  have hu : IsUnit (t : ZMod (orderOf a)) := ⟨_, twist_gen ha h⟩
  refine ⟨hu, ((ZMod.isUnit_intCast_iff_isCoprime _ _).mp hu).symm, ?_⟩
  intro n hn
  have hb : gen b ^ n = 1 := Subtype.ext hn
  apply (ZMod.intCast_eq_intCast_iff _ _ _).mp
  rw [Int.cast_pow, Int.cast_one, ← twist_gen ha h, ← Units.val_pow_eq_pow_val,
    ← map_pow, hb, map_one, Units.val_one]

theorem normal_twist (ha : IsOfFinOrder a) (hn : (zpowers a).Normal) (b : G) :
    ∃ t : ℤ, b * a * b⁻¹ = a ^ t ∧ IsUnit (t : ZMod (orderOf a)) ∧
      IsCoprime t (orderOf a : ℤ) ∧
      ∀ u : ℤ, b * a * b⁻¹ = a ^ u ↔ u ≡ t [ZMOD (orderOf a : ℤ)] := by
  obtain ⟨t,ht⟩ := mem_zpowers_iff.mp (hn.conj_mem a (mem_zpowers a) b)
  obtain ⟨hu,hc,_⟩ := unit_and_congruence ha ht.symm
  exact ⟨t,ht.symm,hu,hc,fun u => by rw [← ht, eq_comm, zpow_eq_zpow_iff_modEq]⟩

theorem certificate (a : G) (ha : IsOfFinOrder a) :
    (∀ (b : G) (t : ℤ), b * a * b⁻¹ = a ^ t →
      IsUnit (t : ZMod (orderOf a)) ∧ IsCoprime t (orderOf a : ℤ) ∧
      ∀ n : ℕ, b ^ n = 1 → t ^ n ≡ 1 [ZMOD (orderOf a : ℤ)]) ∧
    ((zpowers a).Normal → ∀ b : G,
      ∃ t : ℤ, b * a * b⁻¹ = a ^ t ∧ IsUnit (t : ZMod (orderOf a)) ∧
        IsCoprime t (orderOf a : ℤ) ∧
        ∀ u : ℤ, b * a * b⁻¹ = a ^ u ↔ u ≡ t [ZMOD (orderOf a : ℤ)]) :=
  ⟨fun _ _ h => unit_and_congruence ha h, normal_twist ha⟩

end
end Arche.Lessons.Astra.ClassificationOrders2pPqAndPSquared1.Units
