import Arche.Lessons.CertFour.AbDual.Shared

namespace Arche.Lessons.CertFour.AbDual.CharacterBasics
open Shared

/-- The pointwise group structure, built axiom by axiom from `ℂˣ`. -/
abbrev pointwise (G : Type*) [Group G] : CommGroup (G →* ℂˣ) where
  mul χ ψ :=
    { toFun := fun g => χ g * ψ g
      map_one' := by rw [map_one, map_one, mul_one]
      map_mul' := fun g h => by
        rw [map_mul, map_mul]
        exact mul_mul_mul_comm _ _ _ _ }
  one := { toFun := fun _ => 1, map_one' := rfl, map_mul' := fun _ _ => (mul_one 1).symm }
  inv χ :=
    { toFun := fun g => (χ g)⁻¹
      map_one' := by rw [map_one, inv_one]
      map_mul' := fun g h => by rw [map_mul, mul_inv] }
  mul_assoc _ _ _ := MonoidHom.ext fun _ => mul_assoc _ _ _
  mul_comm _ _ := MonoidHom.ext fun _ => mul_comm _ _
  one_mul _ := MonoidHom.ext fun _ => one_mul _
  mul_one _ := MonoidHom.ext fun _ => mul_one _
  inv_mul_cancel _ := MonoidHom.ext fun _ => inv_mul_cancel _
  npow n χ := (powMonoidHom n).comp χ
  npow_zero _ := MonoidHom.ext fun _ => pow_zero _
  npow_succ _ _ := MonoidHom.ext fun _ => pow_succ _ _
  zpow n χ := (zpowGroupHom n).comp χ
  zpow_zero' _ := MonoidHom.ext fun _ => zpow_zero _
  zpow_succ' n χ := MonoidHom.ext fun g => by
    change χ g ^ ((n.succ : ℕ) : ℤ) = χ g ^ (n : ℤ) * χ g
    rw [zpow_natCast, zpow_natCast, pow_succ]
  zpow_neg' n _ := MonoidHom.ext fun _ => zpow_negSucc _ n

/-- Source: `grp.abelian.character.proof-pointwise`. -/
theorem characterGroupProperties (G : Type*) [Group G] :
    (∃ I : CommGroup (G →* ℂˣ), I = (inferInstance : CommGroup (G →* ℂˣ)) ∧
      (∀ (χ ψ : G →* ℂˣ) (g : G), I.mul χ ψ g = χ g * ψ g) ∧
      (∀ g : G, I.one g = 1) ∧ (∀ (χ : G →* ℂˣ) (g : G), I.inv χ g = (χ g)⁻¹)) ∧
    (∀ (χ : G →* ℂˣ) (g : G) (n : ℕ), 0 < n → orderOf g = n →
      (χ g : ℂ) ^ n = 1 ∧ ‖(χ g : ℂ)‖ = 1 ∧
      (starRingEnd ℂ) (χ g : ℂ) = (χ g : ℂ)⁻¹ ∧ (χ g : ℂ)⁻¹ = (χ g⁻¹ : ℂˣ)) ∧
    (Finite G → ∀ (χ : G →* ℂˣ) (g : G), (χ g : ℂ) ^ Nat.card G = 1) ∧
    (∀ (χ : G →* ℂˣ) (n : ℕ), 0 < n → (χ ^ n = 1 ↔ ∀ g : G, χ (g ^ n) = 1)) := by
  have order : ∀ (χ : G →* ℂˣ) (g : G), (χ g : ℂ) ^ orderOf g = 1 := fun χ g => by
    rw [← Units.val_pow_eq_pow_val, ← map_pow, pow_orderOf_eq_one, map_one, Units.val_one]
  refine ⟨⟨pointwise G, ?_, fun _ _ _ => rfl, fun _ => rfl, fun _ _ => rfl⟩, ?_, ?_, ?_⟩
  · exact CommGroup.ext (by ext; rfl)
  · rintro χ g n hn rfl
    have h1 := order χ g
    have habs : ‖(χ g : ℂ)‖ = 1 := by
      have h2 : ‖(χ g : ℂ)‖ ^ orderOf g = 1 := by rw [← norm_pow, h1, norm_one]
      exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) hn.ne').1 h2
    refine ⟨h1, habs, ?_, ?_⟩
    · have h3 : (χ g : ℂ) * (starRingEnd ℂ) (χ g : ℂ) = 1 := by
        rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, habs]; norm_num
      exact eq_inv_of_mul_eq_one_right h3
    · rw [map_inv, Units.val_inv_eq_inv_val]
  · intro _ χ g
    obtain ⟨c, hc⟩ := orderOf_dvd_natCard g
    rw [hc, pow_mul, order, one_pow]
  · intro χ n _
    constructor
    · intro h g
      rw [map_pow]
      exact DFunLike.congr_fun h g
    · intro h
      ext g
      rw [MonoidHom.pow_apply, ← map_pow, h g, MonoidHom.one_apply]

/-- The last sentence: for abelian `G` the condition is triviality on the subgroup `G^n`. -/
theorem pow_eq_one_iff_perp (G : Type*) [CommGroup G] (n : ℕ) (hn : 0 < n) (χ : Dual G) :
    χ ^ n = 1 ↔ χ ∈ perp (pows G n) := by
  rw [(characterGroupProperties G).2.2.2 χ n hn, mem_perp]
  constructor
  · rintro h _ ⟨g, rfl⟩
    exact h g
  · intro h g
    exact h _ ⟨g, rfl⟩

/-- Source: `grp.abelian.character.proof-pointwise`, with the sentence on abelian groups. -/
theorem characterGroup :
    (∀ (G : Type*) [Group G],
      (∃ I : CommGroup (G →* ℂˣ), I = (inferInstance : CommGroup (G →* ℂˣ)) ∧
        (∀ (χ ψ : G →* ℂˣ) (g : G), I.mul χ ψ g = χ g * ψ g) ∧
        (∀ g : G, I.one g = 1) ∧ (∀ (χ : G →* ℂˣ) (g : G), I.inv χ g = (χ g)⁻¹)) ∧
      (∀ (χ : G →* ℂˣ) (g : G) (n : ℕ), 0 < n → orderOf g = n →
        (χ g : ℂ) ^ n = 1 ∧ ‖(χ g : ℂ)‖ = 1 ∧
        (starRingEnd ℂ) (χ g : ℂ) = (χ g : ℂ)⁻¹ ∧ (χ g : ℂ)⁻¹ = (χ g⁻¹ : ℂˣ)) ∧
      (Finite G → ∀ (χ : G →* ℂˣ) (g : G), (χ g : ℂ) ^ Nat.card G = 1) ∧
      (∀ (χ : G →* ℂˣ) (n : ℕ), 0 < n → (χ ^ n = 1 ↔ ∀ g : G, χ (g ^ n) = 1))) ∧
    (∀ (G : Type*) [CommGroup G] (n : ℕ), 0 < n → ∀ χ : Dual G,
      χ ^ n = 1 ↔ χ ∈ perp (pows G n)) :=
  ⟨fun G _ => characterGroupProperties G, fun G _ n hn χ => pow_eq_one_iff_perp G n hn χ⟩

end Arche.Lessons.CertFour.AbDual.CharacterBasics
