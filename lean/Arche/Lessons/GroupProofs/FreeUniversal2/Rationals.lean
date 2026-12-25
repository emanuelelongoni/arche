import Mathlib.GroupTheory.SpecificGroups.Cyclic
import Mathlib.GroupTheory.Finiteness
import Mathlib.Algebra.Order.Ring.Rat
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

set_option autoImplicit false

namespace Arche.Lessons.GroupProofs.FreeUniversal2.Rationals

/-- The common denominator `D` of a finite list of rationals: every member is an integer multiple
of `1 / D`. -/
theorem common_denominator (S : Finset ℚ) :
    AddSubgroup.closure (S : Set ℚ) ≤ AddSubgroup.zmultiples (1 / ((∏ q ∈ S, q.den : ℕ) : ℚ)) := by
  rw [AddSubgroup.closure_le]
  intro q hq
  obtain ⟨c, hc⟩ : q.den ∣ ∏ q ∈ S, q.den := Finset.dvd_prod_of_mem _ hq
  have hD : (∏ q ∈ S, q.den) ≠ 0 := Finset.prod_ne_zero_iff.mpr fun q _ => q.den_nz
  have hc0 : (c : ℚ) ≠ 0 := by
    rintro h
    exact hD (by rw [hc, Nat.cast_eq_zero.mp h, mul_zero])
  refine AddSubgroup.mem_zmultiples_iff.mpr ⟨q.num * c, ?_⟩
  have hd : (q.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr q.den_nz
  rw [hc, zsmul_eq_mul]
  push_cast
  conv_rhs => rw [← Rat.num_div_den q]
  field_simp

/-- Statement 1: a finitely generated subgroup of `ℚ` is cyclic. -/
theorem fg_cyclic (K : AddSubgroup ℚ) (hK : K.FG) : ∃ q : ℚ, K = AddSubgroup.zmultiples q := by
  obtain ⟨S, rfl⟩ := AddSubgroup.isAddFG_iff.mp hK
  -- a subgroup of the cyclic group `(1 / D)ℤ` is cyclic
  set C := AddSubgroup.zmultiples (1 / ((∏ q ∈ S, q.den : ℕ) : ℚ))
  have hle : AddSubgroup.closure (S : Set ℚ) ≤ C := common_denominator S
  have : IsAddCyclic ((AddSubgroup.closure (S : Set ℚ)).addSubgroupOf C) := inferInstance
  have : IsAddCyclic (AddSubgroup.closure (S : Set ℚ)) :=
    isAddCyclic_of_surjective (AddSubgroup.addSubgroupOfEquivOfLe hle)
      (AddSubgroup.addSubgroupOfEquivOfLe hle).surjective
  obtain ⟨q, hq⟩ := (AddSubgroup.isAddCyclic_iff_exists_zmultiples_eq _).mp this
  exact ⟨q, hq.symm⟩

/-- Statement 2: `ℚ` is not finitely generated. -/
theorem not_fg : ¬ (⊤ : AddSubgroup ℚ).FG := by
  intro h
  obtain ⟨q, hq⟩ := fg_cyclic ⊤ h
  have hq0 : q ≠ 0 := by
    rintro rfl
    have h1 : (1 : ℚ) ∈ AddSubgroup.zmultiples (0 : ℚ) := hq ▸ AddSubgroup.mem_top 1
    rw [AddSubgroup.zmultiples_zero_eq_bot, AddSubgroup.mem_bot] at h1
    exact one_ne_zero h1
  have h2 : q / 2 ∈ AddSubgroup.zmultiples q := hq ▸ AddSubgroup.mem_top _
  obtain ⟨c, hc⟩ := AddSubgroup.mem_zmultiples_iff.mp h2
  rw [zsmul_eq_mul] at hc
  have h3 : (c : ℚ) * 2 = 1 := by
    apply mul_right_cancel₀ hq0
    linear_combination 2 * hc
  have h4 : c * 2 = 1 := by exact_mod_cast h3
  omega

/-- Statement 3: `ℚ` has no maximal subgroup. -/
theorem no_maximal (M : AddSubgroup ℚ) (hM : M ≠ ⊤)
    (hmax : ∀ K : AddSubgroup ℚ, M ≤ K → K = M ∨ K = ⊤) : False := by
  -- the quotient has exactly two subgroups
  have hnt : Nontrivial (ℚ ⧸ M) := by
    obtain ⟨q, hq⟩ : ∃ q, q ∉ M := by
      by_contra! h
      exact hM ((AddSubgroup.eq_top_iff' M).mpr h)
    exact ⟨⟨(q : ℚ ⧸ M), 0, fun h => hq ((QuotientAddGroup.eq_zero_iff q).mp h)⟩⟩
  have htwo (L : AddSubgroup (ℚ ⧸ M)) : L = ⊥ ∨ L = ⊤ := by
    have hsurj := QuotientAddGroup.mk'_surjective M
    have hle : M ≤ L.comap (QuotientAddGroup.mk' M) := fun m hm => by
      rw [AddSubgroup.mem_comap, QuotientAddGroup.mk'_apply, (QuotientAddGroup.eq_zero_iff m).mpr hm]
      exact L.zero_mem
    rcases hmax _ hle with h | h
    · left
      rw [← AddSubgroup.map_comap_eq_self_of_surjective hsurj L, h, eq_bot_iff]
      rintro _ ⟨m, hm, rfl⟩
      exact (QuotientAddGroup.eq_zero_iff m).mpr hm
    · right
      rw [← AddSubgroup.map_comap_eq_self_of_surjective hsurj L, h,
        AddSubgroup.map_top_of_surjective _ hsurj]
  -- so it is cyclic of prime order `p`
  have : IsSimpleAddGroup (ℚ ⧸ M) := ⟨fun L _ => htwo L⟩
  have hp : (Nat.card (ℚ ⧸ M)).Prime := IsSimpleAddGroup.prime_card
  set p := Nat.card (ℚ ⧸ M)
  -- `p q ∈ M` for every rational `q`, and every rational is `p` times a rational
  have hmem (q : ℚ) : p • q ∈ M := by
    rw [← QuotientAddGroup.eq_zero_iff, QuotientAddGroup.mk_nsmul]
    exact card_nsmul_eq_zero'
  refine hM ((AddSubgroup.eq_top_iff' M).mpr fun q => ?_)
  have hp0 : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
  have := hmem (q / p)
  rwa [nsmul_eq_mul, mul_div_cancel₀ _ hp0] at this

/-- `grp.free.q-not-finitely-generated.proof-common-denominator`. In the additive group `ℚ` every
finitely generated subgroup is cyclic, `ℚ` is not finitely generated, and there is no maximal
subgroup. -/
theorem rationals :
    (∀ K : AddSubgroup ℚ, K.FG → ∃ q : ℚ, K = AddSubgroup.zmultiples q) ∧
    ¬ AddGroup.FG ℚ ∧
    ¬ ∃ M : AddSubgroup ℚ, M ≠ ⊤ ∧ ∀ K : AddSubgroup ℚ, M ≤ K → K = M ∨ K = ⊤ :=
  ⟨fg_cyclic, fun h => not_fg ((AddGroup.fg_def).mp h), fun ⟨M, h1, h2⟩ => no_maximal M h1 h2⟩

end Arche.Lessons.GroupProofs.FreeUniversal2.Rationals
