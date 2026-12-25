import Arche.Lessons.GroupProofs.ExtensionsTransfer2.CycleTelescope
import Arche.Lessons.GroupProofs.ExtensionsTransfer2.ChangeTransversal

/-! The transfer into a central subgroup is a power map. -/

set_option autoImplicit false

namespace Arche.Lessons.GroupProofs.ExtensionsTransfer2.CentralSubgroup

open Shared

variable {G : Type*} [Group G] {H : Subgroup G} {ι κ : Type*} [Fintype ι] {t : ι → G}

/-- Part 1: a central `z` in `H` fixes every index, and each factor is `z`. -/
theorem central_element (ht : IsTransversal H t) {z : G} (hz : z ∈ Subgroup.center G) (hH : z ∈ H) :
    V ht z = Group.Abelianization.of (⟨z, hH⟩ : H) ^ H.index := by
  have h (i : ι) : factor ht z i = ⟨z, hH⟩ :=
    (eq_of_mul_eq ht (j := i) (Subgroup.mem_center_iff.1 hz (t i)).symm).2
  simp only [V, h, Finset.prod_const, Finset.card_univ, card_eq_index ht]

/-- A central subgroup is abelian, so its derived subgroup is trivial. -/
theorem commutator_eq_bot (hc : H ≤ Subgroup.center G) : commutator H = ⊥ := by
  rw [commutator_def, Subgroup.commutator_eq_bot_iff_le_centralizer]
  intro a _
  exact Subgroup.mem_centralizer_iff.2 fun b _ =>
    Subtype.ext (Subgroup.mem_center_iff.1 (hc a.2) b)

/-- For central `H` the factor `xⱼ⁻¹ g^{nⱼ} xⱼ` is `g^{nⱼ}`, and the product over the cycles is `gⁿ`. -/
theorem prod_eq (hc : H ≤ Subgroup.center G) {g : G} (x : κ → G) (n : κ → ℕ)
    (h : ∀ j, (x j)⁻¹ * g ^ n j * x j ∈ H) (s : Finset κ) :
    ∃ m : g ^ (∑ j ∈ s, n j) ∈ H, ∏ j ∈ s, Group.Abelianization.of (⟨_, h j⟩ : H) =
      Group.Abelianization.of (⟨_, m⟩ : H) := by
  have hg (j : κ) : g ^ n j = (x j)⁻¹ * g ^ n j * x j := by
    have := Subgroup.mem_center_iff.1 (hc (h j)) (x j)
    calc g ^ n j = x j * ((x j)⁻¹ * g ^ n j * x j) * (x j)⁻¹ := by group
      _ = _ := by rw [this, mul_inv_cancel_right]
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨by simp, by
      rw [Finset.prod_empty, ← map_one Group.Abelianization.of]
      exact congrArg _ (Subtype.ext (by simp))⟩
  | insert j s hj ih =>
    obtain ⟨m, hm⟩ := ih
    have e : g ^ (∑ i ∈ insert j s, n i) = (x j)⁻¹ * g ^ n j * x j * g ^ (∑ i ∈ s, n i) := by
      rw [Finset.sum_insert hj, pow_add, ← hg]
    refine ⟨e ▸ H.mul_mem (h j) m, ?_⟩
    rw [Finset.prod_insert hj, hm, ← map_mul]
    exact congrArg _ (Subtype.ext e.symm)

/-- grp.extensions.transfer-into-central-subgroup.proof-conjugates-of-central-elements. Let `H` have
finite index `n`, and compute `V` from any left transversal. If `z` in `H` is central in `G`, then
`V(z) = zⁿ H'`. If `H` is central, then `H'` is trivial, `gⁿ` lies in `H` and `V(g)` is its class for
every `g`, and `g ↦ gⁿ` is a homomorphism from `G` to `H`. -/
theorem transfer_central [H.FiniteIndex] (ht : IsTransversal H t) :
    (∀ (z : G) (_ : z ∈ Subgroup.center G) (hH : z ∈ H),
      V ht z = Group.Abelianization.of (⟨z, hH⟩ : H) ^ H.index) ∧
    (H ≤ Subgroup.center G → commutator H = ⊥ ∧
      (∀ g : G, ∃ m : g ^ H.index ∈ H, V ht g = Group.Abelianization.of (⟨_, m⟩ : H)) ∧
      ∃ φ : G →* H, ∀ g, (φ g : G) = g ^ H.index) := by
  refine ⟨fun z hz hH => central_element ht hz hH, fun hc => ?_⟩
  have key (g : G) : ∃ m : g ^ H.index ∈ H, V ht g = Group.Abelianization.of (⟨_, m⟩ : H) := by
    let := Fintype.ofFinite (MulAction.orbitRel.Quotient (Subgroup.zpowers g) (G ⧸ H))
    obtain ⟨hn, h, hV⟩ := CycleTelescope.cycle_formula (cycleReps_out H g)
    rw [hV ι t ht, ← hn]
    exact prod_eq hc _ _ h Finset.univ
  refine ⟨commutator_eq_bot hc, key, MonoidHom.mk' (fun g => ⟨g ^ H.index, (key g).1⟩) ?_,
    fun _ => rfl⟩
  intro a b
  have inj : Function.Injective (Group.Abelianization.of : H →* Group.Abelianization H) := by
    rw [← MonoidHom.ker_eq_bot_iff, Group.Abelianization.ker_of, commutator_eq_bot hc]
  refine inj ?_
  rw [map_mul, ← (key a).2, ← (key b).2, ← (key (a * b)).2, ChangeTransversal.V_mul]

end Arche.Lessons.GroupProofs.ExtensionsTransfer2.CentralSubgroup
