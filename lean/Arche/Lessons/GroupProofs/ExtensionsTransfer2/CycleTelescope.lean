import Arche.Lessons.GroupProofs.ExtensionsTransfer2.Shared

/-! The cycle formula for the transfer: the factors of an arbitrary transversal telescope along each
cycle. Independence of the transversal is not used. -/

set_option autoImplicit false

namespace Arche.Lessons.GroupProofs.ExtensionsTransfer2.CycleTelescope

open Shared

variable {G : Type*} [Group G] {H : Subgroup G} {ι κ : Type*} {t : ι → G}

/-- `h_{i_{k-1}} ⋯ h_{i₁} h_{i₀}`, where `i₀ = i` and `i_{l+1} = g(i_l)`. -/
noncomputable def chain (ht : IsTransversal H t) (g : G) (i : ι) : ℕ → H
  | 0 => 1
  | k + 1 => factor ht g ((idx ht g)^[k] i) * chain ht g i k

/-- `gᵏ t_{i₀} = t_{i_k} h_{i_{k-1}} ⋯ h_{i₀}`, by induction on `k`. -/
theorem pow_mul_eq (ht : IsTransversal H t) (g : G) (i : ι) (k : ℕ) :
    g ^ k * t i = t ((idx ht g)^[k] i) * chain ht g i k := by
  induction k with
  | zero => simp [chain]
  | succ k ih =>
    rw [pow_succ', mul_assoc, ih, ← mul_assoc, mul_eq ht g, Function.iterate_succ_apply', chain,
      Subgroup.coe_mul, mul_assoc]

/-- The place `k` of the cycle through the coset `xH` is the index of the coset `gᵏ xH`. -/
theorem iterate_ix (ht : IsTransversal H t) (g x : G) (k : ℕ) :
    (idx ht g)^[k] (ix ht x) = ix ht (g ^ k * x) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih, idx]
    refine ix_congr ht ?_
    have := ix_mem ht (g ^ k * x)
    simpa [mul_assoc, pow_succ'] using this

/-- Once around the cycle: `t_{i₀}⁻¹ gᵐ t_{i₀} = h_{i_{m-1}} ⋯ h_{i₀}`, before any passage to `H/H'`. -/
theorem conj_eq_chain [H.FiniteIndex] (ht : IsTransversal H t) (g x : G) :
    (t (ix ht x))⁻¹ * g ^ cycleLength H g x * t (ix ht x) =
      chain ht g (ix ht x) (cycleLength H g x) := by
  have h : ix ht (g ^ cycleLength H g x * x) = ix ht x :=
    (ix_congr ht (QuotientGroup.eq.1 (pow_cycleLength_smul (H := H) g x).symm)).symm
  rw [mul_assoc, pow_mul_eq ht, iterate_ix, h, inv_mul_cancel_left]

/-- In the abelian group `H/H'` the order of the factors along the cycle is irrelevant. -/
theorem of_chain (ht : IsTransversal H t) (g : G) (i : ι) (m : ℕ) :
    Group.Abelianization.of (chain ht g i m) =
      ∏ k : Fin m, Group.Abelianization.of (factor ht g ((idx ht g)^[k] i)) := by
  rw [Fin.prod_univ_eq_prod_range fun k => Group.Abelianization.of (factor ht g ((idx ht g)^[k] i))]
  induction m with
  | zero => simp [chain]
  | succ m ih => rw [chain, map_mul, ih, Finset.prod_range_succ, mul_comm]

/-- With `x = t_{i₀} k`, the element `x⁻¹ gᵐ x` is the conjugate by `k` in `H` of the product along the
cycle. -/
theorem conj_rep [H.FiniteIndex] (ht : IsTransversal H t) (g x : G) :
    ∃ k : H, x⁻¹ * g ^ cycleLength H g x * x =
      (k⁻¹ * chain ht g (ix ht x) (cycleLength H g x) * k : H) := by
  refine ⟨⟨_, ix_mem ht x⟩, ?_⟩
  simp only [Subgroup.coe_mul, Subgroup.coe_inv, ← conj_eq_chain]
  group

/-- grp.extensions.transfer-cycle-formula.proof-telescope-along-each-cycle. Let `H` have finite index,
`x₁, …, x_r` one element for each cycle of `g` on the left cosets, `nⱼ` the number of cosets in the cycle
of `xⱼ H`. The `nⱼ` add up to the index, `xⱼ⁻¹ g^{nⱼ} xⱼ` lies in `H`, and `V(g)`, computed from any left
transversal, is the product of the classes of these elements. -/
theorem cycle_formula [H.FiniteIndex] [Fintype κ] {g : G} {x : κ → G} (hx : CycleReps H g x) :
    ∑ j, cycleLength H g (x j) = H.index ∧
    ∃ h : ∀ j, (x j)⁻¹ * g ^ cycleLength H g (x j) * x j ∈ H,
      ∀ (ι : Type*) [Fintype ι] (t : ι → G) (ht : IsTransversal H t),
        V ht g = ∏ j, Group.Abelianization.of (⟨_, h j⟩ : H) := by
  refine ⟨sum_cycleLength hx, fun j => ?_, fun ι _ t ht => ?_⟩
  · obtain ⟨k, hk⟩ := conj_rep (out_isTransversal H) g (x j)
    rw [hk]; exact SetLike.coe_mem _
  · let e : (Σ j, Fin (cycleLength H g (x j))) ≃ ι :=
      (Equiv.ofBijective _ (cycle_bijective hx)).trans (toCoset ht).symm
    have he (p) : e p = (idx ht g)^[p.2] (ix ht (x p.1)) := by
      rw [iterate_ix]
      exact (toCoset ht).symm_apply_eq.2 (toCoset_ix ht _).symm
    rw [V, ← e.prod_comp, Fintype.prod_sigma]
    refine Finset.prod_congr rfl fun j _ => ?_
    simp only [he]
    rw [← of_chain]
    obtain ⟨k, hk⟩ := conj_rep ht g (x j)
    rw [Subtype.ext (a1 := ⟨_, _⟩) hk, map_mul, map_mul, map_inv, mul_right_comm, inv_mul_cancel,
      one_mul]

/-- The value `V(g)` of this folder is Mathlib's transfer for the projection `H → H/H'`. -/
theorem V_eq_mathlib [H.FiniteIndex] [Fintype ι] (ht : IsTransversal H t) (g : G) :
    V ht g = MonoidHom.transfer (Group.Abelianization.of : H →* Group.Abelianization H) g := by
  classical
  let := Fintype.ofFinite (Quotient (MulAction.orbitRel (Subgroup.zpowers g) (G ⧸ H)))
  obtain ⟨-, h, hV⟩ := cycle_formula (cycleReps_out H g)
  rw [MonoidHom.transfer_eq_prod_quotient_orbitRel_zpowers_quot, hV ι t ht]
  refine Finset.prod_congr rfl fun q _ => congrArg _ (Subtype.ext ?_)
  simp only [cycleLength_eq, QuotientGroup.out_eq']

end Arche.Lessons.GroupProofs.ExtensionsTransfer2.CycleTelescope
