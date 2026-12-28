import Arche.Lessons.GroupProofs.ExtensionsTransfer2.Shared

/-! The theorem on the transfer: change the transversal and reindex. -/

set_option autoImplicit false

namespace Arche.Lessons.GroupProofs.ExtensionsTransfer2.ChangeTransversal

open Shared

variable {G : Type*} [Group G] {H : Subgroup G} {ι κ : Type*} [Fintype ι] [Fintype κ]

/-- Two transversals with the same numbering, `t'ᵢ = tᵢ kᵢ`: the factor at `i` becomes
`k_{g(i)}⁻¹ hᵢ kᵢ`, and the `k`'s cancel in `H/H'`. -/
theorem change {t t' : ι → G} (ht : IsTransversal H t) (ht' : IsTransversal H t') (k : ι → H)
    (hk : ∀ i, t' i = t i * k i) (g : G) : V ht' g = V ht g := by
  have hf (i : ι) : factor ht' g i = (k (idx ht g i))⁻¹ * factor ht g i * k i := by
    refine (eq_of_mul_eq ht' (j := idx ht g i) ?_).2
    rw [hk, hk, ← mul_assoc, mul_eq ht g i]
    simp [mul_assoc]
  have hp : ∏ i, Group.Abelianization.of (k (idx ht g i)) = ∏ i, Group.Abelianization.of (k i) :=
    Equiv.prod_comp (perm ht g) fun i => Group.Abelianization.of (k i)
  simp only [V, hf, map_mul, map_inv, Finset.prod_mul_distrib, Finset.prod_inv_distrib, hp]
  rw [mul_right_comm, inv_mul_cancel, one_mul]

/-- `V(g)` is the same for any two transversals, however they are numbered. -/
theorem independent {t : ι → G} {s : κ → G} (ht : IsTransversal H t) (hs : IsTransversal H s)
    (g : G) : V hs g = V ht g := by
  obtain ⟨e, hs', he⟩ := exists_numbering ht hs
  rw [← renumber hs e hs' g]
  exact change ht hs' (fun i => ⟨(t i)⁻¹ * s (e i), QuotientGroup.eq.1 (he i)⟩)
    (fun i => by simp) g

/-- `V(gg') = V(g) V(g')`. -/
theorem V_mul {t : ι → G} (ht : IsTransversal H t) (g g' : G) :
    V ht (g * g') = V ht g * V ht g' := by
  have hp : ∏ i, Group.Abelianization.of (factor ht g (idx ht g' i)) = V ht g :=
    Equiv.prod_comp (perm ht g') fun i => Group.Abelianization.of (factor ht g i)
  rw [← hp]
  simp only [V, (idx_factor_mul ht g g' _).2, map_mul, Finset.prod_mul_distrib]

/-- grp.extensions.transfer.proof-change-the-transversal-and-reindex. For a finite left transversal
`(tᵢ)` of `H`: its number of members is the index; the index `g(i)` with `g tᵢ ∈ t_{g(i)} H` exists and is
unique; `i ↦ g(i)` is a permutation and `(gg')(i) = g(g'(i))`; the coset `V(g)` of the product of the
factors in `H` is the same for every order of the factors and for every other transversal; and
`V` is a homomorphism `G → H/H'`. -/
theorem transfer_theorem {t : ι → G} (ht : IsTransversal H t) :
    Fintype.card ι = H.index ∧
    (∀ g i, ∃! j, (t j)⁻¹ * (g * t i) ∈ H) ∧
    (∀ g i, (t (idx ht g i))⁻¹ * (g * t i) ∈ H ∧
      (factor ht g i : G) = (t (idx ht g i))⁻¹ * (g * t i)) ∧
    (∀ g, Function.Bijective (idx ht g)) ∧
    (∀ g g' i, idx ht (g * g') i = idx ht g (idx ht g' i)) ∧
    (∀ (g : G) (n : ℕ) (e : Fin n ≃ ι),
      (Group.Abelianization.of (List.ofFn fun k => factor ht g (e k)).prod : Group.Abelianization H) = V ht g) ∧
    (∀ (s : κ → G) (hs : IsTransversal H s) (g : G), V hs g = V ht g) ∧
    ∃ φ : G →* Group.Abelianization H, ∀ g, φ g = V ht g :=
  ⟨card_eq_index ht, fun _ _ => ht _, fun _ _ => ⟨ix_mem ht _, rfl⟩, fun g => (perm ht g).bijective,
    fun g g' i => (idx_factor_mul ht g g' i).1, fun g _ e => (V_eq_ordered ht g e).symm,
    fun _ hs g => independent ht hs g, MonoidHom.mk' (V ht) (V_mul ht), fun _ => rfl⟩


end Arche.Lessons.GroupProofs.ExtensionsTransfer2.ChangeTransversal
