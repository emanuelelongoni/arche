import Arche.Lessons.ModularRepresentations.PGroups

namespace Arche.Lessons.ModularRepresentations.ProjectiveDimension

open MonoidAlgebra Module Shared
noncomputable section
universe u v w

/-! ### Step 1: a projective module stays projective over a subgroup -/
section Restriction
variable (k : Type*) [CommRing k] {G : Type*} [Group G] (H : Subgroup G)

theorem coeff_incl (a : k[H]) (h : H) : (incl k H a).coeff (h : G) = a.coeff h := by
  induction a using MonoidAlgebra.induction_linear with
  | zero => simp
  | add a b ha hb => rw [map_add, coeff_add, coeff_add, add_apply, add_apply, ha, hb]
  | single g c => classical simp [incl, coeff_single, Finsupp.single_apply]

theorem coeff_incl_notMem (a : k[H]) {g : G} (hg : g ∉ H) : (incl k H a).coeff g = 0 := by
  induction a using MonoidAlgebra.induction_linear with
  | zero => simp
  | add a b ha hb => rw [map_add, coeff_add, add_apply, ha, hb, add_zero]
  | single h c =>
    classical
    have : (h : G) ≠ g := fun e => hg (e ▸ h.2)
    simp [incl, this]

/-- The group is the union of the cosets `H g`. -/
abbrev Cosets := Quotient (QuotientGroup.rightRel H)

theorem mem_of_coset (g : G) : g * (Quotient.out (Quotient.mk (QuotientGroup.rightRel H) g))⁻¹ ∈ H :=
  QuotientGroup.rightRel_apply.mp (Quotient.exact (Quotient.out_eq _))

/-- The elements of one coset `H g` span a free `k[H]`-module with the generator `g`, and `k[G]` is
their direct sum. -/
theorem free_groupAlgebra : Module.Free k[H] k[G] := by
  let b : Cosets H → k[G] := fun q => single q.out 1
  have ind : LinearIndependent k[H] b := by
    rw [linearIndependent_iff']
    intro s a ha q hq
    apply coeff_injective
    ext h
    have e := congrArg (fun x : k[G] => x.coeff ((h : G) * q.out)) ha
    simp only [coeff_sum, sum_apply, coeff_zero, FunLike.coe_zero, Pi.zero_apply] at e
    rw [Finset.sum_eq_single q] at e
    · change (incl k H (a q) * single q.out 1).coeff _ = 0 at e
      rwa [coeff_mul_single_apply, mul_inv_cancel_right, mul_one, coeff_incl] at e
    · intro d _ hd
      change (incl k H (a d) * single d.out 1).coeff ((h : G) * q.out) = 0
      rw [coeff_mul_single_apply, coeff_incl_notMem, zero_mul]
      intro hm
      refine hd ?_
      rw [← Quotient.out_eq d, ← Quotient.out_eq q]
      refine Quotient.sound (QuotientGroup.rightRel_apply.mpr ?_)
      rw [mul_assoc] at hm
      exact (H.mul_mem_cancel_left h.2).mp hm
    · exact fun h => absurd hq h
  have span : ⊤ ≤ Submodule.span k[H] (Set.range b) := by
    intro x _
    induction x using MonoidAlgebra.induction_linear with
    | zero => exact zero_mem _
    | add x y hx hy => exact add_mem (hx trivial) (hy trivial)
    | single g c =>
      have e : (single g c : k[G]) = (single ⟨_, mem_of_coset H g⟩ c : k[H]) • b (Quotient.mk _ g) := by
        change _ = incl k H (single _ c) * single _ 1
        simp [incl, single_mul_single]
      rw [e]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, rfl⟩)
  exact Module.Free.of_basis (Basis.mk ind span)

/-- Step 1. -/
theorem projective_res (P : Type*) [AddCommGroup P] [Module k[G] P] [Module k[H] P]
    [IsScalarTower k[H] k[G] P] [hP : Module.Projective k[G] P] : Module.Projective k[H] P := by
  have := free_groupAlgebra k H
  -- `P` is a direct summand of a free `k[G]`-module, and this is free over `k[H]`
  obtain ⟨s, hs⟩ := hP.out
  have : Module.Projective k[H] (P →₀ k[G]) := inferInstance
  exact Module.Projective.of_split (s.restrictScalars k[H])
    ((Finsupp.linearCombination k[G] (id : P → P)).restrictScalars k[H]) (LinearMap.ext hs)
end Restriction

variable (p : ℕ) [Fact p.Prime] (K : Type u) [Field K] [CharP K p] (G : Type v) [Group G] [Finite G]

/-- Step 2. -/
theorem dvd_finrank (a m : ℕ) (hG : Nat.card G = p ^ a * m) (hm : ¬ p ∣ m)
    (P : Type w) [AddCommGroup P] [Module K[G] P] [Module K P] [IsScalarTower K K[G] P]
    [FiniteDimensional K P] [Module.Projective K[G] P] : p ^ a ∣ finrank K P := by
  let H : Sylow p G := default
  have card : Nat.card H = p ^ a := by
    rw [H.card_eq_multiplicity, hG]
    congr 1
    have hp := (Fact.out : p.Prime)
    have m0 : m ≠ 0 := fun h => hm (h ▸ dvd_zero p)
    rw [Nat.factorization_mul (pow_ne_zero _ hp.ne_zero) m0, add_apply, hp.factorization_pow,
      Finsupp.single_eq_same, Nat.factorization_eq_zero_of_not_dvd hm, add_zero]
  let : Module K[H] P := Module.compHom P (incl K (H : Subgroup G))
  have tower : IsScalarTower K[H] K[G] P := isScalarTower_res K (H : Subgroup G) P
  have towerK : IsScalarTower K K[H] P := isScalarTower_base K (H : Subgroup G) P
  have : Module.Projective K[H] P := projective_res K (H : Subgroup G) P
  have : Module.Finite K[H] P := Module.Finite.of_restrictScalars_finite K K[H] P
  have : Module.Free K[H] P := PGroups.free_of_projective p K H.isPGroup P
  have dimH : finrank K K[H] = p ^ a := by
    have := Fintype.ofFinite H
    rw [(MonoidAlgebra.coeffLinearEquiv K).finrank_eq, finrank_finsupp_self, ← card,
      Nat.card_eq_fintype_card]
  let b := Module.Free.chooseBasis K[H] P
  rw [(b.equivFun.restrictScalars K).finrank_eq, finrank_pi_fintype, Finset.sum_const, dimH,
    smul_eq_mul]
  exact dvd_mul_left _ _

/-- grp.modular-representations.projective-dimension.proof: the full power of `p` divides the
dimension, and if `p` divides `|G|`, the module of dimension 1 with the identity action is not
projective. -/
theorem projectiveDimension :
    (∀ a m : ℕ, Nat.card G = p ^ a * m → ¬ p ∣ m →
      ∀ (P : Type w) [AddCommGroup P] [Module K[G] P] [Module K P] [IsScalarTower K K[G] P],
        FiniteDimensional K P → Module.Projective K[G] P → p ^ a ∣ finrank K P) ∧
    (p ∣ Nat.card G →
      letI : Module K[G] K := Module.compHom K (PGroups.ε K G)
      (∀ (g : G) (x : K), (single g 1 : K[G]) • x = x) ∧ ¬ Module.Projective K[G] K) := by
  refine ⟨fun a m hG hm P _ _ _ _ _ _ => dvd_finrank p K G a m hG hm P, fun hp => ?_⟩
  let act : Module K[G] K := Module.compHom K (PGroups.ε K G)
  have val (x : K[G]) (y : K) : x • y = PGroups.ε K G x * y := rfl
  refine ⟨fun g x => by rw [val, PGroups.ε_single, one_mul], fun proj => ?_⟩
  have : IsScalarTower K K[G] K := ⟨fun c x y => by
    rw [val, val, smul_eq_mul, ← mul_assoc]
    congr 1
    exact map_smul (MonoidAlgebra.lift K K G 1) c x⟩
  have pp := (Fact.out : p.Prime)
  obtain ⟨a, m, hm, e⟩ := Nat.exists_eq_pow_mul_and_not_dvd
    (Nat.card_pos (α := G)).ne' p pp.ne_one
  have h := dvd_finrank p K G a m e hm K
  rw [finrank_self, Nat.dvd_one] at h
  rw [e, h, one_mul] at hp
  exact hm hp

end
end Arche.Lessons.ModularRepresentations.ProjectiveDimension
