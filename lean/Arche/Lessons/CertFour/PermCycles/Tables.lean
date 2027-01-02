import Mathlib

namespace Arche.Lessons.CertFour.PermCycles.Tables

open Equiv
open scoped Pointwise

section Blocks

variable (G : Type*) {X : Type*} [Group G] [MulAction G X]

/-- A nonempty set each of whose translates equals it or misses it. -/
def IsBlockOf (B : Set X) : Prop := B.Nonempty ∧ ∀ g : G, g • B = B ∨ Disjoint (g • B) B

/-- A transitive action on at least two points whose only blocks are the singletons and `X`. -/
def Primitive (X : Type*) [MulAction G X] : Prop :=
  MulAction.IsPretransitive G X ∧ Nontrivial X ∧
    ∀ B : Set X, IsBlockOf G B → (∃ x, B = {x}) ∨ B = Set.univ

/-- Source: grp.permutations.block-size-divides-degree.proof-count-the-parts-of-the-block-system. -/
theorem blockSizeDividesDegree [MulAction.IsPretransitive G X] [Finite X] :
    (∀ B : Set X, IsBlockOf G B → B.ncard ∣ Nat.card X) ∧
    ((Nat.card X).Prime → Primitive G X) := by
  classical
  have count (B : Set X) (hB : IsBlockOf G B) : B.ncard ∣ Nat.card X := by
    obtain ⟨⟨b, hb⟩, trans⟩ := hB
    -- two translates that meet are equal
    have meet (g h : G) (x : X) (hg : x ∈ g • B) (hh : x ∈ h • B) : g • B = h • B := by
      have key : (h⁻¹ * g) • B = B := by
        refine (trans _).resolve_right fun d => ?_
        have m : h⁻¹ • x ∈ (h⁻¹ * g) • B := by
          rw [mul_smul]
          exact Set.smul_mem_smul_set hg
        exact Set.disjoint_left.mp d m (Set.mem_smul_set_iff_inv_smul_mem.mp hh)
      calc g • B = h • ((h⁻¹ * g) • B) := by rw [← mul_smul, mul_inv_cancel_left]
        _ = h • B := by rw [key]
    -- the translates cover `X`
    have cover (x : X) : ∃ g : G, x ∈ g • B := by
      obtain ⟨g, rfl⟩ := MulAction.exists_smul_eq G b x
      exact ⟨g, Set.smul_mem_smul_set hb⟩
    choose γ hγ using cover
    let P := Set.range fun g : G => g • B
    let part : X → P := fun x => ⟨γ x • B, γ x, rfl⟩
    have fibre (p : P) : Nat.card {x // part x = p} = B.ncard := by
      obtain ⟨_, g, rfl⟩ := p
      have e : {x | part x = ⟨g • B, g, rfl⟩} = g • B := by
        ext x
        constructor
        · intro h
          have h' : γ x • B = g • B := congrArg Subtype.val h
          exact h' ▸ hγ x
        · intro h
          exact Subtype.ext (meet _ _ x (hγ x) h)
      calc Nat.card {x // part x = ⟨g • B, g, rfl⟩} = (g • B).ncard :=
            congrArg Set.ncard e
        _ = B.ncard := Set.ncard_image_of_injective _ (MulAction.injective g)
    have : Finite P := Finite.of_surjective (fun x : X => part x) (by
      rintro ⟨_, g, rfl⟩
      exact ⟨g • b, Subtype.ext (meet _ _ (g • b) (hγ _) (Set.smul_mem_smul_set hb))⟩)
    have : Fintype P := Fintype.ofFinite P
    have total := Nat.card_congr (Equiv.sigmaFiberEquiv part)
    rw [Nat.card_sigma] at total
    simp only [fibre, Finset.sum_const, smul_eq_mul] at total
    exact ⟨_, total.symm.trans (mul_comm _ _)⟩
  refine ⟨count, fun prime => ⟨inferInstance, ?_, fun B hB => ?_⟩⟩
  · exact Finite.one_lt_card_iff_nontrivial.mp prime.one_lt
  · rcases (Nat.dvd_prime prime).mp (count B hB) with one | all
    · exact Or.inl (Set.ncard_eq_one.mp one)
    · exact Or.inr (Set.eq_of_subset_of_ncard_le (Set.subset_univ B)
        (by rw [Set.ncard_univ, all]))

end Blocks

section CoherentTables

variable {X : Type*} {k n : ℕ}

/-- The permutation that turns row `i` into row `j`. -/
def transition (r : Fin n → (Fin k ≃ X)) (i j : Fin n) : Perm X := (r i).symm.trans (r j)

/-- The transition set of row `i`. -/
def transitionSet (r : Fin n → (Fin k ≃ X)) (i : Fin n) : Set (Perm X) :=
  Set.range (transition r i)

/-- All rows have the same transition set. -/
def Coherent (r : Fin n → (Fin k ≃ X)) : Prop := ∀ i j, transitionSet r i = transitionSet r j

/-- The rows are exactly the arrangements `h r₁` with `h ∈ H`. -/
def RowsAre (r : Fin n → (Fin k ≃ X)) (H : Subgroup (Perm X)) (r₁ : Fin k ≃ X) : Prop :=
  Set.range r = {s | ∃ h ∈ H, s = r₁.trans h}

theorem transition_spec (r : Fin n → (Fin k ≃ X)) (i j : Fin n) :
    (∀ t, transition r i j (r i t) = r j t) ∧
      ∀ π : Perm X, (∀ t, π (r i t) = r j t) → π = transition r i j := by
  refine ⟨fun t => by simp [transition], fun π h => ?_⟩
  ext x
  obtain ⟨t, rfl⟩ := (r i).surjective x
  simp [h, transition]

private theorem of_rows {r : Fin n → (Fin k ≃ X)} {H : Subgroup (Perm X)} {r₁ : Fin k ≃ X}
    (hr : RowsAre r H r₁) (i : Fin n) : transitionSet r i = H := by
  obtain ⟨h, hh, e⟩ := hr.subset ⟨i, rfl⟩
  ext π
  constructor
  · rintro ⟨j, rfl⟩
    obtain ⟨h', hh', e'⟩ := hr.subset ⟨j, rfl⟩
    have : transition r i j = h' * h⁻¹ := by
      ext x
      simp [transition, e, e']
    exact this ▸ H.mul_mem hh' (H.inv_mem hh)
  · intro hπ
    obtain ⟨j, hj⟩ := hr.superset ⟨π * h, H.mul_mem hπ hh, rfl⟩
    refine ⟨j, ?_⟩
    ext x
    simp [transition, e, hj]

private theorem count_rows [Finite X] {r : Fin n → (Fin k ≃ X)} (inj : Function.Injective r)
    {H : Subgroup (Perm X)} {r₁ : Fin k ≃ X} (hr : RowsAre r H r₁) : n = Nat.card H := by
  let f : H → Set.range r := fun h => ⟨r₁.trans h.val, hr.superset ⟨h, h.2, rfl⟩⟩
  have hf : Function.Bijective f := by
    constructor
    · intro a b e
      have e' : r₁.trans a.val = r₁.trans b.val := congrArg Subtype.val e
      apply Subtype.ext
      ext x
      simpa using DFunLike.congr_fun e' (r₁.symm x)
    · rintro ⟨s, hs⟩
      obtain ⟨h, hh, rfl⟩ := hr.subset hs
      exact ⟨⟨h, hh⟩, rfl⟩
  rw [Nat.card_congr (Equiv.ofBijective f hf), Nat.card_congr (Equiv.ofInjective r inj).symm,
    Nat.card_fin]

/-- Source: grp.permutations.coherent-table-is-coset.proof-transition-sets-are-translates.
An arrangement is a bijection `Fin k ≃ X`; a table is an injective list of `n` rows and `z` is the
index of its first row. -/
theorem coherentTableIsCoset (r : Fin n → (Fin k ≃ X)) (inj : Function.Injective r)
    (hn : 0 < n) :
    let z : Fin n := ⟨0, hn⟩
    List.TFAE [Coherent r,
      ∃ i, ∃ H : Subgroup (Perm X), transitionSet r i = H,
      ∀ i, ∃ H : Subgroup (Perm X), transitionSet r i = H,
      ∃ H : Subgroup (Perm X), RowsAre r H (r z)] ∧
    (∀ H : Subgroup (Perm X), RowsAre r H (r z) →
      (∀ i, transitionSet r i = H) ∧ n = Nat.card H ∧ n ∣ k.factorial) ∧
    (∀ (H : Subgroup (Perm X)) (s : Fin k ≃ X),
      (∃ (m : ℕ) (r' : Fin m → (Fin k ≃ X)), 0 < m ∧ Function.Injective r' ∧ RowsAre r' H s) ∧
      ∀ (m : ℕ) (r' : Fin m → (Fin k ≃ X)), Function.Injective r' → RowsAre r' H s →
        Coherent r' ∧ ∀ i, transitionSet r' i = H) ∧
    (∀ r₀ : Fin k ≃ X,
      Function.Bijective (fun s : Fin k ≃ X => (r₀.symm.trans s : Perm X)) ∧
      ∀ H : Subgroup (Perm X), RowsAre r H (r z) ↔
        (fun s : Fin k ≃ X => (r₀.symm.trans s : Perm X)) '' Set.range r =
          MulOpposite.op (r₀.symm.trans (r z) : Perm X) • (H : Set (Perm X))) := by
  intro z
  have : Finite X := Finite.of_equiv _ (r z)
  have ab : Coherent r → ∃ i, ∃ H : Subgroup (Perm X), transitionSet r i = H := by
    intro coh
    have one : (1 : Perm X) ∈ transitionSet r z := ⟨z, by ext x; simp [transition]⟩
    have mul : ∀ a ∈ transitionSet r z, ∀ b ∈ transitionSet r z, a * b ∈ transitionSet r z := by
      rintro a ha _ ⟨l, rfl⟩
      obtain ⟨j, rfl⟩ := (coh z l).subset ha
      exact ⟨j, by ext x; simp [transition]⟩
    let M : Submonoid (Perm X) :=
      { carrier := transitionSet r z, one_mem' := one, mul_mem' := fun {a b} ha hb => mul a ha b hb }
    refine ⟨z, { M with inv_mem' := fun {a} ha => ?_ }, rfl⟩
    -- the finite subgroup test: an inverse is a power
    have h : a⁻¹ = a ^ (orderOf a - 1) := by
      rw [inv_eq_iff_mul_eq_one, ← pow_succ', Nat.sub_add_cancel (orderOf_pos a), pow_orderOf_eq_one]
    change a⁻¹ ∈ M
    rw [h]
    exact M.pow_mem ha _
  have bd : (∃ i, ∃ H : Subgroup (Perm X), transitionSet r i = H) →
      ∃ H : Subgroup (Perm X), RowsAre r H (r z) := by
    rintro ⟨i, H, hH⟩
    have h1 : transition r i z ∈ H := by
      rw [← SetLike.mem_coe, ← hH]; exact ⟨z, rfl⟩
    refine ⟨H, Set.Subset.antisymm ?_ ?_⟩
    · rintro _ ⟨j, rfl⟩
      have h2 : transition r i j ∈ H := by
        rw [← SetLike.mem_coe, ← hH]; exact ⟨j, rfl⟩
      refine ⟨_, H.mul_mem h2 (H.inv_mem h1), ?_⟩
      ext t
      have : (transition r i z)⁻¹ (r z t) = r i t := by
        rw [Perm.inv_eq_iff_eq]; simp [transition]
      rw [Equiv.trans_apply, Perm.mul_apply, this]
      simp [transition]
    · rintro s ⟨h, hh, rfl⟩
      have h3 : h * transition r i z ∈ transitionSet r i := by
        rw [hH]; exact H.mul_mem hh h1
      obtain ⟨j, hj⟩ := h3
      refine ⟨j, ?_⟩
      ext t
      have := DFunLike.congr_fun hj (r i t)
      simpa [transition] using this
  have dc : (∃ H : Subgroup (Perm X), RowsAre r H (r z)) →
      ∀ i, ∃ H : Subgroup (Perm X), transitionSet r i = H :=
    fun ⟨H, hH⟩ i => ⟨H, of_rows hH i⟩
  have da : (∃ H : Subgroup (Perm X), RowsAre r H (r z)) → Coherent r :=
    fun ⟨H, hH⟩ i j => (of_rows hH i).trans (of_rows hH j).symm
  refine ⟨?_, ?_, ?_, ?_⟩
  · tfae_have 1 → 2 := ab
    tfae_have 2 → 4 := bd
    tfae_have 4 → 3 := dc
    tfae_have 4 → 1 := da
    tfae_have 3 → 2 := fun h => ⟨z, h z⟩
    tfae_finish
  · intro H hH
    have c := count_rows inj hH
    refine ⟨of_rows hH, c, ?_⟩
    have l := Subgroup.card_subgroup_dvd_card H
    rwa [← c, Nat.card_perm, Nat.card_congr (r z).symm, Nat.card_fin] at l
  · intro H s
    constructor
    · let e := Finite.equivFin H
      refine ⟨Nat.card H, fun i => s.trans (e.symm i).val, Nat.card_pos, ?_, ?_⟩
      · intro i j hij
        apply e.symm.injective
        apply Subtype.ext
        ext x
        simpa using DFunLike.congr_fun hij (s.symm x)
      · ext t
        constructor
        · rintro ⟨i, rfl⟩
          exact ⟨_, (e.symm i).2, rfl⟩
        · rintro ⟨h, hh, rfl⟩
          exact ⟨e ⟨h, hh⟩, by simp⟩
    · intro m r' _ hr'
      exact ⟨fun i j => (of_rows hr' i).trans (of_rows hr' j).symm, of_rows hr'⟩
  · intro r₀
    have bij : Function.Bijective (fun s : Fin k ≃ X => (r₀.symm.trans s : Perm X)) := by
      constructor
      · intro s t e
        ext u
        simpa using DFunLike.congr_fun e (r₀ u)
      · intro π
        exact ⟨r₀.trans π, by ext x; simp⟩
    refine ⟨bij, fun H => ?_⟩
    have coset : (fun s : Fin k ≃ X => (r₀.symm.trans s : Perm X)) ''
        {s | ∃ h ∈ H, s = (r z).trans h} =
          MulOpposite.op (r₀.symm.trans (r z) : Perm X) • (H : Set (Perm X)) := by
      ext π
      constructor
      · rintro ⟨_, ⟨h, hh, rfl⟩, rfl⟩
        exact ⟨h, hh, rfl⟩
      · rintro ⟨h, hh, rfl⟩
        exact ⟨_, ⟨h, hh, rfl⟩, rfl⟩
    rw [← coset]
    exact (bij.1.image_injective.eq_iff).symm

end CoherentTables

end Arche.Lessons.CertFour.PermCycles.Tables
