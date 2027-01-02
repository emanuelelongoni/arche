import Arche.Lessons.GroupSeries.RemakCentralAutomorphisms
import Arche.Lessons.GroupSeries.IndecomposableCyclic
import Arche.Lessons.CertFour.AbDual.SizeOfKilledSubgroup

namespace Arche.Lessons.Astra.SeriesKrullRemakSchmidt1.Abelian
open Arche.Lessons.GroupSeries Defs RemakDecompositionTools
open Arche.Lessons.CertFour.AbDual Shared SizeOfKilledSubgroup
open Finset

variable {a b : ℕ} {A : Fin a → Type*} {B : Fin b → Type*}
  [∀ i, CommGroup (A i)] [∀ i, CommGroup (B i)]
  [∀ i, IsCyclic (A i)] [∀ i, IsCyclic (B i)]

def Same (q : Fin a → ℕ) (r : Fin b → ℕ) : Prop :=
  a = b ∧ ∃ σ : Fin a ≃ Fin b, ∀ i, q i = r (σ i)

private theorem reorder (h : Same (fun i => Nat.card (A i)) (fun j => Nat.card (B j))) :
    Nonempty ((∀ i, A i) ≃* (∀ j, B j)) := by
  obtain ⟨_, σ, hσ⟩ := h
  let f : (∀ j, B j) ≃* (∀ i, B (σ i)) :=
    { (Equiv.piCongrLeft B σ).symm with map_mul' := fun _ _ => rfl }
  exact ⟨(MulEquiv.piCongrRight fun i => mulEquivOfCyclicCardEq (hσ i)).trans f.symm⟩

private theorem coordinates {G : Type*} [CommGroup G] (e : (∀ i, A i) ≃* G) :
    ∃ H : Fin a → Subgroup G, IsInternalProduct H ∧
      (∀ i, IsCyclic (H i)) ∧ ∀ i, Nat.card (H i) = Nat.card (A i) := by
  let f := fun i => e.toMonoidHom.comp (MonoidHom.mulSingle A i)
  let H := fun i => (f i).range
  refine ⟨H, ⟨fun _ => inferInstance, ?_, ?_⟩,
    fun i => isCyclic_of_surjective _ (f i).rangeRestrict_surjective,
    fun i => Nat.card_range_of_injective (f := f i) (e.injective.comp (Pi.mulSingle_injective i))⟩
  · rw [iSupIndep_def]
    intro i
    let π : G →* A i := ⟨⟨fun g => e.symm g i, by simp⟩, by simp⟩
    have le : (⨆ j, ⨆ _ : j ≠ i, H j) ≤ π.ker := by
      refine iSup₂_le fun j h => ?_
      rintro _ ⟨x,rfl⟩
      change e.symm (e (Pi.mulSingle j x)) i = 1
      rw [e.symm_apply_apply, Pi.mulSingle_eq_of_ne h.symm]
    apply Subgroup.disjoint_def.mpr
    rintro _ ⟨x,rfl⟩ hx
    have h : e.symm (e (Pi.mulSingle i x)) i = 1 := le hx
    rw [e.symm_apply_apply, Pi.mulSingle_eq_same] at h
    rw [h, map_one]
  · apply top_unique
    intro y _
    obtain ⟨x,rfl⟩ := e.surjective y
    rw [← Finset.univ_prod_mulSingle x, map_prod]
    exact Subgroup.prod_mem _ fun i _ => (le_iSup H i) (show e (Pi.mulSingle i (x i)) ∈ H i from
      ⟨x i, rfl⟩)

private theorem remak {G : Type*} [CommGroup G] [Finite G] {H : Fin a → Subgroup G}
    (h : IsInternalProduct H) (c : ∀ i, IsCyclic (H i)) (q : ∀ i, IsPrimePow (Nat.card (H i))) :
    IsRemak H :=
  ⟨h.normal, fun i => IndecomposableCyclic.indecomposable_of_isPrimePow (q i), h.indep, h.gen⟩

theorem general (ha : ∀ i, IsPrimePow (Nat.card (A i))) (hb : ∀ j, IsPrimePow (Nat.card (B j))) :
    Nonempty ((∀ i, A i) ≃* (∀ j, B j)) ↔
      Same (fun i => Nat.card (A i)) (fun j => Nat.card (B j)) := by
  refine ⟨?_, reorder⟩
  rintro ⟨e⟩
  have : ∀ i, Finite (B i) := fun i => Nat.finite_of_card_ne_zero (hb i).one_lt.ne_zero
  obtain ⟨H,hH,cH,oH⟩ := coordinates e
  obtain ⟨K,hK,cK,oK⟩ := coordinates (MulEquiv.refl (∀ i, B i))
  obtain ⟨mx,mn⟩ := RemakCentralAutomorphisms.conditions_of_finite (G := ∀ i, B i) fun N => N.Normal
  obtain ⟨σ, _, pairs⟩ := exchange mx mn (remak hH cH fun i => oH i ▸ ha i)
    (remak hK cK fun i => oK i ▸ hb i)
  refine ⟨by simpa using Fintype.card_congr σ, σ, fun i => ?_⟩
  dsimp only
  rw [← oH, ← oK]
  exact Nat.card_congr ((pairs i).equiv _)

private def n {r : ℕ} (q : Fin r → ℕ) (p k : ℕ) :=
  (univ.filter fun i => p ^ k ∣ q i).card

private lemma multiplicity {r : ℕ} (q : Fin r → ℕ) (hq : ∀ i, IsPrimePow (q i))
    (p k : ℕ) (hp : p.Prime) (hk : 0 < k) :
    Fintype.card {i // q i = p^k} + n q p (k+1) = n q p k := by
  have eq (i : Fin r) : p^k ∣ q i ∧ ¬p^(k+1) ∣ q i ↔ q i = p^k := by
    obtain ⟨l,d,hl,_,e⟩ := hq i
    rw [← e]
    by_cases he : p = l
    · subst l
      rw [Nat.pow_dvd_pow_iff_le_right hp.one_lt, Nat.pow_dvd_pow_iff_le_right hp.one_lt,
        (pow_right_injective₀ hp.pos hp.ne_one).eq_iff]
      omega
    · have nd : ¬p^k ∣ l^d := fun h => he ((Nat.prime_dvd_prime_iff_eq hp hl.nat_prime).mp
        (hp.dvd_of_dvd_pow ((dvd_pow_self p hk.ne').trans h)))
      exact iff_of_false (fun h => nd h.1) (fun h => nd h.symm.dvd)
  unfold n
  rw [Fintype.card_subtype, add_comm]
  have e := Finset.card_filter_add_card_filter_not (s := univ.filter fun i => p^k ∣ q i)
    (fun i => p^(k+1) ∣ q i)
  have nested (i) : p^k ∣ q i ∧ p^(k+1) ∣ q i ↔ p^(k+1) ∣ q i :=
    and_iff_right_of_imp fun h => (pow_dvd_pow p (Nat.le_succ k)).trans h
  simpa only [filter_filter, eq, nested] using e

private lemma step (ha : ∀ i, IsPrimePow (Nat.card (A i))) (p k : ℕ) (hp : p.Prime) :
    Nat.card (tors (∀ i, A i) (p^(k+1))) =
      p ^ n (fun i => Nat.card (A i)) p (k+1) * Nat.card (tors (∀ i, A i) (p^k)) := by
  have : ∀ i, Finite (A i) := fun i => Nat.finite_of_card_ne_zero (ha i).one_lt.ne_zero
  obtain ⟨H,hH,cH,oH⟩ := coordinates (MulEquiv.refl (∀ i, A i))
  simpa only [n, oH] using card_step hH cH (fun _ => inferInstance)
    (fun i => oH i ▸ ha i) p hp k

theorem counting (ha : ∀ i, IsPrimePow (Nat.card (A i))) (hb : ∀ j, IsPrimePow (Nat.card (B j))) :
    Nonempty ((∀ i, A i) ≃* (∀ j, B j)) ↔
      Same (fun i => Nat.card (A i)) (fun j => Nat.card (B j)) := by
  refine ⟨?_, reorder⟩
  rintro ⟨e⟩
  have : ∀ i, Finite (B i) := fun i => Nat.finite_of_card_ne_zero (hb i).one_lt.ne_zero
  have torsEq (m : ℕ) : Nat.card (tors (∀ i, A i) m) = Nat.card (tors (∀ i, B i) m) := by
    apply Nat.card_congr
    apply Equiv.subtypeEquiv e.toEquiv
    intro x
    change x ^ m = 1 ↔ (e x) ^ m = 1
    rw [← map_pow, map_eq_one_iff e e.injective]
  let q := fun i => Nat.card (A i)
  let r := fun j => Nat.card (B j)
  have all (p : ℕ) (hp : p.Prime) (k : ℕ) (hk : 0 < k) : n q p k = n r p k := by
    obtain _ | k := k
    · omega
    have h := step ha p k hp
    rw [torsEq, torsEq, step hb p k hp] at h
    exact pow_right_injective₀ hp.pos hp.ne_one (Nat.mul_right_cancel Nat.card_pos h.symm)
  have equal (x : ℕ) : Fintype.card {i // q i = x} = Fintype.card {j // r j = x} := by
    by_cases h : IsPrimePow x
    · obtain ⟨p,k,hp,hk,rfl⟩ := h
      have h₁ := multiplicity q ha p k hp.nat_prime hk
      have h₂ := multiplicity r hb p k hp.nat_prime hk
      rw [all p hp.nat_prime _ (Nat.succ_pos k), all p hp.nat_prime _ hk] at h₁
      exact Nat.add_right_cancel (h₁.trans h₂.symm)
    · have l (i) : q i ≠ x := fun he => h (he ▸ (ha i : IsPrimePow (q i)))
      have d (j) : r j ≠ x := fun he => h (he ▸ (hb j : IsPrimePow (r j)))
      simp [l, d]
  let fibers := fun x => Fintype.equivOfCardEq (equal x)
  let σ := Equiv.ofFiberEquiv fibers
  exact ⟨by simpa using Fintype.card_congr σ, σ, fun i => (Equiv.ofFiberEquiv_map fibers i).symm⟩

abbrev C (n : ℕ) := Multiplicative (ZMod n)

def Exceptions : Prop :=
  (∀ (G : Type*) [Group G], Nonempty (G × C 1 ≃* G)) ∧
  Nonempty (C 6 ≃* C 2 × C 3)

theorem exceptions : Exceptions :=
  ⟨fun _ _ => ⟨MulEquiv.prodUnique⟩,
    ⟨(AddEquiv.toMultiplicative (ZMod.chineseRemainder (by decide : Nat.Coprime 2 3)).toAddEquiv).trans
      (MulEquiv.prodMultiplicative _ _)⟩⟩

/-- The coordinate version of exchange covers the empty decompositions too. -/
theorem by_exchange (ha : ∀ i, IsPrimePow (Nat.card (A i))) (hb : ∀ j, IsPrimePow (Nat.card (B j))) :
    (Nonempty ((∀ i, A i) ≃* (∀ j, B j)) ↔
      Same (fun i => Nat.card (A i)) (fun j => Nat.card (B j))) ∧ Exceptions :=
  ⟨general ha hb, exceptions⟩

theorem by_counting (ha : ∀ i, IsPrimePow (Nat.card (A i))) (hb : ∀ j, IsPrimePow (Nat.card (B j))) :
    (Nonempty ((∀ i, A i) ≃* (∀ j, B j)) ↔
      Same (fun i => Nat.card (A i)) (fun j => Nat.card (B j))) ∧ Exceptions :=
  ⟨counting ha hb, exceptions⟩

end Arche.Lessons.Astra.SeriesKrullRemakSchmidt1.Abelian
