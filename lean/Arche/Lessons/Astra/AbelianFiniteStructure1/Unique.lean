import Arche.Lessons.CertFour.AbDual.Types

namespace Arche.Lessons.Astra.AbelianFiniteStructure1.Unique
open Arche.Lessons.CertFour.AbDual Shared SizeOfKilledSubgroup

universe u
variable {p m : ℕ} {G : Type u} [CommGroup G] [Finite G]

def above (e : Fin m → ℕ) (k : ℕ) : ℕ :=
  (Finset.univ.filter fun i => k ≤ e i).card

def Formula (G : Type u) [CommGroup G] (p : ℕ) (e : Fin m → ℕ) : Prop :=
  ∀ k : ℕ, Nat.card (tors G (p ^ (k+1))) =
    p ^ above e (k+1) * Nat.card (tors G (p ^ k))

def Reading (G : Type u) [CommGroup G] (p : ℕ) (e : Fin m → ℕ) : Prop :=
  (∀ k : ℕ, 1 ≤ k →
    above e k = Nat.log p (Nat.card (tors G (p ^ k)) / Nat.card (tors G (p ^ (k-1))))) ∧
    m = Nat.log p (Nat.card (tors G p))

def UniqueType (G : Type u) [CommGroup G] (p : ℕ) : Prop :=
  ∀ {m : ℕ} (Z : Fin m → Subgroup G) (e : Fin m → ℕ),
    IsInternalProduct Z → (∀ i, IsCyclic (Z i)) → (∀ i, 0 < e i) →
    (∀ i, Nat.card (Z i) = p ^ e i) →
    Reading G p e ∧
    ∀ {n : ℕ} (W : Fin n → Subgroup G) (f : Fin n → ℕ),
      IsInternalProduct W → (∀ i, IsCyclic (W i)) → (∀ i, 0 < f i) →
      (∀ i, Nat.card (W i) = p ^ f i) →
      Reading G p f ∧ m = n ∧
      ∃ σ : Fin m ≃ Fin n, ∀ i, e i = f (σ i) ∧ Nat.card (Z i) = Nat.card (W (σ i))

private theorem single (G : Type u) [CommGroup G] [Finite G] :
    Nat.card (tors G 1) = 1 := by
  rw [← Subgroup.eq_bot_iff_card]
  ext
  simp [mem_tors]

private theorem readOff (hp : p.Prime) {e : Fin m → ℕ} (pos : ∀ i, 0 < e i)
    (h : Formula G p e) : Reading G p e := by
  have hlog (k : ℕ) : Nat.log p (Nat.card (tors G (p ^ (k+1))) /
      Nat.card (tors G (p ^ k))) = above e (k+1) := by
    rw [h k, Nat.mul_div_cancel _ Nat.card_pos, Nat.log_pow hp.one_lt]
  constructor
  · rintro (_|k) hk
    · omega
    exact (hlog k).symm
  · have he : above e 1 = m := by
      simp [above, Finset.filter_true_of_mem (fun i _ => show 1 ≤ e i from pos i)]
    simpa only [zero_add, pow_one, pow_zero, single, Nat.div_one, he] using (hlog 0).symm

private theorem exactCount (e : Fin m → ℕ) (k : ℕ) :
    Fintype.card {i // e i = k} = above e k - above e (k+1) := by
  rw [Fintype.card_subtype]
  have h := (Finset.univ.filter fun i => k ≤ e i).card_filter_add_card_filter_not
    (fun i => k+1 ≤ e i)
  rw [Finset.filter_filter, Finset.filter_filter] at h
  simp only [show ∀ i, (k ≤ e i ∧ k+1 ≤ e i) ↔ k+1 ≤ e i by intro i; omega,
    show ∀ i, (k ≤ e i ∧ ¬ k+1 ≤ e i) ↔ e i = k by intro i; omega] at h
  unfold above
  omega

private theorem conclude (hp : p.Prime)
    (all : ∀ {m : ℕ} (Z : Fin m → Subgroup G) (e : Fin m → ℕ),
      IsInternalProduct Z → (∀ i, IsCyclic (Z i)) → (∀ i, 0 < e i) →
      (∀ i, Nat.card (Z i) = p ^ e i) → Formula G p e) :
    UniqueType G p := by
  intro m Z e hZ cZ pe ze
  have re := readOff hp pe (all Z e hZ cZ pe ze)
  refine ⟨re, ?_⟩
  intro n W f hW cW pf wf
  have rf := readOff hp pf (all W f hW cW pf wf)
  have mn := re.2.trans rf.2.symm
  refine ⟨rf, mn, ?_⟩
  have counts (k : ℕ) : above e k = above f k := by
    cases k with
    | zero => simp [above, mn]
    | succ k => exact (re.1 _ (Nat.succ_pos k)).trans (rf.1 _ (Nat.succ_pos k)).symm
  let matchAt (k : ℕ) : {i // e i = k} ≃ {j // f j = k} :=
    Fintype.equivOfCardEq (by rw [exactCount, exactCount, counts, counts])
  let σ := (Equiv.sigmaFiberEquiv e).symm.trans
    ((Equiv.sigmaCongrRight matchAt).trans (Equiv.sigmaFiberEquiv f))
  refine ⟨σ, fun i => ?_⟩
  have hi : e i = f (σ i) := (matchAt (e i) ⟨i, rfl⟩).2.symm
  exact ⟨hi, by rw [ze, wf, hi]⟩

/-- Read all layers directly from the counts of killed elements. -/
theorem killed (G : Type u) [CommGroup G] [Finite G] (hp : p.Prime) :
    UniqueType G p := by
  apply conclude hp
  intro m Z e hZ hc he cards k
  have pp (i) : IsPrimePow (Nat.card (Z i)) := ⟨p, e i, hp.prime, he i, (cards i).symm⟩
  simpa only [cards, Nat.pow_dvd_pow_iff_le_right hp.one_lt, above] using
    card_step hZ hc (fun _ => inferInstance) pp p hp k

end Arche.Lessons.Astra.AbelianFiniteStructure1.Unique
