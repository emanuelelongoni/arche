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
  simp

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


/-- The image of the restricted power map is torsion in the power subgroup.
Types.card_layer_mul counts this image by its kernel. -/
private theorem descend (G : Type u) [CommGroup G] (p j : ℕ) :
    Nat.card (tors G (p ^ (j+1))) =
      Nat.card (tors (pows G p) (p ^ j)) * Nat.card (tors G p) := by
  rw [pow_succ', ← Types.card_layer_mul]
  congr 1
  exact Nat.card_congr
    { toFun := fun x => ⟨⟨x.1, x.2.2⟩, Subtype.ext x.2.1⟩
      invFun := fun x => ⟨x.1.1, congrArg Subtype.val (show x.1 ^ (p ^ j) = 1 from x.2), x.1.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }

/-- For induction we retain any trivial factors with exponent zero. They
contribute 1 to the product and are absent from every positive layer. -/
private theorem first (hp : p.Prime) {Z : Fin m → Subgroup G}
    (hZ : IsInternalProduct Z) (hc : ∀ i, IsCyclic (Z i))
    (e : Fin m → ℕ) (cards : ∀ i, Nat.card (Z i) = p ^ e i) :
    Nat.card (tors G p) = p ^ above e 1 := by
  have gcd (i) : p.gcd (Nat.card (Z i)) = p ^ (if 1 ≤ e i then 1 else 0) := by
    rw [cards]
    split_ifs with h
    · rw [pow_one, Nat.gcd_eq_left (dvd_pow_self p (show e i ≠ 0 by omega))]
    · simp [show e i = 0 by omega]
  rw [card_tors hZ hc (fun _ => inferInstance) p hp.pos,
    Finset.prod_congr rfl (fun i _ => gcd i), Finset.prod_pow_eq_pow_sum]
  simp only [above, Finset.card_filter]

private theorem through (hp : p.Prime) (n : ℕ) (G : Type u) [CommGroup G] [Finite G]
    (bound : Nat.card G ≤ n) (Z : Fin m → Subgroup G)
    (hZ : IsInternalProduct Z) (hc : ∀ i, IsCyclic (Z i))
    (e : Fin m → ℕ) (cards : ∀ i, Nat.card (Z i) = p ^ e i) :
    Formula G p e := by
  induction n generalizing G e with
  | zero => exact (not_lt_of_ge bound (Nat.card_pos (α := G))).elim
  | succ n ih =>
    by_cases small : Nat.card G = 1
    · have one (S : Subgroup G) : Nat.card S = 1 :=
        le_antisymm ((Nat.card_le_card_of_injective S.subtype S.subtype_injective).trans small.le) Nat.card_pos
      have zero (i) : e i = 0 := by
        by_contra h
        exact (Nat.one_lt_pow h hp.one_lt).ne ((one (Z i)).symm.trans (cards i))
      intro k
      rw [one, one]
      simp [above, zero]
    have hfirst := first hp hZ hc e cards
    have live : 0 < above e 1 := by
      by_contra! h
      apply small
      rw [hZ.card]
      apply Finset.prod_eq_one
      intro i _
      have hi : ¬ 1 ≤ e i := fun hi => (not_lt_of_ge h)
        (Finset.card_pos.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩⟩)
      rw [cards, show e i = 0 by omega, pow_zero]
    have smaller : Nat.card (pows G p) < Nat.card G := by
      rw [← card_tors_mul_card_pows G p, hfirst]
      exact lt_mul_of_one_lt_left Nat.card_pos (Nat.one_lt_pow live.ne' hp.one_lt)
    obtain ⟨incl, internal, _⟩ := sub_internal hZ (fun i => pows (Z i) p)
      (pows G p) (pows_mem hZ p)
    let B := fun i => ((pows (Z i) p).map (Z i).subtype).subgroupOf (pows G p)
    let eqv (i) : B i ≃* pows (Z i) p :=
      (Subgroup.subgroupOfEquivOfLe (incl i)).trans
        ((pows (Z i) p).equivMapOfInjective _ (Z i).subtype_injective).symm
    have cyc (i) : IsCyclic (B i) :=
      isCyclic_of_surjective (eqv i).symm.toMonoidHom (eqv i).symm.surjective
    have sizes (i) : Nat.card (B i) = p ^ (e i - 1) := by
      rw [Nat.card_congr (eqv i).toEquiv, card_pows_cyclic _ p hp.pos, cards]
      cases e i with
      | zero => simp
      | succ r =>
        rw [Nat.gcd_eq_left (dvd_pow_self p (Nat.succ_ne_zero r)), pow_succ,
          Nat.mul_div_cancel _ hp.pos, Nat.add_sub_cancel]
    have step := ih (pows G p) (by omega) B internal cyc (fun i => e i - 1) sizes
    intro k
    cases k with
    | zero => simp only [Nat.zero_add, pow_zero, pow_one, hfirst, single, mul_one]
    | succ k =>
      have shifted : above (fun i => e i - 1) (k + 1) = above e (k + 1 + 1) := by
        simp only [above, show ∀ i, (k+1 ≤ e i - 1) ↔ k+1+1 ≤ e i by intro i; omega]
      rw [descend G p (k+1), descend G p k, step k, shifted, mul_assoc]

/-- Induct on group order, applying the induction hypothesis to the p-th powers. -/
theorem powers (G : Type u) [CommGroup G] [Finite G] (hp : p.Prime) :
    UniqueType G p := by
  apply conclude hp
  intro m Z e hZ hc _ cards
  exact through hp (Nat.card G) G le_rfl Z hZ hc e cards

end Arche.Lessons.Astra.AbelianFiniteStructure1.Unique
