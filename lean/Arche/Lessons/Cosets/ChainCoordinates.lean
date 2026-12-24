import Mathlib

/-! Coordinates along a descending subgroup chain, for
grp.series.order-from-factors.proof-normal-form-from-transversals. -/
namespace Arche.Lessons.Cosets.ChainCoordinates

universe u
variable {G : Type u} [Group G] (H : ℕ → Subgroup G)

abbrev Factor (i : ℕ) := H i ⧸ (H (i+1)).subgroupOf (H i)

/-- A tuple of consecutive cosets, starting at inclusion i. -/
def Tuple (i : ℕ) : ℕ → Type u
  | 0 => PUnit
  | n+1 => Factor H i × Tuple (i+1) n

variable (s : ∀ i, Factor H i → H i)

def word (i : ℕ) : (n : ℕ) → Tuple H i n → G
  | 0, _ => 1
  | n+1, p => (s i p.1 : G) * word (i+1) n p.2

variable (down : Antitone H)
    (rep : ∀ i c, (QuotientGroup.mk (s i c) : Factor H i) = c)

include down in
theorem tail_mem (i n : ℕ) (p : Tuple H i n) : word H s i n p ∈ H i := by
  induction n generalizing i with
  | zero => exact (H i).one_mem
  | succ n ih =>
    exact (H i).mul_mem (s i p.1).property (down (Nat.le_succ i) (ih (i+1) p.2))

include down rep in
theorem normalForm (i n : ℕ) (g : G) (hg : g ∈ H i) :
    ∃! p : Tuple H i n, (word H s i n p)⁻¹ * g ∈ H (i+n) := by
  induction n generalizing i g with
  | zero =>
    refine ⟨PUnit.unit, ?_, fun _ _ => rfl⟩
    simpa [word] using hg
  | succ n ih =>
    let c : Factor H i := QuotientGroup.mk (⟨g, hg⟩ : H i)
    let r := (s i c : G)⁻¹ * g
    have hr : r ∈ H (i+1) := by
      have h := QuotientGroup.eq.mp
        (show (QuotientGroup.mk (s i c) : Factor H i) = QuotientGroup.mk (⟨g,hg⟩ : H i) from rep i c)
      exact h
    obtain ⟨t, ht, unique⟩ := ih (i+1) r hr
    rw [show i + (n+1) = i+1+n by omega]
    refine ⟨(c,t), ?_, ?_⟩
    · simpa only [word, mul_inv_rev, mul_assoc, r] using ht
    rintro ⟨d,v⟩ hv
    simp only [word, mul_inv_rev, mul_assoc] at hv
    have hd : (s i d : G)⁻¹ * g ∈ H (i+1) := by
      have h := (H (i+1)).mul_mem (tail_mem H s down (i+1) n v)
        (down (Nat.le_add_right (i+1) n) hv)
      simpa only [mul_inv_cancel_left] using h
    have same : d = c := (rep i d).symm.trans (QuotientGroup.eq.mpr hd)
    subst d
    exact Prod.ext rfl (unique v hv)

include down rep in
noncomputable def coordinates (top : H 0 = ⊤) (n : ℕ) :
    Tuple H 0 n ≃ (G ⧸ H n) := by
  apply Equiv.ofBijective (fun p => QuotientGroup.mk (word H s 0 n p))
  constructor
  · intro p q eq
    have h := normalForm H s down rep 0 n (word H s 0 n q) (by rw [top]; trivial)
    rw [Nat.zero_add] at h
    exact h.unique (QuotientGroup.eq.mp eq) (by simp)
  · intro c
    refine Quotient.inductionOn' c ?_
    intro g
    obtain ⟨p,hp,_⟩ := normalForm H s down rep 0 n g (by rw [top]; trivial)
    rw [Nat.zero_add] at hp
    exact ⟨p, QuotientGroup.eq.mpr hp⟩

theorem tupleCardinal (i n : ℕ) :
    Cardinal.mk (Tuple H i n) = ∏ j ∈ Finset.range n, Cardinal.mk (Factor H (i+j)) := by
  induction n generalizing i with
  | zero => simp [Tuple]
  | succ n ih =>
    rw [Tuple, Cardinal.mk_prod, ih, Finset.prod_range_succ', Nat.add_zero, mul_comm]
    simp only [Nat.add_assoc, Nat.add_comm 1, Nat.add_zero, Cardinal.lift_id]

theorem cardinalProduct (descending : Antitone H) (top : H 0 = ⊤) (n : ℕ) :
    Cardinal.mk (G ⧸ H n) = ∏ i ∈ Finset.range n, Cardinal.mk (Factor H i) := by
  let e := coordinates H (fun _ c => c.out) descending (fun _ c => Quotient.out_eq' c) top n
  simpa only [Nat.zero_add] using (Cardinal.mk_congr e.symm).trans (tupleCardinal H 0 n)

theorem tupleSize (i n : ℕ) :
    Nat.card (Tuple H i n) = ∏ j ∈ Finset.range n, Nat.card (Factor H (i+j)) := by
  induction n generalizing i with
  | zero => simp [Tuple]
  | succ n ih =>
    rw [Tuple, Nat.card_prod, ih, Finset.prod_range_succ', Nat.add_zero, mul_comm]
    simp only [Nat.add_assoc, Nat.add_comm 1, Nat.add_zero]

private theorem finite_iff_card (α : Type u) [Nonempty α] :
    Finite α ↔ Nat.card α ≠ 0 := by
  rw [← Nat.pos_iff_ne_zero, Nat.card_pos_iff, and_iff_right (inferInstance : Nonempty α)]

/-- The order result needs no normality. In a subnormal series the coset
types in the product are exactly the underlying types of the factor groups. -/
theorem orderFromFactors (descending : Antitone H) (top : H 0 = ⊤) (n : ℕ) :
    (Finite (G ⧸ H n) ↔ ∀ i < n, Finite (Factor H i)) ∧
    Nat.card (G ⧸ H n) = ∏ i ∈ Finset.range n, Nat.card (Factor H i) ∧
    (H n = ⊥ → (Finite G ↔ ∀ i < n, Finite (Factor H i)) ∧
      Nat.card G = ∏ i ∈ Finset.range n, Nat.card (Factor H i) ∧
      Nat.card G = ∏ i ∈ (Finset.range n).filter (fun j => Nat.card (Factor H j) ≠ 1),
        Nat.card (Factor H i)) := by
  let e := coordinates H (fun _ c => c.out) descending (fun _ c => Quotient.out_eq' c) top n
  have count : Nat.card (G ⧸ H n) = ∏ i ∈ Finset.range n, Nat.card (Factor H i) := by
    simpa only [Nat.zero_add] using (Nat.card_congr e.symm).trans (tupleSize H 0 n)
  have f : Finite (G ⧸ H n) ↔ ∀ i < n, Finite (Factor H i) := by
    simp only [finite_iff_card, count, Finset.prod_ne_zero_iff, Finset.mem_range]
  refine ⟨f, count, fun last => ?_⟩
  have b : Nat.card (G ⧸ H n) = Nat.card G := by
    rw [last]
    exact Nat.card_congr QuotientGroup.quotientBot.toEquiv
  rw [finite_iff_card, b] at f
  rw [b] at count
  exact ⟨(finite_iff_card G).trans f, count,
    count.trans (Finset.prod_filter_of_ne (fun _ _ h => h)).symm⟩

end Arche.Lessons.Cosets.ChainCoordinates
