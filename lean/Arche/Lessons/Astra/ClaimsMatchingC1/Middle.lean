import Mathlib

/-! "Try middle": match consecutive levels by Hall, then join the resulting
chains at the middle level. -/

namespace Arche.Lessons.Astra.ClaimsMatchingC1.Middle

open Finset

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- Local double counting gives Hall's condition: each (k+1)-set has k+1
possible deletions, each deletion can come from at most n-k such sets. -/
lemma downward (k : ℕ) (hk : Fintype.card α ≤ 2 * k + 1) :
    ∃ d : {s : Finset α // s.card = k + 1} → Finset α,
      Function.Injective d ∧ ∀ s, d s ⊆ s.val ∧ (d s).card = k := by
  let L := {s : Finset α // s.card = k + 1}
  let options (s : L) := s.val.image s.val.erase
  have hall (U : Finset L) : U.card ≤ (U.biUnion options).card := by
    let A := U.image (fun s => s.val)
    have hs : (A : Set (Finset α)).Sized (k + 1) := by
      intro t ht
      obtain ⟨s, _, rfl⟩ := mem_image.mp ht
      exact s.property
    have hc : A.card = U.card := card_image_of_injective _ Subtype.val_injective
    have sub : shadow A ⊆ U.biUnion options := by
      intro t ht
      obtain ⟨s, ha, a, h, rfl⟩ := mem_shadow_iff.mp ht
      obtain ⟨x, hx, rfl⟩ := mem_image.mp ha
      exact mem_biUnion.mpr ⟨x, hx, mem_image_of_mem _ h⟩
    rw [← hc]
    apply Nat.le_of_mul_le_mul_right _ (Nat.succ_pos k)
    exact (card_mul_le_card_shadow_mul hs).trans (Nat.mul_le_mul (card_le_card sub) (by omega))
  obtain ⟨d, hi, hd⟩ := (all_card_le_biUnion_card_iff_existsInjective' options).mp hall
  refine ⟨d, hi, fun s => ?_⟩
  obtain ⟨x, hx, eq⟩ := mem_image.mp (hd s)
  rw [← eq, card_erase_of_mem hx, s.property, Nat.add_sub_cancel]
  exact ⟨erase_subset _ _, rfl⟩

/-- The fibres of f are chains on levels m through k, each labelled by
its member of size m. -/
structure Labels (m k : ℕ) (f : Finset α → Finset α) : Prop where
  fixed : ∀ s, s.card = m → f s = s
  rank : ∀ s, m ≤ s.card → s.card ≤ k → (f s).card = m
  chain : ∀ s t, m ≤ s.card → s.card ≤ t.card → t.card ≤ k → f s = f t → s ⊆ t

lemma extend {m k : ℕ} {f : Finset α → Finset α}
    (hf : Labels m k f) (hm : m ≤ k) (hk : Fintype.card α ≤ 2 * k + 1) :
    ∃ g : Finset α → Finset α, Labels m (k + 1) g := by
  obtain ⟨d, hi, hd⟩ := downward k hk
  let g (s : Finset α) := if h : s.card = k + 1 then f (d ⟨s, h⟩) else f s
  have old (s : Finset α) (h : s.card ≤ k) : g s = f s := by
    simp [g, show s.card ≠ k + 1 by omega]
  have new (s : Finset α) (h : s.card = k + 1) : g s = f (d ⟨s, h⟩) := by simp [g, h]
  refine ⟨g, ?_, ?_, ?_⟩
  · intro s hs
    rw [old s (by omega), hf.fixed s hs]
  · intro s hs hs'
    by_cases h : s.card = k + 1
    · rw [new s h]
      have sz := (hd ⟨s, h⟩).2
      exact hf.rank _ (by omega) sz.le
    rw [old s (by omega)]
    exact hf.rank s hs (by omega)
  · intro s t hs hst ht eq
    by_cases H : t.card = k + 1
    · rw [new t H] at eq
      obtain ⟨sub, sz⟩ := hd ⟨t, H⟩
      by_cases h : s.card = k + 1
      · rw [new s h] at eq
        have sz' := (hd ⟨s, h⟩).2
        have le := hf.chain _ _ (hm.trans sz'.ge) (sz'.trans sz.symm).le sz.le eq
        have same := hi (eq_of_subset_of_card_le le (sz.trans sz'.symm).le)
        exact (congrArg Subtype.val same : s = t).le
      rw [old s (by omega)] at eq
      exact (hf.chain _ _ hs (by omega) sz.le eq).trans sub
    rw [old s (by omega), old t (by omega)] at eq
    exact hf.chain s t hs hst (by omega) eq

lemma upper (m : ℕ) (hm : Fintype.card α ≤ 2 * m + 1) (k : ℕ) (hk : m ≤ k) :
    ∃ f : Finset α → Finset α, Labels m k f := by
  induction k, hk using Nat.le_induction with
  | base =>
    refine ⟨id, fun _ _ => rfl, fun _ a b => le_antisymm b a, ?_⟩
    exact fun _ _ _ _ _ eq => le_of_eq eq
  | succ k hk ih =>
    obtain ⟨f, hf⟩ := ih
    exact extend hf hk (by omega)

omit [DecidableEq α] in
lemma Labels.inside {m : ℕ} {f : Finset α → Finset α}
    (hf : Labels m (Fintype.card α) f) (s : Finset α) (hs : m ≤ s.card) :
    f s ⊆ s := by
  have sz := hf.rank s hs (card_le_univ _)
  exact hf.chain _ _ sz.ge (sz.le.trans hs) (card_le_univ _) (hf.fixed _ sz)

/-- Take m = ceil(n/2). Applying downward matching to complements gives
upward matching on levels below m. The two labellings agree at m. -/
lemma join_halves (m : ℕ) (hm : m = Fintype.card α - Fintype.card α / 2) :
    ∃ f : Finset α → Finset α,
      (∀ s, s.card = m → f s = s) ∧ (∀ s, (f s).card = m) ∧
      ∀ s t, s.card ≤ t.card → f s = f t → s ⊆ t := by
  obtain ⟨u, hu⟩ := upper (α := α) m (by omega) (Fintype.card α) (by omega)
  obtain ⟨d, hd⟩ := upper (α := α) (Fintype.card α / 2) (by omega) (Fintype.card α) (by omega)
  let f (s : Finset α) := if m ≤ s.card then u s else (d sᶜ)ᶜ
  have above (s : Finset α) (hs : m ≤ s.card) : f s = u s := ite_eq_left hs
  have below (s : Finset α) (hs : s.card ≤ m) : f s = (d sᶜ)ᶜ := by
    rcases hs.eq_or_lt with h|h
    · rw [above s h.ge, hu.fixed s h, hd.fixed sᶜ (by rw [card_compl]; omega), compl_compl]
    · exact ite_eq_right (not_le.mpr h)
  have large (s : Finset α) (hs : s.card ≤ m) : Fintype.card α / 2 ≤ sᶜ.card := by
    rw [card_compl]; omega
  refine ⟨f, fun s h => (above s h.ge).trans (hu.fixed s h), ?_, ?_⟩
  · intro s
    rcases le_total m s.card with h|h
    · rw [above s h, hu.rank s h (card_le_univ _)]
    · rw [below s h, card_compl, hd.rank _ (large s h) (card_le_univ _), hm]
  · intro s t h eq
    by_cases hs : m ≤ s.card
    · rw [above s hs, above t (hs.trans h)] at eq
      exact hu.chain _ _ hs h (card_le_univ _) eq
    rw [below s (by omega)] at eq
    rcases le_total m t.card with ht|ht
    · rw [above t ht] at eq
      have inc := compl_subset_compl.mpr (hd.inside sᶜ (large s (by omega)))
      rw [compl_compl, eq] at inc
      exact inc.trans (hu.inside t ht)
    rw [below t ht] at eq
    apply compl_subset_compl.mp
    exact hd.chain _ _ (large t ht) (by rw [card_compl, card_compl]; omega)
      (card_le_univ _) (compl_injective eq.symm)

/-- Each subset has a unique chain label. All labels occur, their number
is the middle binomial coefficient and their fibres are chains. -/
theorem partition (α : Type*) [Fintype α] [DecidableEq α] :
    ∃ f : Finset α → Finset α,
      univ.image f = (univ : Finset α).powersetCard (Fintype.card α - Fintype.card α / 2) ∧
      (univ.image f).card = (Fintype.card α).choose (Fintype.card α / 2) ∧
      ∀ s t, f s = f t → s ⊆ t ∨ t ⊆ s := by
  obtain ⟨f, fixed, rank, chain⟩ := join_halves (α := α) _ rfl
  have labels : univ.image f =
      (univ : Finset α).powersetCard (Fintype.card α - Fintype.card α / 2) := by
    ext s
    constructor
    · intro h
      obtain ⟨x, _, rfl⟩ := mem_image.mp h
      exact mem_powersetCard.mpr ⟨subset_univ _, rank x⟩
    · intro h
      exact mem_image.mpr ⟨s, mem_univ _, fixed s (mem_powersetCard.mp h).2⟩
  refine ⟨f, labels, ?_, fun s t h => ?_⟩
  · rw [labels, card_powersetCard, card_univ, Nat.choose_symm (Nat.div_le_self _ _)]
  · exact (le_total s.card t.card).imp (fun l => chain s t l h) (fun l => chain t s l h.symm)

/-- "Try middle". An antichain uses at most one subset of each chain. -/
theorem middle (F : Finset (Finset α)) (anti : ∀ s ∈ F, ∀ t ∈ F, s ⊆ t → s = t) :
    F.card ≤ (Fintype.card α).choose (Fintype.card α / 2) ∧
    ∃ f : Finset α → Finset α,
      (univ.image f).card = (Fintype.card α).choose (Fintype.card α / 2) ∧
      ∀ s t, f s = f t → s ⊆ t ∨ t ⊆ s := by
  obtain ⟨f, _, size, chain⟩ := partition α
  have inj : Set.InjOn f (F : Set (Finset α)) := by
    intro s hs t ht eq
    exact (chain s t eq).elim (anti s hs t ht) (fun h => (anti t ht s hs h).symm)
  refine ⟨?_, f, size, chain⟩
  rw [← size, ← card_image_of_injOn inj]
  exact card_le_card (image_mono f (subset_univ F))

end Arche.Lessons.Astra.ClaimsMatchingC1.Middle
