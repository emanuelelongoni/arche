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
