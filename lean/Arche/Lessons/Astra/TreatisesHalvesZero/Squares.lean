import Mathlib

namespace Arche.Lessons.Astra.TreatisesHalvesZero.Squares

open Finset
variable {p : ℕ} [Fact p.Prime]

private def groupOf (a : ZMod p) : Finset (ZMod p) := {a, -a, a⁻¹, -a⁻¹}

private lemma same {a b : ZMod p} : b ∈ groupOf a ↔ groupOf b = groupOf a := by
  constructor
  · simp only [groupOf, mem_insert, mem_singleton]
    rintro (rfl | rfl | rfl | rfl) <;> ext x <;> simp [inv_neg] <;> tauto
  · intro h
    rw [← h]
    simp [groupOf]

private lemma four (ho : Odd p) {a : ZMod p}
    (h : a ≠ 0) (h₁ : a^2 ≠ 1) (h₂ : a^2 ≠ -1) : #(groupOf a) = 4 := by
  have ha : a ≠ a⁻¹ := fun e => h₁ (by rw [sq]; nth_rw 1 [e]; exact inv_mul_cancel₀ h)
  have hb : a ≠ -a⁻¹ := fun e => h₂ (by rw [sq]; nth_rw 1 [e]; simp [h])
  have hc : -a ≠ a⁻¹ := fun e => hb (neg_eq_iff_eq_neg.mp e)
  simp [groupOf, card_insert_of_notMem, ZMod.ne_neg_self ho h,
    ZMod.ne_neg_self ho (inv_ne_zero h), ha, hb, hc]

private lemma count (ho : Odd p) (S : Finset (ZMod p))
    (hS : ∀ a, a ∈ S ↔ a ≠ 0 ∧ a^2 ≠ 1 ∧ a^2 ≠ -1) : 4 ∣ #S := by
  rw [card_eq_sum_card_fiberwise (f := groupOf) (t := S.image groupOf)
    (fun x hx => mem_image_of_mem _ hx)]
  apply dvd_sum
  intro b hb
  obtain ⟨a, ha, rfl⟩ := mem_image.mp hb
  obtain ⟨h, h₁, h₂⟩ := (hS a).mp ha
  have hi : (a⁻¹)^2 ≠ 1 := by rw [inv_pow]; simpa using h₁
  have hj : (a⁻¹)^2 ≠ -1 := by
    rw [inv_pow]
    intro he
    apply h₂
    simpa using congrArg Inv.inv he
  have sub : groupOf a ⊆ S := by
    intro x hx
    simp only [groupOf, mem_insert, mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl <;> simp [hS, h, h₁, h₂, -inv_pow, hi, hj]
  have e : S.filter (fun x => groupOf x = groupOf a) = groupOf a := by
    ext x
    rw [mem_filter, ← same]
    exact and_iff_right_of_imp (fun hx => sub hx)
  rw [e, four ho h h₁ h₂]

private lemma grouping (ho : Odd p) : (∃ k : ZMod p, k^2 = -1) ↔ p % 4 = 1 := by
  have hn := ZMod.ne_neg_self ho (one_ne_zero : (1 : ZMod p) ≠ 0)
  have size (S : Finset (ZMod p))
      (hs : ∀ a, a ∈ S ↔ a = 0 ∨ a^2 = 1 ∨ a^2 = -1) : 4 ∣ p - #S ∧ #S ≤ p := by
    have hc := count ho Sᶜ (by intro a; simp [hs])
    have hl := card_le_univ S
    rw [card_compl, ZMod.card] at hc
    rw [ZMod.card] at hl
    exact ⟨hc, hl⟩
  by_cases hk : ∃ k : ZMod p, k^2 = -1
  · rw [iff_true_intro hk, true_iff]
    obtain ⟨k, hk⟩ := hk
    have h₀ : k ≠ 0 := by intro e; simp [e] at hk
    have h₁ : k ≠ 1 := by intro e; apply hn; simpa [e] using hk
    have h₂ : k ≠ -1 := by intro e; apply hn; simpa [e] using hk
    have h := size {k, -k, 0, 1, -1} (by
      intro a
      rw [← hk, sq_eq_sq_iff_eq_or_eq_neg]
      simp [hk]
      tauto)
    have h₃ : -k ≠ 1 := fun e => h₂ (neg_eq_iff_eq_neg.mp e)
    simp [card_insert_of_notMem, hn, ZMod.ne_neg_self ho h₀, h₀, h₁, h₂, h₃] at h
    omega
  · push Not at hk
    have h := size {0, 1, -1} (by intro a; simp [hk a])
    simp [card_insert_of_notMem, hn] at h
    simp only [not_exists.mpr hk, false_iff]
    omega
