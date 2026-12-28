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

private lemma pairs {k : ZMod p} (hk : k^2 = -1) : ∃ a b : ℤ, a^2 + b^2 = (p : ℤ) := by
  let m := p.sqrt
  let f : Fin (m+1) × Fin (m+1) → ZMod p := fun u => u.1.val - k*u.2.val
  obtain ⟨u,v,ne,e⟩ := Fintype.exists_ne_map_eq_of_card_lt f (by
    simp only [Fintype.card_prod, Fintype.card_fin, ZMod.card]
    exact Nat.lt_succ_sqrt p)
  let a := (u.1.val : ℤ) - v.1.val
  let b := (u.2.val : ℤ) - v.2.val
  have he : (a : ZMod p) = k*b := by
    dsimp [f] at e
    dsimp [a,b]
    push_cast
    linear_combination e
  have hd : (p : ℤ) ∣ a^2 + b^2 := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    push_cast
    rw [he, mul_pow, hk]
    ring
  have hp := Fact.out (p := p.Prime)
  have hl : m*m < p := lt_of_le_of_ne (Nat.sqrt_le p)
    (fun e => hp.prime.not_isSquare ⟨m,e.symm⟩)
  have bound (i j : Fin (m+1)) : ((i.val : ℤ) - j.val)^2 < p := by
    have hu : (m : ℤ)*m < p := by exact_mod_cast hl
    have lo : -(m : ℤ) ≤ (i.val : ℤ) - j.val := by omega
    have hi : (i.val : ℤ) - j.val ≤ m := by omega
    nlinarith
  have ha : a^2 < p := bound u.1 v.1
  have hb : b^2 < p := bound u.2 v.2
  have hpos : 0 < a^2 + b^2 := by
    by_contra! h
    have ea : a = 0 := by nlinarith [sq_nonneg b]
    have eb : b = 0 := by nlinarith [sq_nonneg a]
    dsimp [a,b] at ea eb
    exact ne (Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega)))
  refine ⟨a,b,?_⟩
  obtain ⟨t,ht⟩ := hd
  have hp' : (0 : ℤ) < p := by exact_mod_cast hp.pos
  have l : 0 < t := by by_contra! h; nlinarith
  have r : t < 2 := by by_contra! h; nlinarith
  rw [ht, show t = 1 by omega, mul_one]

private lemma converse {a b : ℤ} (e : a^2+b^2 = p) : ∃ k : ZMod p, k^2 = -1 := by
  have he : (a : ZMod p)^2 + (b : ZMod p)^2 = 0 := by
    simpa using congrArg (fun z : ℤ => (z : ZMod p)) e
  by_cases hb : (b : ZMod p) = 0
  · have ha : (a : ZMod p) = 0 := by simpa [hb] using he
    rw [ZMod.intCast_zmod_eq_zero_iff_dvd] at ha hb
    have h : (p : ℤ)^2 ∣ p := by nth_rw 2 [← e]; exact dvd_add (pow_dvd_pow_of_dvd ha 2) (pow_dvd_pow_of_dvd hb 2)
    have hp := (Fact.out (p := p.Prime)).one_lt
    have h' : p^2 ∣ p := by exact_mod_cast h
    have := Nat.le_of_dvd (by omega) h'
    nlinarith
  · refine ⟨a / (b : ZMod p), ?_⟩
    rw [div_pow, div_eq_iff (pow_ne_zero 2 hb)]
    linear_combination he

theorem zero_squares (ho : Odd p) :
    ((∃ k : ZMod p, k^2 = -1) ↔ p % 4 = 1) ∧
    ((∃ a b : ℤ, a^2 + b^2 = p) ↔ p % 4 = 1) ∧
    ∀ a b : ZMod p,
      (∃ c d : ZMod p, (c ≠ 0 ∨ d ≠ 0) ∧ a*c - b*d = 0 ∧ a*d + b*c = 0) ↔
      a^2 + b^2 = 0 := by
  refine ⟨grouping ho, ?_, ?_⟩
  · rw [← grouping ho]
    exact ⟨fun ⟨_,_,e⟩ => converse e, fun ⟨_,hk⟩ => pairs hk⟩
  intro a b
  constructor
  · rintro ⟨c,d,h,e,g⟩
    rcases h with hc | hd
    · apply (mul_eq_zero.mp (show (a^2+b^2)*c = 0 by linear_combination a*e+b*g)).resolve_right hc
    · apply (mul_eq_zero.mp (show (a^2+b^2)*d = 0 by linear_combination a*g-b*e)).resolve_right hd
  · intro hn
    by_cases h : a ≠ 0 ∨ b ≠ 0
    · exact ⟨a,-b, by simpa, by linear_combination hn, by ring⟩
    push Not at h
    exact ⟨1,0,by simp [h]⟩

end Arche.Lessons.Astra.TreatisesHalvesZero.Squares
