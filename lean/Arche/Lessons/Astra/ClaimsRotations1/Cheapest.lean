import Mathlib

namespace Arche.Lessons.Astra.ClaimsRotations1.Cheapest

def price (n : ℕ) : ℚ := 1 - 1 / (n:ℚ)

lemma mono {a b : ℕ} (ha : 0 < a) (h : a ≤ b) : price a ≤ price b :=
  sub_le_sub_left (one_div_le_one_div_of_le (by exact_mod_cast ha) (by exact_mod_cast h)) _

/-- Only triples in four small families can lie at or below the proposed minimum. -/
lemma small {p q r : ℕ} (hp : 2 ≤ p) (pq : p ≤ q) (qr : q ≤ r)
    (h : price p + price q + price r ≤ 2 + 1/42) :
    (p = 2 ∧ q = 2) ∨ (p = 2 ∧ q = 3 ∧ r ≤ 7) ∨
    (p = 2 ∧ q = 4 ∧ r ≤ 4) ∨ (p = 3 ∧ q = 3 ∧ r ≤ 3) := by
  have large {a b c : ℕ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
      (hle : a ≤ p ∧ b ≤ q ∧ c ≤ r) (ht : 2 + 1/42 < price a + price b + price c) : False :=
    (not_lt.mpr ((add_le_add (add_le_add (mono ha hle.1) (mono hb hle.2.1))
      (mono hc hle.2.2)).trans h)) ht
  have t : ¬(3 ≤ p ∧ 3 ≤ q ∧ 4 ≤ r) :=
    fun e => large (by decide +kernel) (by decide +kernel) (by decide +kernel) e (by decide +kernel)
  have f : ¬(2 ≤ p ∧ 4 ≤ q ∧ 5 ≤ r) :=
    fun e => large (by decide +kernel) (by decide +kernel) (by decide +kernel) e (by decide +kernel)
  have s : ¬(2 ≤ p ∧ 3 ≤ q ∧ 8 ≤ r) :=
    fun e => large (by decide +kernel) (by decide +kernel) (by decide +kernel) e (by decide +kernel)
  omega

theorem sorted {p q r : ℕ} (hp : 2 ≤ p) (pq : p ≤ q) (qr : q ≤ r)
    (h : 2 < price p + price q + price r) :
    2 + 1/42 ≤ price p + price q + price r ∧
    (price p + price q + price r = 2 + 1/42 ↔ p = 2 ∧ q = 3 ∧ r = 7) := by
  rcases le_or_gt (price p + price q + price r) (2 + 1/42) with e | e
  · rcases small hp pq qr e with ⟨rfl,rfl⟩ | ⟨rfl,rfl,hr⟩ | ⟨rfl,rfl,hr⟩ | ⟨rfl,rfl,hr⟩
    · have hlt : price r < 1 := sub_lt_self _ (one_div_pos.mpr (by exact_mod_cast (by omega : 0 < r)))
      rw [show price 2 = 1/2 by decide +kernel] at h
      linarith
    · interval_cases r <;> first | decide +kernel | exact absurd h (by decide +kernel)
    · obtain rfl : r = 4 := by omega
      exact absurd h (by decide +kernel)
    · obtain rfl : r = 3 := by omega
      exact absurd h (by decide +kernel)
  · refine ⟨e.le, iff_of_false e.ne' ?_⟩
    rintro ⟨rfl,rfl,rfl⟩
    exact e.ne (by decide +kernel)

theorem certificate {p q r : ℕ} (hp : 2 ≤ p) (hq : 2 ≤ q) (hr : 2 ≤ r)
    (h : 2 < price p + price q + price r) :
    2 + 1/42 ≤ price p + price q + price r ∧
    (price p + price q + price r = 2 + 1/42 ↔ [p,q,r].Perm [2,3,7]) := by
  obtain ⟨a,b,c,he,hb,hc⟩ : ∃ a b c, [p,q,r].Perm [a,b,c] ∧ a ≤ b ∧ b ≤ c := by
    rcases (by omega : (p ≤ q ∧ q ≤ r) ∨ (p ≤ r ∧ r ≤ q) ∨ (q ≤ p ∧ p ≤ r) ∨
      (q ≤ r ∧ r ≤ p) ∨ (r ≤ p ∧ p ≤ q) ∨ (r ≤ q ∧ q ≤ p)) with e|e|e|e|e|e
    · exact ⟨p,q,r,.refl _,e⟩
    · exact ⟨p,r,q,.cons _ (.swap _ _ _),e⟩
    · exact ⟨q,p,r,.swap _ _ _,e⟩
    · exact ⟨q,r,p,.trans (.swap _ _ _) (.cons _ (.swap _ _ _)),e⟩
    · exact ⟨r,p,q,.trans (.cons _ (.swap _ _ _)) (.swap _ _ _),e⟩
    · exact ⟨r,q,p,List.reverse_perm _ |>.symm,e⟩
  have ha : 2 ≤ a := by
    have := he.symm.mem_iff.mp (List.mem_cons_self (a := a) (l := [b,c]))
    simp at this
    omega
  have ee := (he.map price).sum_eq
  simp [← add_assoc] at ee
  obtain ⟨low,eq⟩ := sorted ha hb hc (ee ▸ h)
  refine ⟨ee.symm ▸ low, fun h' => ?_, fun h' => ?_⟩
  · obtain ⟨rfl,rfl,rfl⟩ := eq.mp (ee.symm.trans h')
    exact he
  · have := (h'.map price).sum_eq
    simp [← add_assoc] at this
    exact this.trans (by decide +kernel)

end Arche.Lessons.Astra.ClaimsRotations1.Cheapest
