import Arche.Lessons.Astra.PermutationsBoxesAndNails1.Shared
import Arche.Developments.HundredBoxes.Claim1

set_option autoImplicit false
namespace Arche.Lessons.Astra.PermutationsBoxesAndNails1.Loops
noncomputable section

open Equiv Finset Function Shared Arche.Developments.HundredBoxes.Claim1
variable {X : Type*} [LinearOrder X] [Fintype X]

/-- At a fresh turn b is the person's number; thereafter b is the last slip.
If the budget runs out, the least closed box is opened. -/
def follow (m : ℕ) : Pick X where
  next _ B p b k := if k < m ∧ b ∈ B then b else first B p
  fresh _ B p b k h := by split <;> first | exact ‹_ ∧ _›.2 | exact first_mem h p
  known _ _ _ _ _ _ _ := rfl

lemma cycle_eq (s : Perm X) {x y : X} (h : s.SameCycle x y) : cyc s x = cyc s y := by
  ext z
  simp only [cyc, mem_filter, mem_univ, true_and]
  exact ⟨fun a => h.symm.trans a, fun a => h.trans a⟩

lemma turn (s : Perm X) (m n : ℕ) (B : Finset X) (p b : X) (k : ℕ)
    (size : B.card = n) (hb : b ∈ B) (step : b = s^[k] p)
    (closed : ∀ t ∈ B.image s, t ≠ p → t ∈ B.erase b)
    (h : Good m (B.image s) p k (trace (follow m) s n B p b k)) :
    ∀ x ∈ B, (cyc s x).card ≤ m := by
  induction n generalizing B p b k with
  | zero => simp [card_eq_zero.mp size] at hb
  | succ n ih =>
    have hk : k < m := by
      rw [trace] at h
      simp only [Good] at h
      exact h.1
    have next : (follow m).next s B p b k = b := ite_eq_left ⟨hk,hb⟩
    rw [trace] at h
    simp only [next, Good, ← Shared.image_erase] at h
    have sz : (B.erase b).card = n := by rw [card_erase_of_mem hb, size]; omega
    by_cases stop : s b = p
    · have eq : (B.erase b).image s = B.erase b := by
        apply eq_of_subset_of_card_le _ (by rw [card_image_of_injective _ s.injective])
        intro t ht
        rw [Shared.image_erase, mem_erase, stop] at ht
        exact closed t ht.2 ht.1
      simp only [ite_eq_left stop] at h
      intro x hx
      by_cases xb : x = b
      · have per : s.SameCycle p b := ⟨(k : ℤ), by rw [zpow_natCast, Perm.coe_pow, step]⟩
        rw [xb, ← cycle_eq s per]
        exact (finds_iff s _ p).mp ⟨k,hk, by rw [opened_eq, ← step,stop]⟩
      · have ne := (show (B.erase b).Nonempty from ⟨x,mem_erase.mpr ⟨xb,hx⟩⟩)
        rw [eq] at h
        have recu := ih _ (first (B.erase b) p) _ 0 sz (first_mem ne p) rfl
          (fun t ht ht' => mem_erase.mpr ⟨ht', eq ▸ ht⟩)
        rw [eq] at recu
        exact recu h.2 x (mem_erase.mpr ⟨xb,hx⟩)
    · simp only [ite_eq_right stop] at h
      have ht := closed (s b) (mem_image_of_mem s hb) stop
      have recu := ih _ p (s b) (k+1) sz ht (by rw [iterate_succ_apply',← step])
        (by
          intro t hmem hne
          rw [Shared.image_erase, mem_erase] at hmem
          exact mem_erase.mpr ⟨hmem.1, closed _ hmem.2 hne⟩) h.2
      intro x hx
      by_cases xb : x = b
      · rw [xb, cycle_eq s (show s.SameCycle b (s b) from ⟨1,by simp⟩)]
        exact recu _ ht
      exact recu _ (mem_erase.mpr ⟨xb,hx⟩)

theorem short_cycles (m : ℕ) (u : X) (s : Perm X)
    (h : Short m u (order (follow m) u s)) : ∀ C ∈ cycles s, C.card ≤ m := by
  intro C hc
  obtain ⟨x, _, rfl⟩ := mem_image.mp hc
  apply turn s m _ univ (first univ u) (first univ u) 0 card_univ (mem_univ _) rfl
    (fun t _ hn => mem_erase.mpr ⟨hn,mem_univ _⟩) _ x (mem_univ _)
  rw [image_all]
  exact h


end
end Arche.Lessons.Astra.PermutationsBoxesAndNails1.Loops
