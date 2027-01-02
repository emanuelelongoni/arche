import Arche.Lessons.Next.N1Circle.Lengths

namespace Arche.Lessons.Astra.ClaimsDevRingFactorsCarlitzBlackBeads2.Pairings

open Arche.Lessons.Next.N1Circle
open Arche.Lessons.Next.N1Circle.Pairings
open Arche.Lessons.Next.N1Circle.Lengths

private theorem ways {f : Trig} (hf : f ≠ 0) (hd : (circ (zeros f)).Nodup)
    (n : ℕ) (hn : (circ (zeros f)).card = 2 * n) :
    (Factorisations f).ncard = ∏ i ∈ Finset.range n, (2 * i + 1) := by
  classical
  obtain ⟨F, hF, hcard⟩ := count_pairings n _ hd hn
  have hb := bijOn hf
  rw [← hF] at hb
  rw [← hcard, ← Set.ncard_coe_finset F, ← hb.image_eq, hb.injOn.ncard_image]

/-- Counts use multiplicity. In the last row four zeros lie on the circle, all distinct. -/
theorem number_of_factorisations (f : Trig) (hf : f ≠ 0) :
    Set.BijOn circlePairs (Factorisations f) (Joinings (circ (zeros f))) ∧
    ((zeros f).card = 4 → (circ (zeros f)).card = 4 → (circ (zeros f)).Nodup →
      (Factorisations f).ncard = 3) ∧
    ((zeros f).card = 6 → (circ (zeros f)).card = 2 → (circ (zeros f)).Nodup →
      (Factorisations f).ncard = 1) ∧
    ((zeros f).card = 6 → (circ (zeros f)).card = 6 → (circ (zeros f)).Nodup →
      (Factorisations f).ncard = 15) ∧
    ((zeros f).card = 6 → (circ (zeros f)).card = 4 → (circ (zeros f)).Nodup →
      (Factorisations f).ncard = 3) := by
  refine ⟨bijOn hf, ?_, ?_, ?_, ?_⟩
  · intro _ hc hd
    rw [ways hf hd 2 hc]
    decide
  · intro _ hc hd
    rw [ways hf hd 1 hc]
    decide
  · intro _ hc hd
    rw [ways hf hd 3 hc]
    decide
  · intro _ hc hd
    rw [ways hf hd 2 hc]
    decide

private theorem single {a b : ℂ} {Q : Multiset (Multiset ℂ)}
    (h : Q ∈ Joinings ({a,b} : Multiset ℂ)) : Q = {{a,b}} := by
  have hc := card_pairing h
  simp at hc
  obtain ⟨q,rfl⟩ := Multiset.card_eq_one.mp (show Q.card = 1 by omega)
  have he : q = {a,b} := by simpa using h.2
  rw [he]

private theorem possibilities {a b c : ℂ} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    Joinings ({a,a,b,c} : Multiset ℂ) =
    ({{{a,a},{b,c}},{{a,b},{a,c}}} : Set (Multiset (Multiset ℂ))) := by
  classical
  ext P
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · intro h
    obtain ⟨w, hw, Q, hQ, rfl⟩ := partner (z := a) (S := {a,b,c}) h
    simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at hw
    change Q ∈ Joinings ((a ::ₘ b ::ₘ {c}).erase w) at hQ
    rcases hw with rfl | rfl | rfl
    · rw [Multiset.erase_cons_head] at hQ
      rw [single hQ]
      exact Or.inl rfl
    · rw [Multiset.erase_cons_tail _ hab, Multiset.erase_cons_head] at hQ
      rw [single hQ]
      exact Or.inr rfl
    · rw [Multiset.erase_cons_tail _ hac, Multiset.erase_cons_tail _ hbc,
        Multiset.erase_singleton, Multiset.cons_zero] at hQ
      rw [single hQ]
      exact Or.inr (Multiset.cons_swap _ _ 0)
  · rintro (rfl | rfl)
    · exact cons_mem a a (by simp [Joinings])
    · have h : ({{a,b},{a,c}} : Multiset (Multiset ℂ)) ∈ Joinings (a ::ₘ b ::ₘ a ::ₘ {c}) :=
        cons_mem a b (by simp [Joinings])
      rw [Multiset.cons_swap b a] at h
      exact h

theorem same_point_twice (f : Trig) (hd : deg f = 2)
    (a b c : ℂ) (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) (hc : ‖c‖ = 1)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) (hz : zeros f = {a,a,b,c}) :
    Set.BijOn circlePairs (Factorisations f) {{{a,a},{b,c}},{{a,b},{a,c}}} ∧
    (Factorisations f).ncard = 2 := by
  have hf : f ≠ 0 := Primes.ne_zero_of_deg (by omega)
  have hall : ∀ x ∈ zeros f, ‖x‖ = 1 := by
    rw [hz]
    simp [ha,hb,hc]
  have hcir : circ (zeros f) = zeros f := Multiset.filter_eq_self.mpr hall
  have h := bijOn hf
  rw [hcir,hz,possibilities hab hac hbc] at h
  refine ⟨h,?_⟩
  rw [← h.injOn.ncard_image,h.image_eq]
  apply Set.ncard_pair
  apply Pairings.ne_of_mem (a := ({a,a} : Multiset ℂ)) (by simp)
  simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton]
  exact fun e => e.elim (fun h => hab (pair_inj h)) (fun h => hac (pair_inj h))

end Arche.Lessons.Astra.ClaimsDevRingFactorsCarlitzBlackBeads2.Pairings
