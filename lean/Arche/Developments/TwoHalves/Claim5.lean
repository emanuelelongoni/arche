import Mathlib.RingTheory.PrincipalIdealDomain

set_option autoImplicit false

namespace Arche.Developments.TwoHalves.Claim5

/-!
Certificate for the claim `m5` of `dev.ring.factors.pid-unique.two-halves`, stated in
the section "Splitting stops".
-/

/-- The claim `m5`, for every principal ideal domain `R`. The first part has the reason too: the union of
the ideals consists of the multiples of one `d`, this `d` lies in some ideal `I N`, and all later ideals
are equal to `I N`. The second part says that an element other than `0` cannot be split for ever, where
each step goes to a factor and the other factor is not a unit. -/
theorem certificate (R : Type*) [CommRing R] [IsDomain R] [IsPrincipalIdealRing R] :
    (∀ I : ℕ → Ideal R, (∀ n, I n ≤ I (n + 1)) →
      ∃ (d : R) (N : ℕ), (∀ x, (∃ n, x ∈ I n) ↔ d ∣ x) ∧ d ∈ I N ∧ ∀ m, N ≤ m → I m = I N) ∧
    (¬ ∃ a : ℕ → R, a 0 ≠ 0 ∧ ∀ n, ∃ b, ¬ IsUnit b ∧ a n = a (n + 1) * b) ∧
    ∀ a : R, a ≠ 0 → ¬ IsUnit a → ∃ s : Multiset R, (∀ p ∈ s, Irreducible p) ∧ s.prod = a := by
  have chain (I : ℕ → Ideal R) (h : ∀ n, I n ≤ I (n + 1)) :
      ∃ (d : R) (N : ℕ), (∀ x, (∃ n, x ∈ I n) ↔ d ∣ x) ∧ d ∈ I N ∧ ∀ m, N ≤ m → I m = I N := by
    have hm : Monotone I := monotone_nat_of_le_succ h
    have hU (x : R) : x ∈ ⨆ n, I n ↔ ∃ n, x ∈ I n :=
      Submodule.mem_iSup_of_directed I hm.directed_le
    obtain ⟨d, hd⟩ := (IsPrincipalIdealRing.principal (⨆ n, I n)).principal
    have hd' (x : R) : (∃ n, x ∈ I n) ↔ d ∣ x := by
      rw [← hU, hd]
      exact Ideal.mem_span_singleton
    obtain ⟨N, hN⟩ := (hd' d).mpr dvd_rfl
    exact ⟨d, N, hd', hN, fun m hNm => le_antisymm
      (fun x hx => Ideal.mem_of_dvd _ ((hd' x).mp ⟨m, hx⟩) hN) (hm hNm)⟩
  refine ⟨chain, ?_, fun a h0 hu => ?_⟩
  · rintro ⟨a, h0, h⟩
    have hne (n : ℕ) : a n ≠ 0 := by
      induction n with
      | zero => exact h0
      | succ n ih =>
        obtain ⟨b, -, e⟩ := h n
        exact left_ne_zero_of_mul (e ▸ ih)
    obtain ⟨d, N, -, -, hN⟩ := chain (fun n => Ideal.span {a n}) fun n => by
      obtain ⟨b, -, e⟩ := h n
      exact Ideal.span_singleton_le_span_singleton.mpr ⟨b, e⟩
    obtain ⟨b, hb, e⟩ := h N
    obtain ⟨c, hc⟩ := Ideal.span_singleton_le_span_singleton.mp (hN (N + 1) (Nat.le_succ N)).le
    refine hb (IsUnit.of_mul_eq_one c (mul_left_cancel₀ (hne (N + 1)) ?_))
    rw [← mul_assoc, ← e, ← hc, mul_one]
  · obtain ⟨s, hs, w, e⟩ := WfDvdMonoid.exists_factors a h0
    rcases s.empty_or_exists_mem with rfl | ⟨p, hp⟩
    · rw [Multiset.prod_zero, one_mul] at e
      exact (hu (e ▸ w.isUnit)).elim
    · obtain ⟨t, rfl⟩ := Multiset.exists_cons_of_mem hp
      refine ⟨(p * w) ::ₘ t, fun q hq => ?_, by rw [← e, Multiset.prod_cons, Multiset.prod_cons]; ring⟩
      rcases Multiset.mem_cons.mp hq with rfl | hq
      · exact (irreducible_mul_units w).mpr (hs p hp)
      · exact hs q (Multiset.mem_cons_of_mem hq)

end Arche.Developments.TwoHalves.Claim5
