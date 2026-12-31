import Arche.Developments.SixPromises.Basic

set_option autoImplicit false

namespace Arche.Developments.SixPromises.Claim2

/-!
Certificate for the claim `m2` of `dev.ana.line.equivalent-forms.six-promises`, stated in the section
"Once round": from Border to Rise, and from Rise to Nest with the companion.
-/

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

/-- If a rising sequence has a least upper bound `s`, it converges to `s`: some term is above `s - ε`, and so
are all later ones. -/
theorem lim_of_isLUB {x : ℕ → K} (hx : Monotone x) {s : K} (hs : IsLUB (Set.range x) s) :
    Lim x s := by
  intro e he
  obtain ⟨_, ⟨N, rfl⟩, hN, -⟩ := hs.exists_between (sub_lt_self s he)
  exact ⟨N, fun n hn => abs_lt.2
    ⟨by linarith [hx hn], by linarith [show x n ≤ s from hs.1 ⟨n, rfl⟩]⟩⟩

/-- Under Rise, an upper bound of `1, 2, 3, …` would make this sequence converge to some `s`, and without its
first term it would converge both to `s` and to `s + 1`. -/
theorem companion (h : Rise K) : Companion K := by
  intro y
  by_contra! bd
  obtain ⟨s, hs⟩ := h (fun n => ((n + 1 : ℕ) : K))
    (fun _ _ l => Nat.cast_le.2 (Nat.add_le_add_right l 1)) ⟨y, by rintro _ ⟨n, rfl⟩; exact bd _⟩
  have shift : Lim (fun n : ℕ => ((n + 1 + 1 : ℕ) : K)) s := fun e he =>
    (hs e he).imp fun N hN n hn => hN (n + 1) (by omega)
  have plus : Lim (fun n : ℕ => ((n + 1 + 1 : ℕ) : K)) (s + 1) := fun e he =>
    (hs e he).imp fun N hN n hn => by
      have := hN n hn
      dsimp only at this ⊢
      rwa [Nat.cast_succ, add_sub_add_right_eq_sub]
  linarith [lim_unique shift plus]

/-- The left ends rise, and every right end is a ceiling for them. So their limit is in every
interval. -/
theorem nest (h : Rise K) : Nest K := by
  intro a b hab hin
  have step (n) := (Set.Icc_subset_Icc_iff (hab (n + 1))).1 (hin n)
  have ha : Monotone a := monotone_nat_of_le_succ fun n => (step n).1
  have hb : Antitone b := antitone_nat_of_succ_le fun n => (step n).2
  have cross (m n) : a m ≤ b n :=
    (ha (le_max_left m n)).trans ((hab _).trans (hb (le_max_right m n)))
  obtain ⟨s, hs⟩ := h a ha ⟨b 0, by rintro _ ⟨m, rfl⟩; exact cross m 0⟩
  exact ⟨s, fun n => ⟨le_lim ha hs n, lim_le hs fun m => cross m n⟩⟩

/-- The claim `m2`. -/
theorem certificate (K : Type*) [Field K] [LinearOrder K] [IsStrictOrderedRing K] :
    -- from Border to Rise; the limit is the least upper bound
    (Border K → Rise K) ∧
    (∀ x : ℕ → K, Monotone x → ∀ s, IsLUB (Set.range x) s → Lim x s) ∧
    -- from Rise to Nest, and nobody is infinitely large
    (Rise K → Companion K ∧ Nest K) :=
  ⟨fun h x hx bd => (h _ (Set.range_nonempty x) bd).imp fun _ => lim_of_isLUB hx,
    fun _ hx _ => lim_of_isLUB hx, fun h => ⟨companion h, nest h⟩⟩

end Arche.Developments.SixPromises.Claim2
