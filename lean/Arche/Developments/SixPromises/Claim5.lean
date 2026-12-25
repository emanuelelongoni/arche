import Arche.Developments.SixPromises.Basic

set_option autoImplicit false

namespace Arche.Developments.SixPromises.Claim5

/-!
Certificate for the claim `m5` of `dev.ana.line.equivalent-forms.six-promises`, stated in the section
"Once round": from Settle to Border, by halving.
-/

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

/-- Halving between a left end that is not an upper bound and a right end that is one leads to the
least upper bound. -/
theorem border_of_settle (arch : Companion K) (h : Settle K) : Border K := by
  rintro S ⟨x, hx⟩ ⟨b, hb⟩
  -- some `a` that is not an upper bound
  have ha : x - 1 ∉ upperBounds S := fun f => by linarith [f hx]
  obtain ⟨u, v, -, -, inv, mono⟩ :=
    halving (fun a b => a ∉ upperBounds S ∧ b ∈ upperBounds S)
      (fun a b _ hab => by
        by_cases c : (a + b) / 2 ∈ upperBounds S
        · exact Or.inl ⟨hab.1, c⟩
        · exact Or.inr ⟨c, hab.2⟩)
      (show x - 1 ≤ b by linarith [hb hx]) ⟨ha, hb⟩
  have hu : Monotone u := monotone_nat_of_le_succ fun k => (mono k).1
  have hv : Antitone v := antitone_nat_of_succ_le fun k => (mono k).2
  have narrow (e : K) (he : 0 < e) : ∃ k, v k - u k < e := by
    obtain ⟨k, hk⟩ := halves_small arch (b - (x - 1)) he
    exact ⟨k, (inv k).2.2.trans_lt hk⟩
  -- the left ends settle among themselves
  obtain ⟨s, hs⟩ := h u fun e he => by
    obtain ⟨k, hk⟩ := narrow e he
    refine ⟨k, fun m hm n hn => abs_lt.2 ?_⟩
    constructor <;> linarith [hu hm, hu hn, hv hm, hv hn, (inv m).1, (inv n).1]
  -- the right ends converge to the same `s`
  have ht : Lim v s := by
    intro e he
    obtain ⟨k, hk⟩ := narrow _ (half_pos he)
    obtain ⟨N, hN⟩ := hs _ (half_pos he)
    refine ⟨max k N, fun n hn => abs_lt.2 ?_⟩
    obtain ⟨l, m⟩ := max_le_iff.1 hn
    constructor <;> linarith [abs_lt.1 (hN n m), hu l, hv l, (inv n).1]
  refine ⟨s, fun y hy => ?_, fun y hy => ?_⟩
  · by_contra! lt
    obtain ⟨N, hN⟩ := ht _ (sub_pos.2 lt)
    linarith [(abs_lt.1 (hN N le_rfl)).2, (inv N).2.1.2 hy]
  · by_contra! lt
    obtain ⟨N, hN⟩ := hs _ (sub_pos.2 lt)
    exact (inv N).2.1.1 fun z hz => (hy hz).trans (by linarith [(abs_lt.1 (hN N le_rfl)).1])

/-- The claim `m5`. -/
theorem certificate (K : Type*) [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (arch : Companion K) (h : Settle K) : Border K :=
  border_of_settle arch h

end Arche.Developments.SixPromises.Claim5
