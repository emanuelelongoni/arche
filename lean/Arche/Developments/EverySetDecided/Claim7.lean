import Arche.Developments.EverySetDecided.Claim2
import Mathlib.Data.Sym.Sym2
import Mathlib.Order.OrderIsoNat

set_option autoImplicit false

namespace Arche.Developments.EverySetDecided.Claim7

/-!
Certificate for the claim `m7` of `dev.top.filters.compact-tests.every-set-decided`, stated in the
problem "Two colours, infinitely many points".

A colouring gives a colour, `true` (red) or `false` (blue), to each unordered pair `s(a, b)`. What it
does on the pairs `s(a, a)` is of no importance. The proof is that of the text.
-/

open Set Arche.FilterNet
open Arche.Lessons.First.W4Topology.FilterBases
open Arche.Lessons.First.W4Topology.Ultrafilters (IsUltra)

/-- The points different from `n` that are joined to `n` by a line of the colour `k`. -/
def joined (c : Sym2 ℕ+ → Bool) (k : Bool) (n : ℕ+) : Set ℕ+ := {m | m ≠ n ∧ c s(n, m) = k}

/-- For each `n` exactly one of the two sets is large. -/
theorem one_colour {𝓤 : Set (Set ℕ+)} (hU : IsUltra 𝓤) (hc : ∀ A : Set ℕ+, Aᶜ.Finite → A ∈ 𝓤)
    (c : Sym2 ℕ+ → Bool) (n : ℕ+) : ∃! k, joined c k n ∈ 𝓤 := by
  have hn : ({n}ᶜ : Set ℕ+) ∈ 𝓤 := hc _ (by rw [compl_compl]; exact finite_singleton n)
  have ex : ∃ k, joined c k n ∈ 𝓤 := by
    by_cases h : joined c true n ∈ 𝓤
    · exact ⟨true, h⟩
    · refine ⟨false, hU.larger _ (hU.inter _ hn _ ((hU.compl_mem_iff _).2 h)) _ ?_⟩
      rintro m ⟨hm, hr⟩
      exact ⟨hm, Bool.eq_false_iff.2 fun e => hr ⟨hm, e⟩⟩
  obtain ⟨k, hk⟩ := ex
  refine ⟨k, hk, fun k' hk' => ?_⟩
  obtain ⟨m, h1, h2⟩ := pointExists hU.proper (hU.inter _ hk' _ hk)
  exact h1.2.symm.trans h2.2

/-- The claim `m7`. -/
theorem certificate (c : Sym2 ℕ+ → Bool) :
    ∃ (S : Set ℕ+) (k : Bool), S.Infinite ∧ ∀ a ∈ S, ∀ b ∈ S, a ≠ b → c s(a, b) = k := by
  classical
  obtain ⟨𝓤, hU, hc⟩ := Claim2.exists_free
  choose col hcol _ using one_colour hU hc c
  -- the red points or the blue points are large
  obtain ⟨k, hk⟩ : ∃ k, {n | col n = k} ∈ 𝓤 := by
    rcases hU.decides {n | col n = true} with h | h
    · exact ⟨true, h⟩
    · exact ⟨false, hU.larger _ h _ fun n hn => Bool.eq_false_iff.2 hn⟩
  -- one point after the other
  obtain ⟨a, ha, hlt⟩ := exists_seq_of_forall_finset_exists (fun n => col n = k)
    (fun m n => n ∈ joined c k m) fun s hs => by
      have hE : ⋂₀ ((joined c k) '' (s : Set ℕ+)) ∈ 𝓤 := by
        refine sInter_mem hU.proper.1 (s.finite_toSet.image _) ?_
        rintro _ ⟨m, hm, rfl⟩
        have h1 := hcol m
        rwa [hs m hm] at h1
      obtain ⟨n, hn, hn'⟩ := pointExists hU.proper (hU.inter _ hk _ hE)
      exact ⟨n, hn, fun m hm => hn' _ ⟨m, hm, rfl⟩⟩
  have inj : Function.Injective a := by
    intro i j e
    rcases lt_trichotomy i j with h | h | h
    · exact absurd e.symm (hlt i j h).1
    · exact h
    · exact absurd e (hlt j i h).1
  refine ⟨range a, k, infinite_range_of_injective inj, ?_⟩
  rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩ hne
  rcases lt_trichotomy i j with h | rfl | h
  · exact (hlt i j h).2
  · exact absurd rfl hne
  · rw [Sym2.eq_swap]
    exact (hlt j i h).2

end Arche.Developments.EverySetDecided.Claim7
