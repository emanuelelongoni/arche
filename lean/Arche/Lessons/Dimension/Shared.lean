import Mathlib

/-!
Auxiliary lemmas on chains of prime ideals, shared by the certificates of the cluster `ring-dimension`.
`Ideal.height P` is the supremum of the lengths of chains of prime ideals that end in `P`, and
`ringKrullDim R` is the supremum of the lengths of all chains of prime ideals.
Nothing here uses a theorem on Noetherian rings.
-/

namespace Arche.Lessons.Dimension.Shared
open Ideal

section Chains
variable {R : Type*} [CommRing R]

/-- A chain of length `n + 1` that ends in `Q` is a chain of length `n` that ends in a smaller prime. -/
lemma succ_le_height {Q : Ideal R} [Q.IsPrime] {n : ℕ} :
    ((n + 1 : ℕ) : ℕ∞) ≤ Q.height ↔ ∃ P : Ideal R, P.IsPrime ∧ P < Q ∧ (n : ℕ∞) ≤ P.height := by
  have h := (Ideal.height_le_iff (p := Q) (n := n)).not
  push Not at h
  rw [← h, Nat.cast_succ, ENat.add_one_le_iff (ENat.natCast_ne_top n)]

/-- In a domain a prime ideal different from zero has height at least one. -/
lemma one_le_height [IsDomain R] {P : Ideal R} [P.IsPrime] (h : P ≠ ⊥) : 1 ≤ P.height := by
  have := (succ_le_height (Q := P) (n := 0)).mpr
    ⟨⊥, isPrime_bot, bot_lt_iff_ne_bot.mpr h, by simp⟩
  simpa using this

/-- The heights are compared by comparing all natural numbers below them. -/
lemma le_of_nat {a b : ℕ∞} (h : ∀ n : ℕ, (n : ℕ∞) ≤ a → (n : ℕ∞) ≤ b) : a ≤ b :=
  ENat.forall_natCast_le_iff_le.mp h

end Chains

section Quotients
variable {R : Type*} [CommRing R] {p P Q : Ideal R}

lemma map_mk_prime (hP : P.IsPrime) (h : p ≤ P) : (P.map (Ideal.Quotient.mk p)).IsPrime :=
  Ideal.map_isPrime_of_surjective Ideal.Quotient.mk_surjective (by rwa [Ideal.mk_ker])

lemma le_comap_mk (J : Ideal (R ⧸ p)) : p ≤ J.comap (Ideal.Quotient.mk p) :=
  p.mk_ker.symm.trans_le (Ideal.ker_le_comap _)

lemma map_comap_mk (J : Ideal (R ⧸ p)) :
    (J.comap (Ideal.Quotient.mk p)).map (Ideal.Quotient.mk p) = J :=
  Ideal.map_comap_of_surjective _ Ideal.Quotient.mk_surjective J

lemma map_mk_lt (hp : p ≤ P) (h : P < Q) :
    P.map (Ideal.Quotient.mk p) < Q.map (Ideal.Quotient.mk p) := by
  refine lt_of_le_of_ne (Ideal.map_mono h.le) fun e => h.ne ?_
  rw [← comap_map_mk hp, e, comap_map_mk (hp.trans h.le)]

/-- A prime ideal of the quotient below the image of `P` comes from one between `p` and `P`. -/
lemma of_lt_map_mk (hP : p ≤ P) {J : Ideal (R ⧸ p)} (h : J < P.map (Ideal.Quotient.mk p)) :
    J.comap (Ideal.Quotient.mk p) < P := by
  refine lt_of_le_of_ne ((Ideal.comap_mono h.le).trans (comap_map_mk hP).le) fun e => h.ne ?_
  rw [← e, map_comap_mk]

/-- Put a chain below `p` and a chain between `p` and `P` together. -/
lemma height_add_height_quotient_le (hP : P.IsPrime) (h : p ≤ P) :
    p.height + (P.map (Ideal.Quotient.mk p)).height ≤ P.height := by
  have main : ∀ (n : ℕ) (P : Ideal R), P.IsPrime → p ≤ P →
      (n : ℕ∞) ≤ (P.map (Ideal.Quotient.mk p)).height → p.height + n ≤ P.height := by
    intro n
    induction n with
    | zero => intro P _ h _; simpa using Ideal.height_mono h
    | succ n ih =>
      intro P hP h hn
      have := map_mk_prime hP h
      obtain ⟨J, hJ, lt, le⟩ := succ_le_height.mp hn
      have pJ := hJ.comap (Ideal.Quotient.mk p)
      have := ih _ pJ (le_comap_mk J) (by rwa [map_comap_mk])
      have step := Ideal.height_add_one_le_of_lt_of_isPrime (of_lt_map_mk h lt)
      rw [Nat.cast_succ, ← add_assoc]
      exact (add_le_add_left this 1).trans step
  by_cases top : (P.map (Ideal.Quotient.mk p)).height = ⊤
  · have : P.height = ⊤ := by
      refine top_le_iff.mp (le_of_nat fun n _ => ?_)
      exact le_add_self.trans (main n P hP h (by rw [top]; exact le_top))
    rw [this]; exact le_top
  · obtain ⟨n, hn⟩ := ENat.ne_top_iff_exists.mp top
    rw [← hn]
    exact main n P hP h hn.le

/-- In a domain a chain of length `n + 1` that ends in `P` gives a prime ideal different from zero
(the second one of the chain) and a chain of length `n` modulo it. -/
lemma exists_first [IsDomain R] (n : ℕ) : ∀ P : Ideal R, P.IsPrime → ((n + 1 : ℕ) : ℕ∞) ≤ P.height →
    ∃ p : Ideal R, p.IsPrime ∧ p ≠ ⊥ ∧ p ≤ P ∧
      (n : ℕ∞) ≤ (P.map (Ideal.Quotient.mk p)).height := by
  induction n with
  | zero =>
    intro P hP h
    obtain ⟨P', _, lt, _⟩ := succ_le_height.mp h
    exact ⟨P, hP, ne_bot_of_gt lt, le_rfl, by simp⟩
  | succ n ih =>
    intro P hP h
    obtain ⟨P', hP', lt, le⟩ := succ_le_height.mp h
    obtain ⟨p, hp, ne, sub, len⟩ := ih P' hP' le
    have := map_mk_prime hP' sub
    have := map_mk_prime hP (sub.trans lt.le)
    exact ⟨p, hp, ne, sub.trans lt.le, succ_le_height.mpr ⟨_, inferInstance, map_mk_lt sub lt, len⟩⟩

/-- Minimality over an ideal can be checked modulo a smaller ideal. -/
lemma map_mk_mem_minimalPrimes {I : Ideal R} (hP : P ∈ I.minimalPrimes) (h : p ≤ P) :
    P.map (Ideal.Quotient.mk p) ∈ (I.map (Ideal.Quotient.mk p)).minimalPrimes := by
  refine ⟨⟨map_mk_prime hP.isPrime h, Ideal.map_mono hP.le⟩, fun J ⟨hJ, le⟩ sub => ?_⟩
  refine Ideal.map_le_iff_le_comap.mpr (hP.2 ⟨hJ.comap _, Ideal.map_le_iff_le_comap.mp le⟩ ?_)
  exact (Ideal.comap_mono sub).trans (comap_map_mk h).le

end Quotients

/-- The generators of an ideal are mapped to generators of its image. -/
lemma map_span_range {R S ι : Type*} [CommRing R] [CommRing S] (f : R →+* S) (a : ι → R) :
    (span (Set.range a)).map f = span (Set.range fun i => f (a i)) := by
  rw [Ideal.map_span, ← Set.range_comp]; rfl

end Arche.Lessons.Dimension.Shared
