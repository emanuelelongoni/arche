import Mathlib.ModelTheory.Ultraproducts
import Mathlib.ModelTheory.Algebra.Field.CharP
import Mathlib.NumberTheory.LegendreSymbol.Basic
import Mathlib.NumberTheory.PrimesCongruentOne
import Mathlib.NumberTheory.LSeries.PrimesInAP
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Order.Filter.Ultrafilter.Basic
import Mathlib.Tactic

/-! The ultraproduct of the fields with a prime number of elements. -/

namespace Arche.Lessons.Next.N8Compact.PrimesVote

open FirstOrder FirstOrder.Language FirstOrder.Ring FirstOrder.Field

/-- The field with `p` elements for a prime number `p`. -/
abbrev Fp (p : Nat.Primes) : Type := ZMod p

instance (p : Nat.Primes) : Fact (p : ℕ).Prime := ⟨p.2⟩

noncomputable instance (p : Nat.Primes) : CompatibleRing (Fp p) := compatibleRingOfRing _

/-- The ultraproduct of the fields `𝔽_p`. -/
abbrev F (U : Ultrafilter Nat.Primes) : Type := (U : Filter Nat.Primes).Product Fp

/-- Łoś: a sentence is true in `F` if and only if the set of the voters who call it true is in the
ultrafilter. -/
theorem vote (U : Ultrafilter Nat.Primes) (φ : Language.ring.Sentence) :
    F U ⊨ φ ↔ {p | Fp p ⊨ φ} ∈ U :=
  Ultraproduct.sentence_realize φ

/-- A sentence that all voters call true wins. -/
theorem unanimous (U : Ultrafilter Nat.Primes) (φ : Language.ring.Sentence)
    (h : ∀ p, Fp p ⊨ φ) : F U ⊨ φ :=
  (vote U φ).mpr (Filter.mem_of_superset Filter.univ_mem fun p _ => h p)

instance models_field (U : Ultrafilter Nat.Primes) : F U ⊨ Theory.field := by
  rw [Theory.model_iff]
  exact fun φ hφ => unanimous U φ fun p => Theory.realize_sentence_of_mem Theory.field hφ

/-- The axioms of fields win, so `F` is a field, with the operations that the ultraproduct has as
a structure for the language of rings. -/
noncomputable instance field (U : Ultrafilter Nat.Primes) : Field (F U) :=
  fieldOfModelField (F U)

noncomputable instance compatible (U : Ultrafilter Nat.Primes) : CompatibleRing (F U) :=
  compatibleRingOfModelField (F U)

/-- No finite set of voters wins. -/
def Free (U : Ultrafilter Nat.Primes) : Prop := ∀ E : Set Nat.Primes, E.Finite → E ∉ U

open BoundedFormula in
/-- "Every element is a sum of two squares." -/
def twoSquares : Language.ring.Sentence :=
  ∀' ∃' ∃' (&0 =' (&1 * &1 + &2 * &2 : Language.ring.Term (Empty ⊕ Fin 3)))

open BoundedFormula in
/-- "`-1` is a square." -/
def minusOne : Language.ring.Sentence :=
  ∃' ((-1 : Language.ring.Term (Empty ⊕ Fin 1)) =' (&0 * &0))

section
variable {K : Type*} [Field K] [CompatibleRing K]

theorem realize_twoSquares : K ⊨ twoSquares ↔ ∀ c : K, ∃ a b, c = a * a + b * b := by
  simp [twoSquares, Sentence.Realize, Formula.Realize, Fin.snoc]

theorem realize_minusOne : K ⊨ minusOne ↔ IsSquare (-1 : K) := by
  simp [minusOne, Sentence.Realize, Formula.Realize, Fin.snoc, IsSquare]

theorem realize_eqZero' (n : ℕ) : K ⊨ eqZero n ↔ (n : K) = 0 := realize_eqZero n _
end

/-- The sentence `q · 1 = 0` has at most one voter, so `F` has characteristic `0`. -/
theorem charZero {U : Ultrafilter Nat.Primes} (hU : Free U) : CharZero (F U) := by
  rw [CharZero.charZero_iff_forall_prime_ne_zero]
  intro q hq h0
  have hw := (vote U (eqZero q)).mp ((realize_eqZero' q).mpr h0)
  refine hU _ (Set.Finite.subset (Set.finite_singleton ⟨q, hq⟩) ?_) hw
  intro p hp
  have hp' : ((q : ℕ) : Fp p) = 0 := (realize_eqZero' q).mp hp
  rw [ZMod.natCast_eq_zero_iff] at hp'
  exact Subtype.ext ((Nat.prime_dvd_prime_iff_eq p.2 hq).mp hp')

theorem sums (U : Ultrafilter Nat.Primes) (c : F U) : ∃ a b, c = a * a + b * b := by
  refine realize_twoSquares.mp (unanimous U twoSquares fun p => realize_twoSquares.mpr fun c => ?_) c
  obtain ⟨a, b, h⟩ := ZMod.sq_add_sq p c
  exact ⟨a, b, by rw [← h]; ring⟩

/-- In an ordered field `0 = 1 + a² + b²` is impossible. -/
theorem no_order (U : Ultrafilter Nat.Primes) :
    ¬ ∃ _ : LinearOrder (F U), IsStrictOrderedRing (F U) := by
  rintro ⟨_, _⟩
  obtain ⟨a, b, h⟩ := sums U (-1)
  have h0 : (0 : F U) = 1 + (a * a + b * b) := by rw [← h]; ring
  have h1 : (0 : F U) < 1 := one_pos
  have ha := mul_self_nonneg a
  have hb := mul_self_nonneg b
  exact absurd h0 (add_pos_of_pos_of_nonneg h1 (add_nonneg ha hb)).ne

/-- An infinite set belongs to an ultrafilter that contains no finite set. More generally this
holds for a family of sets such that any finitely many have infinitely many common elements. -/
theorem exists_free (P : Set (Set Nat.Primes))
    (hP : ∀ T : Finset (Set Nat.Primes), (T : Set (Set Nat.Primes)) ⊆ P →
      (⋂₀ (T : Set (Set Nat.Primes))).Infinite) :
    ∃ U : Ultrafilter Nat.Primes, Free U ∧ ∀ A ∈ P, A ∈ U := by
  classical
  -- the sets `A \ E` with finite `E`
  obtain ⟨U, hU⟩ := Ultrafilter.exists_ultrafilter_of_finite_inter_nonempty
    {B : Set Nat.Primes | ∃ A ∈ insert Set.univ P, ∃ E : Set Nat.Primes, E.Finite ∧ B = A \ E} (by
      intro T hT
      choose! A hA E hE hB using hT
      have hinf := hP ((T.image A).filter (· ∈ P)) (by intro B hB; simp at hB; exact hB.2)
      obtain ⟨p, hp, hpE⟩ := hinf.exists_notMem_finite (T.finite_toSet.biUnion fun B hB => hE hB)
      refine ⟨p, fun B hBT => ?_⟩
      rw [hB hBT]
      refine ⟨?_, fun h => hpE (Set.mem_biUnion hBT h)⟩
      rcases hA hBT with h | h
      · rw [h]; trivial
      · exact hp _ (by simpa using ⟨⟨B, hBT, rfl⟩, h⟩))
  refine ⟨U, fun E hE hEU => ?_, fun A hA => ?_⟩
  · have hc : Set.univ \ E ∈ U := hU ⟨_, .inl rfl, E, hE, rfl⟩
    have := Filter.inter_mem hEU hc
    simp at this
  · have : A \ ∅ ∈ U := hU ⟨A, .inr hA, ∅, Set.finite_empty, rfl⟩
    simpa using this

theorem exists_free_of_infinite {A : Set Nat.Primes} (hA : A.Infinite) :
    ∃ U : Ultrafilter Nat.Primes, Free U ∧ A ∈ U := by
  obtain ⟨U, hU, h⟩ := exists_free {A} (by
    intro T hT
    refine hA.mono fun p hp B hB => ?_
    rw [Set.mem_singleton_iff.mp (hT hB)]; exact hp)
  exact ⟨U, hU, h A rfl⟩

/-- An infinite set of prime numbers, as a set of voters. -/
theorem infinite_voters {P : ℕ → Prop} (h : {p : ℕ | p.Prime ∧ P p}.Infinite) :
    {p : Nat.Primes | P p}.Infinite := by
  intro hf
  refine h ((hf.image Subtype.val).subset ?_)
  rintro p ⟨hp, hP⟩
  exact ⟨⟨p, hp⟩, hP, rfl⟩

/-- `-1` is a square in `F` exactly if the primes with the remainder `1` win. -/
theorem square_iff {U : Ultrafilter Nat.Primes} (hU : Free U) :
    IsSquare (-1 : F U) ↔ {p : Nat.Primes | (p : ℕ) % 4 = 1} ∈ U := by
  rw [← realize_minusOne, vote]
  have h2 : {p : Nat.Primes | (p : ℕ) ≠ 2} ∈ U := by
    have := (U.compl_mem_iff_notMem).mpr (hU {⟨2, Nat.prime_two⟩} (Set.finite_singleton _))
    refine Filter.mem_of_superset this fun p hp h => hp (Subtype.ext h)
  refine Filter.congr_sets (Filter.mem_of_superset h2 fun p (hp : (p : ℕ) ≠ 2) => ?_)
  change Fp p ⊨ minusOne ↔ (p : ℕ) % 4 = 1
  rw [realize_minusOne, ZMod.exists_sq_eq_neg_one_iff]
  have := p.2.eq_two_or_odd
  omega

/-- `logic.compact.eg-primes-vote`. For an ultrafilter `U` without finite sets the ultraproduct `F`
is a field (`field`, with the operations of the ultraproduct), a sentence is true in it if and only
if its voters are in `U`, it has characteristic `0`, each element is a sum of two squares,
`0 = 1 + a² + b²`, and there is no order. There are two such ultrafilters: `-1` is a square in the
first field and not in the second, and the fields are not isomorphic. -/
theorem primes_vote :
    (∀ U : Ultrafilter Nat.Primes, Free U →
      (∀ φ : Language.ring.Sentence, F U ⊨ φ ↔ {p | Fp p ⊨ φ} ∈ U) ∧
      CharZero (F U) ∧
      (∀ c : F U, ∃ a b, c = a ^ 2 + b ^ 2) ∧
      (∃ a b : F U, 0 = 1 + a ^ 2 + b ^ 2) ∧
      (¬ ∃ _ : LinearOrder (F U), IsStrictOrderedRing (F U)) ∧
      (IsSquare (-1 : F U) ↔ {p : Nat.Primes | (p : ℕ) % 4 = 1} ∈ U)) ∧
    ∃ U V : Ultrafilter Nat.Primes, Free U ∧ Free V ∧
      {p : Nat.Primes | (p : ℕ) % 4 = 1} ∈ U ∧ {p : Nat.Primes | (p : ℕ) % 4 = 3} ∈ V ∧
      IsSquare (-1 : F U) ∧ ¬ IsSquare (-1 : F V) ∧ IsEmpty (F U ≃+* F V) := by
  refine ⟨fun U hU => ⟨vote U, charZero hU, fun c => ?_, ?_, no_order U, square_iff hU⟩, ?_⟩
  · simpa only [sq] using sums U c
  · obtain ⟨a, b, h⟩ := sums U (-1)
    refine ⟨a, b, ?_⟩
    calc (0 : F U) = 1 + -1 := (add_neg_cancel 1).symm
      _ = 1 + a ^ 2 + b ^ 2 := by rw [h]; ring
  · obtain ⟨U, hU, h1⟩ := exists_free_of_infinite
      (infinite_voters (Nat.infinite_setOfPred_prime_and_modEq (q := 4) (a := 1)
        (by decide) (by decide)))
    obtain ⟨V, hV, h3⟩ := exists_free_of_infinite
      (infinite_voters (Nat.infinite_setOfPred_prime_and_modEq (q := 4) (a := 3)
        (by decide) (by decide)))
    have sU : IsSquare (-1 : F U) := (square_iff hU).mpr h1
    have sV : ¬ IsSquare (-1 : F V) := by
      rw [square_iff hV]
      intro h
      have := Filter.inter_mem h h3
      refine hV _ (Set.Finite.subset Set.finite_empty ?_) this
      rintro p ⟨a, b⟩
      have a' : (p : ℕ) % 4 = 1 := a
      have b' : (p : ℕ) % 4 = 3 % 4 := b
      omega
    refine ⟨U, V, hU, hV, h1, h3, sU, sV, ⟨fun e => sV ?_⟩⟩
    obtain ⟨a, ha⟩ := sU
    exact ⟨e a, by rw [← map_mul, ← ha, map_neg, map_one]⟩

end Arche.Lessons.Next.N8Compact.PrimesVote
