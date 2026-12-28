import Mathlib.Data.Set.Countable
import Mathlib.Data.Set.Card
import Mathlib.Data.Nat.Prime.Infinite
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Nat.Nth
import Mathlib.Order.Zorn
import Mathlib.Basic.Denumerable
import Mathlib.Tactic

/-! Is there always room for one more club? (`x.set.match.one-more-club`).
A club is an infinite set of natural numbers. -/

namespace Arche.Lessons.Next.N8Sizes.Clubs

open Set

/-- Two clubs get along if they have only finitely many members in common. -/
def GetAlong (A B : Set ℕ) : Prop := (A ∩ B).Finite

/-- A set of clubs in which any two different ones get along. -/
def System (C : Set (Set ℕ)) : Prop := (∀ A ∈ C, A.Infinite) ∧ C.Pairwise GetAlong

/-- `B` is a club outside `C` that gets along with all clubs in `C`. -/
def CanAdd (C : Set (Set ℕ)) (B : Set ℕ) : Prop := B.Infinite ∧ B ∉ C ∧ ∀ A ∈ C, GetAlong B A

/-- Step 1, part (a): the even and the odd numbers. -/
theorem part_a : ∃ C : Set (Set ℕ), System C ∧ C.ncard = 2 ∧
    (∀ B : Set ℕ, (∀ A ∈ C, GetAlong B A) → B.Finite) ∧ ¬ ∃ B, CanAdd C B := by
  have hd : ({n | Even n} : Set ℕ) ∩ {n | Odd n} = ∅ := by
    ext n
    simp only [mem_inter_iff, mem_ofPred_eq, mem_empty_iff_false, iff_false, not_and,
      Nat.not_odd_iff_even]
    exact id
  have hu : ({n | Even n} : Set ℕ) ∪ {n | Odd n} = univ := by
    ext n
    simpa using Nat.even_or_odd n
  have hne : ({n | Even n} : Set ℕ) ≠ {n | Odd n} := by
    intro h
    have : (0 : ℕ) ∈ {n | Odd n} := h ▸ (show Even 0 from ⟨0, rfl⟩)
    exact absurd this (by simp)
  have hfin : ∀ B : Set ℕ, (∀ A ∈ ({{n | Even n}, {n | Odd n}} : Set (Set ℕ)), GetAlong B A) →
      B.Finite := by
    intro B hB
    have h1 : (B ∩ {n | Even n}).Finite := hB _ (by simp)
    have h2 : (B ∩ {n | Odd n}).Finite := hB _ (by simp)
    have := h1.union h2
    rwa [← inter_union_distrib_left, hu, inter_univ] at this
  refine ⟨{{n | Even n}, {n | Odd n}}, ⟨?_, ?_⟩, ncard_pair hne, hfin,
    fun ⟨B, hB, _, h⟩ => hB (hfin B h)⟩
  · rintro A (rfl | rfl)
    · exact infinite_of_injective_forall_mem (f := fun n : ℕ => 2 * n)
        (fun a b h => by simpa using h) fun n => ⟨n, by ring⟩
    · exact infinite_of_injective_forall_mem (f := fun n : ℕ => 2 * n + 1)
        (fun a b h => by simpa using h) fun n => ⟨n, rfl⟩
  · rintro A (rfl | rfl) B (rfl | rfl) hAB
    · exact (hAB rfl).elim
    · change (_ ∩ _ : Set ℕ).Finite
      rw [hd]; exact finite_empty
    · change (_ ∩ _ : Set ℕ).Finite
      rw [inter_comm, hd]; exact finite_empty
    · exact (hAB rfl).elim

/-- The members of the club `Cₙ` that are in none of the earlier clubs. -/
def new (c : ℕ → Set ℕ) (n : ℕ) : Set ℕ := c n \ ⋃ j ∈ Finset.range n, c j

/-- Step 2. This set is infinite. -/
theorem new_infinite {c : ℕ → Set ℕ} (hi : ∀ n, (c n).Infinite)
    (hp : ∀ i j, i ≠ j → GetAlong (c i) (c j)) (n : ℕ) : (new c n).Infinite := by
  have hf : (⋃ j ∈ Finset.range n, c n ∩ c j).Finite :=
    (Finset.range n).finite_toSet.biUnion fun j hj =>
      hp n j (by have := Finset.mem_range.1 (Finset.mem_coe.1 hj); omega)
  have h := (hi n).sdiff hf
  have hsub : c n \ (⋃ j ∈ Finset.range n, c n ∩ c j) ⊆ new c n := by
    refine fun x hx => ⟨hx.1, fun hx2 => hx.2 ?_⟩
    simp only [mem_iUnion] at hx2 ⊢
    obtain ⟨j, hj, hxj⟩ := hx2
    exact ⟨j, hj, hx.1, hxj⟩
  exact h.mono hsub

/-- The numbers `b₀ < b₁ < …`: always the smallest possible number. -/
noncomputable def b (c : ℕ → Set ℕ) : ℕ → ℕ
  | 0 => sInf (new c 0)
  | n + 1 => sInf {m | m ∈ new c (n + 1) ∧ b c n < m}

theorem b_spec {c : ℕ → Set ℕ} (h : ∀ n, (new c n).Infinite) :
    StrictMono (b c) ∧ ∀ n, b c n ∈ new c n := by
  have hs : ∀ n, b c (n + 1) ∈ {m | m ∈ new c (n + 1) ∧ b c n < m} := fun n =>
    Nat.sInf_mem ((h (n + 1)).exists_gt (b c n))
  refine ⟨strictMono_nat_of_lt_succ fun n => (hs n).2, fun n => ?_⟩
  cases n with
  | zero => exact Nat.sInf_mem (h 0).nonempty
  | succ n => exact (hs n).1

/-- Step 2, part (b): a countably infinite system has room for another club. -/
theorem part_b {C : Set (Set ℕ)} (hC : System C) (hinf : C.Infinite) (hcount : C.Countable) :
    ∃ B, CanAdd C B := by
  have := hcount.to_subtype
  have := hinf.to_subtype
  obtain ⟨e⟩ := nonempty_equiv_of_countable (α := ℕ) (β := C)
  let c : ℕ → Set ℕ := fun n => e n
  have hi : ∀ n, (c n).Infinite := fun n => hC.1 _ (e n).2
  have hp : ∀ i j, i ≠ j → GetAlong (c i) (c j) := fun i j hij =>
    hC.2 (e i).2 (e j).2 fun h => hij (e.injective (Subtype.ext h))
  obtain ⟨hmono, hb⟩ := b_spec (new_infinite hi hp)
  have hle : ∀ n j, b c n ∈ c j → n ≤ j := by
    intro n j hnj
    by_contra hlt
    refine (hb n).2 ?_
    simp only [mem_iUnion]
    exact ⟨j, Finset.mem_range.2 (by omega), hnj⟩
  have hinfB : (range (b c)).Infinite := infinite_range_of_injective hmono.injective
  have hal : ∀ j, GetAlong (range (b c)) (c j) := by
    intro j
    refine ((Finset.range (j + 1)).finite_toSet.image (b c)).subset ?_
    rintro _ ⟨⟨n, rfl⟩, hn⟩
    exact ⟨n, Finset.mem_coe.2 (Finset.mem_range.2 (by have := hle n j hn; omega)), rfl⟩
  have hall : ∀ A ∈ C, GetAlong (range (b c)) A := by
    intro A hA
    have := hal (e.symm ⟨A, hA⟩)
    simpa [c] using this
  refine ⟨range (b c), hinfB, fun hmem => hinfB ?_, hall⟩
  simpa [GetAlong] using hall _ hmem

/-- The powers `p, p², p³, …`. -/
def powers (p : ℕ) : Set ℕ := range fun k : ℕ => p ^ (k + 1)

/-- The powers of the different primes form an infinite system of clubs. -/
theorem powers_system : System (powers '' {p | p.Prime}) ∧ (powers '' {p | p.Prime}).Infinite := by
  have hdis : ∀ p q : ℕ, p.Prime → q.Prime → ∀ x, x ∈ powers p → x ∈ powers q → p = q := by
    rintro p q hp hq x ⟨k, rfl⟩ ⟨l, hl⟩
    have h : p ∣ q ^ (l + 1) := by
      change q ^ (l + 1) = p ^ (k + 1) at hl
      rw [hl]; exact dvd_pow_self p (by omega)
    exact (Nat.prime_dvd_prime_iff_eq hp hq).1 (hp.dvd_of_dvd_pow h)
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · rintro _ ⟨p, hp, rfl⟩
    refine infinite_range_of_injective fun k l h => ?_
    have := Nat.pow_right_injective hp.two_le h
    omega
  · rintro _ ⟨p, hp, rfl⟩ _ ⟨q, hq, rfl⟩ hne
    have : powers p ∩ powers q = ∅ := by
      rw [eq_empty_iff_forall_notMem]
      rintro x ⟨h1, h2⟩
      exact hne (congrArg powers (hdis p q hp hq x h1 h2))
    change (powers p ∩ powers q).Finite
    rw [this]; exact finite_empty
  · refine Nat.infinite_setOfPred_prime.image fun p hp q hq h => ?_
    have h1 : p ∈ powers p := ⟨0, by simp⟩
    exact hdis p q hp hq p h1 (h ▸ h1)

/-- The union of a chain of systems is a system. -/
theorem chain_union {K : Set (Set (Set ℕ))} (hK : ∀ C ∈ K, System C) (hch : IsChain (· ⊆ ·) K) :
    System (⋃₀ K) := by
  constructor
  · rintro A ⟨C, hC, hA⟩
    exact (hK C hC).1 A hA
  · rintro A ⟨C, hC, hA⟩ B ⟨D, hD, hB⟩ hne
    rcases hch.total hC hD with h | h
    · exact (hK D hD).2 (h hA) hB hne
    · exact (hK C hC).2 hA (h hB) hne

/-- An infinite system without room for another club is uncountable, by part (b). -/
theorem uncountable {C : Set (Set ℕ)} (hC : System C) (hinf : C.Infinite)
    (hmax : ¬ ∃ B, CanAdd C B) : ¬ C.Countable :=
  fun h => hmax (part_b hC hinf h)

/-- Step 3, part (c): by Zorn's lemma there is an infinite system without room for another club. -/
theorem part_c : ∃ C, System C ∧ C.Infinite ∧ (¬ ∃ B, CanAdd C B) ∧ ¬ C.Countable := by
  obtain ⟨h0, h0i⟩ := powers_system
  obtain ⟨C, hsub, hC⟩ := zorn_subset_nonempty {C | System C}
    (fun K hK hch _ => ⟨⋃₀ K, chain_union hK hch, fun C hC => subset_sUnion_of_mem hC⟩) _ h0
  have hinf : C.Infinite := h0i.mono hsub
  have hsys : System C := hC.prop
  have hmax : ¬ ∃ B, CanAdd C B := by
    rintro ⟨B, hB, hBC, hBa⟩
    have hins : System (insert B C) := by
      constructor
      · rintro A (rfl | hA)
        · exact hB
        · exact hsys.1 A hA
      · rintro A (rfl | hA) D (rfl | hD) hne
        · exact (hne rfl).elim
        · exact hBa D hD
        · change (_ ∩ _ : Set ℕ).Finite
          rw [inter_comm]; exact hBa A hA
        · exact hsys.2 hA hD hne
    exact hBC (hC.le_of_ge hins (subset_insert B C) (mem_insert B C))
  exact ⟨C, hsys, hinf, hmax, uncountable hsys hinf hmax⟩

/-- `x.set.match.one-more-club.solution`. (a) There is a system of exactly two clubs to which no club
can be added. (b) To a countably infinite system a club can be added. (c) There is an infinite system
to which no club can be added, and every such system is uncountable. -/
theorem one_more_club :
    (∃ C : Set (Set ℕ), System C ∧ C.ncard = 2 ∧
      (∀ B : Set ℕ, (∀ A ∈ C, GetAlong B A) → B.Finite) ∧ ¬ ∃ B, CanAdd C B) ∧
    (∀ C : Set (Set ℕ), System C → C.Infinite → C.Countable → ∃ B, CanAdd C B) ∧
    (∃ C : Set (Set ℕ), System C ∧ C.Infinite ∧ ¬ ∃ B, CanAdd C B) ∧
    ∀ C : Set (Set ℕ), System C → C.Infinite → (¬ ∃ B, CanAdd C B) → ¬ C.Countable := by
  obtain ⟨C, h1, h2, h3, -⟩ := part_c
  exact ⟨part_a, fun _ => part_b, ⟨C, h1, h2, h3⟩, fun _ => uncountable⟩

end Arche.Lessons.Next.N8Sizes.Clubs
