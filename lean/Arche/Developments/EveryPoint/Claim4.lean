import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Set.Card
import Mathlib.Tactic
import Arche.Lessons.First.W9Graphs.Complement
import Arche.Lessons.First.W9Graphs.Connected

set_option autoImplicit false

namespace Arche.Developments.EveryPoint.Claim4

open Arche.Lessons.First.W9Graphs SimpleGraph

/-!
Certificate for the claim `m4` of `dev.comb.graphs.connected.every-point`, stated in the problem "So
many lines that it must hold together".

A graph is a `SimpleGraph`: a line joins two different points, and at most one line joins two points.
`G.edgeSet.ncard` is the number of lines.
-/

/-- `binom(n, 2) = binom(n - 1, 2) + (n - 1)`. -/
theorem choose_pred {n : ℕ} (hn : 1 ≤ n) : n.choose 2 = (n - 1).choose 2 + (n - 1) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  rw [Nat.choose_succ_succ' m 1, Nat.choose_one_right, Nat.add_sub_cancel, add_comm]

/-- If no line goes from `A` to its complement, at least `k (n - k)` pairs are missing, where `A` has
`k` points. -/
theorem missing {V : Type*} [Fintype V] (G : SimpleGraph V) (A : Set V)
    (none : ∀ a ∈ A, ∀ b ∈ Aᶜ, ¬G.Adj a b) : A.ncard * Aᶜ.ncard ≤ Gᶜ.edgeSet.ncard := by
  rw [← Set.ncard_prod]
  refine Set.ncard_le_ncard_of_injOn (fun p => s(p.1, p.2)) ?_ ?_ (Set.toFinite _)
  · rintro ⟨a, b⟩ ⟨ha, hb⟩
    rw [mem_edgeSet, compl_adj]
    exact ⟨fun e => hb (e ▸ ha), none a ha b hb⟩
  · rintro ⟨a, b⟩ ⟨ha, hb⟩ ⟨c, d⟩ ⟨hc, hd⟩ h
    rcases Sym2.eq_iff.mp h with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Prod.ext h1 h2
    · have h1 : a = d := h1
      exact (hd (show d ∈ A from h1 ▸ ha)).elim

/-- The complete graph on all points of `Fin n` but `z`, and `z` as a separate point. -/
def apart {n : ℕ} (z : Fin n) : SimpleGraph (Fin n) where
  Adj x y := x ≠ y ∧ x ≠ z ∧ y ≠ z
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.2, h.2.1⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

/-- The pairs that are missing in `apart z` are the `n - 1` pairs with `z`. -/
theorem apart_missing {n : ℕ} (z : Fin n) : (apart z)ᶜ.edgeSet.ncard = n - 1 := by
  have : (apart z)ᶜ.edgeSet = (fun b => s(z, b)) '' ({z}ᶜ : Set (Fin n)) := by
    ext e
    induction e with | _ x y
    simp only [mem_edgeSet, compl_adj, apart, Set.mem_image, Set.mem_compl_iff,
      Set.mem_singleton_iff, Sym2.eq_iff]
    constructor
    · rintro ⟨ne, h⟩
      by_cases hx : x = z
      · exact ⟨y, fun e => ne (hx.trans e.symm), .inl ⟨hx.symm, rfl⟩⟩
      · by_cases hy : y = z
        · exact ⟨x, hx, .inr ⟨hy.symm, rfl⟩⟩
        · exact (h ⟨ne, hx, hy⟩).elim
    · rintro ⟨b, hb, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
      · exact ⟨fun e => hb e.symm, fun h => h.2.1 rfl⟩
      · exact ⟨hb, fun h => h.2.2 rfl⟩
  rw [this, Set.ncard_image_of_injective _ fun a b h => Sym2.congr_right.mp h, Set.ncard_compl]
  simp

/-- The claim `m4`. -/
theorem certificate :
    -- a graph with `n ≥ 1` points and more than `binom(n - 1, 2)` lines is connected
    (∀ (V : Type*) [Fintype V] (G : SimpleGraph V) (n : ℕ), Fintype.card V = n → 1 ≤ n →
      (n - 1).choose 2 < G.edgeSet.ncard → G.Connected) ∧
    -- for every `n ≥ 2` there is one with `n` points and `binom(n - 1, 2)` lines that is not connected
    (∀ n : ℕ, 2 ≤ n → ∃ G : SimpleGraph (Fin n),
      G.edgeSet.ncard = (n - 1).choose 2 ∧ ¬G.Connected) := by
  constructor
  · intro V _ G n hV hn lines
    have : Nonempty V := Fintype.card_pos_iff.mp (by omega)
    apply Connected.connected
    intro A B nA nB dis all
    by_contra none
    push Not at none
    obtain rfl : B = Aᶜ := by
      ext x
      exact ⟨fun hx ha => Set.disjoint_left.mp dis ha hx,
        (show x ∈ A ∪ B from all ▸ Set.mem_univ x).resolve_left⟩
    have miss := missing G A none
    have pairs := Complement.pairs G
    have sum := Set.ncard_add_ncard_compl A
    rw [Nat.card_eq_fintype_card, hV] at sum
    rw [hV, choose_pred hn] at pairs
    have hA : 0 < A.ncard := (Set.ncard_pos).mpr nA
    have hB : 0 < Aᶜ.ncard := (Set.ncard_pos).mpr nB
    -- `k (n - k) - (n - 1) = (k - 1)(n - k - 1) ≥ 0`
    obtain ⟨a, ha⟩ : ∃ a, A.ncard = a + 1 := ⟨A.ncard - 1, by omega⟩
    obtain ⟨b, hb⟩ : ∃ b, Aᶜ.ncard = b + 1 := ⟨Aᶜ.ncard - 1, by omega⟩
    rw [ha, hb] at miss sum
    have : (a + 1) * (b + 1) = a * b + (n - 1) := by
      rw [show n - 1 = a + b + 1 by omega]; ring
    have := Nat.zero_le (a * b)
    omega
  · intro n hn
    let z : Fin n := ⟨0, by omega⟩
    refine ⟨apart z, ?_, fun con => ?_⟩
    · have pairs := Complement.pairs (apart z)
      rw [apart_missing, Fintype.card_fin, choose_pred (by omega)] at pairs
      omega
    · -- being `z` is a function that is the same at neighbours
      have h := Connected.constant con Prop (fun x => x = z)
        (fun x y e => by simp [e.2.1, e.2.2]) z ⟨1, by omega⟩
      simp [z] at h

end Arche.Developments.EveryPoint.Claim4
