import Arche.Lessons.First.G1Infinity.Dimension
import Mathlib.LinearAlgebra.Projectivization.Cardinality
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.Algebra.Field.ZMod
import Mathlib.Tactic

set_option autoImplicit false

/-!
Certificate for the claim `m9` of `dev.geo.infinity.height.two-rails`, stated in the problem
"A game with symbols".
-/

namespace Arche.Developments.TwoRails.Claim9

open Module LinearAlgebra.Projectivization Arche.Lessons.First.G1Infinity.Dimension

/-- The seven cards of the page. -/
def card : Fin 7 → Finset ℕ :=
  ![{1, 2, 4}, {2, 3, 5}, {3, 4, 6}, {4, 5, 7}, {1, 5, 6}, {2, 6, 7}, {1, 3, 7}]

section Plane
variable (K : Type*) [Field K]

/-- The lines of the projective plane over `K`: the flats of dimension 1, as sets of points. -/
def Lines : Set (Set (ℙ K (Fin 3 → K))) := {F | HasDim F 1}

variable {K}

theorem mem_lines {F : Set (ℙ K (Fin 3 → K))} :
    F ∈ Lines K ↔ ∃ U : Submodule K (Fin 3 → K), finrank K U = 2 ∧ projFlat U = F := by
  constructor
  · rintro ⟨U, rfl, -, h⟩
    exact ⟨U, by omega, rfl⟩
  · rintro ⟨U, h, rfl⟩
    exact ⟨U, rfl, inferInstance, by omega⟩

/-- Any two different lines have exactly one common point. -/
theorem meet {F G : Set (ℙ K (Fin 3 → K))} (hF : F ∈ Lines K) (hG : G ∈ Lines K) (n : F ≠ G) :
    ∃! p, p ∈ F ∧ p ∈ G := by
  obtain ⟨U, hU, rfl⟩ := mem_lines.1 hF
  obtain ⟨T, hT, rfl⟩ := mem_lines.1 hG
  have lt : U < U ⊔ T := lt_of_le_of_ne le_sup_left fun e => n (by
    have le : T ≤ U := by rw [e]; exact le_sup_right
    rw [Submodule.eq_of_le_of_finrank_eq le (hT.trans hU.symm)])
  have a := Submodule.finrank_lt_finrank_of_lt lt
  have b := Submodule.finrank_le (U ⊔ T)
  have c := Submodule.finrank_sup_add_finrank_inf_eq U T
  rw [finrank_fin_fun] at b
  obtain ⟨p, hp⟩ := hasDim_zero_iff.1
    (hasDim_projFlat.2 ⟨inferInstance, by omega⟩ : HasDim (projFlat (U ⊓ T)) 0)
  rw [← inter_eq] at hp
  exact ⟨p, hp.superset rfl, fun q hq => hp.subset hq⟩

/-- A line has `q + 1` points. -/
theorem card_line [Finite K] {F : Set (ℙ K (Fin 3 → K))} (hF : F ∈ Lines K) :
    Nat.card F = Nat.card K + 1 := by
  obtain ⟨U, hU, rfl⟩ := mem_lines.1 hF
  have e : projFlat U = Set.range (Projectivization.map U.subtype U.injective_subtype) := by
    ext p
    constructor
    · rintro ⟨w, hw, h, rfl⟩
      exact ⟨Projectivization.mk K ⟨w, h⟩ fun k => hw (congrArg Subtype.val k), rfl⟩
    · rintro ⟨q, rfl⟩
      induction q using Projectivization.ind with
      | h u hu => exact ⟨u, fun k => hu (Subtype.ext k), u.2, rfl⟩
  rw [e, Nat.card_range_of_injective (Projectivization.map_injective _ _),
    Projectivization.card_of_finrank_two K U hU]

/-- There are `1 + q + q²` points. -/
theorem card_points [Finite K] :
    Nat.card (ℙ K (Fin 3 → K)) = 1 + Nat.card K + Nat.card K ^ 2 := by
  rw [Projectivization.card_of_finrank K _ (finrank_fin_fun K)]
  simp [Finset.sum_range_succ]

/-- There are as many lines as points: the subspaces of dimension 2 correspond to the subspaces of
dimension 1 of the dual space. -/
theorem card_lines [Finite K] : Nat.card (Lines K) = 1 + Nat.card K + Nat.card K ^ 2 := by
  let V := Fin 3 → K
  have e1 : {U : Submodule K V // finrank K U = 2} ≃ Lines K :=
    Equiv.ofBijective (fun U => ⟨projFlat U.1, mem_lines.2 ⟨U.1, U.2, rfl⟩⟩)
      ⟨fun U T h => Subtype.ext (projFlat_injective (congrArg Subtype.val h)), fun ⟨F, hF⟩ => by
        obtain ⟨U, hU, rfl⟩ := mem_lines.1 hF
        exact ⟨⟨U, hU⟩, rfl⟩⟩
  have e2 : {U : Submodule K V // finrank K U = 2} ≃
      {H : Submodule K (Dual K V) // finrank K H = 1} :=
    ((Subspace.orderIsoFiniteDimensional (K := K) (V := V)).toEquiv.trans
      OrderDual.ofDual).subtypeEquiv fun U => by
        have h := Subspace.finrank_add_finrank_dualAnnihilator_eq U
        rw [finrank_fin_fun] at h
        change _ ↔ finrank K U.dualAnnihilator = 1
        omega
  rw [← Nat.card_congr e1, Nat.card_congr e2,
    ← Nat.card_congr (Projectivization.equivSubmodule K (Dual K V)),
    Projectivization.card_of_finrank K _ (Subspace.dual_finrank_eq.trans (finrank_fin_fun K))]
  simp [Finset.sum_range_succ]

end Plane

section Game
variable {α : Type*} [DecidableEq α] {F : Finset (Finset α)} {k : ℕ}

/-- If some set `c` of the family does not contain `s`, at most `k` sets contain `s`: they share
different elements with `c`. -/
theorem degree (hk : ∀ c ∈ F, c.card = k) (h1 : ∀ c ∈ F, ∀ d ∈ F, c ≠ d → ∃! s, s ∈ c ∧ s ∈ d)
    (h0 : ∀ s, ∃ c ∈ F, s ∉ c) (s : α) : (F.filter fun c => s ∈ c).card ≤ k := by
  obtain ⟨c, hc, sc⟩ := h0 s
  have ex : ∀ d ∈ F.filter fun c => s ∈ c, ∃ t, t ∈ d ∧ t ∈ c := fun d hd => by
    rw [Finset.mem_filter] at hd
    exact (h1 d hd.1 c hc fun e => sc (e ▸ hd.2)).exists
  have : Nonempty α := ⟨s⟩
  choose! f hf using ex
  rw [← hk c hc]
  refine Finset.card_le_card_of_injOn f (fun d hd => (hf d hd).2) fun d hd e he h => ?_
  by_contra n
  have a := hf d hd
  have b := hf e he
  rw [Finset.mem_coe, Finset.mem_filter] at hd he
  exact sc ((h1 d hd.1 e he.1 n).unique ⟨hd.2, he.2⟩ ⟨a.1, h ▸ b.1⟩ ▸ a.2)

/-- Each other set shares one of the `k` elements of a chosen set. -/
theorem bound (hk : ∀ c ∈ F, c.card = k) (h1 : ∀ c ∈ F, ∀ d ∈ F, c ≠ d → ∃! s, s ∈ c ∧ s ∈ d)
    (h0 : ∀ s, ∃ c ∈ F, s ∉ c) : F.card ≤ k ^ 2 - k + 1 := by
  rcases F.eq_empty_or_nonempty with rfl | ⟨c, hc⟩
  · simp
  have sub : F.erase c ⊆ c.biUnion fun s => (F.filter fun d => s ∈ d).erase c := fun d hd => by
    rw [Finset.mem_erase] at hd
    obtain ⟨s, a, b⟩ := (h1 c hc d hd.2 hd.1.symm).exists
    exact Finset.mem_biUnion.2
      ⟨s, a, Finset.mem_erase.2 ⟨hd.1, Finset.mem_filter.2 ⟨hd.2, b⟩⟩⟩
  have le := (Finset.card_le_card sub).trans (Finset.card_biUnion_le_card_mul _ _ (k - 1)
    fun s hs => by
      rw [Finset.card_erase_of_mem (Finset.mem_filter.2 ⟨hc, hs⟩)]
      exact Nat.sub_le_sub_right (degree hk h1 h0 s) 1)
  rw [Finset.card_erase_of_mem hc, hk c hc, Nat.mul_sub, mul_one, ← sq] at le
  omega

end Game

/-- The claim `m9`. -/
theorem certificate :
    -- seven different cards with three of the symbols 1, ..., 7; any two have exactly one in common
    (Function.Injective card ∧ (∀ i, (card i).card = 3) ∧
      Finset.univ.biUnion card = Finset.Icc 1 7 ∧
      ∀ i j, i ≠ j → ∃! s, s ∈ card i ∧ s ∈ card j) ∧
    -- the projective plane over a field with seven elements
    (∀ (K : Type*) [Field K], Nat.card K = 7 →
      Nat.card (ℙ K (Fin 3 → K)) = 57 ∧ Nat.card (Lines K) = 57 ∧
      (∀ F ∈ Lines K, Nat.card F = 8) ∧
      ∀ F ∈ Lines K, ∀ G ∈ Lines K, F ≠ G → ∃! p, p ∈ F ∧ p ∈ G) ∧
    -- there is such a field
    (∃ _ : Field (ZMod 7), Nat.card (ZMod 7) = 7) ∧
    -- the bound for all games
    (∀ (α : Type*) (F : Finset (Finset α)) (k : ℕ), (∀ c ∈ F, c.card = k) →
      (∀ c ∈ F, ∀ d ∈ F, c ≠ d → ∃! s, s ∈ c ∧ s ∈ d) → (∀ s, ∃ c ∈ F, s ∉ c) →
      (∀ s, {c | c ∈ F ∧ s ∈ c}.ncard ≤ k) ∧ F.card ≤ k ^ 2 - k + 1) ∧
    8 ^ 2 - 8 + 1 = 57 := by
  have inter : ∀ i j, i ≠ j → (card i ∩ card j).card = 1 := by decide +kernel
  refine ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, fun i j n => ?_⟩,
    fun K _ h => ?_, ?_, fun α F k hk h1 h0 => ?_, by norm_num⟩
  · obtain ⟨s, hs⟩ := Finset.card_eq_one.1 (inter i j n)
    have e : ∀ t, t ∈ card i ∧ t ∈ card j ↔ t = s := fun t => by
      rw [← Finset.mem_inter, hs, Finset.mem_singleton]
    exact ⟨s, (e s).2 rfl, fun t => (e t).1⟩
  · have : Finite K := Nat.finite_of_card_ne_zero (by omega)
    exact ⟨by rw [card_points, h]; norm_num, by rw [card_lines, h]; norm_num,
      fun F hF => by rw [card_line hF, h], fun F hF G hG => meet hF hG⟩
  · have : Fact (Nat.Prime 7) := ⟨by norm_num⟩
    exact ⟨inferInstance, Nat.card_zmod 7⟩
  · classical
    refine ⟨fun s => ?_, bound hk h1 h0⟩
    have e : {c | c ∈ F ∧ s ∈ c} = ((F.filter fun c => s ∈ c : Finset (Finset α)) :
        Set (Finset α)) := by ext c; simp
    rw [e, Set.ncard_coe_finset]
    exact degree hk h1 h0 s

end Arche.Developments.TwoRails.Claim9
