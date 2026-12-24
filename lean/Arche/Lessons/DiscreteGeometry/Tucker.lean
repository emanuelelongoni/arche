import Mathlib.Data.Finset.Card
import Mathlib.Algebra.Ring.Parity
import Mathlib.Combinatorics.Enumerative.DoubleCounting
import Mathlib.Tactic

namespace Arche.Lessons.DiscreteGeometry.Tucker
open Finset

variable {V : Type} [DecidableEq V]

/-- The number of vertices of `σ` whose label has a smaller absolute value than that of `v`. -/
def rank (l : V → ℤ) (σ : Finset V) (v : V) : ℕ := #{w ∈ σ | |l w| < |l v|}

/-- A positive alternating simplex: the absolute values of the labels differ, and in their order
the signs are `+, -, +, …`. -/
def Pos (l : V → ℤ) (σ : Finset V) : Prop :=
  Set.InjOn (fun v => |l v|) σ ∧ ∀ v ∈ σ, (0 < l v ↔ Even (rank l σ v))

/-- A negative alternating simplex: the signs are `-, +, -, …`. -/
def Neg (l : V → ℤ) (σ : Finset V) : Prop :=
  Set.InjOn (fun v => |l v|) σ ∧ ∀ v ∈ σ, (0 < l v ↔ ¬ Even (rank l σ v))

noncomputable instance (l : V → ℤ) : DecidablePred (Pos l) := Classical.decPred _

noncomputable instance (l : V → ℤ) : DecidablePred (Neg l) := Classical.decPred _

lemma rank_erase (l : V → ℤ) {σ : Finset V} {u : V} (hu : u ∈ σ) (v : V) :
    rank l σ v = rank l (σ.erase u) v + if |l u| < |l v| then 1 else 0 := by
  unfold rank
  conv_lhs => rw [← insert_erase hu]
  rw [filter_insert]
  split_ifs with h
  · rw [card_insert_of_notMem (by simp)]
  · simp

/-- Step 1 for an alternating simplex: leave out the last label or the first one. -/
lemma sides_alternating {l : V → ℤ} {σ : Finset V} (hσ : σ.Nonempty)
    (h : Pos l σ ∨ Neg l σ) : #{v ∈ σ | Pos l (σ.erase v)} = 1 := by
  rw [card_eq_one]
  rcases h with ⟨hi, hs⟩ | ⟨hi, hs⟩
  · obtain ⟨a, ha, hmax⟩ := exists_max_image σ (fun v => |l v|) hσ
    refine ⟨a, ?_⟩
    ext v
    simp only [mem_filter, mem_singleton]
    constructor
    · rintro ⟨hv, hp⟩
      by_contra hne
      have hlt : |l v| < |l a| :=
        lt_of_le_of_ne (hmax v hv) fun e => hne (hi hv ha e)
      have h1 := hs a ha
      have h2 := hp.2 a (mem_erase.2 ⟨fun e => hne e.symm, ha⟩)
      rw [rank_erase l hv a, ite_eq_left hlt, Nat.even_add_one] at h1
      tauto
    · rintro rfl
      refine ⟨ha, hi.mono (by simp), fun w hw => ?_⟩
      have hw' := mem_of_mem_erase hw
      have h1 := hs w hw'
      rwa [rank_erase l ha w, ite_eq_right (not_lt.2 (hmax w hw')), add_zero] at h1
  · obtain ⟨a, ha, hmin⟩ := exists_min_image σ (fun v => |l v|) hσ
    refine ⟨a, ?_⟩
    ext v
    simp only [mem_filter, mem_singleton]
    constructor
    · rintro ⟨hv, hp⟩
      by_contra hne
      have h1 := hs a ha
      have h2 := hp.2 a (mem_erase.2 ⟨fun e => hne e.symm, ha⟩)
      rw [rank_erase l hv a, ite_eq_right (not_lt.2 (hmin v hv)), add_zero] at h1
      tauto
    · rintro rfl
      refine ⟨ha, hi.mono (by simp), fun w hw => ?_⟩
      have hw' := mem_of_mem_erase hw
      have hlt : |l v| < |l w| :=
        lt_of_le_of_ne (hmin w hw') fun e => (mem_erase.1 hw).1 (hi ha hw' e).symm
      have h1 := hs w hw'
      rwa [rank_erase l ha w, ite_eq_left hlt, Nat.even_add_one, not_not] at h1

/-- If a side of a simplex that is not alternating is positive, the remaining vertex `u` has a
neighbour `w` in the order of the labels with the same sign. -/
lemma exists_neighbour {l : V → ℤ} {σ : Finset V} (opp : ∀ v ∈ σ, ∀ w ∈ σ, l v + l w ≠ 0)
    (h : ¬(Pos l σ ∨ Neg l σ)) {u : V} (hu : u ∈ σ) (hp : Pos l (σ.erase u)) :
    ∃ w ∈ σ.erase u, (0 < l w ↔ 0 < l u) ∧
      ∀ v ∈ σ.erase u, v ≠ w → |l v| ≠ |l u| ∧ (|l v| < |l w| ↔ |l v| < |l u|) := by
  by_cases hold : ∃ w ∈ σ.erase u, |l w| = |l u|
  · -- the label of `u` occurs in the side
    obtain ⟨w, hw, e⟩ := hold
    have : l w = l u := by
      rcases abs_eq_abs.1 e with e | e
      · exact e
      · exact absurd (by rw [e]; ring) (opp w (mem_of_mem_erase hw) u hu)
    exact ⟨w, hw, by rw [this], fun v hv hne =>
      ⟨fun e' => hne (hp.1 hv hw (e'.trans e.symm)), by rw [e]⟩⟩
  · push Not at hold
    have hi : Set.InjOn (fun v => |l v|) (σ : Set V) := by
      intro a ha b hb e
      by_cases ea : a = u
      · by_cases eb : b = u
        · rw [ea, eb]
        · subst ea; exact absurd e.symm (hold b (mem_erase.2 ⟨eb, hb⟩))
      · by_cases eb : b = u
        · subst eb; exact absurd e (hold a (mem_erase.2 ⟨ea, ha⟩))
        · exact hp.1 (by simpa using ⟨ha, ea⟩) (by simpa using ⟨hb, eb⟩) e
    have hru : rank l σ u = rank l (σ.erase u) u := by rw [rank_erase l hu u]; simp
    by_cases good : (0 < l u ↔ Even (rank l σ u))
    · -- the label fits with its predecessor, so it is not the last one
      have : ∃ v ∈ σ.erase u, |l u| < |l v| := by
        by_contra hno
        push Not at hno
        refine h (Or.inl ⟨hi, fun v hv => ?_⟩)
        by_cases e : v = u
        · rw [e]; exact good
        · have hv' := mem_erase.2 ⟨e, hv⟩
          rw [rank_erase l hu v, ite_eq_right (not_lt.2 (hno v hv')), add_zero]
          exact hp.2 v hv'
      have hne : ({v ∈ σ.erase u | |l u| < |l v|} : Finset V).Nonempty := by
        obtain ⟨v, hv, hv'⟩ := this
        exact ⟨v, mem_filter.2 ⟨hv, hv'⟩⟩
      obtain ⟨w, hw, hmin⟩ := exists_min_image _ (fun v => |l v|) hne
      rw [mem_filter] at hw
      have key : ∀ v ∈ σ.erase u, (|l v| < |l w| ↔ |l v| < |l u|) := fun v hv =>
        ⟨fun hlt => lt_of_le_of_ne (not_lt.1 fun hgt =>
          absurd (hmin v (mem_filter.2 ⟨hv, hgt⟩)) (not_le.2 hlt)) (hold v hv),
          fun hlt => hlt.trans hw.2⟩
      refine ⟨w, hw.1, ?_, fun v hv _ => ⟨hold v hv, key v hv⟩⟩
      have : rank l (σ.erase u) w = rank l (σ.erase u) u := by
        unfold rank; rw [filter_congr key]
      rw [hp.2 w hw.1, good, hru, this]
    · -- the label fits with its successor, so it is not the first one
      have : ∃ v ∈ σ.erase u, |l v| < |l u| := by
        by_contra hno
        push Not at hno
        have hr0 : rank l σ u = 0 := by
          rw [hru]; unfold rank
          rw [card_eq_zero, filter_eq_empty_iff]
          exact fun v hv => not_lt.2 (hno v hv)
        refine h (Or.inr ⟨hi, fun v hv => ?_⟩)
        by_cases e : v = u
        · rw [e]; tauto
        · have hv' := mem_erase.2 ⟨e, hv⟩
          rw [rank_erase l hu v, ite_eq_left (lt_of_le_of_ne (hno v hv') (hold v hv').symm),
            Nat.even_add_one, not_not]
          exact hp.2 v hv'
      have hne : ({v ∈ σ.erase u | |l v| < |l u|} : Finset V).Nonempty := by
        obtain ⟨v, hv, hv'⟩ := this
        exact ⟨v, mem_filter.2 ⟨hv, hv'⟩⟩
      obtain ⟨w, hw, hmax⟩ := exists_max_image _ (fun v => |l v|) hne
      rw [mem_filter] at hw
      have key : ∀ v ∈ σ.erase u, v ≠ w → (|l v| < |l w| ↔ |l v| < |l u|) := fun v hv hvw =>
        ⟨fun hlt => hlt.trans hw.2, fun hlt => lt_of_le_of_ne (hmax v (mem_filter.2 ⟨hv, hlt⟩))
          fun e => hvw (hp.1 hv hw.1 e)⟩
      refine ⟨w, hw.1, ?_, fun v hv hvw => ⟨hold v hv, key v hv hvw⟩⟩
      have : rank l (σ.erase u) u = rank l (σ.erase u) w + 1 := by
        rw [rank_erase l hw.1 u, rank_erase l hw.1 w, ite_eq_left hw.2]
        simp only [lt_irrefl, ite_false, add_zero]
        congr 1
        unfold rank
        rw [filter_congr fun v hv => (key v (mem_of_mem_erase hv) (mem_erase.1 hv).1).symm]
      rw [hp.2 w hw.1]
      rw [hru, this, Nat.even_add_one] at good
      tauto

/-- Step 1 for a simplex that is not alternating: it has no positive alternating side or two. -/
lemma sides_not_alternating {l : V → ℤ} {σ : Finset V}
    (opp : ∀ v ∈ σ, ∀ w ∈ σ, l v + l w ≠ 0) (h : ¬(Pos l σ ∨ Neg l σ)) :
    #{v ∈ σ | Pos l (σ.erase v)} = 0 ∨ #{v ∈ σ | Pos l (σ.erase v)} = 2 := by
  rcases Finset.eq_empty_or_nonempty ({v ∈ σ | Pos l (σ.erase v)} : Finset V) with he | ⟨u, hu⟩
  · left; rw [he, card_empty]
  right
  obtain ⟨hu, hp⟩ := mem_filter.1 hu
  obtain ⟨w, hw, hsign, hw'⟩ := exists_neighbour opp h hu hp
  have hwu : w ≠ u := (mem_erase.1 hw).1
  have hwσ := mem_of_mem_erase hw
  have huw : u ∈ σ.erase w := mem_erase.2 ⟨hwu.symm, hu⟩
  have comm : (σ.erase u).erase w = (σ.erase w).erase u := erase_right_comm
  rw [card_eq_two]
  refine ⟨u, w, hwu.symm, ?_⟩
  ext v
  simp only [mem_filter, mem_insert, mem_singleton]
  constructor
  · rintro ⟨hv, hq⟩
    by_contra hne
    push Not at hne
    have hu1 : u ∈ σ.erase v := mem_erase.2 ⟨hne.1.symm, hu⟩
    have hw1 : w ∈ σ.erase v := mem_erase.2 ⟨hne.2.symm, hwσ⟩
    have h1 := hq.2 u hu1
    have h2 := hq.2 w hw1
    have hw2 : w ∈ (σ.erase v).erase u := mem_erase.2 ⟨hwu, hw1⟩
    have e : rank l (((σ.erase v).erase u).erase w) u
        = rank l (((σ.erase v).erase u).erase w) w := by
      unfold rank
      congr 1
      refine filter_congr fun x hx => ?_
      simp only [mem_erase] at hx
      exact (hw' x (mem_erase.2 ⟨hx.2.1, hx.2.2.2⟩) hx.1).2.symm
    rw [rank_erase l hu1, rank_erase l hw2] at h1 h2
    have hne' : |l u| ≠ |l w| := fun e => hwu.symm (hq.1 hu1 hw1 e)
    rcases lt_or_gt_of_ne hne' with hlt | hlt
    · rw [e] at h1
      simp only [lt_irrefl, ite_false, add_zero, hlt, ite_true, not_lt.2 hlt.le] at h1 h2
      rw [Nat.even_add_one] at h2
      tauto
    · rw [e] at h1
      simp only [lt_irrefl, ite_false, add_zero, hlt, ite_true, not_lt.2 hlt.le] at h1 h2
      rw [Nat.even_add_one] at h1
      tauto
  · rintro (rfl | rfl)
    · exact ⟨hu, hp⟩
    refine ⟨hwσ, ?_, ?_⟩
    · intro a ha b hb e
      have ha := mem_erase.1 (mem_coe.1 ha)
      have hb := mem_erase.1 (mem_coe.1 hb)
      by_cases ea : a = u
      · by_cases eb : b = u
        · rw [ea, eb]
        · subst ea; exact absurd e.symm (hw' b (mem_erase.2 ⟨eb, hb.2⟩) hb.1).1
      · by_cases eb : b = u
        · subst eb; exact absurd e (hw' a (mem_erase.2 ⟨ea, ha.2⟩) ha.1).1
        · exact hp.1 (by simpa using ⟨ha.2, ea⟩) (by simpa using ⟨hb.2, eb⟩) e
    · intro x hx
      have hx' := mem_erase.1 hx
      by_cases e : x = u
      · subst e
        rw [← hsign, hp.2 v hw, rank_erase l hw v, rank_erase l huw x, ← comm]
        simp only [lt_irrefl, ite_false, add_zero]
        have : rank l ((σ.erase x).erase v) v = rank l ((σ.erase x).erase v) x := by
          unfold rank
          rw [filter_congr fun y hy =>
            (hw' y (mem_of_mem_erase hy) (mem_erase.1 hy).1).2]
        rw [this]
      · have hxu : x ∈ σ.erase u := mem_erase.2 ⟨e, hx'.2⟩
        rw [hp.2 x hxu, rank_erase l hw x, rank_erase l huw x, ← comm]
        have h1 := hw' x hxu hx'.1
        have h2 : |l x| ≠ |l v| := fun e' => hx'.1 (hp.1 hxu hw e')
        have : (|l v| < |l x| ↔ |l u| < |l x|) := by
          have := h1.2
          have := h1.1
          omega
        simp only [this]

/-- Step 1, for the sides themselves in place of the vertices left out. -/
lemma card_sides (l : V → ℤ) {σ : Finset V} {n : ℕ} (hσ : #σ = n + 1) :
    #{τ ∈ σ.powersetCard n | Pos l τ} = #{v ∈ σ | Pos l (σ.erase v)} := by
  symm
  refine card_bij (fun v _ => σ.erase v) ?_ ?_ ?_
  · intro v hv
    rw [mem_filter] at hv
    refine mem_filter.2 ⟨mem_powersetCard.2 ⟨erase_subset _ _, ?_⟩, hv.2⟩
    rw [card_erase_of_mem hv.1, hσ]; rfl
  · intro a ha b hb e
    exact erase_injOn σ (mem_filter.1 ha).1 (mem_filter.1 hb).1 e
  · intro τ hτ
    rw [mem_filter, mem_powersetCard] at hτ
    obtain ⟨⟨hs, hc⟩, hp⟩ := hτ
    obtain ⟨a, ha⟩ : ∃ a, σ \ τ = {a} := card_eq_one.1 (by rw [card_sdiff_of_subset hs]; omega)
    have haσ : a ∈ σ := (mem_sdiff.1 (ha ▸ mem_singleton_self a)).1
    have : σ.erase a = τ := by
      rw [← sdiff_singleton_eq_erase, ← ha, Finset.sdiff_sdiff_eq_self hs]
    exact ⟨a, mem_filter.2 ⟨haσ, this ▸ hp⟩, this⟩

/-- The combinatorial kind of the divisions: `F` is the set of the simplices with `n` vertices,
`P` is the half `K⁺`, and `G` belongs to `K⁰`, a division of the same kind for `n - 1`. A simplex
with `n - 1` vertices lies in one simplex of the half if it belongs to `K⁰`; otherwise it lies in
two or it does not belong to the half. For `n = 0` there is only the empty simplex. -/
def Sphere (ν : V → V) : ℕ → Finset (Finset V) → Prop
  | 0, F => F = {∅}
  | n + 1, F => ∃ P G : Finset (Finset V), Sphere ν n G ∧ F = P ∪ P.image (image ν) ∧
      Disjoint P (P.image (image ν)) ∧ (∀ σ ∈ P, #σ = n + 1) ∧
      (∀ ρ ∈ G, #{σ ∈ P | ρ ⊆ σ} = 1) ∧
      ∀ ρ, #ρ = n → ρ ∉ G → #{σ ∈ P | ρ ⊆ σ} = 0 ∨ #{σ ∈ P | ρ ⊆ σ} = 2

lemma Sphere.card {ν : V → V} (hν : ν.Injective) {n : ℕ} {F : Finset (Finset V)}
    (h : Sphere ν n F) : ∀ σ ∈ F, #σ = n := by
  cases n with
  | zero => intro σ hσ; rw [Sphere] at h; subst h; simp_all
  | succ n =>
    obtain ⟨P, G, -, rfl, -, hc, -⟩ := h
    intro σ hσ
    rcases mem_union.1 hσ with h | h
    · exact hc σ h
    · obtain ⟨τ, hτ, rfl⟩ := mem_image.1 h
      rw [card_image_of_injective _ hν, hc τ hτ]

/-- The map `v ↦ -v` exchanges positive and negative alternating simplices. -/
lemma pos_image {ν : V → V} (hν : ν.Injective) {l : V → ℤ} {σ : Finset V}
    (odd : ∀ v ∈ σ, l (ν v) = -l v) (h0 : ∀ v ∈ σ, l v ≠ 0) :
    Pos l (σ.image ν) ↔ Neg l σ := by
  have hr : ∀ v ∈ σ, rank l (σ.image ν) (ν v) = rank l σ v := by
    intro v hv
    unfold rank
    rw [filter_image, card_image_of_injective _ hν]
    congr 1
    refine filter_congr fun w hw => ?_
    rw [odd v hv, odd w hw, abs_neg, abs_neg]
  unfold Pos Neg
  refine and_congr ?_ ?_
  · constructor
    · intro h a ha b hb e
      refine hν (h (by simpa using ⟨a, ha, rfl⟩) (by simpa using ⟨b, hb, rfl⟩) ?_)
      simp only [odd a ha, odd b hb, abs_neg]; exact e
    · intro h a ha b hb e
      simp only [coe_image, Set.mem_image, mem_coe] at ha hb
      obtain ⟨a, ha, rfl⟩ := ha
      obtain ⟨b, hb, rfl⟩ := hb
      simp only [odd a ha, odd b hb, abs_neg] at e
      rw [h ha hb e]
  · simp only [forall_mem_image]
    refine forall₂_congr fun v hv => ?_
    rw [hr v hv, odd v hv]
    have := h0 v hv
    constructor
    · intro h; rw [← h]; omega
    · intro h; rw [← not_iff_not, ← h]; omega

/-- Step 2: the number of the positive alternating simplices with `n` vertices is odd. -/
lemma odd_card_pos {ν : V → V} (hν : ν.Injective) {l : V → ℤ} : ∀ {n : ℕ} {F : Finset (Finset V)},
    Sphere ν n F → (∀ σ ∈ F, ∀ v ∈ σ, l (ν v) = -l v) →
    (∀ σ ∈ F, ∀ v ∈ σ, ∀ w ∈ σ, l v + l w ≠ 0) → Odd (#{σ ∈ F | Pos l σ}) := by
  intro n
  induction n with
  | zero =>
    intro F h _ _
    rw [Sphere] at h
    subst h
    have : Pos l (∅ : Finset V) := ⟨by simp, by simp⟩
    rw [filter_singleton, ite_eq_left this]; simp
  | succ n ih =>
    rintro F ⟨P, G, hG, rfl, hd, hc, h1, h2⟩ hodd hopp
    have hP : P ⊆ P ∪ P.image (image ν) := subset_union_left
    have hGP : ∀ ρ ∈ G, ∃ σ ∈ P, ρ ⊆ σ := fun ρ hρ => by
      obtain ⟨σ, hσ⟩ := card_pos.1 (by rw [h1 ρ hρ]; exact one_pos)
      exact ⟨σ, (mem_filter.1 hσ).1, (mem_filter.1 hσ).2⟩
    have hGodd := ih hG
      (fun ρ hρ v hv => by
        obtain ⟨σ, hσ, hs⟩ := hGP ρ hρ
        exact hodd σ (hP hσ) v (hs hv))
      (fun ρ hρ v hv w hw => by
        obtain ⟨σ, hσ, hs⟩ := hGP ρ hρ
        exact hopp σ (hP hσ) v (hs hv) w (hs hw))
    -- the pairs `τ ⊂ σ`, counted in two ways
    let T : Finset (Finset V) := {τ ∈ P.biUnion (powersetCard n) | Pos l τ}
    have count := sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow
      (s := P) (t := T) (fun σ τ => τ ⊆ σ)
    simp only [bipartiteAbove, bipartiteBelow] at count
    have left : ∀ σ ∈ P, #{τ ∈ T | τ ⊆ σ} = #{v ∈ σ | Pos l (σ.erase v)} := by
      intro σ hσ
      rw [← card_sides l (hc σ hσ)]
      congr 1
      ext τ
      simp only [T, mem_filter, mem_biUnion, mem_powersetCard]
      constructor
      · rintro ⟨⟨⟨_, _, _, h⟩, hp⟩, hs⟩; exact ⟨⟨hs, h⟩, hp⟩
      · rintro ⟨⟨hs, h⟩, hp⟩; exact ⟨⟨⟨σ, hσ, hs, h⟩, hp⟩, hs⟩
    -- counted by `σ`: the number `a` of all alternating simplices of the half
    have hleft : (∑ σ ∈ P, #{τ ∈ T | τ ⊆ σ}) % 2 = #{σ ∈ P | Pos l σ ∨ Neg l σ} % 2 := by
      rw [card_filter, sum_nat_mod, sum_nat_mod (f := fun σ => if Pos l σ ∨ Neg l σ then 1 else 0)]
      congr 1
      refine sum_congr rfl fun σ hσ => ?_
      rw [left σ hσ]
      split_ifs with ha
      · rw [sides_alternating (card_pos.1 (by rw [hc σ hσ]; omega)) ha]
      · rcases sides_not_alternating (hopp σ (hP hσ)) ha with e | e <;> rw [e]
    -- counted by `τ`: the positive alternating simplices of the equator
    have hright : (∑ τ ∈ T, #{σ ∈ P | τ ⊆ σ}) % 2 = #{ρ ∈ G | Pos l ρ} % 2 := by
      have hsub : ({ρ ∈ G | Pos l ρ} : Finset (Finset V)) = {τ ∈ T | τ ∈ G} := by
        ext ρ
        simp only [T, mem_filter, mem_biUnion, mem_powersetCard]
        constructor
        · rintro ⟨hρ, hp⟩
          obtain ⟨σ, hσ, hs⟩ := hGP ρ hρ
          exact ⟨⟨⟨σ, hσ, hs, hG.card hν ρ hρ⟩, hp⟩, hρ⟩
        · rintro ⟨⟨_, hp⟩, hρ⟩; exact ⟨hρ, hp⟩
      rw [hsub, card_filter, sum_nat_mod, sum_nat_mod (f := fun τ => if τ ∈ G then 1 else 0)]
      congr 1
      refine sum_congr rfl fun τ hτ => ?_
      split_ifs with hg
      · rw [h1 τ hg]
      · simp only [T, mem_filter, mem_biUnion, mem_powersetCard] at hτ
        obtain ⟨⟨_, _, _, hcard⟩, _⟩ := hτ
        rcases h2 τ hcard hg with e | e <;> rw [e]
    -- the positive ones of `K` are those of the half and the images of its negative ones
    have total : #{σ ∈ P ∪ P.image (image ν) | Pos l σ} = #{σ ∈ P | Pos l σ ∨ Neg l σ} := by
      rw [filter_union, card_union_of_disjoint (disjoint_filter_filter hd), filter_image,
        card_image_of_injective _ (image_injective hν), filter_or, card_union_of_disjoint]
      · congr 2
        refine filter_congr fun σ hσ => pos_image hν (hodd σ (hP hσ)) fun v hv h => ?_
        exact hopp σ (hP hσ) v hv v hv (by rw [h]; rfl)
      · rw [disjoint_filter]
        intro σ hσ hp hn
        obtain ⟨v, hv⟩ := card_pos.1 (by rw [hc σ hσ]; omega : 0 < #σ)
        have := hp.2 v hv
        have := hn.2 v hv
        tauto
    rw [total, Nat.odd_iff, ← hleft, count, hright, ← Nat.odd_iff]
    exact hGodd

/-! ### Barycentric subdivision keeps the combinatorial kind -/

/-- The simplices of the barycentric subdivision with as many vertices as those of `F`: full flags
`σ₁ ⊂ σ₂ ⊂ … ⊂ σₙ = σ` of nonempty subsets of a member `σ` of `F`. -/
def sd (F : Finset (Finset V)) : Finset (Finset (Finset V)) :=
  F.biUnion fun σ => {c ∈ σ.powerset.powerset | c.sup id = σ ∧
    (∀ s ∈ c, ∀ t ∈ c, s ⊆ t ∨ t ⊆ s) ∧ ∅ ∉ c ∧ #c = #σ}

lemma mem_sd {F : Finset (Finset V)} {c : Finset (Finset V)} :
    c ∈ sd F ↔ c.sup id ∈ F ∧ (∀ s ∈ c, ∀ t ∈ c, s ⊆ t ∨ t ⊆ s) ∧ ∅ ∉ c ∧ #c = #(c.sup id) := by
  simp only [sd, mem_biUnion, mem_filter, mem_powerset]
  constructor
  · rintro ⟨σ, hσ, -, rfl, h⟩; exact ⟨hσ, h⟩
  · rintro ⟨h, h'⟩
    exact ⟨_, h, fun s hs => mem_powerset.2 (le_sup (f := id) hs), rfl, h'⟩

section chains
variable {c : Finset (Finset V)} (hc : ∀ s ∈ c, ∀ t ∈ c, s ⊆ t ∨ t ⊆ s)
include hc

omit [DecidableEq V] in
lemma chain_eq {s t : Finset V} (hs : s ∈ c) (ht : t ∈ c) (h : #s = #t) : s = t := by
  rcases hc s hs t ht with h' | h'
  · exact eq_of_subset_of_card_le h' h.ge
  · exact (eq_of_subset_of_card_le h' h.le).symm

omit [DecidableEq V] in
lemma chain_sub {s t : Finset V} (hs : s ∈ c) (ht : t ∈ c) (h : #s ≤ #t) : s ⊆ t := by
  rcases hc s hs t ht with h' | h'
  · exact h'
  · exact (eq_of_subset_of_card_le h' h).symm.subset

lemma chain_sup_mem (hne : c.Nonempty) : c.sup id ∈ c := by
  obtain ⟨m, hm, hmax⟩ := exists_max_image c card hne
  have : c.sup id = m := le_antisymm
    (Finset.sup_le fun s hs => chain_sub hc hs hm (hmax s hs)) (le_sup (f := id) hm)
  rwa [this]

lemma chain_card_sup {n : ℕ} (h0 : ∅ ∉ c) (hn : #c = n) (hle : ∀ s ∈ c, #s ≤ n) :
    #(c.sup id) = n := by
  rcases c.eq_empty_or_nonempty with rfl | hne
  · simpa using hn
  have hinj : Set.InjOn card (c : Set (Finset V)) := fun s hs t ht h => chain_eq hc hs ht h
  have himg : c.image card = Icc 1 n := by
    refine eq_of_subset_of_card_le (fun i hi => ?_) (by rw [card_image_of_injOn hinj, hn]; simp)
    obtain ⟨s, hs, rfl⟩ := mem_image.1 hi
    exact mem_Icc.2 ⟨card_pos.2 (ne_empty_iff_nonempty.1 fun e => h0 (e ▸ hs)), hle s hs⟩
  have : n ∈ c.image card := by
    rw [himg, mem_Icc]; exact ⟨hn ▸ card_pos.2 hne, le_rfl⟩
  obtain ⟨s, hs, hs'⟩ := mem_image.1 this
  exact le_antisymm (hle _ (chain_sup_mem hc hne))
    (hs' ▸ card_le_card (le_sup (f := id) hs))

end chains

/-- A flag that ends with the ridge `ρ` lies in as many full flags as `ρ` lies in simplices. -/
lemma card_above_flag {n : ℕ} {P : Finset (Finset V)} (hP : ∀ σ ∈ P, #σ = n + 1)
    {c : Finset (Finset V)} (hc : ∀ s ∈ c, ∀ t ∈ c, s ⊆ t ∨ t ⊆ s) (h0 : ∅ ∉ c)
    (hn : #c = n) (hs : #(c.sup id) = n) :
    #{d ∈ sd P | c ⊆ d} = #{σ ∈ P | c.sup id ⊆ σ} := by
  have small : ∀ σ ∈ P, σ ∉ c := fun σ hσ h => by
    have := card_le_card (le_sup (f := id) h)
    simp only [id, hP σ hσ, hs] at this; omega
  symm
  refine card_bij (fun σ _ => insert σ c) ?_ ?_ ?_
  · intro σ hσ
    obtain ⟨hσ, hsub⟩ := mem_filter.1 hσ
    refine mem_filter.2 ⟨mem_sd.2 ?_, subset_insert _ _⟩
    have e : (insert σ c).sup id = σ := by rw [sup_insert]; exact sup_eq_left.2 hsub
    have hall : ∀ t ∈ c, t ⊆ σ := fun t ht => (le_sup (f := id) ht).trans hsub
    rw [e]
    refine ⟨hσ, ?_, ?_, ?_⟩
    · intro s hs' t ht'
      rcases mem_insert.1 hs' with rfl | h <;> rcases mem_insert.1 ht' with rfl | h'
      · exact Or.inl subset_rfl
      · exact Or.inr (hall t h')
      · exact Or.inl (hall s h)
      · exact hc s h t h'
    · rw [mem_insert]
      rintro (h | h)
      · have := hP σ hσ; rw [← h] at this; simp at this
      · exact h0 h
    · rw [card_insert_of_notMem (small σ hσ), hn, hP σ hσ]
  · intro σ hσ σ' hσ' e
    have : σ ∈ insert σ' c := by have := mem_insert_self σ c; rwa [e] at this
    exact (mem_insert.1 this).resolve_right (small σ (mem_filter.1 hσ).1)
  · intro d hd
    obtain ⟨hd, hcd⟩ := mem_filter.1 hd
    obtain ⟨h1, h2, h3, h4⟩ := mem_sd.1 hd
    have hne : d.Nonempty := card_pos.1 (by rw [h4, hP _ h1]; omega)
    refine ⟨d.sup id, mem_filter.2 ⟨h1, sup_mono hcd⟩, ?_⟩
    refine eq_of_subset_of_card_le (insert_subset (chain_sup_mem h2 hne) hcd) ?_
    rw [card_insert_of_notMem (small _ h1), hn, h4, hP _ h1]

/-- A flag with a full top and one step missing lies in exactly two full flags. -/
lemma card_above_gap {n : ℕ} {P : Finset (Finset V)} (hP : ∀ σ ∈ P, #σ = n + 1)
    {c : Finset (Finset V)} (hc : ∀ s ∈ c, ∀ t ∈ c, s ⊆ t ∨ t ⊆ s) (h0 : ∅ ∉ c)
    (hn : #c = n) {σ : Finset V} (hσ : σ ∈ P) (hσc : σ ∈ c) (htop : ∀ s ∈ c, s ⊆ σ) :
    #{d ∈ sd P | c ⊆ d} = 2 := by
  have hinj : Set.InjOn card (c : Set (Finset V)) := fun s hs t ht h => chain_eq hc hs ht h
  have hpos : ∀ s ∈ c, 1 ≤ #s := fun s hs =>
    card_pos.2 (ne_empty_iff_nonempty.1 fun e => h0 (e ▸ hs))
  have hle : ∀ s ∈ c, #s ≤ n + 1 := fun s hs => (card_le_card (htop s hs)).trans (hP σ hσ).le
  have hsub : c.image card ⊆ Icc 1 (n + 1) := fun i hi => by
    obtain ⟨s, hs, rfl⟩ := mem_image.1 hi
    exact mem_Icc.2 ⟨hpos s hs, hle s hs⟩
  -- the number `i` of vertices that is missing
  obtain ⟨i, hi⟩ : ∃ i, Icc 1 (n + 1) \ c.image card = {i} := by
    refine card_eq_one.1 ?_
    rw [card_sdiff_of_subset hsub, card_image_of_injOn hinj, hn]; simp
  have hi' : ∀ j, 1 ≤ j → j ≤ n + 1 → j ≠ i → ∃ s ∈ c, #s = j := by
    intro j h1 h2 h3
    by_contra hno
    have : j ∈ Icc 1 (n + 1) \ c.image card :=
      mem_sdiff.2 ⟨mem_Icc.2 ⟨h1, h2⟩, fun h => hno (mem_image.1 h)⟩
    rw [hi, mem_singleton] at this; exact h3 this
  have hii : i ∈ Icc 1 (n + 1) \ c.image card := by rw [hi]; exact mem_singleton_self i
  obtain ⟨hi1, hi2⟩ := mem_sdiff.1 hii
  rw [mem_Icc] at hi1
  have hic : ∀ s ∈ c, #s ≠ i := fun s hs e => hi2 (mem_image.2 ⟨s, hs, e⟩)
  have hin : i ≠ n + 1 := fun e => hic σ hσc (e ▸ hP σ hσ)
  obtain ⟨U, hU, hUc⟩ := hi' (i + 1) (by omega) (by omega) (by omega)
  obtain ⟨L, hLc, hLU, hLt, hL⟩ : ∃ L : Finset V, #L = i - 1 ∧ L ⊆ U ∧
      (∀ t ∈ c, #t < i → t ⊆ L) ∧ (L = ∅ ∨ L ∈ c) := by
    by_cases h1 : i = 1
    · exact ⟨∅, by simp [h1], empty_subset _, fun t ht h => by have := hpos t ht; omega,
        Or.inl rfl⟩
    · obtain ⟨L, hL, hLc⟩ := hi' (i - 1) (by omega) (by omega) (by omega)
      exact ⟨L, hLc, chain_sub hc hL hU (by omega),
        fun t ht h => chain_sub hc ht hL (by omega), Or.inr hL⟩
  obtain ⟨a, b, hab, hUL⟩ : ∃ a b, a ≠ b ∧ U \ L = {a, b} :=
    card_eq_two.1 (by rw [card_sdiff_of_subset hLU]; omega)
  have hsupc : c.sup id = σ := le_antisymm (Finset.sup_le htop) (le_sup (f := id) hσc)
  -- the two sets which fill the gap
  have fill : ∀ x ∈ U \ L, insert x L ∉ c ∧ insert (insert x L) c ∈ sd P := by
    intro x hx
    obtain ⟨hxU, hxL⟩ := mem_sdiff.1 hx
    have hcard : #(insert x L) = i := by rw [card_insert_of_notMem hxL]; omega
    have hnot : insert x L ∉ c := fun h => hic _ h hcard
    have hsU : insert x L ⊆ U := insert_subset hxU hLU
    have cmp : ∀ y ∈ c, insert x L ⊆ y ∨ y ⊆ insert x L := by
      intro y hy
      rcases lt_or_gt_of_ne (hic y hy) with h | h
      · exact Or.inr ((hLt y hy h).trans (subset_insert _ _))
      · exact Or.inl (hsU.trans (chain_sub hc hU hy (by omega)))
    have e : (insert (insert x L) c).sup id = σ := by
      rw [sup_insert, hsupc]; exact sup_eq_right.2 (hsU.trans (htop U hU))
    refine ⟨hnot, mem_sd.2 ?_⟩
    rw [e]
    refine ⟨hσ, ?_, ?_, ?_⟩
    · intro s hs t ht
      rcases mem_insert.1 hs with rfl | hs <;> rcases mem_insert.1 ht with rfl | ht
      · exact Or.inl subset_rfl
      · exact cmp t ht
      · exact (cmp s hs).symm
      · exact hc s hs t ht
    · rw [mem_insert]
      rintro (h | h)
      · exact (insert_nonempty x L).ne_empty h.symm
      · exact h0 h
    · rw [card_insert_of_notMem hnot, hn, hP σ hσ]
  have haU : a ∈ U \ L := by rw [hUL]; simp
  have hbU : b ∈ U \ L := by rw [hUL]; simp
  rw [card_eq_two]
  refine ⟨insert (insert a L) c, insert (insert b L) c, ?_, ?_⟩
  · intro e
    have h1 : insert a L ∈ insert (insert b L) c := by rw [← e]; exact mem_insert_self _ _
    have h2 := (mem_insert.1 h1).resolve_right (fill a haU).1
    have h3 : a ∈ insert b L := by rw [← h2]; exact mem_insert_self _ _
    exact (mem_insert.1 h3).elim hab (mem_sdiff.1 haU).2
  · ext d
    simp only [mem_filter, mem_insert, mem_singleton]
    constructor
    · rintro ⟨hd, hcd⟩
      obtain ⟨h1, h2, h3, h4⟩ := mem_sd.1 hd
      have hdc := hP _ h1
      obtain ⟨t, ht⟩ : ∃ t, d \ c = {t} :=
        card_eq_one.1 (by rw [card_sdiff_of_subset hcd]; omega)
      obtain ⟨htd, htc⟩ := mem_sdiff.1 (ht ▸ mem_singleton_self t : t ∈ d \ c)
      have hde : d = insert t c := by
        rw [insert_eq, ← ht, sdiff_union_of_subset hcd]
      have hti : #t = i := by
        by_contra hne
        obtain ⟨s, hs, hs'⟩ := hi' #t
          (card_pos.2 (ne_empty_iff_nonempty.1 fun e => h3 (e ▸ htd)))
          ((card_le_card (le_sup (f := id) htd)).trans hdc.le) hne
        exact htc (chain_eq h2 (hcd hs) htd hs' ▸ hs)
      have hLt' : L ⊆ t := by
        rcases hL with rfl | hL
        · exact empty_subset _
        · exact chain_sub h2 (hcd hL) htd (by omega)
      have htU : t ⊆ U := chain_sub h2 htd (hcd hU) (by omega)
      obtain ⟨x, hx⟩ : ∃ x, t \ L = {x} :=
        card_eq_one.1 (by rw [card_sdiff_of_subset hLt']; omega)
      have hxt : t = insert x L := by rw [insert_eq, ← hx, sdiff_union_of_subset hLt']
      have hxU : x ∈ U \ L :=
        sdiff_subset_sdiff htU subset_rfl (hx ▸ mem_singleton_self x : x ∈ t \ L)
      rw [hUL, mem_insert, mem_singleton] at hxU
      rcases hxU with rfl | rfl
      · left; rw [hde, hxt]
      · right; rw [hde, hxt]
    · rintro (rfl | rfl)
      · exact ⟨(fill a haU).2, subset_insert _ _⟩
      · exact ⟨(fill b hbU).2, subset_insert _ _⟩

lemma image_mem_sd {ν : V → V} (hν : ν.Injective) {F : Finset (Finset V)}
    {c : Finset (Finset V)} (h : c ∈ sd F) : c.image (image ν) ∈ sd (F.image (image ν)) := by
  obtain ⟨h1, h2, h3, h4⟩ := mem_sd.1 h
  have e : (c.image (image ν)).sup id = (c.sup id).image ν := by
    ext x
    simp only [mem_sup, mem_image, id, exists_exists_and_eq_and]
    constructor
    · rintro ⟨s, hs, y, hy, rfl⟩; exact ⟨y, ⟨s, hs, hy⟩, rfl⟩
    · rintro ⟨y, ⟨s, hs, hy⟩, rfl⟩; exact ⟨s, hs, y, hy, rfl⟩
  refine mem_sd.2 ?_
  rw [e]
  refine ⟨mem_image_of_mem _ h1, ?_, ?_, ?_⟩
  · intro s' hs' t' ht'
    obtain ⟨s, hs, rfl⟩ := mem_image.1 hs'
    obtain ⟨t, ht, rfl⟩ := mem_image.1 ht'
    exact (h2 s hs t ht).imp (image_subset_image ·) (image_subset_image ·)
  · intro h
    obtain ⟨s, hs, e⟩ := mem_image.1 h
    exact h3 (image_eq_empty.1 e ▸ hs)
  · rw [card_image_of_injective _ (image_injective hν), card_image_of_injective _ hν, h4]

lemma sd_image {ν : V → V} (hν : ν.Involutive) (F : Finset (Finset V)) :
    sd (F.image (image ν)) = (sd F).image (image (image ν)) := by
  have h2 : (image ν).Involutive := fun s => by
    rw [image_image, hν.comp_self, image_id]
  have h3 : (image (image ν)).Involutive := fun s => by
    rw [image_image, h2.comp_self, image_id]
  ext c
  rw [mem_image]
  constructor
  · intro h
    refine ⟨c.image (image ν), ?_, h3 c⟩
    have := image_mem_sd hν.injective h
    rwa [image_image, h2.comp_self, image_id] at this
  · rintro ⟨d, hd, rfl⟩; exact image_mem_sd hν.injective hd

/-- Barycentric subdivision gives a division of the same kind; its half is the subdivision of the
half, and its equator that of the equator. -/
theorem Sphere.sd {ν : V → V} (hν : ν.Involutive) : ∀ {n : ℕ} {F : Finset (Finset V)},
    Sphere ν n F → Sphere (image ν) n (sd F) := by
  intro n
  induction n with
  | zero =>
    intro F h
    rw [Sphere] at h ⊢
    subst h
    ext c
    rw [mem_sd, mem_singleton, mem_singleton]
    constructor
    · rintro ⟨h1, -, -, h4⟩
      rw [h1] at h4; exact card_eq_zero.1 h4
    · rintro rfl; simp
  | succ n ih =>
    rintro F ⟨P, G, hG, rfl, hd, hc, h1, h2⟩
    have hGc := hG.card hν.injective
    refine ⟨Tucker.sd P, Tucker.sd G, ih hG, ?_, ?_, ?_, ?_, ?_⟩
    · rw [← sd_image hν]
      ext c
      simp only [mem_union, mem_sd]
      tauto
    · rw [← sd_image hν, disjoint_left]
      intro c h h'
      exact disjoint_left.1 hd (mem_sd.1 h).1 (mem_sd.1 h').1
    · intro c h
      obtain ⟨h1, -, -, h4⟩ := mem_sd.1 h
      rw [h4, hc _ h1]
    · intro c h
      obtain ⟨hs, h2, h3, h4⟩ := mem_sd.1 h
      have := hGc _ hs
      rw [card_above_flag hc h2 h3 (h4.trans this) this, h1 _ hs]
    · intro c hcn hcG
      rcases Finset.eq_empty_or_nonempty ({d ∈ Tucker.sd P | c ⊆ d} : Finset _) with he | ⟨d, hd⟩
      · left; rw [he, card_empty]
      obtain ⟨hd, hcd⟩ := mem_filter.1 hd
      obtain ⟨g1, g2, g3, g4⟩ := mem_sd.1 hd
      have k2 : ∀ s ∈ c, ∀ t ∈ c, s ⊆ t ∨ t ⊆ s := fun s hs t ht => g2 s (hcd hs) t (hcd ht)
      have k3 : ∅ ∉ c := fun h => g3 (hcd h)
      by_cases hle : ∀ s ∈ c, #s ≤ n
      · have hs := chain_card_sup k2 k3 hcn hle
        rw [card_above_flag hc k2 k3 hcn hs]
        exact h2 _ hs fun h => hcG (mem_sd.2 ⟨h, k2, k3, by rw [hcn, hs]⟩)
      · right
        push Not at hle
        obtain ⟨s, hs, hsn⟩ := hle
        have hsd : ∀ t ∈ c, t ⊆ d.sup id := fun t ht => le_sup (f := id) (hcd ht)
        have : s = d.sup id := eq_of_subset_of_card_le (hsd s hs) (by rw [hc _ g1]; omega)
        exact card_above_gap hc k2 k3 hcn g1 (this ▸ hs) hsd

/-! ### The cross-polytope -/

/-- The opposite of the vertex `(i, b)`, which stands for `e_i` or `-e_i`. -/
def flip (v : ℕ × Bool) : ℕ × Bool := (v.1, !v.2)

lemma flip_flip : flip.Involutive := fun v => by simp [flip]

/-- The vertices of a face: `(i, ε i)` for `i < n`. -/
def face (n : ℕ) (ε : ℕ → Bool) : Finset (ℕ × Bool) := (range n).image fun i => (i, ε i)

lemma mem_face {n : ℕ} {ε : ℕ → Bool} {v : ℕ × Bool} :
    v ∈ face n ε ↔ v.1 < n ∧ v.2 = ε v.1 := by
  obtain ⟨i, b⟩ := v
  simp only [face, mem_image, mem_range, Prod.mk.injEq]
  constructor
  · rintro ⟨j, hj, rfl, rfl⟩; exact ⟨hj, rfl⟩
  · rintro ⟨h, rfl⟩; exact ⟨i, h, rfl, rfl⟩

lemma card_face (n : ℕ) (ε : ℕ → Bool) : #(face n ε) = n := by
  rw [face, card_image_of_injective _ fun i j h => (Prod.mk.inj h).1, card_range]

/-- The faces of the cross-polytope with `n` vertices. -/
def cross : ℕ → Finset (Finset (ℕ × Bool))
  | 0 => {∅}
  | n + 1 => (cross n).image (insert (n, true)) ∪
      ((cross n).image (insert (n, true))).image (image flip)

lemma face_succ (n : ℕ) (ε : ℕ → Bool) : face (n + 1) ε = insert (n, ε n) (face n ε) := by
  rw [face, range_add_one, image_insert, face]

lemma image_flip_face (n : ℕ) (ε : ℕ → Bool) :
    (face n ε).image flip = face n fun i => !ε i := by
  rw [face, image_image]; rfl

lemma face_congr {n : ℕ} {ε δ : ℕ → Bool} (h : ∀ i < n, ε i = δ i) : face n ε = face n δ :=
  image_congr fun i hi => by simp only [h i (by simpa using hi)]

lemma mem_cross {n : ℕ} {σ : Finset (ℕ × Bool)} : σ ∈ cross n ↔ ∃ ε, σ = face n ε := by
  induction n generalizing σ with
  | zero => simp [cross, face]
  | succ n ih =>
    simp only [cross, mem_union, mem_image, exists_exists_and_eq_and, ih]
    constructor
    · rintro (⟨τ, ⟨ε, rfl⟩, rfl⟩ | ⟨τ, ⟨ε, rfl⟩, rfl⟩)
      · refine ⟨Function.update ε n true, ?_⟩
        rw [face_succ, Function.update_self]
        congr 1
        exact face_congr fun i hi => (Function.update_of_ne hi.ne _ _).symm
      · refine ⟨Function.update (fun i => !ε i) n false, ?_⟩
        rw [face_succ, Function.update_self, image_insert, image_flip_face]
        congr 1
        exact face_congr fun i hi => by rw [Function.update_of_ne hi.ne]
    · rintro ⟨ε, rfl⟩
      rw [face_succ]
      cases h : ε n
      · right
        refine ⟨face n fun i => !ε i, ⟨_, rfl⟩, ?_⟩
        rw [image_insert, image_flip_face]
        simp [flip]
      · exact Or.inl ⟨face n ε, ⟨_, rfl⟩, rfl⟩

/-- Each ridge of the cross-polytope lies in two simplices: one sign is free. -/
lemma cross_ridge {n : ℕ} {ε : ℕ → Bool} {v : ℕ × Bool} (hv : v ∈ face n ε) :
    #{ρ ∈ cross n | (face n ε).erase v ⊆ ρ} = 2 := by
  obtain ⟨j, b⟩ := v
  obtain ⟨hj, hb⟩ := mem_face.1 hv
  simp only at hj hb
  subst hb
  rw [card_eq_two]
  refine ⟨face n ε, face n (Function.update ε j (!ε j)), ?_, ?_⟩
  · intro h
    rw [h, mem_face] at hv
    simp at hv
  · ext ρ
    simp only [mem_filter, mem_insert, mem_singleton, mem_cross]
    constructor
    · rintro ⟨⟨δ, rfl⟩, hs⟩
      have hδ : ∀ i < n, i ≠ j → δ i = ε i := by
        intro i hi hij
        have := hs (mem_erase.2 ⟨fun h => hij (Prod.mk.inj h).1,
          mem_face.2 ⟨hi, rfl⟩⟩ : (i, ε i) ∈ (face n ε).erase (j, ε j))
        exact (mem_face.1 this).2.symm
      by_cases h : δ j = ε j
      · left
        exact face_congr fun i hi => if e : i = j then e ▸ h else hδ i hi e
      · right
        refine face_congr fun i hi => ?_
        by_cases e : i = j
        · subst e; rw [Function.update_self]
          revert h; cases δ i <;> cases ε i <;> simp
        · rw [Function.update_of_ne e, hδ i hi e]
    · rintro (rfl | rfl)
      · exact ⟨⟨_, rfl⟩, erase_subset _ _⟩
      · refine ⟨⟨_, rfl⟩, fun w hw => ?_⟩
        obtain ⟨hw1, hw2⟩ := mem_erase.1 hw
        obtain ⟨h1, h2⟩ := mem_face.1 hw2
        refine mem_face.2 ⟨h1, ?_⟩
        rw [Function.update_of_ne, h2]
        exact fun e => hw1 (Prod.ext e (by rw [h2, e]))

lemma sphere_cross (n : ℕ) : Sphere flip n (cross n) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have hnot : ∀ ρ ∈ cross n, ∀ b, (n, b) ∉ ρ := by
      intro ρ hρ b h
      obtain ⟨ε, rfl⟩ := mem_cross.1 hρ
      exact absurd (mem_face.1 h).1 (lt_irrefl n)
    have hcard : ∀ ρ ∈ cross n, #ρ = n := by
      intro ρ hρ
      obtain ⟨ε, rfl⟩ := mem_cross.1 hρ
      exact card_face n ε
    refine ⟨_, _, ih, rfl, ?_, ?_, ?_, ?_⟩
    · rw [disjoint_left]
      intro σ h h'
      obtain ⟨ρ, hρ, rfl⟩ := mem_image.1 h
      obtain ⟨σ', h', e⟩ := mem_image.1 h'
      obtain ⟨ρ', hρ', rfl⟩ := mem_image.1 h'
      have : (n, true) ∈ (insert (n, true) ρ').image flip := by rw [e]; exact mem_insert_self _ _
      obtain ⟨⟨i, b⟩, hw, hw'⟩ := mem_image.1 this
      simp only [flip, Prod.mk.injEq] at hw'
      obtain ⟨rfl, hb⟩ := hw'
      rcases mem_insert.1 hw with h | h
      · rw [(Prod.mk.inj h).2] at hb; simp at hb
      · exact hnot ρ' hρ' b h
    · intro σ h
      obtain ⟨ρ, hρ, rfl⟩ := mem_image.1 h
      rw [card_insert_of_notMem (hnot ρ hρ _), hcard ρ hρ]
    · intro ρ hρ
      rw [card_eq_one]
      refine ⟨insert (n, true) ρ, ?_⟩
      ext σ
      simp only [mem_filter, mem_image, mem_singleton]
      constructor
      · rintro ⟨⟨ρ', hρ', rfl⟩, hs⟩
        rw [eq_of_subset_of_card_le
          ((subset_insert_iff_of_notMem (hnot ρ hρ _)).1 hs) (by rw [hcard ρ hρ, hcard ρ' hρ'])]
      · rintro rfl; exact ⟨⟨ρ, hρ, rfl⟩, subset_insert _ _⟩
    · intro τ hτ hτG
      rcases Finset.eq_empty_or_nonempty
        ({σ ∈ (cross n).image (insert (n, true)) | τ ⊆ σ} : Finset _) with he | ⟨σ, hσ⟩
      · left; rw [he, card_empty]
      right
      obtain ⟨hσ, hs⟩ := mem_filter.1 hσ
      obtain ⟨ρ, hρ, rfl⟩ := mem_image.1 hσ
      have hmem : (n, true) ∈ τ := by
        by_contra hno
        exact hτG (eq_of_subset_of_card_le ((subset_insert_iff_of_notMem hno).1 hs)
          (by rw [hτ, hcard ρ hρ]) ▸ hρ)
      have hsub : τ.erase (n, true) ⊆ ρ := subset_insert_iff.1 hs
      obtain ⟨ε, rfl⟩ := mem_cross.1 hρ
      have hnpos : 0 < n := hτ ▸ card_pos.2 ⟨_, hmem⟩
      obtain ⟨v, hv⟩ : ∃ v, face n ε \ τ.erase (n, true) = {v} := card_eq_one.1 (by
        rw [card_sdiff_of_subset hsub, card_face, card_erase_of_mem hmem, hτ]; omega)
      have hvf := (mem_sdiff.1 (hv ▸ mem_singleton_self v : v ∈ face n ε \ _)).1
      have e : τ.erase (n, true) = (face n ε).erase v := by
        rw [← sdiff_singleton_eq_erase v, ← hv, Finset.sdiff_sdiff_eq_self hsub]
      rw [← cross_ridge hvf, ← e]
      symm
      refine card_bij (fun ρ _ => insert (n, true) ρ) ?_ ?_ ?_
      · intro ρ' h
        obtain ⟨h1, h2⟩ := mem_filter.1 h
        exact mem_filter.2 ⟨mem_image_of_mem _ h1, subset_insert_iff.2 h2⟩
      · intro a ha b hb h
        have ha := hnot a (mem_filter.1 ha).1 true
        have hb := hnot b (mem_filter.1 hb).1 true
        rw [← erase_insert ha, ← erase_insert hb, h]
      · intro σ h
        obtain ⟨h1, h2⟩ := mem_filter.1 h
        obtain ⟨ρ', h3, rfl⟩ := mem_image.1 h1
        exact ⟨ρ', mem_filter.2 ⟨h3, subset_insert_iff.1 h2⟩, rfl⟩

/-! ### The divisions in `ℝⁿ` -/

/-- The mean of the points of a finite set. -/
noncomputable def barycentre {n : ℕ} (s : Finset (Fin n → ℝ)) : Fin n → ℝ :=
  (#s : ℝ)⁻¹ • ∑ x ∈ s, x

/-- The division of `◇` by its faces with constant signs `ε i` of the coordinates. A simplex is
the set of its vertices, some of the points `ε i • e i`. -/
def crossPolytope (n : ℕ) : Set (Finset (Fin n → ℝ)) :=
  {s | s.Nonempty ∧ ∃ ε : Fin n → ℝ, (∀ i, ε i = 1 ∨ ε i = -1) ∧
    ∀ x ∈ s, ∃ i, x = Pi.single i (ε i)}

/-- The barycentric subdivision: the vertices are the barycentres of the simplices of `K`, and the
simplices belong to the nonempty chains of simplices of `K`. -/
def subdivision {n : ℕ} (K : Set (Finset (Fin n → ℝ))) : Set (Finset (Fin n → ℝ)) :=
  {s | ∃ c : Finset (Finset (Fin n → ℝ)), c.Nonempty ∧ (∀ t ∈ c, t ∈ K) ∧
    (∀ t ∈ c, ∀ u ∈ c, t ⊆ u ∨ u ⊆ t) ∧ s = c.image barycentre}

/-- The `k`-fold barycentric subdivision of the division of `◇` in `ℝⁿ`. -/
def division (n k : ℕ) : Set (Finset (Fin n → ℝ)) := subdivision^[k] (crossPolytope n)

lemma division_succ (n k : ℕ) : division n (k + 1) = subdivision (division n k) :=
  Function.iterate_succ_apply' _ _ _

lemma barycentre_neg {n : ℕ} (s : Finset (Fin n → ℝ)) :
    barycentre (s.image fun x => -x) = -barycentre s := by
  unfold barycentre
  rw [card_image_of_injective _ neg_injective, sum_image fun a _ b _ h => neg_injective h,
    sum_neg_distrib, smul_neg]

/-- Every division in the statement carries simplices of the combinatorial kind. -/
theorem exists_sphere (n k : ℕ) : ∃ (V : Type) (_ : DecidableEq V) (ν : V → V)
    (F : Finset (Finset V)) (p : V → Fin n → ℝ), ν.Involutive ∧ Sphere ν n F ∧
      (∀ v, p (ν v) = -p v) ∧
      ∀ σ ∈ F, ∀ s ⊆ σ, s.Nonempty → s.image p ∈ division n k := by
  induction k with
  | zero =>
    refine ⟨ℕ × Bool, inferInstance, flip, cross n,
      fun v j => if (j : ℕ) = v.1 then (if v.2 then 1 else -1) else 0, flip_flip,
      sphere_cross n, ?_, ?_⟩
    · rintro ⟨i, b⟩
      ext j
      simp only [flip, Pi.neg_apply]
      cases b <;> split_ifs <;> simp_all
    · intro σ hσ s hs hne
      obtain ⟨ε, rfl⟩ := mem_cross.1 hσ
      refine ⟨hne.image _, fun i => if ε i then 1 else -1, fun i => ?_, ?_⟩
      · dsimp only; split_ifs <;> simp
      · intro x hx
        obtain ⟨v, hv, rfl⟩ := mem_image.1 hx
        obtain ⟨h1, h2⟩ := mem_face.1 (hs hv)
        refine ⟨⟨v.1, h1⟩, ?_⟩
        ext j
        simp only [Pi.single_apply, Fin.ext_iff, h2]
  | succ k ih =>
    obtain ⟨V, _, ν, F, p, hν, hF, hp, hK⟩ := ih
    refine ⟨Finset V, inferInstance, image ν, Tucker.sd F, fun t => barycentre (t.image p),
      fun s => by rw [image_image, hν.comp_self, image_id], hF.sd hν, ?_, ?_⟩
    · intro t
      change barycentre ((t.image ν).image p) = -barycentre (t.image p)
      rw [← barycentre_neg, image_image, image_image]
      congr 1
      exact image_congr fun v _ => hp v
    · intro c hc d hd hne
      obtain ⟨h1, h2, h3, -⟩ := mem_sd.1 hc
      rw [division_succ]
      refine ⟨d.image (image p), hne.image _, ?_, ?_, by rw [image_image]; rfl⟩
      · intro t' ht'
        obtain ⟨t, ht, rfl⟩ := mem_image.1 ht'
        exact hK _ h1 t (le_sup (f := id) (hd ht))
          (ne_empty_iff_nonempty.1 fun e => h3 (e ▸ hd ht))
      · intro t ht u hu
        obtain ⟨t, ht', rfl⟩ := mem_image.1 ht
        obtain ⟨u, hu', rfl⟩ := mem_image.1 hu
        exact (h2 t (hd ht') u (hd hu')).imp (image_subset_image ·) (image_subset_image ·)

/-- `geo.discrete.tucker.proof`. Tucker's lemma for the division of `◇ ⊂ ℝⁿ` and all its repeated
barycentric subdivisions. The labels `l v` of the vertices lie in `{±1, …, ±m}` and are odd. If no
edge joins opposite labels, then `n ≤ m`. -/
theorem tucker (n k m : ℕ) (_hn : 1 ≤ n) (l : (Fin n → ℝ) → ℤ)
    (range : ∀ v, {v} ∈ division n k → l v ≠ 0 ∧ |l v| ≤ m)
    (odd : ∀ v, {v} ∈ division n k → l (-v) = -l v)
    (edge : ∀ v w, v ≠ w → {v, w} ∈ division n k → l v + l w ≠ 0) : n ≤ m := by
  obtain ⟨V, _, ν, F, p, hν, hF, hp, hK⟩ := exists_sphere n k
  have vert : ∀ σ ∈ F, ∀ v ∈ σ, {p v} ∈ division n k := fun σ hσ v hv => by
    have := hK σ hσ {v} (singleton_subset_iff.2 hv) (singleton_nonempty v)
    rwa [image_singleton] at this
  -- Step 2 gives an alternating simplex with `n` vertices
  have h2 := odd_card_pos hν.injective (l := fun v => l (p v)) hF
    (fun σ hσ v hv => by simp only [hp]; exact odd _ (vert σ hσ v hv))
    (fun σ hσ v hv w hw => by
      by_cases e : p v = p w
      · have := (range _ (vert σ hσ v hv)).1
        simp only [← e]; omega
      · refine edge _ _ e ?_
        have := hK σ hσ {v, w} (insert_subset hv (singleton_subset_iff.2 hw)) (insert_nonempty _ _)
        rwa [image_insert, image_singleton] at this)
  obtain ⟨σ, hσ⟩ := card_pos.1 h2.pos
  obtain ⟨hσ, hinj, -⟩ := mem_filter.1 hσ
  -- Step 3: its labels have `n` different absolute values in `1, …, m`
  have := card_le_card_of_injOn (t := Icc (1 : ℤ) m) (fun v => |l (p v)|) (fun v hv => by
    obtain ⟨h0, h1⟩ := range _ (vert σ hσ v hv)
    exact mem_coe.2 (mem_Icc.2 ⟨Int.one_le_abs h0, h1⟩)) hinj
  rwa [hF.card hν.injective σ hσ, Int.card_Icc, add_sub_cancel_right, Int.toNat_natCast] at this

end Arche.Lessons.DiscreteGeometry.Tucker
