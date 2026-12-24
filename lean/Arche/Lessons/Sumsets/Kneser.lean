import Mathlib.Algebra.Pointwise.Stabilizer
import Mathlib.Algebra.Group.Pointwise.Finset.Scalar
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.Tactic

/-!
# Kneser's theorem

`nt.sumsets.kneser.proof`: elements are moved from one set to the other, and a lemma about unions
joins the pieces. The group of periods of a finite set `C` is the stabiliser of `C`; `periods C`
is the same set as a `Finset`.
-/

open scoped Pointwise
open Finset

namespace Arche.Lessons.Sumsets.Kneser

variable {G : Type*} [AddCommGroup G] [DecidableEq G]

/-! ### The group of periods -/

/-- The group of periods `H(C) = {x | x + C = C}`, as a subgroup. -/
abbrev Per (C : Finset G) : AddSubgroup G := AddAction.stabilizer G C

lemma mem_Per {C : Finset G} {x : G} : x ∈ Per C ↔ ∀ c ∈ C, x + c ∈ C :=
  AddAction.mem_stabilizer_finset'

lemma finite_Per {C : Finset G} (hC : C.Nonempty) : (Per C : Set G).Finite := by
  obtain ⟨c, hc⟩ := hC
  refine (C.finite_toSet.image (fun y => y - c)).subset fun x hx => ?_
  exact ⟨x + c, mem_Per.1 hx c hc, by simp⟩

open Classical in
/-- The group of periods as a finite set (for `C` nonempty, see `mem_periods`). -/
noncomputable def periods (C : Finset G) : Finset G :=
  if h : (Per C : Set G).Finite then h.toFinset else ∅

lemma mem_periods {C : Finset G} (hC : C.Nonempty) {x : G} : x ∈ periods C ↔ x ∈ Per C := by
  simp [periods, finite_Per hC]

lemma card_periods {C : Finset G} (hC : C.Nonempty) : #(periods C) = Nat.card (Per C) := by
  have : (periods C : Set G) = (Per C : Set G) := by ext x; simp [mem_periods hC]
  rw [← Set.ncard_coe_finset, this]; rfl

/-! ### Counting by cosets -/

omit [DecidableEq G] in
/-- A finite set that is a union of cosets of `N` has `(number of cosets) * |N|` elements. -/
lemma card_cosets (N : AddSubgroup G) (U : Finset G) (hU : ∀ n ∈ N, ∀ u ∈ U, n + u ∈ U)
    [DecidableEq (G ⧸ N)] :
    #U = #(U.image (QuotientAddGroup.mk : G → G ⧸ N)) * Nat.card N := by
  rw [card_eq_sum_card_image (QuotientAddGroup.mk : G → G ⧸ N) U]
  refine sum_const_nat fun q hq => ?_
  obtain ⟨u, hu, rfl⟩ := mem_image.1 hq
  have h : ((U.filter fun a => (a : G ⧸ N) = u : Finset G) : Set G) = (fun n => n + u) '' N := by
    ext a
    simp only [coe_filter, Set.mem_ofPred_eq, Set.mem_image, SetLike.mem_coe]
    constructor
    · rintro ⟨_, h⟩
      refine ⟨a - u, ?_, by simp⟩
      have := QuotientAddGroup.eq.1 h.symm
      rwa [neg_add_eq_sub] at this
    · rintro ⟨n, hn, rfl⟩
      refine ⟨hU n hn u hu, (QuotientAddGroup.eq.2 ?_).symm⟩
      simpa [add_comm n u] using hn
  rw [← Set.ncard_coe_finset, h, Set.ncard_image_of_injective _ (add_left_injective u)]
  rfl

omit [DecidableEq G] in
lemma card_dvd (N : AddSubgroup G) (U : Finset G) (hU : ∀ n ∈ N, ∀ u ∈ U, n + u ∈ U) :
    Nat.card N ∣ #U := by
  classical exact ⟨_, (card_cosets N U hU).trans (mul_comm _ _)⟩

/-- `A + H` consists of the cosets that `A` meets. -/
lemma card_add_subgroup (N : AddSubgroup G) (P A : Finset G) (hP : ∀ x, x ∈ P ↔ x ∈ N)
    [DecidableEq (G ⧸ N)] :
    #(A + P) = #(A.image (QuotientAddGroup.mk : G → G ⧸ N)) * #P := by
  have h : (P : Set G) = N := by ext x; simp [hP]
  have hc : #P = Nat.card N := by rw [← Set.ncard_coe_finset, h]; rfl
  rw [card_cosets N (A + P), hc]
  · congr 2
    ext q
    simp only [mem_image, mem_add]
    constructor
    · rintro ⟨_, ⟨a, ha, p, hp, rfl⟩, rfl⟩
      exact ⟨a, ha, QuotientAddGroup.eq.2 (by simpa [hP] using hp)⟩
    · rintro ⟨a, ha, rfl⟩
      exact ⟨a, ⟨a, ha, 0, (hP 0).2 N.zero_mem, add_zero a⟩, rfl⟩
  · intro n hn u hu
    obtain ⟨a, ha, p, hp, rfl⟩ := mem_add.1 hu
    exact mem_add.2 ⟨a, ha, n + p, (hP _).2 (N.add_mem hn ((hP p).1 hp)), by abel⟩

/-! ### Step 1 -/

/-- The arithmetic at the end of step 1. `X = |C₁ \ C₂|`, `Y = |C₂ \ C₁|`. -/
lemma arithmetic {n u v m₁ m₂ X Y : ℕ} (hm : m₂ ≤ m₁) (hu : 1 ≤ u) (hum : u ≤ m₂)
    (hv : v < m₁) (hX : u * (m₁ - v) * n ≤ X) (hY : v * (m₂ - u) * n ≤ Y) :
    m₂ * n ≤ X + n ∨ m₁ * n ≤ Y + n := by
  obtain ⟨p, rfl⟩ := Nat.exists_eq_add_of_lt hv
  obtain ⟨q, rfl⟩ := Nat.exists_eq_add_of_le hum
  have e1 : v + p + 1 - v = p + 1 := by omega
  have e2 : u + q - u = q := by omega
  rw [e1] at hX
  rw [e2] at hY
  -- `u = m₂`
  rcases Nat.eq_zero_or_pos q with rfl | hq
  · left; nlinarith [Nat.zero_le (u * p * n)]
  -- `v = 0`
  rcases Nat.eq_zero_or_pos v with rfl | hv0
  · left
    have : (u + q) * n ≤ (0 + p + 1) * n := Nat.mul_le_mul_right _ hm
    have : 1 * ((p + 1) * n) ≤ u * ((p + 1) * n) := Nat.mul_le_mul_right _ hu
    nlinarith
  -- the remaining case
  by_contra hcon
  push Not at hcon
  obtain ⟨h1, h2⟩ := hcon
  have h1' : u * (p + 1) + 1 < u + q := by
    refine lt_of_mul_lt_mul_right (a := n) ?_ (Nat.zero_le _); nlinarith
  have h2' : v * q + 1 < v + p + 1 := by
    refine lt_of_mul_lt_mul_right (a := n) ?_ (Nat.zero_le _); nlinarith
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_lt hq
  have : p ≤ u * p := Nat.le_mul_of_pos_left _ hu
  have : r ≤ v * r := Nat.le_mul_of_pos_left _ hv0
  nlinarith

/-- The common cosets: rows outside `V` and columns in `U` meet inside `E`. -/
lemma count_common (H₁ H₂ : AddSubgroup G) [Finite H₁] (P Q E : Finset G) (x : G)
    (hP : ∀ p ∈ P, p ∈ H₁) (hQ : ∀ q ∈ Q, q ∈ H₂) (hE : ∀ p ∈ P, ∀ q ∈ Q, x + p + q ∈ E) :
    #P * #Q ≤ #E * Nat.card (H₁ ⊓ H₂ : AddSubgroup G) := by
  have : Finite (H₁ ⊓ H₂ : AddSubgroup G) :=
    Finite.of_injective (fun y => (⟨y.1, y.2.1⟩ : H₁)) fun a b h => by
      apply Subtype.ext; simpa using h
  rw [← card_product, mul_comm]
  refine card_le_mul_card_image_of_maps_to (f := fun y : G × G => x + y.1 + y.2)
    (fun y hy => hE _ (mem_product.1 hy).1 _ (mem_product.1 hy).2) _ fun e _ => ?_
  rcases (filter (fun y : G × G => x + y.1 + y.2 = e) (P ×ˢ Q)).eq_empty_or_nonempty with h | ⟨z, hz⟩
  · simp [h]
  simp only [mem_filter, mem_product] at hz
  rw [← Set.ncard_coe_finset, ← Nat.card_coe_set_eq]
  refine Nat.card_le_card_of_injective
    (fun y => (⟨y.1.1 - z.1, ?_, ?_⟩ : (H₁ ⊓ H₂ : AddSubgroup G))) ?_
  · have := y.2
    simp only [coe_filter, mem_product, Set.mem_ofPred_eq] at this
    exact H₁.sub_mem (hP _ this.1.1) (hP _ hz.1.1)
  · have := y.2
    simp only [coe_filter, mem_product, Set.mem_ofPred_eq] at this
    have e : y.1.1 - z.1 = z.2 - y.1.2 := by
      have := this.2.trans hz.2.symm
      rw [sub_eq_sub_iff_add_eq_add, add_comm z.2]
      exact add_left_cancel (a := x) (by simpa [add_assoc] using this)
    change y.1.1 - z.1 ∈ H₂
    rw [e]
    exact H₂.sub_mem (hQ _ hz.1.2) (hQ _ this.1.2)
  · rintro ⟨y, hy⟩ ⟨y', hy'⟩ h
    simp only [coe_filter, mem_product, Set.mem_ofPred_eq] at hy hy'
    have h1 : y.1 = y'.1 := sub_left_injective (congrArg Subtype.val h)
    have h2 := hy.2.trans hy'.2.symm
    rw [h1] at h2
    exact Subtype.ext (Prod.ext h1 (add_left_cancel h2))

/-- Step 1, the claim (1) for `|H₁| ≥ |H₂|`. -/
lemma differences (C₁ C₂ : Finset G) (h₂ : C₂.Nonempty) (hle : Nat.card (Per C₂) ≤ Nat.card (Per C₁))
    (hn : ¬ C₁ ⊆ C₂) :
    Nat.card (Per C₂) ≤ #(C₁ \ C₂) + Nat.card (Per C₁ ⊓ Per C₂ : AddSubgroup G) ∨
    Nat.card (Per C₁) ≤ #(C₂ \ C₁) + Nat.card (Per C₁ ⊓ Per C₂ : AddSubgroup G) := by
  obtain ⟨x, hx1, hx2⟩ := not_subset.1 hn
  have h₁ : C₁.Nonempty := ⟨x, hx1⟩
  have : Finite (Per C₁) := finite_Per h₁
  have : Finite (Per C₂) := finite_Per h₂
  set N : AddSubgroup G := Per C₁ ⊓ Per C₂ with hN
  -- the rows in `C₁` and the columns in `C₂`
  let U := (periods C₂).filter fun h => x + h ∈ C₁
  let V := (periods C₁).filter fun h => x + h ∈ C₂
  have hU : ∀ q ∈ U, q ∈ Per C₂ ∧ x + q ∈ C₁ := fun q hq => by
    simpa [U, mem_periods h₂] using hq
  have hV : ∀ q ∈ V, q ∈ Per C₁ ∧ x + q ∈ C₂ := fun q hq => by
    simpa [V, mem_periods h₁] using hq
  have : Finite N :=
    Finite.of_injective (fun y => (⟨y.1, y.2.1⟩ : Per C₁)) fun a b h => by
      apply Subtype.ext; simpa using h
  have n0 : 0 < Nat.card N := Nat.card_pos
  obtain ⟨u, hu⟩ : Nat.card N ∣ #U := card_dvd N U fun n hn u hu => by
    simp only [U, mem_filter, mem_periods h₂] at hu ⊢
    refine ⟨(Per C₂).add_mem hn.2 hu.1, ?_⟩
    have := mem_Per.1 hn.1 _ hu.2
    rwa [add_left_comm] at this
  obtain ⟨v, hv⟩ : Nat.card N ∣ #V := card_dvd N V fun n hn u hu => by
    simp only [V, mem_filter, mem_periods h₁] at hu ⊢
    refine ⟨(Per C₁).add_mem hn.1 hu.1, ?_⟩
    have := mem_Per.1 hn.2 _ hu.2
    rwa [add_left_comm] at this
  obtain ⟨m₁, hm₁⟩ : Nat.card N ∣ #(periods C₁) := card_dvd N _ fun n hn u hu => by
    rw [mem_periods h₁] at hu ⊢; exact (Per C₁).add_mem hn.1 hu
  obtain ⟨m₂, hm₂⟩ : Nat.card N ∣ #(periods C₂) := card_dvd N _ fun n hn u hu => by
    rw [mem_periods h₂] at hu ⊢; exact (Per C₂).add_mem hn.2 hu
  have hX := count_common (Per C₁) (Per C₂) (periods C₁ \ V) U (C₁ \ C₂) x
    (fun p hp => (mem_periods h₁).1 (mem_sdiff.1 hp).1) (fun q hq => (hU q hq).1)
    (fun p hp q hq => by
      obtain ⟨hp1, hp2⟩ := mem_sdiff.1 hp
      rw [mem_periods h₁] at hp1
      refine mem_sdiff.2 ⟨?_, fun h => hp2 ?_⟩
      · have := mem_Per.1 hp1 _ (hU q hq).2
        rwa [add_left_comm, ← add_assoc] at this
      · refine mem_filter.2 ⟨(mem_periods h₁).2 hp1, ?_⟩
        have := mem_Per.1 ((Per C₂).neg_mem (hU q hq).1) _ h
        have e : -q + (x + p + q) = x + p := by abel
        rwa [e] at this)
  have hY := count_common (Per C₁) (Per C₂) V (periods C₂ \ U) (C₂ \ C₁) x
    (fun p hp => (hV p hp).1) (fun q hq => (mem_periods h₂).1 (mem_sdiff.1 hq).1)
    (fun p hp q hq => by
      obtain ⟨hq1, hq2⟩ := mem_sdiff.1 hq
      rw [mem_periods h₂] at hq1
      refine mem_sdiff.2 ⟨?_, fun h => hq2 ?_⟩
      · have := mem_Per.1 hq1 _ (hV p hp).2
        rwa [add_comm] at this
      · refine mem_filter.2 ⟨(mem_periods h₂).2 hq1, ?_⟩
        have := mem_Per.1 ((Per C₁).neg_mem (hV p hp).1) _ h
        have e : -p + (x + p + q) = x + q := by abel
        rwa [e] at this)
  rw [card_sdiff_of_subset (filter_subset _ _)] at hX hY
  rw [← hN] at hX hY
  rw [← card_periods h₁, ← card_periods h₂] at hle ⊢
  have hu1 : 0 < #U := card_pos.2 ⟨0, mem_filter.2 ⟨(mem_periods h₂).2 (zero_mem _), by simpa⟩⟩
  have hum : #U ≤ #(periods C₂) := card_le_card (filter_subset _ _)
  have hvm : #V < #(periods C₁) := card_lt_card <| (filter_ssubset).2
    ⟨0, (mem_periods h₁).2 (zero_mem _), by simpa⟩
  rw [hu, hm₁, hv] at hX
  rw [hu, hm₂, hv] at hY
  rw [hu] at hu1
  rw [hu, hm₂] at hum
  rw [hv, hm₁] at hvm
  rw [hm₁, hm₂] at hle ⊢
  generalize Nat.card N = n at *
  have key := arithmetic (n := n) (u := u) (v := v) (m₁ := m₁) (m₂ := m₂)
    (X := #(C₁ \ C₂)) (Y := #(C₂ \ C₁)) (Nat.le_of_mul_le_mul_left hle n0)
    (Nat.pos_of_mul_pos_left hu1) (Nat.le_of_mul_le_mul_left hum n0)
    (Nat.lt_of_mul_lt_mul_left hvm)
    (Nat.le_of_mul_le_mul_right (by
      calc _ = (n * m₁ - n * v) * (n * u) := by rw [← Nat.mul_sub]; ring
        _ ≤ _ := hX) n0)
    (Nat.le_of_mul_le_mul_right (by
      calc _ = n * v * (n * m₂ - n * u) := by rw [← Nat.mul_sub]; ring
        _ ≤ _ := hY) n0)
  simpa [mul_comm n] using key

/-- Step 1. The union of two sets loses nothing against one of them. -/
lemma join (C₁ C₂ : Finset G) (h₁ : C₁.Nonempty) (h₂ : C₂.Nonempty) :
    #C₁ + Nat.card (Per C₁) ≤ #(C₁ ∪ C₂) + Nat.card (Per (C₁ ∪ C₂)) ∨
    #C₂ + Nat.card (Per C₂) ≤ #(C₁ ∪ C₂) + Nat.card (Per (C₁ ∪ C₂)) := by
  by_cases s1 : C₁ ⊆ C₂
  · right; rw [union_eq_right.2 s1]
  by_cases s2 : C₂ ⊆ C₁
  · left; rw [union_eq_left.2 s2]
  have hN : Nat.card (Per C₁ ⊓ Per C₂ : AddSubgroup G) ≤ Nat.card (Per (C₁ ∪ C₂)) := by
    have : Finite (Per (C₁ ∪ C₂)) := finite_Per (h₁.mono subset_union_left)
    refine AddSubgroup.card_le_of_le fun x hx => mem_Per.2 fun c hc => ?_
    rcases mem_union.1 hc with h | h
    · exact mem_union_left _ (mem_Per.1 hx.1 c h)
    · exact mem_union_right _ (mem_Per.1 hx.2 c h)
  have c1 : #(C₁ \ C₂) + #C₂ = #(C₁ ∪ C₂) := card_sdiff_add_card _ _
  have c2 : #(C₂ \ C₁) + #C₁ = #(C₁ ∪ C₂) := by rw [union_comm]; exact card_sdiff_add_card _ _
  rcases le_total (Nat.card (Per C₂)) (Nat.card (Per C₁)) with h | h
  · rcases differences C₁ C₂ h₂ h s1 with h | h
    · right; omega
    · left; omega
  · have := differences C₂ C₁ h₁ h s2
    rw [inf_comm] at this
    rcases this with h | h
    · left; omega
    · right; omega

/-! ### Step 2 -/

/-- Step 2. Around each sum there is a large part of `A + B`. -/
lemma around (n : ℕ) : ∀ A B : Finset G, #B = n → ∀ a₀ ∈ A, ∀ b₀ ∈ B,
    ∃ C ⊆ A + B, a₀ + b₀ ∈ C ∧ #A + #B ≤ #C + Nat.card (Per C) := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro A B hn a₀ ha₀ b₀ hb₀
  by_cases hstay : ∀ a ∈ A, ∀ b ∈ B, a + b - b₀ ∈ A
  · -- all `b - b₀` are periods of `A`
    have hA : A.Nonempty := ⟨a₀, ha₀⟩
    have hsum : A + B = b₀ +ᵥ A := by
      ext y
      simp only [mem_add, mem_vadd_finset, vadd_eq_add]
      constructor
      · rintro ⟨a, ha, b, hb, rfl⟩; exact ⟨_, hstay a ha b hb, by abel⟩
      · rintro ⟨a, ha, rfl⟩; exact ⟨a, ha, b₀, hb₀, add_comm _ _⟩
    have hper : Per (A + B) = Per A := by
      ext y
      rw [hsum, mem_Per, mem_Per]
      simp only [mem_vadd_finset, vadd_eq_add]
      constructor
      · intro h a ha
        obtain ⟨c, hc, e⟩ := h _ ⟨a, ha, rfl⟩
        have : c = y + a := add_left_cancel (a := b₀) (by rw [e]; abel)
        rwa [← this]
      · rintro h _ ⟨a, ha, rfl⟩
        exact ⟨_, h a ha, by abel⟩
    refine ⟨A + B, Subset.rfl, add_mem_add ha₀ hb₀, ?_⟩
    rw [hper, hsum, card_vadd_finset, ← card_periods hA]
    refine Nat.add_le_add_left ?_ _
    refine card_le_card_of_injOn (fun b => b - b₀) (fun b hb => ?_)
      (fun _ _ _ _ h => sub_left_injective h)
    refine (mem_periods hA).2 (mem_Per.2 fun a ha => ?_)
    have := hstay a ha b hb
    rwa [add_comm, ← add_sub_assoc]
  · push Not at hstay
    obtain ⟨a₁, ha₁, b₁, hb₁, hout⟩ := hstay
    let e := a₁ - b₀
    let S := B.filter fun b => b + e ∉ A
    let B' := B.filter fun b => b + e ∈ A
    let A' := A ∪ S.image fun b => b + e
    have hb0' : b₀ ∈ B' := mem_filter.2 ⟨hb₀, by simpa [e] using ha₁⟩
    have hSB : #B' + #S = #B := card_filter_add_card_filter_not _
    have hS : 0 < #S := card_pos.2 ⟨b₁, mem_filter.2 ⟨hb₁, by
      have : b₁ + e = a₁ + b₁ - b₀ := by simp only [e]; abel
      rwa [this]⟩⟩
    have hA' : #A' = #A + #S := by
      rw [card_union_of_disjoint, card_image_of_injective _ (add_left_injective e)]
      refine disjoint_right.2 fun y hy => ?_
      obtain ⟨b, hb, rfl⟩ := mem_image.1 hy
      exact (mem_filter.1 hb).2
    obtain ⟨C, hC, hmem, hcard⟩ := ih #B' (by omega) A' B' rfl a₀ (mem_union_left _ ha₀) b₀ hb0'
    refine ⟨C, hC.trans ?_, hmem, by omega⟩
    intro y hy
    obtain ⟨a, ha, b', hb', rfl⟩ := mem_add.1 hy
    obtain ⟨hbB, hbA⟩ := mem_filter.1 hb'
    rcases mem_union.1 ha with ha | ha
    · exact add_mem_add ha hbB
    · obtain ⟨b, hb, rfl⟩ := mem_image.1 ha
      have : b + e + b' = (b' + e) + b := by abel
      rw [this]
      exact add_mem_add hbA (mem_filter.1 hb).1

/-! ### Steps 3 and 4 -/

/-- Step 3. The weak inequality. -/
lemma weak (A B : Finset G) (hA : A.Nonempty) (hB : B.Nonempty) :
    #A + #B ≤ #(A + B) + Nat.card (Per (A + B)) := by
  have key : ∀ T : Finset G, T.Nonempty → T ⊆ A + B →
      ∃ C ⊆ A + B, T ⊆ C ∧ #A + #B ≤ #C + Nat.card (Per C) := by
    intro T hT
    induction hT using Finset.Nonempty.cons_induction with
    | singleton y =>
      intro h
      obtain ⟨a, ha, b, hb, rfl⟩ := mem_add.1 (singleton_subset_iff.1 h)
      obtain ⟨C, h1, h2, h3⟩ := around _ A B rfl a ha b hb
      exact ⟨C, h1, singleton_subset_iff.2 h2, h3⟩
    | cons y T hy hT ih =>
      intro h
      rw [cons_eq_insert, insert_subset_iff] at h
      obtain ⟨C, h1, h2, h3⟩ := ih h.2
      obtain ⟨a, ha, b, hb, rfl⟩ := mem_add.1 h.1
      obtain ⟨D, k1, k2, k3⟩ := around _ A B rfl a ha b hb
      refine ⟨D ∪ C, union_subset k1 h1, ?_, ?_⟩
      · rw [cons_eq_insert, insert_subset_iff]
        exact ⟨mem_union_left _ k2, h2.trans subset_union_right⟩
      · rcases join D C ⟨_, k2⟩ (hT.mono h2) with h | h <;> omega
  obtain ⟨C, h1, h2, h3⟩ := key (A + B) (hA.add hB) Subset.rfl
  rwa [h1.antisymm h2] at h3

/-- `nt.sumsets.kneser.proof`. For finite nonempty subsets `A`, `B` of an abelian group, `periods
(A + B)` is a subgroup `H`, namely the set of all `x` with `x + (A + B) = A + B`; the set `A + B` is
a union of cosets of `H`; Kneser's inequality `|A + B| ≥ |A + H| + |B + H| - |H|` holds; and
`|A + B| ≥ |A| + |B| - 1` if `0` is the only period. -/
theorem kneser (A B : Finset G) (hA : A.Nonempty) (hB : B.Nonempty) :
    (∀ x, x ∈ periods (A + B) ↔ x +ᵥ (A + B) = A + B) ∧
    (∃ H : AddSubgroup G, (H : Set G) = periods (A + B)) ∧
    (A + B) + periods (A + B) = A + B ∧
    #(A + periods (A + B)) + #(B + periods (A + B)) ≤ #(A + B) + #(periods (A + B)) ∧
    ((∀ x : G, x +ᵥ (A + B) = A + B → x = 0) → #A + #B ≤ #(A + B) + 1) := by
  have hC := hA.add hB
  have hmem : ∀ x, x ∈ periods (A + B) ↔ x +ᵥ (A + B) = A + B := fun x => mem_periods hC
  have h0 : (0 : G) ∈ periods (A + B) := (mem_periods hC).2 (zero_mem _)
  have habs : (A + B) + periods (A + B) = A + B := by
    refine Subset.antisymm (fun y hy => ?_) fun y hy => mem_add.2 ⟨y, hy, 0, h0, add_zero y⟩
    obtain ⟨c, hc, h, hh, rfl⟩ := mem_add.1 hy
    rw [add_comm c h]
    exact mem_Per.1 ((mem_periods hC).1 hh) c hc
  have hdouble : periods (A + B) + periods (A + B) = periods (A + B) := by
    refine Subset.antisymm (fun y hy => ?_) fun y hy => mem_add.2 ⟨y, hy, 0, h0, add_zero y⟩
    obtain ⟨c, hc, h, hh, rfl⟩ := mem_add.1 hy
    rw [mem_periods hC] at *
    exact add_mem hc hh
  refine ⟨hmem, ⟨Per (A + B), by ext x; simp [mem_periods hC]⟩, habs, ?_, fun h => ?_⟩
  · have := weak (A + periods (A + B)) (B + periods (A + B)) (hA.add ⟨0, h0⟩) (hB.add ⟨0, h0⟩)
    rwa [add_add_add_comm, hdouble, habs, ← card_periods hC] at this
  · have hw := weak A B hA hB
    rw [← card_periods hC] at hw
    have : #(periods (A + B)) ≤ 1 := card_le_one.2 fun x hx y hy => by
      rw [h x ((hmem x).1 hx), h y ((hmem y).1 hy)]
    omega

end Arche.Lessons.Sumsets.Kneser
