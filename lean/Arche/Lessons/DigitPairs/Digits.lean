import Arche.Lessons.DigitPairs.Defs

/-!
# Pairs of digits: carries in one digit, and base four

Choices of digits exist and their shares attain a maximum; the maximum for `bℤ` in `ℤ`; and two
choices of pairs of digits in base four.
-/

namespace Arche.Lessons.DigitPairs.Digits

open Arche.Lessons.DigitPairs.Defs

section General

/-- The carry of two digits exists, is unique, and is zero exactly when the sum is a digit. -/
theorem carry {G : Type*} [AddCommGroup G] {H : AddSubgroup G} {X : Set G} (hX : IsReps H X)
    {x y : G} (_hx : x ∈ X) (_hy : y ∈ X) :
    ∃! z, z ∈ X ∧ -z + x + y ∈ H ∧ (-z + x + y = 0 ↔ x + y ∈ X) := by
  obtain ⟨z, ⟨hz, hzH⟩, huniq⟩ := hX (x + y)
  refine ⟨z, ⟨hz, by rwa [add_assoc], ?_, ?_⟩, ?_⟩
  · intro h
    have : x + y = z := by rw [add_assoc] at h; exact (neg_add_eq_zero.1 h).symm
    rwa [this]
  · intro h
    have := huniq (x + y) ⟨h, by simp⟩
    rw [add_assoc, this, neg_add_cancel]
  · rintro w ⟨hw, hwH, -⟩
    exact huniq w ⟨hw, by rwa [← add_assoc]⟩

variable {G : Type*} [AddGroup G]

/-- A choice of representatives is mapped bijectively onto the cosets. -/
theorem bijOn {H : AddSubgroup G} {X : Set G} (hX : IsReps H X) :
    Set.BijOn (fun x : G => (x : G ⧸ H)) X Set.univ := by
  refine ⟨fun _ _ => Set.mem_univ _, ?_, ?_⟩
  · intro x hx y hy h
    exact (hX y).unique ⟨hx, QuotientAddGroup.eq.1 h⟩ ⟨hy, by simp⟩
  · intro q _
    induction q using QuotientAddGroup.induction_on with
    | H g =>
      obtain ⟨x, ⟨hx, hg⟩, -⟩ := hX g
      exact ⟨x, hx, QuotientAddGroup.eq.2 hg⟩

theorem ncard_eq_index {H : AddSubgroup G} {X : Set G} (hX : IsReps H X) :
    X.ncard = H.index := by
  rw [(bijOn hX).ncard_eq, Set.ncard_univ]; rfl

theorem finite_of_index {H : AddSubgroup G} (hH : H.index ≠ 0) {X : Set G} (hX : IsReps H X) :
    X.Finite :=
  Set.finite_of_ncard_ne_zero (by rwa [ncard_eq_index hX])

theorem exists_isReps (H : AddSubgroup G) : ∃ X : Set G, IsReps H X := by
  refine ⟨Set.range (Quotient.out : G ⧸ H → G), fun g => ⟨(g : G ⧸ H).out, ⟨⟨_, rfl⟩, ?_⟩, ?_⟩⟩
  · exact QuotientAddGroup.eq.1 (QuotientAddGroup.out_eq' _)
  · rintro _ ⟨⟨q, rfl⟩, h⟩
    have := QuotientAddGroup.eq.2 h
    rw [QuotientAddGroup.out_eq'] at this
    rw [this]

theorem noCarry_subset (X : Set G) : noCarry X ⊆ X ×ˢ X := fun _ h => ⟨h.1, h.2.1⟩

/-- For a subgroup of finite index the best share is attained. -/
theorem best_isGreatest_of_index {H : AddSubgroup G} (hH : H.index ≠ 0) :
    IsGreatest {c | ∃ X : Set G, IsReps H X ∧ c = share X} (best H) := by
  have hfin : {c | ∃ X : Set G, IsReps H X ∧ c = share X}.Finite := by
    refine ((Set.finite_Iic (H.index ^ 2)).image
      (fun k : ℕ => (k : ℝ) / (H.index : ℝ) ^ 2)).subset ?_
    rintro _ ⟨X, hX, rfl⟩
    refine ⟨(noCarry X).ncard, ?_, by simp only [share, ncard_eq_index hX]⟩
    have hf := finite_of_index hH hX
    have := Set.ncard_le_ncard (noCarry_subset X) (hf.prod hf)
    rwa [Set.ncard_prod, ncard_eq_index hX, ← sq] at this
  have hne : {c | ∃ X : Set G, IsReps H X ∧ c = share X}.Nonempty := by
    obtain ⟨X, hX⟩ := exists_isReps H
    exact ⟨_, X, hX, rfl⟩
  exact ⟨hne.csSup_mem hfin, fun c hc => le_csSup hfin.bddAbove hc⟩

/-- For a subgroup of finite index no share exceeds the best one. -/
theorem share_le_best_of_index {H : AddSubgroup G} (hH : H.index ≠ 0) {X : Set G}
    (hX : IsReps H X) : share X ≤ best H :=
  (best_isGreatest_of_index hH).2 ⟨X, hX, rfl⟩

theorem index_multiples (b : ℕ) : (multiples b).index = b := by
  simp [multiples, Int.index_zmultiples]

theorem index_multiples₂ (b : ℕ) : (multiples₂ b).index = b ^ 2 := by
  rw [multiples₂, AddSubgroup.index_prod, index_multiples, sq]

/-- A choice of digits in base `b` has `b` elements. -/
theorem ncard_one (b : ℕ) (hb : 1 ≤ b) {X : Set ℤ} (hX : IsReps (multiples b) X) :
    X.Finite ∧ X.ncard = b :=
  ⟨finite_of_index (by rw [index_multiples]; omega) hX, by rw [ncard_eq_index hX, index_multiples]⟩

theorem index_multiples₂_ne (b : ℕ) (hb : 1 ≤ b) : (multiples₂ b).index ≠ 0 := by
  rw [index_multiples₂]; positivity

/-- A choice of pairs of digits in base `b` has `b²` elements. -/
theorem ncard_two (b : ℕ) (hb : 1 ≤ b) {X : Set (ℤ × ℤ)} (hX : IsReps (multiples₂ b) X) :
    X.Finite ∧ X.ncard = b ^ 2 :=
  ⟨finite_of_index (index_multiples₂_ne b hb) hX, by rw [ncard_eq_index hX, index_multiples₂]⟩

/-- The best share for pairs of digits is attained. -/
theorem best_isGreatest (b : ℕ) (hb : 1 ≤ b) :
    IsGreatest {c | ∃ X, IsReps (multiples₂ b) X ∧ c = share X} (best (multiples₂ b)) :=
  best_isGreatest_of_index (index_multiples₂_ne b hb)

/-- The best share for single digits is attained. -/
theorem best_isGreatest_one (b : ℕ) (hb : 1 ≤ b) :
    IsGreatest {c | ∃ X, IsReps (multiples b) X ∧ c = share X} (best (multiples b)) :=
  best_isGreatest_of_index (by rw [index_multiples]; omega)

/-- No share for pairs of digits exceeds the best one. -/
theorem share_le_best (b : ℕ) (hb : 1 ≤ b) {X : Set (ℤ × ℤ)} (hX : IsReps (multiples₂ b) X) :
    share X ≤ best (multiples₂ b) :=
  (best_isGreatest b hb).2 ⟨X, hX, rfl⟩

/-- No share for single digits exceeds the best one. -/
theorem share_le_best_one (b : ℕ) (hb : 1 ≤ b) {X : Set ℤ} (hX : IsReps (multiples b) X) :
    share X ≤ best (multiples b) :=
  (best_isGreatest_one b hb).2 ⟨X, hX, rfl⟩

end General

section One

/-- Among `k` positive integers at most `k (k - 1) / 2` ordered pairs have their sum among them:
`(x, y)` gives the two ordered pairs `(x, x + y)` and `(x + y, x)` of different elements. -/
theorem two_mul_card_sums_le (P : Finset ℤ) (hP : ∀ x ∈ P, 0 < x) :
    2 * ((P ×ˢ P).filter (fun p => p.1 + p.2 ∈ P)).card ≤ P.card * P.card - P.card := by
  set S := (P ×ˢ P).filter (fun p => p.1 + p.2 ∈ P) with hS
  have hmem : ∀ p : ℤ × ℤ, p ∈ S ↔ (p.1 ∈ P ∧ p.2 ∈ P) ∧ p.1 + p.2 ∈ P := by
    intro p; simp [hS]
  have h1 : (S.image fun p => (p.1, p.1 + p.2)).card = S.card :=
    Finset.card_image_of_injective _ (by
      rintro ⟨a, b⟩ ⟨c, d⟩ h; simp only [Prod.mk.injEq] at h ⊢; omega)
  have h2 : (S.image fun p => (p.1 + p.2, p.1)).card = S.card :=
    Finset.card_image_of_injective _ (by
      rintro ⟨a, b⟩ ⟨c, d⟩ h; simp only [Prod.mk.injEq] at h ⊢; omega)
  have hd : Disjoint (S.image fun p => (p.1, p.1 + p.2)) (S.image fun p => (p.1 + p.2, p.1)) := by
    rw [Finset.disjoint_left]
    intro q hq hq'
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.1 hq
    obtain ⟨r, hr, h⟩ := Finset.mem_image.1 hq'
    have a := hP _ ((hmem p).1 hp).1.2
    have b := hP _ ((hmem r).1 hr).1.2
    simp only [Prod.mk.injEq] at h
    omega
  have hsub : (S.image fun p => (p.1, p.1 + p.2)) ∪ (S.image fun p => (p.1 + p.2, p.1))
      ⊆ P.offDiag := by
    intro q hq
    rw [Finset.mem_offDiag]
    rcases Finset.mem_union.1 hq with h | h <;> obtain ⟨p, hp, rfl⟩ := Finset.mem_image.1 h <;>
      have hp := (hmem p).1 hp <;> have := hP _ hp.1.2
    · exact ⟨hp.1.1, hp.2, by simp only; omega⟩
    · exact ⟨hp.2, hp.1.1, by simp only; omega⟩
  have := Finset.card_le_card hsub
  rw [Finset.card_union_of_disjoint hd, h1, h2, Finset.offDiag_card] at this
  omega

/-- `k` positive integers have at least `k (k + 1) / 2` carries among themselves. -/
theorem carries_pos (P : Finset ℤ) (hP : ∀ x ∈ P, 0 < x) :
    P.card * P.card + P.card ≤ 2 * ((P ×ˢ P).filter (fun p => p.1 + p.2 ∉ P)).card := by
  have h := two_mul_card_sums_le P hP
  have h' := Finset.card_filter_add_card_filter_not (s := P ×ˢ P) (fun p => p.1 + p.2 ∈ P)
  rw [Finset.card_product] at h'
  have := Nat.le_mul_self P.card
  omega

/-- The same for negative integers. -/
theorem carries_neg (N : Finset ℤ) (hN : ∀ x ∈ N, x < 0) :
    N.card * N.card + N.card ≤ 2 * ((N ×ˢ N).filter (fun p => p.1 + p.2 ∉ N)).card := by
  have h := carries_pos (N.image Neg.neg) (by
    intro x hx; obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 hx; have := hN y hy; omega)
  rw [Finset.card_image_of_injective _ neg_injective] at h
  refine h.trans (Nat.mul_le_mul_left 2 ?_)
  refine Finset.card_le_card_of_injOn (fun p => (-p.1, -p.2)) ?_ ?_
  · rintro ⟨x, y⟩ hp
    simp only [Finset.coe_filter, Finset.mem_product, Finset.mem_image, Set.mem_ofPred_eq] at hp ⊢
    obtain ⟨⟨⟨a, ha, rfl⟩, ⟨c, hc, rfl⟩⟩, hs⟩ := hp
    refine ⟨⟨by simpa using ha, by simpa using hc⟩, fun h => hs ⟨a + c, by simpa using h, by ring⟩⟩
  · rintro ⟨x, y⟩ - ⟨z, w⟩ - h
    simpa using h

/-- Every finite set of `b` integers has at least `⌊b² / 4⌋` carries. -/
theorem carries_ge (X : Finset ℤ) :
    X.card ^ 2 / 4 ≤ ((X ×ˢ X).filter (fun p => p.1 + p.2 ∉ X)).card := by
  set P := X.filter (0 < ·) with hPdef
  set N := X.filter (· < 0) with hNdef
  have hP := carries_pos P (fun x hx => (Finset.mem_filter.1 hx).2)
  have hN := carries_neg N (fun x hx => (Finset.mem_filter.1 hx).2)
  have hcard : X.card ≤ P.card + N.card + 1 := by
    have : X ⊆ (P ∪ N) ∪ {0} := by
      intro x hx
      simp only [hPdef, hNdef, Finset.mem_union, Finset.mem_filter, Finset.mem_singleton, hx,
        true_and]
      omega
    calc X.card ≤ _ := Finset.card_le_card this
      _ ≤ (P ∪ N).card + 1 := Finset.card_union_le _ _
      _ ≤ _ := Nat.add_le_add_right (Finset.card_union_le _ _) 1
  have hd : Disjoint ((P ×ˢ P).filter (fun p => p.1 + p.2 ∉ P))
      ((N ×ˢ N).filter (fun p => p.1 + p.2 ∉ N)) := by
    rw [Finset.disjoint_left]
    intro p hp hq
    simp only [hPdef, hNdef, Finset.mem_filter, Finset.mem_product] at hp hq
    omega
  have hsub : ((P ×ˢ P).filter (fun p => p.1 + p.2 ∉ P)) ∪
      ((N ×ˢ N).filter (fun p => p.1 + p.2 ∉ N)) ⊆ (X ×ˢ X).filter (fun p => p.1 + p.2 ∉ X) := by
    intro p hp
    rcases Finset.mem_union.1 hp with h | h <;>
      simp only [hPdef, hNdef, Finset.mem_filter, Finset.mem_product, not_and] at h ⊢ <;>
      exact ⟨⟨h.1.1.1, h.1.2.1⟩, fun hx => h.2 hx (by omega)⟩
  have hle := Finset.card_le_card hsub
  rw [Finset.card_union_of_disjoint hd] at hle
  set c := ((X ×ˢ X).filter (fun p => p.1 + p.2 ∉ X)).card
  have : X.card ^ 2 ≤ 4 * c + 1 := by
    nlinarith [sq_nonneg ((P.card : ℤ) - N.card), Nat.pow_le_pow_left hcard 2,
      two_mul_le_add_sq P.card N.card]
  omega

/-- The pairs from `1, …, M` with a sum greater than `M`: there are `M (M + 1) / 2`. -/
theorem card_big (M : ℕ) :
    2 * ((Finset.Icc 1 M ×ˢ Finset.Icc 1 M).filter (fun p : ℕ × ℕ => M < p.1 + p.2)).card
      = M * (M + 1) := by
  have h : ((Finset.Icc 1 M ×ˢ Finset.Icc 1 M).filter (fun p : ℕ × ℕ => M < p.1 + p.2)).card
      = ∑ x ∈ Finset.range (M + 1), x := by
    have : (Finset.Icc 1 M ×ˢ Finset.Icc 1 M).filter (fun p : ℕ × ℕ => M < p.1 + p.2)
        = (Finset.range (M + 1)).biUnion
          (fun x => (Finset.Icc (M + 1 - x) M).image (fun y => (x, y))) := by
      ext ⟨x, y⟩
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_Icc, Finset.mem_biUnion,
        Finset.mem_range, Finset.mem_image, Prod.mk.injEq]
      constructor
      · intro h; exact ⟨x, by omega, y, by omega, rfl, rfl⟩
      · rintro ⟨a, ha, c, hc, rfl, rfl⟩; omega
    rw [this, Finset.card_biUnion]
    · refine Finset.sum_congr rfl fun x hx => ?_
      rw [Finset.card_image_of_injective _ (Prod.mk_right_injective x), Nat.card_Icc]
      have := Finset.mem_range.1 hx
      omega
    · intro x _ y _ hxy
      rw [Function.onFun, Finset.disjoint_left]
      intro p hp hq
      simp only [Finset.mem_image] at hp hq
      obtain ⟨_, _, rfl⟩ := hp
      obtain ⟨_, _, h⟩ := hq
      simp only [Prod.mk.injEq] at h
      exact hxy h.1.symm
  rw [h, mul_comm, Finset.sum_range_id_mul_two, Nat.add_sub_cancel, mul_comm]

/-- The balanced digits `-m, …, M` have at most `(M (M + 1) + m (m + 1)) / 2` carries. -/
theorem carries_balanced (m M : ℕ) :
    2 * ((Finset.Icc (-(m : ℤ)) M ×ˢ Finset.Icc (-(m : ℤ)) M).filter
      (fun p => p.1 + p.2 ∉ Finset.Icc (-(m : ℤ)) M)).card ≤ M * (M + 1) + m * (m + 1) := by
  rw [← card_big M, ← card_big m, ← mul_add]
  refine Nat.mul_le_mul_left 2 ?_
  refine le_trans (Finset.card_le_card ?_) ((Finset.card_union_le
    (((Finset.Icc 1 M ×ˢ Finset.Icc 1 M).filter (fun p : ℕ × ℕ => M < p.1 + p.2)).image
      (fun p => ((p.1 : ℤ), (p.2 : ℤ))))
    (((Finset.Icc 1 m ×ˢ Finset.Icc 1 m).filter (fun p : ℕ × ℕ => m < p.1 + p.2)).image
      (fun p => (-(p.1 : ℤ), -(p.2 : ℤ))))).trans
    (add_le_add Finset.card_image_le Finset.card_image_le))
  rintro ⟨x, y⟩ h
  simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_Icc, Finset.mem_union,
    Finset.mem_image, Prod.mk.injEq, Prod.exists] at h ⊢
  by_cases hs : (M : ℤ) < x + y
  · exact Or.inl ⟨x.toNat, y.toNat, by omega, by omega, by omega⟩
  · exact Or.inr ⟨(-x).toNat, (-y).toNat, by omega, by omega, by omega⟩

/-- An interval of `b` integers contains one element from each class modulo `b`. -/
theorem isReps_Icc (b : ℕ) (m M : ℕ) (h : m + M + 1 = b) :
    IsReps (multiples b) (↑(Finset.Icc (-(m : ℤ)) M) : Set ℤ) := by
  have hb : (0 : ℤ) < b := by omega
  intro g
  have hr := Int.emod_nonneg (g + m) hb.ne'
  have hr' := Int.emod_lt_of_pos (g + m) hb
  have he := Int.emod_add_mul_ediv (g + m) b
  refine ⟨(g + m) % b - m, ⟨?_, ?_⟩, ?_⟩
  · simp only [Finset.coe_Icc, Set.mem_Icc]; omega
  · rw [multiples, Int.mem_zmultiples_iff]
    exact ⟨(g + m) / b, by linarith⟩
  · rintro y ⟨hy, hyg⟩
    simp only [Finset.coe_Icc, Set.mem_Icc] at hy
    rw [multiples, Int.mem_zmultiples_iff] at hyg
    have : (y + m) % b = (g + m) % b := Int.modEq_iff_dvd.2 (by
      rwa [show g + m - (y + m) = -y + g by ring])
    rw [Int.emod_eq_of_lt (by omega) (by omega)] at this
    omega

theorem noCarry_coe {G : Type*} [AddGroup G] [DecidableEq G] (X : Finset G) :
    noCarry (↑X : Set G) = ↑((X ×ˢ X).filter (fun p => p.1 + p.2 ∈ X)) := by
  ext p; simp [noCarry, and_assoc]

/-- Pairs without a carry and pairs with a carry are all pairs. -/
theorem noCarry_add {G : Type*} [AddGroup G] [DecidableEq G] (X : Finset G) :
    (noCarry (↑X : Set G)).ncard + ((X ×ˢ X).filter (fun p => p.1 + p.2 ∉ X)).card
      = X.card ^ 2 := by
  rw [noCarry_coe, Set.ncard_coe_finset, Finset.card_filter_add_card_filter_not,
    Finset.card_product, sq]

/-- For one digit in base `b` the fewest carries are `⌊b² / 4⌋`, so the best share of pairs without
a carry is `1 - ⌊b² / 4⌋ / b²`. The inner division `b ^ 2 / 4` is that of natural numbers, the
outer one that of real numbers. -/
theorem best_one (b : ℕ) (hb : 1 ≤ b) :
    best (multiples b) = 1 - ((b ^ 2 / 4 : ℕ) : ℝ) / (b : ℝ) ^ 2 := by
  have hpos : (0 : ℝ) < (b : ℝ) ^ 2 := by positivity
  apply le_antisymm
  · obtain ⟨X, hX, he⟩ := (best_isGreatest_one b hb).1
    obtain ⟨hf, hn⟩ := ncard_one b hb hX
    lift X to Finset ℤ using hf
    rw [Set.ncard_coe_finset] at hn
    have h1 := carries_ge X
    have h2 := noCarry_add X
    rw [hn] at h1 h2
    have h3 : (noCarry (↑X : Set ℤ)).ncard + b ^ 2 / 4 ≤ b ^ 2 := by omega
    have h4 : ((noCarry (↑X : Set ℤ)).ncard : ℝ) + ((b ^ 2 / 4 : ℕ) : ℝ) ≤ (b : ℝ) ^ 2 := by
      exact_mod_cast h3
    rw [he, share, Set.ncard_coe_finset, hn, one_sub_div hpos.ne']
    gcongr
    linarith
  · have hr := isReps_Icc b ((b - 1) / 2) (b / 2) (by omega)
    refine le_trans ?_ (share_le_best_one b hb hr)
    have hn := (ncard_one b hb hr).2
    have h1 := carries_balanced ((b - 1) / 2) (b / 2)
    have h2 := noCarry_add (Finset.Icc (-(((b - 1) / 2 : ℕ) : ℤ)) ((b / 2 : ℕ) : ℤ))
    rw [show (Finset.Icc (-(((b - 1) / 2 : ℕ) : ℤ)) ((b / 2 : ℕ) : ℤ)).card = b by
      rw [← Set.ncard_coe_finset, hn]] at h2
    have h0 : (b / 2) * (b / 2 + 1) + ((b - 1) / 2) * ((b - 1) / 2 + 1) = 2 * (b ^ 2 / 4) := by
      rcases Nat.even_or_odd' b with ⟨c, rfl | rfl⟩
      · obtain ⟨d, rfl⟩ : ∃ d, c = d + 1 := ⟨c - 1, by omega⟩
        have e1 : 2 * (d + 1) / 2 = d + 1 := by omega
        have e2 : (2 * (d + 1) - 1) / 2 = d := by omega
        have e3 : (2 * (d + 1)) ^ 2 / 4 = (d + 1) ^ 2 := by
          rw [mul_pow]; exact Nat.mul_div_cancel_left _ (by norm_num)
        rw [e1, e2, e3]; ring
      · have e1 : (2 * c + 1) / 2 = c := by omega
        have e2 : (2 * c + 1 - 1) / 2 = c := by omega
        have e3 : (2 * c + 1) ^ 2 / 4 = c * (c + 1) := by
          have : (2 * c + 1) ^ 2 = 4 * (c * (c + 1)) + 1 := by ring
          omega
        rw [e1, e2, e3]; ring
    have h3 : b ^ 2 ≤ (noCarry (↑(Finset.Icc (-(((b - 1) / 2 : ℕ) : ℤ)) ((b / 2 : ℕ) : ℤ)) :
        Set ℤ)).ncard + b ^ 2 / 4 := by omega
    have h4 : (b : ℝ) ^ 2 ≤ ((noCarry (↑(Finset.Icc (-(((b - 1) / 2 : ℕ) : ℤ)) ((b / 2 : ℕ) : ℤ)) :
        Set ℤ)).ncard : ℝ) + ((b ^ 2 / 4 : ℕ) : ℝ) := by
      exact_mod_cast h3
    rw [share, hn, one_sub_div hpos.ne']
    gcongr
    linarith

/-- In base four the best share for one digit is `3/4`. -/
theorem one_four : best (multiples 4) = 3 / 4 := by
  rw [best_one 4 (by norm_num)]; norm_num

end One

section BaseFour

/-- The points with coordinates `-1, 0, 1, 2`. -/
def A : Finset (ℤ × ℤ) := {-1, 0, 1, 2} ×ˢ {-1, 0, 1, 2}

/-- `A` with `(2, -1)`, `(-1, 2)` replaced by `(-2, -1)`, `(-1, -2)`. -/
def B : Finset (ℤ × ℤ) := (A \ {(2, -1), (-1, 2)}) ∪ {(-2, -1), (-1, -2)}

/-- A finite set is a choice of pairs of digits if it contains exactly one point for each pair of
remainders. -/
theorem isReps_of_remainders (b : ℕ) (hb : 1 ≤ b) (X : Finset (ℤ × ℤ))
    (h : ∀ r ∈ Finset.Ico (0 : ℤ) b ×ˢ Finset.Ico (0 : ℤ) b,
      ∃ x ∈ X, (x.1 % b = r.1 ∧ x.2 % b = r.2) ∧
        ∀ y ∈ X, y.1 % b = r.1 ∧ y.2 % b = r.2 → y = x) :
    IsReps (multiples₂ b) (↑X : Set (ℤ × ℤ)) := by
  have hb' : (0 : ℤ) < b := by omega
  have key : ∀ x g : ℤ × ℤ, -x + g ∈ multiples₂ b ↔ x.1 % b = g.1 % b ∧ x.2 % b = g.2 % b := by
    intro x g
    rw [multiples₂, AddSubgroup.mem_prod, multiples, Int.mem_zmultiples_iff,
      Int.mem_zmultiples_iff, Prod.fst_add, Prod.snd_add, Prod.fst_neg, Prod.snd_neg,
      neg_add_eq_sub, neg_add_eq_sub]
    exact and_congr Int.modEq_iff_dvd.symm Int.modEq_iff_dvd.symm
  intro g
  obtain ⟨x, hx, hxr, hu⟩ := h (g.1 % b, g.2 % b) (by
    simp [Int.emod_nonneg _ hb'.ne', Int.emod_lt_of_pos _ hb'])
  exact ⟨x, ⟨hx, (key x g).2 hxr⟩, fun y hy => hu y hy.1 ((key y g).1 hy.2)⟩

/-- In base four the square of sixteen points has `144` pairs without a carry, and after the
replacement of two points there are `150`. -/
theorem base_four :
    IsReps (multiples₂ 4) (↑A : Set (ℤ × ℤ)) ∧ (noCarry (↑A : Set (ℤ × ℤ))).ncard = 144 ∧
    IsReps (multiples₂ 4) (↑B : Set (ℤ × ℤ)) ∧ (noCarry (↑B : Set (ℤ × ℤ))).ncard = 150 := by
  refine ⟨isReps_of_remainders 4 (by norm_num) A (by decide +kernel), ?_,
    isReps_of_remainders 4 (by norm_num) B (by decide +kernel), ?_⟩
  · rw [noCarry_coe, Set.ncard_coe_finset]; decide +kernel
  · rw [noCarry_coe, Set.ncard_coe_finset]; decide +kernel

/-- In base four pairs of digits do better than the best single digits in both coordinates. -/
theorem two_four : best (multiples 4) ^ 2 < best (multiples₂ 4) := by
  obtain ⟨-, -, hB, h150⟩ := base_four
  refine lt_of_lt_of_le ?_ (share_le_best 4 (by norm_num) hB)
  rw [one_four, share, h150, (ncard_two 4 (by norm_num) hB).2]
  norm_num

end BaseFour

end Arche.Lessons.DigitPairs.Digits
