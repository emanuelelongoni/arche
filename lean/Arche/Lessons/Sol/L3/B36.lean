import Mathlib

/-!
Certificates for the worked solutions of the exercises on conjugacy in symmetric groups
(numbers 3 to 10). Permutations compose right to left, and the point `k` of the prose is
`k - 1 : Fin n`.
-/

namespace Arche.Lessons.Sol.L3.B36

open Equiv Equiv.Perm
open scoped Nat

/-! ## Exercise 3 -/

private abbrev t3 : Perm (Fin 7) := c[4, 2, 3, 0, 1]
private abbrev m3 : Perm (Fin 7) := c[2, 3, 1, 0, 4]
private abbrev s3 : Perm (Fin 7) := c[4, 2, 3, 1] * c[5, 6]
private abbrev five3 : Finset (Perm (Fin 7)) :=
  {c[1, 4, 2, 3], c[0, 1], c[0, 2] * c[1, 3, 4], c[0, 3, 2, 4], c[0, 4, 3] * c[1, 2]}

private lemma cent3_mem (g : Perm (Fin 7)) (hg : g * t3 = t3 * g) :
    ∃ p : Fin 5 × Fin 2, t3 ^ (p.1 : ℕ) * (c[5, 6] : Perm (Fin 7)) ^ (p.2 : ℕ) = g := by
  have app : ∀ x, g (t3 x) = t3 (g x) := fun x => by
    have := Perm.congr_fun hg x
    simpa [Perm.mul_apply] using this
  have fix : ∀ y : Fin 7, t3 y = y ↔ y = 5 ∨ y = 6 := by decide
  have mov : ∀ y : Fin 7, t3 y ≠ y → ∃ j : Fin 5, (t3 ^ (j : ℕ)) 4 = y := by decide
  have h4 : t3 (g 4) ≠ g 4 := by
    intro h
    rw [← app] at h
    exact absurd (g.injective h) (by decide)
  obtain ⟨j, hj⟩ := mov _ h4
  set h := (t3 ^ (j : ℕ))⁻¹ * g with hh
  have hc : Commute h t3 := (((Commute.refl t3).pow_left (j : ℕ)).inv_left).mul_left hg
  have h44 : h 4 = 4 := by rw [hh, Perm.mul_apply, ← hj]; simp
  clear_value h
  have hcyc : ∀ k : ℕ, h ((t3 ^ k) 4) = (t3 ^ k) 4 := by
    intro k
    have := Perm.congr_fun (hc.pow_right k).eq 4
    rwa [Perm.mul_apply, Perm.mul_apply, h44] at this
  have cyc : ∀ y : Fin 7, y ≠ 5 → y ≠ 6 → ∃ k : Fin 5, (t3 ^ (k : ℕ)) 4 = y := by decide
  have low : ∀ y : Fin 7, y ≠ 5 → y ≠ 6 → h y = y := by
    intro y y5 y6
    obtain ⟨k, rfl⟩ := cyc y y5 y6
    exact hcyc k
  have high : ∀ y : Fin 7, y = 5 ∨ y = 6 → h y = 5 ∨ h y = 6 := by
    intro y hy
    by_contra hne
    push Not at hne
    have e := h.injective (low (h y) hne.1 hne.2)
    rcases hy with rfl | rfl
    · exact hne.1 e
    · exact hne.2 e
  have h56 : h 5 ≠ h 6 := fun e => absurd (h.injective e) (by decide)
  have hcase : h = 1 ∨ h = c[5, 6] := by
    have small : ∀ y : Fin 7, y = 0 ∨ y = 1 ∨ y = 2 ∨ y = 3 ∨ y = 4 ∨ y = 5 ∨ y = 6 := by decide
    rcases high 5 (Or.inl rfl) with a | a
    · have b : h 6 = 6 := (high 6 (Or.inr rfl)).resolve_left (fun b => h56 (a.trans b.symm))
      left
      ext y : 1
      rcases small y with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        first
          | exact low _ (by decide) (by decide)
          | exact a
          | exact b
    · have b : h 6 = 5 := (high 6 (Or.inr rfl)).resolve_right (fun b => h56 (a.trans b.symm))
      right
      ext y : 1
      rcases small y with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        first
          | exact (low _ (by decide) (by decide)).trans (by decide)
          | exact a.trans (by decide)
          | exact b.trans (by decide)
  have hg' : g = t3 ^ (j : ℕ) * h := by rw [hh, mul_inv_cancel_left]
  rcases hcase with e | e
  · exact ⟨(j, 0), by rw [hg', e]; simp⟩
  · exact ⟨(j, 1), by rw [hg', e]; simp⟩

private lemma cent3 :
    Finset.univ.filter (fun g : Perm (Fin 7) => g * t3 = t3 * g)
      = (Finset.univ : Finset (Fin 5 × Fin 2)).image
          (fun p => t3 ^ (p.1 : ℕ) * (c[5, 6] : Perm (Fin 7)) ^ (p.2 : ℕ)) := by
  ext g
  rw [Finset.mem_filter, Finset.mem_image]
  constructor
  · rintro ⟨-, hg⟩
    obtain ⟨p, hp⟩ := cent3_mem g hg
    exact ⟨p, Finset.mem_univ _, hp⟩
  · rintro ⟨p, -, rfl⟩
    refine ⟨Finset.mem_univ _, ?_⟩
    have hd : Commute (c[5, 6] : Perm (Fin 7)) t3 :=
      show c[5, 6] * t3 = t3 * c[5, 6] by decide
    exact (((Commute.refl t3).pow_left _).mul_left (hd.pow_left _)).eq

private lemma coset3 :
    Finset.univ.filter (fun g : Perm (Fin 7) => g * t3 * g⁻¹ = m3)
      = (Finset.univ.filter (fun g : Perm (Fin 7) => g * t3 = t3 * g)).image (fun g => s3 * g) := by
  have hs : s3 * t3 * s3⁻¹ = m3 := by decide
  ext g
  simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and]
  constructor
  · intro h
    refine ⟨s3⁻¹ * g, ?_, mul_inv_cancel_left _ _⟩
    have h' : g * t3 * g⁻¹ = s3 * t3 * s3⁻¹ := h.trans hs.symm
    calc s3⁻¹ * g * t3 = s3⁻¹ * (g * t3 * g⁻¹) * g := by group
      _ = s3⁻¹ * (s3 * t3 * s3⁻¹) * g := by rw [h']
      _ = t3 * (s3⁻¹ * g) := by group
  · rintro ⟨k, hk, rfl⟩
    rw [← hs]
    calc s3 * k * t3 * (s3 * k)⁻¹ = s3 * (k * t3) * k⁻¹ * s3⁻¹ := by group
      _ = s3 * t3 * s3⁻¹ := by rw [hk]; group

private lemma conj3_all :
    Finset.univ.filter (fun g : Perm (Fin 7) => g * t3 * g⁻¹ = m3)
      = five3 ∪ five3.image (fun g => g * c[5, 6]) := by
  rw [coset3, cent3]
  decide

/-- x.grp.permutations.conjugacy.03.solution -/
theorem solution03 :
    s3 * t3 * s3⁻¹ = m3 ∧
    (s3⁻¹ * t3 * s3 = c[1, 4, 2, 0, 3] ∧ s3⁻¹ * t3 * s3 ≠ m3) ∧
    (Finset.univ.filter (fun g : Perm (Fin 7) => g * t3 * g⁻¹ = m3)).card = 10 ∧
    Finset.univ.filter (fun g : Perm (Fin 7) => g * t3 * g⁻¹ = m3 ∧ g 5 = 5 ∧ g 6 = 6) = five3 ∧
    five3.card = 5 ∧
    ((c[0, 1] : Perm (Fin 7)) ∈ five3 ∧ (c[0, 1] : Perm (Fin 7)).IsSwap) ∧
    (c[1, 4, 2, 3] : Perm (Fin 7)) = s3 * c[5, 6] ∧
    Finset.univ.filter (fun g : Perm (Fin 7) => g * t3 * g⁻¹ = m3)
      = five3 ∪ five3.image (fun g => g * c[5, 6]) ∧
    (Finset.univ.filter (fun g : Perm (Fin 7) => g * t3 = t3 * g)).card = 10 ∧
    Finset.univ.filter (fun g : Perm (Fin 7) => g * t3 = t3 * g)
      = (Finset.univ : Finset (Fin 5 × Fin 2)).image
          (fun p => t3 ^ (p.1 : ℕ) * (c[5, 6] : Perm (Fin 7)) ^ (p.2 : ℕ)) ∧
    Finset.univ.filter (fun g : Perm (Fin 7) => g * t3 * g⁻¹ = m3)
      = (Finset.univ.filter (fun g : Perm (Fin 7) => g * t3 = t3 * g)).image
          (fun g => s3 * g) := by
  refine ⟨by decide, ⟨by decide, by decide⟩, ?_, ?_, by decide, ⟨by decide, ?_⟩, by decide,
    conj3_all, ?_, cent3, coset3⟩
  · rw [conj3_all]; decide
  · rw [← Finset.filter_filter, conj3_all]; decide
  · exact ⟨0, 1, by decide, by decide⟩
  · rw [cent3]; decide

/-! ## Exercise 4 -/

private def rep4 : Fin 7 → Perm (Fin 5) :=
  ![1, c[0, 1], c[0, 1] * c[2, 3], c[0, 1, 2], c[0, 1, 2] * c[3, 4], c[0, 1, 2, 3],
    c[0, 1, 2, 3, 4]]
private def type4 : Fin 7 → Multiset ℕ := ![0, {2}, {2, 2}, {3}, {3, 2}, {4}, {5}]
private def ord4 : Fin 7 → ℕ := ![1, 2, 2, 3, 6, 4, 5]
private def cen4 : Fin 7 → ℕ := ![120, 12, 8, 6, 6, 4, 5]
private def size4 : Fin 7 → ℕ := ![1, 10, 15, 20, 20, 30, 24]
private lemma type4_ok (i : Fin 7) : (rep4 i).cycleType = type4 i := by
  have key : ∀ (g : Perm (Fin 5)) (l : List (Perm (Fin 5))), l.prod = g →
      (∀ c ∈ l, c.IsCycle) → l.Pairwise Equiv.Perm.Disjoint →
      ∀ m : Multiset ℕ, ((l.map (Finset.card ∘ supportFinset) : List ℕ) : Multiset ℕ) = m →
      g.cycleType = m := by
    intro g l h1 h2 h3 m h4
    rw [← h4]
    exact cycleType_eq l h1 h2 h3
  have cyc : ∀ l : List (Fin 5), l.Nodup → 2 ≤ l.length → l.formPerm.IsCycle :=
    fun l h1 h2 => List.isCycle_formPerm h1 h2
  fin_cases i
  · exact key _ [] (by decide) (by simp) (by simp) _ (by decide)
  · refine key _ [c[0, 1]] (by decide) ?_ (by simp) _ (by decide)
    simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    exact cyc [0, 1] (by decide) (by decide)
  · refine key _ [c[0, 1], c[2, 3]] (by decide) ?_ ?_ _ (by decide)
    · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
      exact ⟨cyc [0, 1] (by decide) (by decide), cyc [2, 3] (by decide) (by decide)⟩
    · simp only [List.pairwise_cons, List.forall_mem_cons, List.not_mem_nil, false_implies,
        implies_true, and_true, List.Pairwise.nil]
      unfold Equiv.Perm.Disjoint; decide
  · refine key _ [c[0, 1, 2]] (by decide) ?_ (by simp) _ (by decide)
    simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    exact cyc [0, 1, 2] (by decide) (by decide)
  · refine key _ [c[0, 1, 2], c[3, 4]] (by decide) ?_ ?_ _ (by decide)
    · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
      exact ⟨cyc [0, 1, 2] (by decide) (by decide), cyc [3, 4] (by decide) (by decide)⟩
    · simp only [List.pairwise_cons, List.forall_mem_cons, List.not_mem_nil, false_implies,
        implies_true, and_true, List.Pairwise.nil]
      unfold Equiv.Perm.Disjoint; decide
  · refine key _ [c[0, 1, 2, 3]] (by decide) ?_ (by simp) _ (by decide)
    simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    exact cyc [0, 1, 2, 3] (by decide) (by decide)
  · refine key _ [c[0, 1, 2, 3, 4]] (by decide) ?_ (by simp) _ (by decide)
    simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    exact cyc [0, 1, 2, 3, 4] (by decide) (by decide)

set_option maxRecDepth 20000 in
private lemma ord4_ok : ∀ i : Fin 7, rep4 i ^ ord4 i = 1 ∧
    ∀ m < ord4 i, 0 < m → rep4 i ^ m ≠ 1 := by decide +kernel

private lemma parts5 (p : Nat.Partition 5) :
    ∃ i : Fin 7, type4 i + Multiset.replicate (5 - (type4 i).sum) 1 = p.parts := by
  have hle : ∀ k ∈ p.parts, k ∈ Finset.Icc 1 5 := fun k hk =>
    Finset.mem_Icc.2 ⟨p.parts_pos hk, p.parts_sum ▸ Multiset.le_sum_of_mem hk⟩
  have e : ∑ k ∈ Finset.Icc 1 5, p.parts.count k • ({k} : Multiset ℕ) = p.parts := by
    conv_rhs => rw [← Multiset.toFinset_sum_count_nsmul_eq p.parts]
    refine (Finset.sum_subset (fun k hk => hle k (Multiset.mem_toFinset.1 hk)) fun k _ hk => ?_).symm
    rw [Multiset.count_eq_zero.2 (fun h => hk (Multiset.mem_toFinset.2 h)), zero_nsmul]
  have hs := p.parts_sum
  rw [← e] at hs ⊢
  have h15 : Finset.Icc 1 5 = ({1, 2, 3, 4, 5} : Finset ℕ) := by decide
  rw [h15] at hs ⊢
  simp [Multiset.sum_nsmul] at hs ⊢
  generalize p.parts.count 1 = a at hs ⊢
  generalize p.parts.count 2 = b at hs ⊢
  generalize p.parts.count 3 = c at hs ⊢
  generalize p.parts.count 4 = d at hs ⊢
  generalize p.parts.count 5 = f at hs ⊢
  have hb : b ≤ 2 := by omega
  have hc : c ≤ 1 := by omega
  have hd : d ≤ 1 := by omega
  have hf : f ≤ 1 := by omega
  have ha : a ≤ 5 := by omega
  interval_cases b <;> interval_cases c <;> interval_cases d <;> interval_cases f <;>
    interval_cases a <;> first | omega | decide

/-- x.grp.permutations.conjugacy.04.solution -/
theorem solution04 :
    Nat.card (ConjClasses (Perm (Fin 5))) = 7 ∧
    Fintype.card (Nat.Partition 5) = 7 ∧
    (∀ y : Perm (Fin 5), ∃! i : Fin 7, IsConj (rep4 i) y) ∧
    (∀ i : Fin 7,
      (rep4 i).cycleType = type4 i ∧
      orderOf (rep4 i) = ord4 i ∧
      Nat.card (Subgroup.centralizer {rep4 i}) = cen4 i ∧
      Nat.card {y : Perm (Fin 5) | IsConj (rep4 i) y} = size4 i ∧
      size4 i * cen4 i = 120) ∧
    ∑ i, size4 i = 120 ∧
    Nat.card (Perm (Fin 5)) = 120 := by
  have tinj : ∀ i j : Fin 7, type4 i = type4 j → i = j := by decide
  have sep : ∀ i j : Fin 7, IsConj (rep4 i) (rep4 j) → i = j := fun i j h => by
    rw [isConj_iff_cycleType_eq, type4_ok, type4_ok] at h
    exact tinj i j h
  have bij : Function.Bijective (fun i => (rep4 i).partition) := by
    refine ⟨fun i j h => sep i j (partition_eq_of_isConj.2 h), fun p => ?_⟩
    have p' : ∃ i : Fin 7, (rep4 i).partition.parts = p.parts := by
      have q : Nat.Partition 5 := p
      obtain ⟨i, hi⟩ := parts5 p
      refine ⟨i, ?_⟩
      rw [parts_partition, ← sum_cycleType, type4_ok]
      simpa only [Fintype.card_fin] using hi
    obtain ⟨i, hi⟩ := p'
    exact ⟨i, Nat.Partition.ext hi⟩
  have hP : Fintype.card (Nat.Partition 5) = 7 :=
    (Fintype.card_of_bijective bij).symm.trans (Fintype.card_fin 7)
  have uniq : ∀ y : Perm (Fin 5), ∃! i : Fin 7, IsConj (rep4 i) y := by
    intro y
    obtain ⟨i, hi⟩ := bij.2 y.partition
    have h : IsConj (rep4 i) y := partition_eq_of_isConj.2 hi
    exact ⟨i, h, fun j hj => sep j i (hj.trans h.symm)⟩
  have cen : ∀ i, Nat.card (Subgroup.centralizer {rep4 i}) = cen4 i := by
    intro i
    rw [nat_card_centralizer, type4_ok, Fintype.card_fin]
    revert i; decide
  refine ⟨?_, hP, uniq, fun i => ⟨type4_ok i, ?_, cen i, ?_, ?_⟩, by decide, ?_⟩
  · have hb : Function.Bijective (fun i => ConjClasses.mk (rep4 i)) := by
      constructor
      · intro i j h
        exact sep i j (ConjClasses.mk_eq_mk_iff_isConj.1 h)
      · intro q
        obtain ⟨y, rfl⟩ := ConjClasses.mk_surjective q
        obtain ⟨i, hi, -⟩ := uniq y
        exact ⟨i, ConjClasses.mk_eq_mk_iff_isConj.2 hi⟩
    rw [← Nat.card_congr (Equiv.ofBijective _ hb), Nat.card_fin]
  · have h := ord4_ok i
    have hpos : 0 < ord4 i := by revert i; decide
    exact (orderOf_eq_iff hpos).2 h
  · have h := card_isConj_mul_eq (rep4 i)
    rw [← nat_card_centralizer (rep4 i), cen i, Fintype.card_fin] at h
    have e : size4 i * cen4 i = 5 ! := by clear h; revert i; decide
    have pos : 0 < cen4 i := by clear h; revert i; decide
    exact Nat.eq_of_mul_eq_mul_right pos (h.trans e.symm)
  · revert i; decide
  · rw [Nat.card_eq_fintype_card, Fintype.card_perm, Fintype.card_fin]; decide

/-! ## Exercise 5 -/

private lemma card_cent {n : ℕ} (g : Perm (Fin n)) (l : List (Perm (Fin n))) (hp : l.prod = g)
    (hc : ∀ c ∈ l, c.IsCycle) (hd : l.Pairwise Equiv.Perm.Disjoint) (m : Multiset ℕ)
    (hm : ((l.map (Finset.card ∘ supportFinset) : List ℕ) : Multiset ℕ) = m) :
    Nat.card (Subgroup.centralizer {g}) =
      (n - m.sum)! * m.prod * ∏ k ∈ m.toFinset, (m.count k)! := by
  have h : g.cycleType = m := by rw [← hm]; exact cycleType_eq l hp hc hd
  rw [nat_card_centralizer, h, Fintype.card_fin]

private abbrev xa : Perm (Fin 5) := c[0, 1]
private abbrev xb : Perm (Fin 6) := c[0, 1] * c[2, 3] * c[4, 5]
private abbrev xc : Perm (Fin 6) := c[0, 1, 2, 3, 4, 5]
private abbrev xd : Perm (Fin 9) := c[0, 1, 2] * c[3, 4, 5] * c[6, 7, 8]

private lemma cyc {n : ℕ} (l : List (Fin n)) (h1 : l.Nodup) (h2 : 2 ≤ l.length) :
    l.formPerm.IsCycle := List.isCycle_formPerm h1 h2

private lemma ca : Nat.card (Subgroup.centralizer {xa}) = 12 := by
  rw [card_cent xa [c[0, 1]] (by decide) ?_ (by simp) {2} (by decide)]
  · decide
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    exact cyc [0, 1] (by decide) (by decide)

private lemma cb : Nat.card (Subgroup.centralizer {xb}) = 48 := by
  rw [card_cent xb [c[0, 1], c[2, 3], c[4, 5]] (by decide) ?_ ?_ {2, 2, 2} (by decide)]
  · decide
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    exact ⟨cyc [0, 1] (by decide) (by decide), cyc [2, 3] (by decide) (by decide),
      cyc [4, 5] (by decide) (by decide)⟩
  · simp only [List.pairwise_cons, List.forall_mem_cons, List.not_mem_nil, false_implies,
      implies_true, and_true, List.Pairwise.nil]
    unfold Equiv.Perm.Disjoint; decide

private lemma cc : Nat.card (Subgroup.centralizer {xc}) = 6 := by
  rw [card_cent xc [c[0, 1, 2, 3, 4, 5]] (by decide) ?_ (by simp) {6} (by decide)]
  · decide
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    exact cyc [0, 1, 2, 3, 4, 5] (by decide) (by decide)

private lemma cd : Nat.card (Subgroup.centralizer {xd}) = 162 := by
  rw [card_cent xd [c[0, 1, 2], c[3, 4, 5], c[6, 7, 8]] (by decide) ?_ ?_ {3, 3, 3} (by decide)]
  · decide
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    exact ⟨cyc [0, 1, 2] (by decide) (by decide), cyc [3, 4, 5] (by decide) (by decide),
      cyc [6, 7, 8] (by decide) (by decide)⟩
  · simp only [List.pairwise_cons, List.forall_mem_cons, List.not_mem_nil, false_implies,
      implies_true, and_true, List.Pairwise.nil]
    unfold Equiv.Perm.Disjoint; decide

/-- The three rotations of the pairs, in (b). -/
private abbrev Rb : Finset (Perm (Fin 6)) :=
  (Finset.univ : Finset (Fin 2 × Fin 2 × Fin 2)).image
    (fun p => (c[0, 1] : Perm (Fin 6)) ^ (p.1 : ℕ) * (c[2, 3] : Perm (Fin 6)) ^ (p.2.1 : ℕ)
      * (c[4, 5] : Perm (Fin 6)) ^ (p.2.2 : ℕ))

/-- The permutations of the pairs, in (b). -/
private abbrev Wb : Finset (Perm (Fin 6)) :=
  Finset.univ.filter (fun g => g * xb = xb * g ∧
    ∀ i : Fin 6, (i : ℕ) % 2 = 0 → (g i : ℕ) % 2 = 0)

set_option maxRecDepth 20000 in
private lemma Rb_closure : (Subgroup.closure ({c[0, 1], c[2, 3], c[4, 5]} : Set (Perm (Fin 6))) : Set (Perm (Fin 6)))
    = (Rb : Set (Perm (Fin 6))) := by
  have h1 : (1 : Perm (Fin 6)) ∈ Rb := by decide
  have hm : ∀ a ∈ Rb, ∀ b ∈ Rb, a * b ∈ Rb := by decide +kernel
  have hi : ∀ a ∈ Rb, a⁻¹ ∈ Rb := by decide +kernel
  let H : Subgroup (Perm (Fin 6)) :=
    { carrier := (Rb : Set (Perm (Fin 6)))
      one_mem' := h1
      mul_mem' := fun ha hb => hm _ ha _ hb
      inv_mem' := fun ha => hi _ ha }
  apply Set.Subset.antisymm
  · have : Subgroup.closure ({c[0, 1], c[2, 3], c[4, 5]} : Set (Perm (Fin 6))) ≤ H := by
      rw [Subgroup.closure_le]
      intro x hx
      have hg : ∀ y ∈ ({c[0, 1], c[2, 3], c[4, 5]} : Finset (Perm (Fin 6))), y ∈ Rb := by decide
      exact hg x (by simpa using hx)
    exact this
  · intro x hx
    rw [Finset.mem_coe, Finset.mem_image] at hx
    obtain ⟨p, -, rfl⟩ := hx
    refine mul_mem (mul_mem (pow_mem ?_ _) (pow_mem ?_ _)) (pow_mem ?_ _) <;>
      exact Subgroup.subset_closure (by simp)

set_option maxRecDepth 20000 in
private lemma partb : Rb.card = 8 ∧ Wb.card = 6 ∧
    (∀ g : Perm (Fin 6), g * xb = xb * g → ∃ r ∈ Rb, ∃ w ∈ Wb, g = r * w) ∧
    (∀ g : Perm (Fin 6), g * xb = xb * g → ∀ i j : Fin 6, (i : ℕ) / 2 = (j : ℕ) / 2 →
      (g i : ℕ) / 2 = (g j : ℕ) / 2) := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩

set_option maxRecDepth 20000 in
private lemma partc : ∀ g : Perm (Fin 6), g * xc = xc * g → ∃ k : Fin 6, xc ^ (k : ℕ) = g := by
  decide +kernel

private def r1 : Perm (Fin 9) :=
  ⟨![1, 2, 0, 3, 4, 5, 6, 7, 8], ![2, 0, 1, 3, 4, 5, 6, 7, 8], by decide, by decide⟩
private def r2 : Perm (Fin 9) :=
  ⟨![0, 1, 2, 4, 5, 3, 6, 7, 8], ![0, 1, 2, 5, 3, 4, 6, 7, 8], by decide, by decide⟩
private def r3 : Perm (Fin 9) :=
  ⟨![0, 1, 2, 3, 4, 5, 7, 8, 6], ![0, 1, 2, 3, 4, 5, 8, 6, 7], by decide, by decide⟩
private def w1 : Perm (Fin 9) :=
  ⟨![3, 4, 5, 0, 1, 2, 6, 7, 8], ![3, 4, 5, 0, 1, 2, 6, 7, 8], by decide, by decide⟩
private def w2 : Perm (Fin 9) :=
  ⟨![3, 4, 5, 6, 7, 8, 0, 1, 2], ![6, 7, 8, 0, 1, 2, 3, 4, 5], by decide, by decide⟩

private lemma tables : r1 = c[0, 1, 2] ∧ r2 = c[3, 4, 5] ∧ r3 = c[6, 7, 8] ∧
    w1 = c[0, 3] * c[1, 4] * c[2, 5] ∧ w2 = c[0, 3, 6] * c[1, 4, 7] * c[2, 5, 8] := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> exact Equiv.ext (by decide)

private abbrev Rd : Finset (Perm (Fin 9)) :=
  (Finset.univ : Finset (Fin 3 × Fin 3 × Fin 3)).image
    (fun p => r1 ^ (p.1 : ℕ) * r2 ^ (p.2.1 : ℕ) * r3 ^ (p.2.2 : ℕ))

private abbrev Wd : Finset (Perm (Fin 9)) := {1, w1, w2, w1 * w2, w2 * w1, w2 * w2}
private abbrev RWd : Finset (Perm (Fin 9)) := (Rd ×ˢ Wd).image (fun p => p.1 * p.2)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
private lemma partd : Rd.card = 27 ∧ Wd.card = 6 ∧ RWd.card = 162 ∧
    (∀ g ∈ RWd, g * xd = xd * g) := by
  have g1 : ∀ x : Fin 9, (r1 x : ℕ) / 3 = (x : ℕ) / 3 := by decide
  have g2 : ∀ x : Fin 9, (r2 x : ℕ) / 3 = (x : ℕ) / 3 := by decide
  have g3 : ∀ x : Fin 9, (r3 x : ℕ) / 3 = (x : ℕ) / 3 := by decide
  have mulB : ∀ a b : Perm (Fin 9), (∀ x : Fin 9, (a x : ℕ) / 3 = (x : ℕ) / 3) →
      (∀ x : Fin 9, (b x : ℕ) / 3 = (x : ℕ) / 3) →
      ∀ x : Fin 9, ((a * b) x : ℕ) / 3 = (x : ℕ) / 3 := fun a b ha hb x => by
    rw [Perm.mul_apply, ha, hb]
  have powB : ∀ a : Perm (Fin 9), (∀ x : Fin 9, (a x : ℕ) / 3 = (x : ℕ) / 3) →
      ∀ (k : ℕ) (x : Fin 9), ((a ^ k) x : ℕ) / 3 = (x : ℕ) / 3 := fun a ha k => by
    induction k with
    | zero => intro x; rfl
    | succ k ih => rw [pow_succ]; exact mulB _ _ ih ha
  have blocks : ∀ r ∈ Rd, ∀ x : Fin 9, (r x : ℕ) / 3 = (x : ℕ) / 3 := by
    intro r hr
    obtain ⟨q, -, rfl⟩ := Finset.mem_image.1 hr
    exact mulB _ _ (mulB _ _ (powB _ g1 _) (powB _ g2 _)) (powB _ g3 _)
  have p1 : ∀ x : Fin 9, (w1 x : ℕ) % 3 = (x : ℕ) % 3 := by decide
  have p2 : ∀ x : Fin 9, (w2 x : ℕ) % 3 = (x : ℕ) % 3 := by decide
  have mulP : ∀ a b : Perm (Fin 9), (∀ x : Fin 9, (a x : ℕ) % 3 = (x : ℕ) % 3) →
      (∀ x : Fin 9, (b x : ℕ) % 3 = (x : ℕ) % 3) →
      ∀ x : Fin 9, ((a * b) x : ℕ) % 3 = (x : ℕ) % 3 := fun a b ha hb x => by
    rw [Perm.mul_apply, ha, hb]
  have places : ∀ w ∈ Wd, ∀ x : Fin 9, (w x : ℕ) % 3 = (x : ℕ) % 3 := by
    intro w hw
    simp only [Wd, Finset.mem_insert, Finset.mem_singleton] at hw
    rcases hw with rfl | rfl | rfl | rfl | rfl | rfl
    exacts [fun _ => rfl, p1, p2, mulP _ _ p1 p2, mulP _ _ p2 p1, mulP _ _ p2 p2]
  have h1 : Rd.card = 27 ∧ Wd.card = 6 := by
    constructor
    · have ev : ∀ q : Fin 3 × Fin 3 × Fin 3,
          let g := r1 ^ (q.1 : ℕ) * r2 ^ (q.2.1 : ℕ) * r3 ^ (q.2.2 : ℕ)
          (g 0 : ℕ) = q.1 ∧ (g 3 : ℕ) = 3 + q.2.1 ∧ (g 6 : ℕ) = 6 + q.2.2 := by decide +kernel
      rw [Finset.card_image_of_injective]
      · simp
      intro q q' e
      have a := ev q
      have b := ev q'
      dsimp only at a b e
      rw [e] at a
      obtain ⟨q1, q2, q3⟩ := q
      obtain ⟨p1, p2, p3⟩ := q'
      dsimp only at a b
      have e1 : q1 = p1 := Fin.ext (a.1.symm.trans b.1)
      have e2 : q2 = p2 := Fin.ext (Nat.add_left_cancel (a.2.1.symm.trans b.2.1))
      have e3 : q3 = p3 := Fin.ext (Nat.add_left_cancel (a.2.2.symm.trans b.2.2))
      rw [e1, e2, e3]
    · have six : (Wd.image (fun g => (g 0, g 3))).card = 6 := by decide +kernel
      exact le_antisymm Finset.card_le_six (six ▸ Finset.card_image_le)
  have hcard : RWd.card = 162 := by
    rw [Finset.card_image_of_injOn, Finset.card_product, h1.1, h1.2]
    rintro ⟨r, w⟩ h ⟨r', w'⟩ h' e
    rw [Finset.mem_coe, Finset.mem_product] at h h'
    dsimp only at h h' e
    have ew : w = w' := by
      ext x : 1
      have ex : r (w x) = r' (w' x) := Perm.congr_fun e x
      apply Fin.ext
      have d : (w x : ℕ) / 3 = (w' x : ℕ) / 3 := by
        rw [← blocks r h.1 (w x), ← blocks r' h'.1 (w' x), ex]
      have m : (w x : ℕ) % 3 = (w' x : ℕ) % 3 := by
        rw [places w h.2 x, places w' h'.2 x]
      omega
    subst ew
    rw [mul_right_cancel e]
  refine ⟨h1.1, h1.2, hcard, fun g hg => ?_⟩
  have hx : xd = r1 * r2 * r3 := by rw [tables.1, tables.2.1, tables.2.2.1]
  have G : ∀ h : Perm (Fin 9), (∀ x, h (r1 (r2 (r3 x))) = r1 (r2 (r3 (h x)))) →
      h ∈ Subgroup.centralizer {xd} := fun h hh => by
    refine Subgroup.mem_centralizer_singleton_iff.2 (?_ : h * xd = xd * h)
    rw [hx]
    exact Equiv.ext hh
  have c1 := G r1 (by decide)
  have c2 := G r2 (by decide)
  have c3 := G r3 (by decide)
  have m1 := G w1 (by decide)
  have m2 := G w2 (by decide)
  obtain ⟨⟨r, w⟩, hp, rfl⟩ := Finset.mem_image.1 hg
  obtain ⟨hr, hw⟩ := Finset.mem_product.1 hp
  dsimp only at hr hw ⊢
  refine Subgroup.mem_centralizer_singleton_iff.1 ?_
  refine mul_mem ?_ ?_
  · obtain ⟨q, -, rfl⟩ := Finset.mem_image.1 hr
    exact mul_mem (mul_mem (pow_mem c1 _) (pow_mem c2 _)) (pow_mem c3 _)
  · simp only [Wd, Finset.mem_insert, Finset.mem_singleton] at hw
    rcases hw with rfl | rfl | rfl | rfl | rfl | rfl
    exacts [one_mem _, m1, m2, mul_mem m1 m2, mul_mem m2 m1, mul_mem m2 m2]

private lemma partd' : (RWd : Set (Perm (Fin 9))) = (Subgroup.centralizer {xd} : Set _) := by
  classical
  refine Set.eq_of_subset_of_ncard_le (fun g hg => ?_) ?_ (Set.toFinite _)
  · rw [SetLike.mem_coe, Subgroup.mem_centralizer_singleton_iff]
    exact partd.2.2.2 g hg
  · rw [Set.ncard_coe_finset, partd.2.2.1, ← Nat.card_coe_set_eq]
    exact le_of_eq cd

/-- x.grp.permutations.conjugacy.05.solution -/
theorem solution05 :
    (Nat.card (Subgroup.centralizer {xa}) = 12 ∧
     Nat.card (Subgroup.centralizer {xb}) = 48 ∧
     Nat.card (Subgroup.centralizer {xc}) = 6 ∧
     Nat.card (Subgroup.centralizer {xd}) = 162) ∧
    -- (a)
    ((∀ g : Perm (Fin 5), g * xa = xa * g → ∃ e ∈ ({1, xa} : Finset (Perm (Fin 5))),
        ∃ q : Perm (Fin 5), q 0 = 0 ∧ q 1 = 1 ∧ g = e * q) ∧
     (∀ q : Perm (Fin 5), q 0 = 0 → q 1 = 1 → q * xa = xa * q) ∧
     (Finset.univ.filter (fun q : Perm (Fin 5) => q 0 = 0 ∧ q 1 = 1)).card = 6) ∧
    -- (b)
    ((Subgroup.closure ({c[0, 1], c[2, 3], c[4, 5]} : Set (Perm (Fin 6))) : Set (Perm (Fin 6))) = (Rb : Set _) ∧
     Rb.card = 8 ∧ Wb.card = 6 ∧
     (∀ g : Perm (Fin 6), g * xb = xb * g → ∃ r ∈ Rb, ∃ w ∈ Wb, g = r * w) ∧
     (∀ g : Perm (Fin 6), g * xb = xb * g → ∀ i j : Fin 6, (i : ℕ) / 2 = (j : ℕ) / 2 →
       (g i : ℕ) / 2 = (g j : ℕ) / 2) ∧
     ((c[0, 2] * c[1, 3] : Perm (Fin 6)) ∈ Wb ∧
      (c[0, 2] * c[1, 3] : Perm (Fin 6)) * c[0, 1] * (c[0, 2] * c[1, 3])⁻¹ = c[2, 3] ∧
      (c[0, 2] * c[1, 3] : Perm (Fin 6)) * c[2, 3] * (c[0, 2] * c[1, 3])⁻¹ = c[0, 1] ∧
      (c[0, 2] * c[1, 3] : Perm (Fin 6)) 4 = 4 ∧ (c[0, 2] * c[1, 3] : Perm (Fin 6)) 5 = 5)) ∧
    -- (c)
    Subgroup.centralizer {xc} = Subgroup.zpowers xc ∧
    -- (d)
    ((r1 = c[0, 1, 2] ∧ r2 = c[3, 4, 5] ∧ r3 = c[6, 7, 8] ∧
      w1 = c[0, 3] * c[1, 4] * c[2, 5] ∧ w2 = c[0, 3, 6] * c[1, 4, 7] * c[2, 5, 8]) ∧
     Rd.card = 27 ∧ Wd.card = 6 ∧
     (RWd : Set (Perm (Fin 9))) = (Subgroup.centralizer {xd} : Set _)) := by
  refine ⟨⟨ca, cb, cc, cd⟩, ⟨?_, by decide +kernel, by decide +kernel⟩,
    ⟨Rb_closure, partb.1, partb.2.1, partb.2.2.1, partb.2.2.2,
      by decide +kernel, by decide, by decide, by decide, by decide⟩, ?_, tables, partd.1, partd.2.1, partd'⟩
  · have key : ∀ g : Perm (Fin 5), g * xa = xa * g →
        (g 0 = 0 ∧ g 1 = 1) ∨ ((xa⁻¹ * g) 0 = 0 ∧ (xa⁻¹ * g) 1 = 1) := by decide +kernel
    intro g hg
    rcases key g hg with h | h
    · exact ⟨1, by simp, g, h.1, h.2, (one_mul g).symm⟩
    · exact ⟨xa, by simp, xa⁻¹ * g, h.1, h.2, (mul_inv_cancel_left _ _).symm⟩
  · apply le_antisymm
    · intro g hg
      rw [Subgroup.mem_centralizer_singleton_iff] at hg
      obtain ⟨k, rfl⟩ := partc g hg
      exact pow_mem (Subgroup.mem_zpowers _) _
    · rw [Subgroup.zpowers_le, Subgroup.mem_centralizer_singleton_iff]
      exact Commute.refl xc

/-! ## Exercise 6 -/

private abbrev r6 : Perm (Fin 4) := c[0, 1, 2, 3]
private abbrev s6 : Perm (Fin 4) := c[0, 2]
private abbrev v1 : Perm (Fin 4) := c[0, 1] * c[2, 3]
private abbrev v2 : Perm (Fin 4) := c[0, 2] * c[1, 3]
private abbrev v3 : Perm (Fin 4) := c[0, 3] * c[1, 2]
private abbrev Dl : Finset (Perm (Fin 4)) :=
  {1, c[0, 1, 2, 3], v2, c[0, 3, 2, 1], c[0, 2], c[1, 3], v1, v3}
private abbrev Vl : Finset (Perm (Fin 4)) := {1, v1, v2, v3}

private def ofList (S : Finset (Perm (Fin 4))) (h1 : (1 : Perm (Fin 4)) ∈ S)
    (hm : ∀ a ∈ S, ∀ b ∈ S, a * b ∈ S) (hi : ∀ a ∈ S, a⁻¹ ∈ S) : Subgroup (Perm (Fin 4)) where
  carrier := (S : Set (Perm (Fin 4)))
  one_mem' := h1
  mul_mem' := fun ha hb => hm _ ha _ hb
  inv_mem' := fun ha => hi _ ha

private lemma D_eq : (Subgroup.closure {r6, s6} : Set (Perm (Fin 4))) = (Dl : Set _) := by
  apply Set.Subset.antisymm
  · have : Subgroup.closure {r6, s6} ≤ ofList Dl (by decide) (by decide) (by decide) := by
      rw [Subgroup.closure_le]
      intro x hx
      have hg : ∀ y ∈ ({r6, s6} : Finset (Perm (Fin 4))), y ∈ Dl := by decide
      exact hg x (by simpa using hx)
    exact this
  · intro x hx
    have hr : r6 ∈ Subgroup.closure {r6, s6} := Subgroup.subset_closure (by simp)
    have hs : s6 ∈ Subgroup.closure {r6, s6} := Subgroup.subset_closure (by simp)
    have gen : ∀ y ∈ Dl, ∃ k : Fin 4, y = r6 ^ (k : ℕ) ∨ y = r6 ^ (k : ℕ) * s6 := by decide
    obtain ⟨k, rfl | rfl⟩ := gen x hx
    · exact pow_mem hr _
    · exact mul_mem (pow_mem hr _) hs

private lemma mem_D (g : Perm (Fin 4)) : g ∈ Subgroup.closure {r6, s6} ↔ g ∈ Dl := by
  rw [← SetLike.mem_coe, D_eq, Finset.mem_coe]

private lemma V_eq : (Subgroup.closure {v1, v2} : Set (Perm (Fin 4))) = (Vl : Set _) := by
  apply Set.Subset.antisymm
  · have : Subgroup.closure {v1, v2} ≤ ofList Vl (by decide) (by decide) (by decide) := by
      rw [Subgroup.closure_le]
      intro x hx
      have hg : ∀ y ∈ ({v1, v2} : Finset (Perm (Fin 4))), y ∈ Vl := by decide
      exact hg x (by simpa using hx)
    exact this
  · intro x hx
    have h1 : v1 ∈ Subgroup.closure {v1, v2} := Subgroup.subset_closure (by simp)
    have h2 : v2 ∈ Subgroup.closure {v1, v2} := Subgroup.subset_closure (by simp)
    have gen : ∀ y ∈ Vl, y = 1 ∨ y = v1 ∨ y = v2 ∨ y = v1 * v2 := by decide
    rcases gen x hx with rfl | rfl | rfl | rfl
    · exact one_mem _
    · exact h1
    · exact h2
    · exact mul_mem h1 h2

private lemma mem_V (g : Perm (Fin 4)) : g ∈ Subgroup.closure {v1, v2} ↔ g ∈ Vl := by
  rw [← SetLike.mem_coe, V_eq, Finset.mem_coe]

/-- x.grp.permutations.conjugacy.06.solution -/
theorem solution06 :
    -- the elements of D and V
    (Subgroup.closure {r6, s6} : Set (Perm (Fin 4))) = (Dl : Set _) ∧ Dl.card = 8 ∧
    (Subgroup.closure {v1, v2} : Set (Perm (Fin 4))) = (Vl : Set _) ∧
    -- (a) true
    (∃ g ∈ Subgroup.closure {r6, s6}, g * v1 * g⁻¹ = v3) ∧
    -- (b) false
    (¬ ∃ g ∈ Subgroup.closure {r6, s6}, g * v1 * g⁻¹ = v2) ∧
    (r6 ^ 2 = v2 ∧ ∀ g ∈ Subgroup.closure {r6, s6}, g * v2 * g⁻¹ = v2) ∧
    IsConj v1 v2 ∧
    -- (c) false
    (¬ ∃ g ∈ Subgroup.closure {v1, v2}, g * v1 * g⁻¹ = v2) ∧
    (∀ a ∈ Subgroup.closure {v1, v2}, ∀ b ∈ Subgroup.closure {v1, v2}, a * b = b * a) ∧
    -- (d) false
    (¬ ∃ g ∈ alternatingGroup (Fin 4), g * c[0, 1, 2] * g⁻¹ = c[0, 2, 1]) ∧
    Finset.univ.filter (fun g : Perm (Fin 4) => g * c[0, 1, 2] * g⁻¹ = c[0, 2, 1])
      = {c[1, 2], c[0, 2], c[0, 1]} ∧
    Finset.univ.filter (fun g : Perm (Fin 4) => g * c[0, 1, 2] = c[0, 1, 2] * g)
      = {1, c[0, 1, 2], c[0, 2, 1]} ∧
    -- (e) true
    (c[0, 2, 1] ∈ alternatingGroup (Fin 4) ∧
      (c[0, 2, 1] : Perm (Fin 4)) * v1 * (c[0, 2, 1])⁻¹ = v2) := by
  refine ⟨D_eq, by decide, V_eq, ⟨r6, (mem_D _).2 (by decide), by decide⟩, ?_,
    ⟨by decide, ?_⟩, ?_, ?_, ?_, ?_, by decide, by decide, by rw [mem_alternatingGroup]; decide,
    by decide⟩
  · rintro ⟨g, hg, h⟩
    have key : ∀ g ∈ Dl, g * v1 * g⁻¹ ≠ v2 := by decide
    exact key g ((mem_D g).1 hg) h
  · intro g hg
    have key : ∀ g ∈ Dl, g * v2 * g⁻¹ = v2 := by decide
    exact key g ((mem_D g).1 hg)
  · rw [isConj_iff]
    exact ⟨c[1, 2], by decide⟩
  · rintro ⟨g, hg, h⟩
    have key : ∀ g ∈ Vl, g * v1 * g⁻¹ ≠ v2 := by decide
    exact key g ((mem_V g).1 hg) h
  · intro a ha b hb
    have key : ∀ a ∈ Vl, ∀ b ∈ Vl, a * b = b * a := by decide
    exact key a ((mem_V a).1 ha) b ((mem_V b).1 hb)
  · rintro ⟨g, hg, h⟩
    rw [mem_alternatingGroup] at hg
    have key : ∀ g : Perm (Fin 4), sign g = 1 → g * c[0, 1, 2] * g⁻¹ ≠ c[0, 2, 1] := by
      decide
    exact key g hg h

/-! ## Exercise 7 -/

set_option maxRecDepth 20000 in
/-- x.grp.permutations.conjugacy.07.solution -/
theorem solution07 :
    -- step 3 is wrong
    (∀ x : Perm (Fin 4), x.IsThreeCycle →
      (Finset.univ.filter (fun p => x p = p)).card = 1) ∧
    -- the claim is false
    (¬ ∀ x y : Perm (Fin 4), x.IsThreeCycle → y.IsThreeCycle →
      ∃ g ∈ alternatingGroup (Fin 4), g * x * g⁻¹ = y) ∧
    -- step 1
    (∀ x y : Perm (Fin 4), x.IsThreeCycle → y.IsThreeCycle → ∃ g : Perm (Fin 4), g * x * g⁻¹ = y) ∧
    -- step 4
    (∀ (x : Perm (Fin 4)) (d f : Fin 4), x d = d → x f = f → swap d f * x = x * swap d f) ∧
    -- step 5
    (∀ (G : Type) [Group G] (σ t x y : G), t * x * t⁻¹ = x → σ * x * σ⁻¹ = y →
      (σ * t) * x * (σ * t)⁻¹ = σ * (t * x * t⁻¹) * σ⁻¹ ∧ (σ * t) * x * (σ * t)⁻¹ = y) ∧
    -- the witness
    ((c[0, 1, 2] : Perm (Fin 4)).IsThreeCycle ∧ (c[0, 2, 1] : Perm (Fin 4)).IsThreeCycle ∧
      c[0, 1, 2] ∈ alternatingGroup (Fin 4) ∧ c[0, 2, 1] ∈ alternatingGroup (Fin 4) ∧
      Finset.univ.filter (fun g : Perm (Fin 4) => g * c[0, 1, 2] * g⁻¹ = c[0, 2, 1])
        = {c[0, 1], c[0, 2], c[1, 2]} ∧
      (∀ g ∈ ({c[0, 1], c[0, 2], c[1, 2]} : Finset (Perm (Fin 4))), g.IsSwap ∧ sign g = -1) ∧
      (∀ g : Perm (Fin 4), g * c[0, 1, 2] = c[0, 1, 2] * g ↔
        g ∈ Subgroup.zpowers (c[0, 1, 2] : Perm (Fin 4))) ∧
      (∀ g : Perm (Fin 4), g * c[0, 1, 2] = c[0, 1, 2] * g →
        (g = 1 ∨ g.IsThreeCycle) ∧ sign g = 1)) ∧
    -- in S_5
    ((∀ x : Perm (Fin 5), x.IsThreeCycle → ∃ d f : Fin 5, d ≠ f ∧ x d = d ∧ x f = f) ∧
      (∀ x y : Perm (Fin 5), x.IsThreeCycle → y.IsThreeCycle →
        ∃ g ∈ alternatingGroup (Fin 5), g * x * g⁻¹ = y)) := by
  have t012 : (c[0, 1, 2] : Perm (Fin 4)).IsThreeCycle :=
    card_supportFinset_eq_three_iff.1 (by decide)
  have t021 : (c[0, 2, 1] : Perm (Fin 4)).IsThreeCycle :=
    card_supportFinset_eq_three_iff.1 (by decide)
  have m012 : c[0, 1, 2] ∈ alternatingGroup (Fin 4) := by rw [mem_alternatingGroup]; decide
  have m021 : c[0, 2, 1] ∈ alternatingGroup (Fin 4) := by rw [mem_alternatingGroup]; decide
  have cent : ∀ g : Perm (Fin 4), g * c[0, 1, 2] = c[0, 1, 2] * g →
      g = 1 ∨ g = c[0, 1, 2] ∨ g = c[0, 1, 2] ^ 2 := by decide
  refine ⟨?_, ?_, ?_, ?_, ?_, ⟨t012, t021, m012, m021, by decide, ?_, ?_, ?_⟩, ?_, ?_⟩
  · intro x hx
    have key : ∀ x : Perm (Fin 4), x.supportFinset.card = 3 →
        (Finset.univ.filter (fun p => x p = p)).card = 1 := by decide
    exact key x hx.card_supportFinset
  · intro h
    obtain ⟨g, hg, hc⟩ := h _ _ t012 t021
    rw [mem_alternatingGroup] at hg
    have key : ∀ g : Perm (Fin 4), sign g = 1 → g * c[0, 1, 2] * g⁻¹ ≠ c[0, 2, 1] := by
      decide
    exact key g hg hc
  · intro x y hx hy
    have h : IsConj x y := isConj_iff_cycleType_eq.2 (by rw [hx, hy])
    exact isConj_iff.1 h
  · decide
  · intro G _ σ t x y h1 h2
    have e : (σ * t) * x * (σ * t)⁻¹ = σ * (t * x * t⁻¹) * σ⁻¹ := by group
    exact ⟨e, by rw [e, h1, h2]⟩
  · intro g hg
    have key : ∀ g ∈ ({c[0, 1], c[0, 2], c[1, 2]} : Finset (Perm (Fin 4))),
        (∃ a b : Fin 4, a ≠ b ∧ g = swap a b) ∧ sign g = -1 := by decide
    exact key g hg
  · intro g
    constructor
    · intro hg
      rcases cent g hg with rfl | rfl | rfl
      · exact one_mem _
      · exact Subgroup.mem_zpowers _
      · exact pow_mem (Subgroup.mem_zpowers _) _
    · intro hg
      obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.1 hg
      exact (Commute.zpow_self (c[0, 1, 2] : Perm (Fin 4)) k).eq
  · intro g hg
    rcases cent g hg with rfl | rfl | rfl
    · exact ⟨Or.inl rfl, map_one _⟩
    · exact ⟨Or.inr t012, t012.sign⟩
    · have h : (c[0, 1, 2] ^ 2 : Perm (Fin 4)).IsThreeCycle :=
        card_supportFinset_eq_three_iff.1 (by decide)
      exact ⟨Or.inr h, h.sign⟩
  · intro x hx
    have key : ∀ x : Perm (Fin 5), x.supportFinset.card = 3 →
        ∃ d f : Fin 5, d ≠ f ∧ x d = d ∧ x f = f := by decide +kernel
    exact key x hx.card_supportFinset
  · intro x y hx hy
    have key : ∀ x y : Perm (Fin 5), x.supportFinset.card = 3 → y.supportFinset.card = 3 →
        ∃ g : Perm (Fin 5), sign g = 1 ∧ g * x * g⁻¹ = y := by
      have h0 : ∀ y : Perm (Fin 5), y.supportFinset.card = 3 →
          ∃ g : Perm (Fin 5), sign g = 1 ∧ g * c[0, 1, 2] * g⁻¹ = y := by decide +kernel
      intro x y hx hy
      obtain ⟨a, ha, ea⟩ := h0 x hx
      obtain ⟨b, hb, eb⟩ := h0 y hy
      refine ⟨b * a⁻¹, by rw [map_mul, map_inv, ha, hb]; rfl, ?_⟩
      rw [← ea, ← eb]; group
    obtain ⟨g, hg, hc⟩ := key x y hx.card_supportFinset hy.card_supportFinset
    exact ⟨g, mem_alternatingGroup.2 hg, hc⟩

/-! ## Exercise 8 -/

/-- x.grp.permutations.conjugacy.08.solution -/
theorem solution08 :
    -- lines C, G, E, A, D
    (∀ (α ι : Type*) (a b : ι ≃ α) (next : ι → ι) (τ ρ : Perm α),
      (∀ i, τ (a i) = a (next i)) → (∀ i, ρ (b i) = b (next i)) →
      (∀ i, (a.symm.trans b) (a i) = b i) ∧
      (a.symm.trans b : Perm α) * τ * (a.symm.trans b : Perm α)⁻¹ = ρ) ∧
    -- the displays of lines C and G exist
    (∀ (n : ℕ) (τ ρ : Perm (Fin n)), τ.cycleType = ρ.cycleType → ∃ σ : Perm (Fin n),
      σ * τ * σ⁻¹ = ρ) ∧
    -- line B defines the inverse of the permutation of line E
    (∀ (α ι : Type*) (a b : ι ≃ α),
      (b.symm.trans a : Perm α) = (a.symm.trans b : Perm α)⁻¹) ∧
    (∀ (G : Type*) [Group G] (σ τ ρ : G), σ * τ * σ⁻¹ = ρ →
      σ⁻¹ * ρ * σ = τ ∧ (σ⁻¹ * τ * σ = ρ ↔ σ ^ 2 * τ = τ * σ ^ 2)) ∧
    -- it fails in general (Exercise 1)
    ((c[0, 2] * c[1, 3, 4] : Perm (Fin 5)) * c[2, 1, 4, 3, 0] * (c[0, 2] * c[1, 3, 4])⁻¹
      ≠ (c[0, 2] * c[1, 3, 4])⁻¹ * c[2, 1, 4, 3, 0] * (c[0, 2] * c[1, 3, 4])) ∧
    -- line F is false
    ((c[0, 1] : Perm (Fin 4)).cycleType ≠ (c[0, 1] * c[2, 3] : Perm (Fin 4)).cycleType ∧
      orderOf (c[0, 1] : Perm (Fin 4)) = orderOf (c[0, 1] * c[2, 3] : Perm (Fin 4)) ∧
      (c[0, 1] : Perm (Fin 4)) ∉ Subgroup.zpowers (c[0, 1] * c[2, 3]) ∧
      (c[0, 1] * c[2, 3] : Perm (Fin 4)) ∉ Subgroup.zpowers c[0, 1]) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro α ι a b next τ ρ hτ hρ
    refine ⟨fun i => by simp, ?_⟩
    rw [mul_inv_eq_iff_eq_mul]
    ext x
    obtain ⟨i, rfl⟩ := a.surjective x
    simp [hτ, hρ]
  · intro n τ ρ h
    exact isConj_iff.1 (isConj_iff_cycleType_eq.2 h)
  · intro α ι a b
    rfl
  · intro G _ σ τ ρ h
    subst h
    refine ⟨by group, ?_⟩
    constructor
    · intro h
      calc σ ^ 2 * τ = σ * (σ * τ * σ⁻¹) * σ := by rw [pow_two]; group
        _ = σ * (σ⁻¹ * τ * σ) * σ := by rw [h]
        _ = τ * σ ^ 2 := by rw [pow_two]; group
    · intro h
      calc σ⁻¹ * τ * σ = σ⁻¹ * (τ * σ ^ 2) * σ⁻¹ := by rw [pow_two]; group
        _ = σ⁻¹ * (σ ^ 2 * τ) * σ⁻¹ := by rw [h]
        _ = σ * τ * σ⁻¹ := by rw [pow_two]; group
  · decide
  · have o1 : orderOf (c[0, 1] : Perm (Fin 4)) = 2 := orderOf_eq_prime (by decide) (by decide)
    have o2 : orderOf (c[0, 1] * c[2, 3] : Perm (Fin 4)) = 2 :=
      orderOf_eq_prime (by decide) (by decide)
    refine ⟨?_, o1.trans o2.symm, ?_, ?_⟩
    · intro h
      have := congrArg Multiset.sum h
      rw [sum_cycleType, sum_cycleType] at this
      revert this
      decide
    · rw [(isOfFinOrder_of_finite _).mem_zpowers_iff_mem_range_orderOf, o2]
      decide
    · rw [(isOfFinOrder_of_finite _).mem_zpowers_iff_mem_range_orderOf, o1]
      decide

/-! ## Exercise 9 -/

/-- x.grp.permutations.conjugacy.09.solution -/
theorem solution09 (X : Type*) (α β : Perm X) (h : α * β = β * α) :
    β⁻¹ * α = α * β⁻¹ ∧
    Set.MapsTo ⇑(β⁻¹) {x | α x = x} {x | α x = x} ∧
    Set.BijOn β {x | α x = x} {x | α x = x} ∧
    Set.BijOn β {x | α x = x}ᶜ {x | α x = x}ᶜ ∧
    (∀ (Y : Type) [Finite Y] (f : Y → Y), Function.Injective f → Function.Surjective f) ∧
    Function.Injective (fun n : ℕ => n + 1) ∧ ¬ Function.Surjective (fun n : ℕ => n + 1) := by
  have h' : β⁻¹ * α = α * β⁻¹ := (Commute.inv_right (a := α) (b := β) h).eq.symm
  have maps : ∀ γ : Perm X, α * γ = γ * α → Set.MapsTo γ {x | α x = x} {x | α x = x} := by
    intro γ hγ x (hx : α x = x)
    show α (γ x) = γ x
    have := Perm.congr_fun hγ x
    simpa [Perm.mul_apply, hx] using this
  have m1 := maps β h
  have m2 := maps β⁻¹ h'.symm
  have bij : Set.BijOn β {x | α x = x} {x | α x = x} :=
    ⟨m1, β.injective.injOn, fun y hy => ⟨β⁻¹ y, m2 hy, by simp⟩⟩
  refine ⟨h', m2, bij, ?_, fun Y _ f hf => Finite.surjective_of_injective hf, fun a b hab => Nat.succ.inj hab, fun hs => ?_⟩
  · refine ⟨fun x hx hbx => hx ?_, β.injective.injOn, fun y hy => ⟨β⁻¹ y, fun hb => hy ?_, by simp⟩⟩
    · have := m2 hbx
      simpa using this
    · have := m1 hb
      simpa using this
  · obtain ⟨n, hn⟩ := hs 0
    exact Nat.succ_ne_zero n hn

/-! ## Exercise 10 -/

/-- x.grp.permutations.conjugacy.10.solution -/
theorem solution10 (n : ℕ) (σ : Perm (Fin n)) :
    (∀ a b : Fin n, σ * swap a b * σ⁻¹ = swap (σ a) (σ b)) ∧
    -- (a): a, b = σ a, c = σ b distinct lie in a cycle of length at least 3
    (∀ a : Fin n, σ a ≠ a → σ (σ a) ≠ a → ∃ t : Perm (Fin n), t.IsSwap ∧ σ * t ≠ t * σ) ∧
    -- (b)
    (∀ a b c d : Fin n, a ≠ b → c ≠ d → a ≠ c → a ≠ d → σ a = b → σ b = a → σ c = d → σ d = c →
      ∃ t : Perm (Fin n), t.IsSwap ∧ σ * t ≠ t * σ) ∧
    -- (c)
    (3 ≤ n → σ.IsSwap → ∃ t : Perm (Fin n), t.IsSwap ∧ σ * t ≠ t * σ) ∧
    -- (d)
    (3 ≤ n → Subgroup.center (Perm (Fin n)) = ⊥) ∧
    (swap (0 : Fin 2) 1 ∈ Subgroup.center (Perm (Fin 2)) ∧ swap (0 : Fin 2) 1 ≠ 1) := by
  have rel : ∀ (σ : Perm (Fin n)) (a b : Fin n), σ * swap a b * σ⁻¹ = swap (σ a) (σ b) :=
    fun σ a b => (swap_apply_apply σ a b).symm
  have nc : ∀ (σ : Perm (Fin n)) (a b : Fin n), a ≠ b → (σ a ≠ a ∧ σ a ≠ b) →
      ∃ t : Perm (Fin n), t.IsSwap ∧ σ * t ≠ t * σ := by
    intro σ a b hab h
    refine ⟨swap a b, ⟨a, b, hab, rfl⟩, fun hc => ?_⟩
    have h1 : swap (σ a) (σ b) = swap a b := by
      rw [← rel, hc, mul_inv_cancel_right]
    have h2 : swap a b (σ a) = σ b := by rw [← h1, swap_apply_left]
    rw [swap_apply_of_ne_of_ne h.1 h.2] at h2
    exact hab (σ.injective h2)
  have pa : ∀ (σ : Perm (Fin n)) (a : Fin n), σ a ≠ a → σ (σ a) ≠ a →
      ∃ t : Perm (Fin n), t.IsSwap ∧ σ * t ≠ t * σ := by
    intro σ a h1 h2
    refine ⟨swap a (σ a), ⟨a, σ a, Ne.symm h1, rfl⟩, fun hc => ?_⟩
    have e : swap (σ a) (σ (σ a)) = swap a (σ a) := by
      rw [← rel, hc, mul_inv_cancel_right]
    have e2 : swap a (σ a) (σ a) = σ (σ a) := by rw [← e, swap_apply_left]
    rw [swap_apply_right] at e2
    exact h2 e2.symm
  have pb : ∀ (σ : Perm (Fin n)) (a b c d : Fin n), a ≠ b → c ≠ d → a ≠ c → a ≠ d → σ a = b →
      σ b = a → σ c = d → σ d = c → ∃ t : Perm (Fin n), t.IsSwap ∧ σ * t ≠ t * σ := by
    intro σ a b c d hab _ hac had h1 _ _ h4
    refine nc σ a c hac ⟨by rw [h1]; exact hab.symm, fun h => ?_⟩
    rw [h1] at h
    apply had
    rw [h] at h1
    exact σ.injective (h1.trans h4.symm)
  have pc : ∀ (σ : Perm (Fin n)), 3 ≤ n → σ.IsSwap →
      ∃ t : Perm (Fin n), t.IsSwap ∧ σ * t ≠ t * σ := by
    rintro σ hn ⟨a, b, hab, rfl⟩
    obtain ⟨c, hc⟩ : ∃ c : Fin n, c ∉ ({a, b} : Finset (Fin n)) := by
      by_contra h
      push Not at h
      have h1 : (Finset.univ : Finset (Fin n)) ⊆ {a, b} := fun x _ => h x
      have h2 := (Finset.card_le_card h1).trans Finset.card_le_two
      simp at h2
      omega
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hc
    refine nc _ a c (Ne.symm hc.1) ⟨?_, ?_⟩
    · rw [swap_apply_left]; exact hab.symm
    · rw [swap_apply_left]; exact Ne.symm hc.2
  refine ⟨rel σ, pa σ, pb σ, pc σ, fun hn => ?_, ?_, by decide⟩
  · rw [Subgroup.eq_bot_iff_forall]
    intro g hg
    by_contra h1
    have key : ∃ t : Perm (Fin n), t.IsSwap ∧ g * t ≠ t * g := by
      by_cases h3 : ∃ a, g a ≠ a ∧ g (g a) ≠ a
      · obtain ⟨a, ha, ha'⟩ := h3
        exact pa g a ha ha'
      · push Not at h3
        obtain ⟨a, ha⟩ : ∃ a, g a ≠ a := by
          by_contra h
          push Not at h
          exact h1 (Equiv.ext h)
        by_cases h4 : ∃ c, g c ≠ c ∧ c ≠ a ∧ c ≠ g a
        · obtain ⟨c, hc, hca, hcb⟩ := h4
          exact pb g a (g a) c (g c) ha.symm hc.symm hca.symm
            (fun h => hcb (by rw [h, h3 c hc])) rfl (h3 a ha) rfl (h3 c hc)
        · push Not at h4
          refine pc g hn ⟨a, g a, ha.symm, Equiv.ext fun x => ?_⟩
          by_cases hxa : x = a
          · subst hxa; rw [swap_apply_left]
          by_cases hxb : x = g a
          · rw [hxb, swap_apply_right, h3 a ha]
          rw [swap_apply_of_ne_of_ne hxa hxb]
          by_contra h
          exact hxb (h4 x h hxa)
    obtain ⟨t, -, ht⟩ := key
    exact ht (Subgroup.mem_center_iff.1 hg t).symm
  · rw [Subgroup.mem_center_iff]; decide

end Arche.Lessons.Sol.L3.B36
