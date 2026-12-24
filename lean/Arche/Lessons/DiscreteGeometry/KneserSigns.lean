import Arche.Lessons.DiscreteGeometry.Mesh
import Arche.Lessons.DiscreteGeometry.KneserGraph

namespace Arche.Lessons.DiscreteGeometry.KneserSigns
open Finset KneserGraph

/-- A rule that picks the smallest element of a nonempty set. -/
lemma exists_least {t : ℕ} (ht : 0 < t) : ∃ J : Finset (Fin t) → Fin t, ∀ S : Finset (Fin t),
    S.Nonempty → J S ∈ S ∧ ∀ i ∈ S, J S ≤ i := by
  classical
  exact ⟨fun S => if h : S.Nonempty then S.min' h else ⟨0, ht⟩, fun S h => by
    simp only [h, dite_true]; exact ⟨S.min'_mem h, fun i hi => S.min'_le i hi⟩⟩

variable {n k t : ℕ}

/-- The colours of the sets with `k` elements that are contained in `P`. -/
noncomputable def colours (C : (kneser n k).Coloring (Fin t)) (P : Finset (Fin n)) :
    Finset (Fin t) :=
  open scoped Classical in univ.filter fun c => ∃ A, C A = c ∧ A.1 ⊆ P

lemma mem_colours {C : (kneser n k).Coloring (Fin t)} {P : Finset (Fin n)} {c : Fin t} :
    c ∈ colours C P ↔ ∃ A, C A = c ∧ A.1 ⊆ P := by simp [colours]

/-- No colour occurs both in `P` and in `N` if these are disjoint. -/
lemma colours_disjoint (hk : 1 ≤ k) (C : (kneser n k).Coloring (Fin t)) {P N : Finset (Fin n)}
    (h : Disjoint P N) {c : Fin t} (h1 : c ∈ colours C P) (h2 : c ∈ colours C N) : False := by
  obtain ⟨A, hA, hA'⟩ := mem_colours.1 h1
  obtain ⟨B, hB, hB'⟩ := mem_colours.1 h2
  exact C.valid (adj_of_disjoint hk (h.mono hA' hB')) (hA.trans hB.symm)

/-- Steps 2 and 3: a colouring with `t` colours gives odd labels in `±1, …, ±(2k-2+t)` of the
pairs `(P, N)` of disjoint sets, not both empty, and comparable pairs do not get opposite labels. -/
lemma exists_labels (hk : 1 ≤ k) (hn : 2 * k ≤ n) (C : (kneser n k).Coloring (Fin t)) :
    ∃ lab : Finset (Fin n) → Finset (Fin n) → ℤ,
      (∀ P N, Disjoint P N → (P ∪ N).Nonempty →
        lab P N ≠ 0 ∧ |lab P N| ≤ ((2 * k - 2 + t : ℕ) : ℤ) ∧ lab N P = -lab P N) ∧
      ∀ P N P' N', Disjoint P N → Disjoint P' N' → (P ∪ N).Nonempty → P ⊆ P' → N ⊆ N' →
        lab P N + lab P' N' ≠ 0 := by
  classical
  have ht : 0 < t := by
    obtain ⟨A, -, hA⟩ := exists_subset_card_eq
      (show k ≤ #(univ : Finset (Fin n)) by rw [card_univ, Fintype.card_fin]; omega)
    exact (Nat.zero_le _).trans_lt (C ⟨A, hA⟩).2
  obtain ⟨first, hfirst⟩ := exists_least (t := n) (by omega)
  obtain ⟨least, hleast⟩ := exists_least ht
  let lab : Finset (Fin n) → Finset (Fin n) → ℤ := fun P N =>
    if #(P ∪ N) ≤ 2 * k - 2 then
      (if first (P ∪ N) ∈ P then (#(P ∪ N) : ℤ) else -(#(P ∪ N) : ℤ))
    else (if least (colours C P ∪ colours C N) ∈ colours C P then
        ((2 * k - 2 + (least (colours C P ∪ colours C N) + 1) : ℕ) : ℤ)
      else -((2 * k - 2 + (least (colours C P ∪ colours C N) + 1) : ℕ) : ℤ))
  -- a large pair contains a set with `k` elements on one side
  have big : ∀ P N, Disjoint P N → ¬ #(P ∪ N) ≤ 2 * k - 2 →
      (colours C P ∪ colours C N).Nonempty := by
    intro P N hd h
    rw [card_union_of_disjoint hd] at h
    rcases (by omega : k ≤ #P ∨ k ≤ #N) with h | h
    · obtain ⟨A, hA, hAk⟩ := exists_subset_card_eq h
      exact ⟨C ⟨A, hAk⟩, mem_union_left _ (mem_colours.2 ⟨_, rfl, hA⟩)⟩
    · obtain ⟨A, hA, hAk⟩ := exists_subset_card_eq h
      exact ⟨C ⟨A, hAk⟩, mem_union_right _ (mem_colours.2 ⟨_, rfl, hA⟩)⟩
  have main : ∀ P N, Disjoint P N → (P ∪ N).Nonempty →
      lab P N ≠ 0 ∧ |lab P N| ≤ ((2 * k - 2 + t : ℕ) : ℤ) ∧ lab N P = -lab P N := by
    intro P N hd hne
    have hpos := card_pos.2 hne
    have hf := (hfirst _ hne).1
    have hf' : first (P ∪ N) ∈ N ↔ first (P ∪ N) ∉ P :=
      ⟨fun h h' => disjoint_left.1 hd h' h, fun h => (mem_union.1 hf).resolve_left h⟩
    by_cases hs : #(P ∪ N) ≤ 2 * k - 2
    · refine ⟨?_, ?_, ?_⟩
      · simp only [lab, hs, ite_true]; split_ifs <;> omega
      · simp only [lab, hs, ite_true]
        split_ifs
        · rw [abs_of_nonneg (by omega)]; omega
        · rw [abs_neg, abs_of_nonneg (by omega)]; omega
      · simp only [lab, union_comm N P, hs, ite_true, hf']
        split_ifs <;> simp_all
    · have hl := (hleast _ (big P N hd hs)).1
      have hl' : least (colours C P ∪ colours C N) ∈ colours C N ↔
          least (colours C P ∪ colours C N) ∉ colours C P :=
        ⟨fun h h' => colours_disjoint hk C hd h' h, fun h => (mem_union.1 hl).resolve_left h⟩
      have hlt := (least (colours C P ∪ colours C N)).2
      refine ⟨?_, ?_, ?_⟩
      · simp only [lab, hs, ite_false]; split_ifs <;> omega
      · simp only [lab, hs, ite_false]
        split_ifs
        · rw [abs_of_nonneg (by omega)]; omega
        · rw [abs_neg, abs_of_nonneg (by omega)]; omega
      · simp only [lab, union_comm N P, union_comm (colours C N), hs, ite_false, hl']
        split_ifs <;> simp_all
  refine ⟨lab, main, fun P N P' N' hd hd' hne hP hN hsum => ?_⟩
  have hsub : P ∪ N ⊆ P' ∪ N' := union_subset_union hP hN
  have hpos := card_pos.2 hne
  have hle := card_le_card hsub
  have hne' := hne.mono hsub
  have h0 := (main P N hd hne).1
  by_cases hs : #(P ∪ N) ≤ 2 * k - 2 <;> by_cases hs' : #(P' ∪ N') ≤ 2 * k - 2
  · -- both small: the pairs have the same number of entries, so they are equal
    have hcard : #(P' ∪ N') = #(P ∪ N) := by
      simp only [lab, hs, hs', ite_true] at hsum
      split_ifs at hsum <;> omega
    rw [card_union_of_disjoint hd, card_union_of_disjoint hd'] at hcard
    have h1 := card_le_card hP
    have h2 := card_le_card hN
    have e1 : P = P' := eq_of_subset_of_card_le hP (by omega)
    have e2 : N = N' := eq_of_subset_of_card_le hN (by omega)
    rw [← e1, ← e2] at hsum; omega
  · simp only [lab, hs, hs', ite_true, ite_false] at hsum
    split_ifs at hsum <;> omega
  · omega
  · -- both large: two sets of the same colour, one in `P'` and one in `N'`
    have hl := (hleast _ (big P N hd hs)).1
    have hl' := (hleast _ (big P' N' hd' hs')).1
    have mono : ∀ {A B : Finset (Fin n)}, A ⊆ B → colours C A ⊆ colours C B := fun h c hc => by
      obtain ⟨A, hA, hA'⟩ := mem_colours.1 hc
      exact mem_colours.2 ⟨A, hA, hA'.trans h⟩
    simp only [lab, hs, hs', ite_false] at hsum
    split_ifs at hsum with a b b
    · omega
    · have e : least (colours C P ∪ colours C N) = least (colours C P' ∪ colours C N') :=
        Fin.ext (by omega)
      exact colours_disjoint hk C hd' (mono hP a)
        (e ▸ (mem_union.1 hl').resolve_left b)
    · have e : least (colours C P ∪ colours C N) = least (colours C P' ∪ colours C N') :=
        Fin.ext (by omega)
      exact colours_disjoint hk C hd' b
        (e ▸ mono hN ((mem_union.1 hl).resolve_left a))
    · omega

/-- The sets `x⁺` and `x⁻` of a vector. -/
noncomputable def plus (v : Fin n → ℝ) : Finset (Fin n) := {i | 0 < v i}

noncomputable def minus (v : Fin n → ℝ) : Finset (Fin n) := {i | v i < 0}

/-- For a face of `◇` contained in another one, the sign vectors of the barycentres are
comparable. -/
lemma signs_mono {T T' : Finset (Fin n → ℝ)} (hT : T ⊆ T') (hT' : T' ∈ Tucker.crossPolytope n) :
    plus (Tucker.barycentre T) ⊆ plus (Tucker.barycentre T') ∧
      minus (Tucker.barycentre T) ⊆ minus (Tucker.barycentre T') := by
  obtain ⟨hne, ε, hε, h⟩ := hT'
  have hc' : (0 : ℝ) < (#T' : ℝ)⁻¹ := inv_pos.2 (by exact_mod_cast card_pos.2 hne)
  have hval : ∀ x ∈ T', ∀ i, x i = 0 ∨ x i = ε i := fun x hx i => by
    obtain ⟨j, rfl⟩ := h x hx
    by_cases e : i = j
    · subst e; right; simp
    · left; simp [e]
  have hb : ∀ (T : Finset (Fin n → ℝ)) i,
      Tucker.barycentre T i = (#T : ℝ)⁻¹ * ∑ x ∈ T, x i := fun T i => by
    simp [Tucker.barycentre, Finset.sum_apply]
  have hcT : (0 : ℝ) ≤ (#T : ℝ)⁻¹ := by positivity
  constructor
  · intro i hi
    simp only [plus, mem_filter, mem_univ, true_and, hb] at hi ⊢
    have hs : 0 < ∑ x ∈ T, x i := pos_of_mul_pos_right hi hcT
    obtain ⟨x, hx, hxi⟩ : ∃ x ∈ T, 0 < x i := by
      by_contra hno
      push Not at hno
      exact absurd (sum_nonpos hno) (not_le.2 hs)
    have hεi : 0 < ε i := by rcases hval x (hT hx) i with e | e <;> linarith
    refine mul_pos hc' (sum_pos' (fun y hy => ?_) ⟨x, hT hx, hxi⟩)
    rcases hval y hy i with e | e <;> linarith
  · intro i hi
    simp only [minus, mem_filter, mem_univ, true_and, hb] at hi ⊢
    have hs : ∑ x ∈ T, x i < 0 := neg_of_mul_neg_right hi hcT
    obtain ⟨x, hx, hxi⟩ : ∃ x ∈ T, x i < 0 := by
      by_contra hno
      push Not at hno
      exact absurd (sum_nonneg hno) (not_le.2 hs)
    have hεi : ε i < 0 := by rcases hval x (hT hx) i with e | e <;> linarith
    refine mul_neg_of_pos_of_neg hc' (sum_neg' (fun y hy => ?_) ⟨x, hT hx, hxi⟩)
    rcases hval y hy i with e | e <;> linarith

/-- The vertices of an edge of the first subdivision have comparable sign vectors. -/
lemma edge_comparable {v w : Fin n → ℝ} (h : {v, w} ∈ Tucker.division n 1) :
    (plus v ⊆ plus w ∧ minus v ⊆ minus w) ∨ (plus w ⊆ plus v ∧ minus w ⊆ minus v) := by
  obtain ⟨c, -, hK, hc, e⟩ := h
  obtain ⟨T, hT, rfl⟩ := mem_image.1 (e ▸ mem_insert_self v {w} : v ∈ c.image Tucker.barycentre)
  obtain ⟨T', hT', rfl⟩ := mem_image.1
    (e ▸ mem_insert_of_mem (mem_singleton_self w) : w ∈ c.image Tucker.barycentre)
  rcases hc T hT T' hT' with h | h
  · exact Or.inl (signs_mono h (hK T' hT'))
  · exact Or.inr (signs_mono h (hK T hT))

lemma signs_disjoint (v : Fin n → ℝ) : Disjoint (plus v) (minus v) := by
  rw [disjoint_left]
  intro i h h'
  exact lt_asymm (mem_filter.1 h).2 (mem_filter.1 h').2

lemma signs_nonempty {v : Fin n → ℝ} {s : Finset (Fin n → ℝ)} (hs : s ∈ Tucker.division n 1)
    (hv : v ∈ s) : (plus v ∪ minus v).Nonempty := by
  by_contra h
  have h0 : ∀ i, v i = 0 := fun i => by
    by_contra hi
    refine h ⟨i, ?_⟩
    rcases lt_or_gt_of_ne hi with hi | hi
    · exact mem_union_right _ (mem_filter.2 ⟨mem_univ i, hi⟩)
    · exact mem_union_left _ (mem_filter.2 ⟨mem_univ i, hi⟩)
  have := Mesh.vertex_mem hs hv
  simp [h0] at this

/-- Step 4: every colouring has at least `n - 2k + 2` colours, by Tucker's lemma for the first
barycentric subdivision. -/
lemma le_colours (hk : 1 ≤ k) (hn : 2 * k ≤ n) (C : (kneser n k).Coloring (Fin t)) :
    n - 2 * k + 2 ≤ t := by
  obtain ⟨lab, h1, h2⟩ := exists_labels hk hn C
  have hneg : ∀ v : Fin n → ℝ, plus (-v) = minus v ∧ minus (-v) = plus v := fun v => by
    constructor <;> ext i <;> simp [plus, minus]
  have := Tucker.tucker n 1 (2 * k - 2 + t) (by omega) (fun v => lab (plus v) (minus v))
    (fun v hv => by
      have := h1 _ _ (signs_disjoint v) (signs_nonempty hv (mem_singleton_self v))
      exact ⟨this.1, this.2.1⟩)
    (fun v hv => by
      simp only [(hneg v).1, (hneg v).2]
      exact (h1 _ _ (signs_disjoint v) (signs_nonempty hv (mem_singleton_self v))).2.2)
    (fun v w _ hvw => by
      rcases edge_comparable hvw with h | h
      · exact h2 _ _ _ _ (signs_disjoint v) (signs_disjoint w)
          (signs_nonempty hvw (by simp)) h.1 h.2
      · rw [add_comm]
        exact h2 _ _ _ _ (signs_disjoint w) (signs_disjoint v)
          (signs_nonempty hvw (by simp)) h.1 h.2)
  omega

/-- `geo.discrete.kneser.proof-by-signs`. For `k ≥ 1` and `n ≥ 2k` the chromatic number of the
Kneser graph is `n - 2k + 2`. -/
theorem kneser_signs (n k : ℕ) (hk : 1 ≤ k) (hn : 2 * k ≤ n) :
    (kneser n k).chromaticNumber = (n - 2 * k + 2 : ℕ) := by
  refine le_antisymm (SimpleGraph.chromaticNumber_le_iff_colorable.2 (colorable n k hk hn)) ?_
  refine SimpleGraph.le_chromaticNumber_iff_colorable.2 fun t ht => ?_
  obtain ⟨C⟩ := ht
  exact_mod_cast le_colours hk hn C

end Arche.Lessons.DiscreteGeometry.KneserSigns
