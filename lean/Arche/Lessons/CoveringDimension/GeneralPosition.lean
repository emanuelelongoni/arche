import Mathlib.Analysis.Normed.Affine.AddTorsorBases
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
import Mathlib.Topology.Algebra.Module.FiniteDimension
import Mathlib.Topology.Baire.CompleteMetrizable
import Mathlib.Topology.Baire.Lemmas
import Mathlib.Analysis.Convex.StdSimplex
import Mathlib.Tactic

/-!
# Points in general position

Step 2 of `top.dimension.embedding.proof`: in a space of dimension `2n + 1` points can be chosen in
given open sets so that disjoint simplices with at most `n + 1` corners do not meet, and do not
meet a given affine subspace of dimension `n`.
-/

namespace Arche.Lessons.CoveringDimension.GeneralPosition
open Set Module

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {r : ℕ}

/-- The set of all `∑ i ∈ I, c i • p i` with `c i ≥ 0` and sum `1`; the coefficients outside `I`
are `0`. -/
def K (p : Fin r → F) (I : Finset (Fin r)) : Set F :=
  {y | ∃ c : Fin r → ℝ, (∀ i, 0 ≤ c i) ∧ ∑ i, c i = 1 ∧ (∀ i ∉ I, c i = 0) ∧ ∑ i, c i • p i = y}

set_option linter.deprecated false in
lemma isCompact_K (p : Fin r → F) (I : Finset (Fin r)) : IsCompact (K p I) := by
  have h : IsCompact (stdSimplex ℝ (Fin r) ∩ ⋂ i ∈ (Iᶜ : Finset (Fin r)), {c | c i = 0}) :=
    (isCompact_stdSimplex ℝ (Fin r)).inter_right <| isClosed_biInter fun i _ =>
      isClosed_eq (continuous_apply i) continuous_const
  convert h.image (f := fun c : Fin r → ℝ => ∑ i, c i • p i) (by fun_prop) using 1
  ext y
  constructor
  · rintro ⟨c, h0, h1, h2, rfl⟩
    exact ⟨c, ⟨⟨h0, h1⟩, by simpa using h2⟩, rfl⟩
  · rintro ⟨c, ⟨⟨h0, h1⟩, h2⟩, rfl⟩
    exact ⟨c, h0, h1, by simpa using h2, rfl⟩

/-- Adding `s` points raises the dimension by at most `s`. -/
lemma dim_le [FiniteDimensional ℝ F] (A : AffineSubspace ℝ F) (p : Fin r → F)
    (S : Finset (Fin r)) :
    finrank ℝ (affineSpan ℝ ((A : Set F) ∪ p '' S)).direction ≤ finrank ℝ A.direction + S.card := by
  induction S using Finset.induction_on with
  | empty => rw [Finset.coe_empty, image_empty, union_empty, AffineSubspace.affineSpan_coe]; simp
  | insert a S ha ih =>
    have e : (A : Set F) ∪ p '' (insert a S : Finset (Fin r)) =
        insert (p a) ((A : Set F) ∪ p '' S) := by
      rw [Finset.coe_insert, image_insert_eq, union_insert]
    rw [e, ← affineSpan_insert_affineSpan, direction_affineSpan, Finset.card_insert_of_notMem ha]
    exact (finrank_vectorSpan_insert_le _ _).trans (by omega)

/-- Finitely many affine subspaces of smaller dimension do not cover a nonempty open set. -/
lemma exists_avoid [FiniteDimensional ℝ F] {𝒜 : Set (AffineSubspace ℝ F)} (hf : 𝒜.Finite)
    (hd : ∀ A ∈ 𝒜, finrank ℝ A.direction < finrank ℝ F) {B : Set F} (hB : IsOpen B)
    (hne : B.Nonempty) : ∃ x ∈ B, ∀ A ∈ 𝒜, x ∉ A := by
  have hc := FiniteDimensional.completeSpace ℝ F
  have dense : Dense (⋂ A ∈ 𝒜, (A : Set F)ᶜ) := by
    refine dense_biInter_of_isOpen (fun A _ =>
      (AffineSubspace.isClosed_of_finiteDimensional A).isOpen_compl) hf.countable fun A hA => ?_
    rw [← interior_eq_empty_iff_dense_compl]
    by_contra h
    have top := isOpen_interior.affineSpan_eq_top (ne_empty_iff_nonempty.mp h)
    have : A = ⊤ := top_le_iff.mp (top ▸ affineSpan_le.mpr interior_subset)
    have hlt := hd A hA
    rw [this, AffineSubspace.direction_top, finrank_top] at hlt
    exact hlt.false
  obtain ⟨x, hx, hxB⟩ := dense.exists_mem_open hB hne
  exact ⟨x, hxB, fun A hA => by simpa using mem_iInter₂.mp hx A hA⟩

/-- In a relation with sum of coefficients `0`, a point with a coefficient that is not `0` is an
affine combination of the other points. -/
lemma mem_span_of_relation {ι : Type*} (W : Finset ι) (q : ι → F) (c : ι → ℝ)
    (h0 : ∑ i ∈ W, c i = 0) (h1 : ∑ i ∈ W, c i • q i = 0) {l : ι} (hl : l ∈ W) (hc : c l ≠ 0) :
    q l ∈ affineSpan ℝ (q '' {i | i ∈ W ∧ i ≠ l ∧ c i ≠ 0}) := by
  classical
  let w : ι → ℝ := fun i => -(c i / c l)
  have sum : ∑ i ∈ W.erase l, w i = 1 := by
    have := Finset.add_sum_erase W c hl
    rw [h0] at this
    simp only [w, Finset.sum_neg_distrib, ← Finset.sum_div]
    field_simp
    linarith
  have eq : ∑ i ∈ W.erase l, w i • q i = q l := by
    have := Finset.add_sum_erase W (fun i => c i • q i) hl
    rw [h1] at this
    have h2 : ∑ i ∈ W.erase l, w i • q i = -((c l)⁻¹ • ∑ i ∈ W.erase l, c i • q i) := by
      rw [Finset.smul_sum, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [w, smul_smul, neg_smul, div_eq_inv_mul]
    rw [h2, eq_neg_of_add_eq_zero_right this, smul_neg, neg_neg, inv_smul_smul₀ hc]
  rw [← eq, ← Finset.affineCombination_eq_linear_combination _ _ _ sum]
  refine affineCombination_mem_affineSpan_image sum (fun i hi hn => ?_) q
  have : c i = 0 := by
    by_contra h
    exact hn ⟨Finset.mem_of_mem_erase hi, Finset.ne_of_mem_erase hi, h⟩
  simp [w, this]

/-- The condition on the point `p i` when the points are chosen one after the other. -/
def Good (n : ℕ) (L : AffineSubspace ℝ F) (p : Fin r → F) (i : Fin r) : Prop :=
  ∀ S : Finset (Fin r), (∀ j ∈ S, j < i) →
    (S.card ≤ 2 * n + 1 → p i ∉ affineSpan ℝ (p '' S)) ∧
    (S.card ≤ n → p i ∉ affineSpan ℝ ((L : Set F) ∪ p '' S))

/-- The choice of the points, one after the other. -/
lemma exists_good [FiniteDimensional ℝ F] {n : ℕ} (hF : finrank ℝ F = 2 * n + 1)
    (L : AffineSubspace ℝ F) (hL : finrank ℝ L.direction = n) (B : Fin r → Set F)
    (hB : ∀ i, IsOpen (B i)) (hne : ∀ i, (B i).Nonempty) :
    ∃ p : Fin r → F, (∀ i, p i ∈ B i) ∧ ∀ i, Good n L p i := by
  suffices h : ∀ m ≤ r, ∃ p : Fin r → F, (∀ i, p i ∈ B i) ∧ ∀ i : Fin r, i.val < m → Good n L p i by
    obtain ⟨p, h1, h2⟩ := h r le_rfl
    exact ⟨p, h1, fun i => h2 i i.isLt⟩
  intro m
  induction m with
  | zero => intro _; choose p hp using hne; exact ⟨p, hp, fun i hi => by omega⟩
  | succ m ih =>
    intro hm
    obtain ⟨p, hp, hg⟩ := ih (by omega)
    let a : Fin r := ⟨m, hm⟩
    let 𝒜 : Set (AffineSubspace ℝ F) :=
      ((fun S : Finset (Fin r) => affineSpan ℝ (p '' S)) '' {S | S.card ≤ 2 * n + 1}) ∪
      ((fun S : Finset (Fin r) => affineSpan ℝ ((L : Set F) ∪ p '' S)) '' {S | S.card ≤ n})
    obtain ⟨x, hxB, hx⟩ := exists_avoid (𝒜 := 𝒜)
      ((toFinite _).image _ |>.union ((toFinite _).image _)) (by
        rintro A (⟨S, hS, rfl⟩ | ⟨S, hS, rfl⟩)
        · rcases S.eq_empty_or_nonempty with rfl | ⟨b, hb⟩
          · show finrank ℝ (affineSpan ℝ (p '' (∅ : Finset (Fin r)))).direction < _
            rw [Finset.coe_empty, image_empty, AffineSubspace.span_empty,
              AffineSubspace.direction_bot, finrank_bot, hF]
            omega
          have e : p '' S = ((affineSpan ℝ {p b} : AffineSubspace ℝ F) : Set F) ∪
              p '' (S.erase b : Finset (Fin r)) := by
            rw [AffineSubspace.affineSpan_singleton, AffineSubspace.coe_singleton, ← image_singleton, ← image_union]
            congr 1
            ext i
            by_cases h : i = b <;> simp [h, hb]
          have := dim_le (affineSpan ℝ {p b}) p (S.erase b)
          rw [← e, direction_affineSpan ℝ {p b}, vectorSpan_singleton, finrank_bot,
            Finset.card_erase_of_mem hb] at this
          have hS : S.card ≤ 2 * n + 1 := hS
          show finrank ℝ (affineSpan ℝ (p '' S)).direction < _
          omega
        · have := dim_le L p S
          have hS : S.card ≤ n := hS
          show finrank ℝ (affineSpan ℝ ((L : Set F) ∪ p '' S)).direction < _
          omega) (hB a) (hne a)
    have same (i : Fin r) (hi : i ≤ a) (S : Finset (Fin r)) (hS : ∀ j ∈ S, j < i) :
        Function.update p a x '' S = p '' S :=
      image_congr fun j hj => Function.update_of_ne (((hS j hj).trans_le hi).ne) _ _
    refine ⟨Function.update p a x, fun i => ?_, fun i hi S hS => ?_⟩
    · by_cases h : i = a
      · subst h; simpa using hxB
      · simpa [h] using hp i
    · rcases Nat.lt_succ_iff_lt_or_eq.mp hi with h | h
      · have ha : i < a := h
        rw [same i ha.le S hS, Function.update_of_ne ha.ne]
        exact hg i h S hS
      · obtain rfl : i = a := Fin.ext h
        rw [same a le_rfl S hS, Function.update_self]
        exact ⟨fun h => hx _ (.inl ⟨S, h, rfl⟩), fun h => hx _ (.inr ⟨S, h, rfl⟩)⟩

/-- top.dimension.embedding.proof, step 2. -/
theorem general_position [FiniteDimensional ℝ F] {n : ℕ} (hF : finrank ℝ F = 2 * n + 1)
    (L : AffineSubspace ℝ F) (hL : finrank ℝ L.direction = n) (B : Fin r → Set F)
    (hB : ∀ i, IsOpen (B i)) (hne : ∀ i, (B i).Nonempty) :
    ∃ p : Fin r → F, (∀ i, p i ∈ B i) ∧
      (∀ I J : Finset (Fin r), Disjoint I J → I.card ≤ n + 1 → J.card ≤ n + 1 →
        Disjoint (K p I) (K p J)) ∧
      ∀ I : Finset (Fin r), I.card ≤ n + 1 → Disjoint (K p I) (L : Set F) := by
  classical
  obtain ⟨p, hp, good⟩ := exists_good hF L hL B hB hne
  refine ⟨p, hp, fun I J hd hI hJ => disjoint_left.mpr ?_, fun I hI => disjoint_left.mpr ?_⟩
  · rintro _ ⟨c, c0, c1, c2, rfl⟩ ⟨e, e0, e1, e2, he⟩
    -- the last point with a coefficient that is not zero
    let T := Finset.univ.filter fun i => c i - e i ≠ 0
    have sub : T ⊆ I ∪ J := fun i hi => by
      by_contra h
      rw [Finset.mem_union, not_or] at h
      simp [T, c2 i h.1, e2 i h.2] at hi
    have ne : T.Nonempty := by
      by_contra h
      have all (i : Fin r) : c i = 0 := by
        have h1 : c i - e i = 0 := by
          by_contra h2
          exact h ⟨i, by simp [T, h2]⟩
        by_cases hi : i ∈ I
        · rw [e2 i (Finset.disjoint_left.mp hd hi)] at h1; linarith
        · exact c2 i hi
      simp [all] at c1
    have hl := T.max'_mem ne
    set l := T.max' ne
    have mem := mem_span_of_relation Finset.univ p (fun i => c i - e i)
      (by rw [Finset.sum_sub_distrib, c1, e1, sub_self])
      (by simp only [sub_smul]; rw [Finset.sum_sub_distrib, he, sub_self])
      (Finset.mem_univ l) (by simpa [T] using hl)
    refine (good l (T.erase l) fun j hj => ?_).1 ?_ ?_
    · exact lt_of_le_of_ne (T.le_max' j (Finset.mem_of_mem_erase hj)) (Finset.ne_of_mem_erase hj)
    · have h1 := Finset.card_le_card sub
      have h2 := Finset.card_union_le I J
      rw [Finset.card_erase_of_mem hl]
      omega
    · convert mem using 3
      ext i; simp [T, and_comm]
  · rintro _ ⟨c, c0, c1, c2, rfl⟩ hy
    let T := Finset.univ.filter fun i => c i ≠ 0
    have sub : T ⊆ I := fun i hi => by
      by_contra h
      simp [T, c2 i h] at hi
    have ne : T.Nonempty := by
      by_contra h
      have all (i : Fin r) : c i = 0 := by
        by_contra h2
        exact h ⟨i, by simp [T, h2]⟩
      simp [all] at c1
    have hl := T.max'_mem ne
    set l := T.max' ne
    let q : Option (Fin r) → F := fun o => o.elim (∑ i, c i • p i) p
    have mem := mem_span_of_relation Finset.univ q (fun o => o.elim (-1) c)
      (by simp [Fintype.sum_option, c1]) (by simp [Fintype.sum_option, q])
      (Finset.mem_univ (some l)) (by simpa [T] using hl)
    refine (good l (T.erase l) fun j hj => ?_).2 ?_ (affineSpan_mono ℝ ?_ mem)
    · exact lt_of_le_of_ne (T.le_max' j (Finset.mem_of_mem_erase hj)) (Finset.ne_of_mem_erase hj)
    · have h1 := Finset.card_le_card sub
      rw [Finset.card_erase_of_mem hl]
      omega
    · rintro _ ⟨o, ⟨_, h1, h2⟩, rfl⟩
      cases o with
      | none => exact .inl hy
      | some i => exact .inr ⟨i, by
        have h2 : c i ≠ 0 := h2
        have h1 : i ≠ l := fun h => h1 (by rw [h])
        simp [T, h1, h2], rfl⟩

end Arche.Lessons.CoveringDimension.GeneralPosition
