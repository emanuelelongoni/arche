import Arche.Lessons.ManifoldForms.CellStep
import Arche.Lessons.ManifoldForms.AddCell
import Arche.Lessons.Singular.Cellular

/-! `top.morse.handle.proof`: Steps 5 and 6, and the certificate for the parts (a) to (d). -/

set_option linter.unusedSectionVars false
noncomputable section
open Set Filter Function IsManifold
open scoped Manifold ContDiff Topology ContinuousMap
namespace Arche.Lessons.ManifoldForms.Handle
open Arche.Lessons.Cells.Complex Arche.Lessons.Cells.Reattach
open Descend Join Index CellStep AddCell
open Lower (V)

section top
variable {M : Type} [TopologicalSpace M]

/-- A deformation retract is homotopy equivalent to the space. -/
lemma Retract.equiv {A B : Set M} (h : Retract A B) : Nonempty (B ≃ₕ A) := by
  obtain ⟨s, h, h1, h2, h3, h4, h5⟩ := h
  have c1 : Continuous fun p : B => h 1 p.1 :=
    h1.comp_continuous (f := fun p : B => ((1 : ℝ), p.1)) (by fun_prop) fun p => ⟨by simp, p.2⟩
  have c2 : Continuous fun q : unitInterval × B => h q.1.1 q.2.1 :=
    h1.comp_continuous (f := fun q : unitInterval × B => (q.1.1, q.2.1)) (by fun_prop) fun q => ⟨q.1.2, q.2.2⟩
  let r : C(B, A) := ⟨fun p => ⟨h 1 p.1, h4 _ p.2⟩, c1.subtype_mk _⟩
  let i : C(A, B) := ⟨inclusion s, continuous_inclusion s⟩
  have e : r.comp i = .id _ := by
    ext p; exact h5 1 (by simp) _ p.2
  refine ⟨⟨r, i, ⟨ContinuousMap.Homotopy.symm ?_⟩, by rw [e]⟩⟩
  exact
    { toFun := fun q => ⟨h q.1.1 q.2.1, h2 _ q.1.2 _ q.2.2⟩
      continuous_toFun := c2.subtype_mk _
      map_zero_left := fun p => Subtype.ext (h3 _ p.2)
      map_one_left := fun p => rfl }

variable [T2Space M]

lemma compactD (k : ℕ) : CompactSpace (D k) := isCompact_iff_compactSpace.1 (isCompact_closedBall _ _)

/-- A subspace `A ∪ e` with an attached cell is the space `A ∪_φ e^k`. -/
lemma one {A e : Set M} (hA : IsClosed A) {k : ℕ} {Φ : C(D k, M)} (hc : IsCell A e Φ) (hd : Disjoint e A)
    {N : ℕ → ℕ} (h : Good A N) : Good (A ∪ e : Set M) fun n => N n + if n = k then 1 else 0 := by
  have := compactD k
  let φ : C(S k, A) := ⟨fun z => ⟨Φ z.1, hc.border z.1 z.2⟩, by fun_prop⟩
  have inn : ∀ z : D k, ‖z.1‖ < 1 → Φ z ∈ e := fun z hz => hc.image ▸ ⟨z, hz, rfl⟩
  have mem : ∀ z, Φ z ∈ A ∪ e := fun z => (D_le z).lt_or_eq.elim (fun hz => Or.inr (inn z hz))
    fun hz => Or.inl (hc.border z hz)
  obtain ⟨F, F1, F2⟩ := glue_map (φ := φ) (⟨inclusion subset_union_left, continuous_inclusion _⟩ : C(A, (A ∪ e : Set M)))
    ⟨fun z => ⟨Φ z, mem z⟩, by fun_prop⟩ fun z => rfl
  have G1 (y) : (F (base φ y)).1 = y.1 := by rw [F1]; rfl
  have G2 (z) : (F (disc φ z)).1 = Φ z := by rw [F2]; rfl
  have rep : ∀ x : Att φ, (∃ y, x = base φ y) ∨ ∃ z : D k, ‖z.1‖ < 1 ∧ x = disc φ z := by
    intro x
    induction x using Quot.ind with
    | mk a =>
      rcases a with y | z
      · exact Or.inl ⟨y, rfl⟩
      · rcases (D_le z).lt_or_eq with hz | hz
        · exact Or.inr ⟨z, hz, rfl⟩
        · exact Or.inl ⟨φ ⟨z, hz⟩, glued ⟨z, hz⟩⟩
  have inj : Injective F := by
    intro x x' hx
    have hx := congrArg Subtype.val hx
    rcases rep x with ⟨y, rfl⟩ | ⟨z, hz, rfl⟩ <;> rcases rep x' with ⟨y', rfl⟩ | ⟨z', hz', rfl⟩
    · rw [G1, G1] at hx; rw [Subtype.ext hx]
    · rw [G1, G2] at hx; exact absurd (hx ▸ y.2) (Set.disjoint_left.1 hd (inn z' hz'))
    · rw [G1, G2] at hx; exact absurd (hx ▸ y'.2) (Set.disjoint_left.1 hd (inn z hz))
    · rw [G2, G2] at hx; rw [hc.inj hz hz' hx]
  have sur : Surjective F := by
    rintro ⟨x, hx | hx⟩
    · exact ⟨base φ ⟨x, hx⟩, Subtype.ext (G1 _)⟩
    · have := hx
      rw [← hc.image] at this
      obtain ⟨z, -, rfl⟩ := this
      exact ⟨disc φ z, Subtype.ext (G2 _)⟩
  have clo : IsClosedMap F := by
    intro T hT
    have h1 : IsClosed (Subtype.val '' (base φ ⁻¹' T) : Set M) :=
      hA.isClosedEmbedding_subtypeVal.isClosedMap _ (hT.preimage (base φ).continuous)
    have h2 : IsClosed (Φ '' (disc φ ⁻¹' T)) :=
      ((hT.preimage (disc φ).continuous).isCompact.image Φ.continuous).isClosed
    convert (h1.union h2).preimage (continuous_subtypeVal (p := fun x => x ∈ A ∪ e)) using 1
    ext x
    constructor
    · rintro ⟨t, ht, rfl⟩
      rcases rep t with ⟨y, rfl⟩ | ⟨z, -, rfl⟩
      · exact Or.inl ⟨y, ht, (G1 y).symm⟩
      · exact Or.inr ⟨z, ht, (G2 z).symm⟩
    · rintro (⟨y, hy, h⟩ | ⟨z, hz, h⟩)
      · exact ⟨_, hy, Subtype.ext ((G1 y).trans h)⟩
      · exact ⟨_, hz, Subtype.ext ((G2 z).trans h)⟩
  have H : IsHomeomorph F := isHomeomorph_iff_continuous_isClosedMap_bijective.2 ⟨F.continuous, clo, inj, sur⟩
  exact (h.attach φ).equiv H.homeomorph.symm.toHomotopyEquiv

/-- One cell after the other. -/
lemma many {J : Type} {A : Set M} (hA : IsClosed A) {k : J → ℕ} {e : J → Set M} {Φ : ∀ j, C(D (k j), M)}
    (hc : ∀ j, IsCell A (e j) (Φ j)) (hd : ∀ j, Disjoint (e j) A) (hdd : ∀ i j, i ≠ j → Disjoint (e i) (e j))
    {N : ℕ → ℕ} (h : Good A N) (s : Finset J) :
    IsClosed (A ∪ ⋃ j ∈ s, e j) ∧ Good (A ∪ ⋃ j ∈ s, e j : Set M) fun n => N n + ∑ j ∈ s, if n = k j then 1 else 0 := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    have eq : (A ∪ ⋃ j ∈ (∅ : Finset J), e j) = A := by simp
    rw [eq]
    exact ⟨hA, by simpa using h⟩
  | insert i s hi ih =>
    have := compactD (k i)
    have eq : (A ∪ ⋃ j ∈ insert i s, e j) = (A ∪ ⋃ j ∈ s, e j) ∪ e i := by
      rw [Finset.set_biUnion_insert, union_comm (e i), union_assoc]
    have hc' : IsCell (A ∪ ⋃ j ∈ s, e j) (e i) (Φ i) := ⟨(hc i).image, (hc i).inj, fun z hz => Or.inl ((hc i).border z hz)⟩
    have hd' : Disjoint (e i) (A ∪ ⋃ j ∈ s, e j) := by
      refine disjoint_union_right.2 ⟨hd i, ?_⟩
      simp only [disjoint_iUnion_right]
      exact fun j hj => hdd i j fun h => hi (h ▸ hj)
    refine ⟨?_, ?_⟩
    · have : (A ∪ ⋃ j ∈ insert i s, e j) = (A ∪ ⋃ j ∈ s, e j) ∪ range (Φ i) := by
        rw [eq]
        ext x
        constructor
        · rintro (h | h)
          · exact Or.inl h
          · rw [← (hc i).image] at h
            obtain ⟨z, -, rfl⟩ := h; exact Or.inr ⟨z, rfl⟩
        · rintro (h | ⟨z, rfl⟩)
          · exact Or.inl h
          · rcases (D_le z).lt_or_eq with hz | hz
            · exact Or.inr ((hc i).image ▸ ⟨z, hz, rfl⟩)
            · exact Or.inl (Or.inl ((hc i).border z hz))
      rw [this]
      exact ih.1.union (isCompact_range (Φ i).continuous).isClosed
    · rw [eq]
      convert one ih.1 hc' hd' ih.2 using 2 with n
      rw [Finset.sum_insert hi]; ring

end top

variable {m : ℕ} {M : Type} [TopologicalSpace M] [ChartedSpace (V m) M] [IsManifold (𝓡 m) ∞ M]
  [IsManifold (𝓡 m) 1 M] [T2Space M] [SecondCountableTopology M]

/-- Step 5, the induction over the critical values. `Z` is the set of the critical points. -/
lemma levels [CompactSpace M] {f : M → ℝ} (hf : ContMDiff (𝓡 m) 𝓘(ℝ) ∞ f) {k : M → ℕ}
    (hn : ∀ p, Crit (𝓡 m) f p → Nondeg (m := m) f p (k p)) (Z : Finset M) (hZ : ∀ p, p ∈ Z ↔ Crit (𝓡 m) f p)
    (s : ℕ) : ∀ a : ℝ, (Z.filter fun p => f p ≤ a).card = s → (∀ p ∈ Z, f p ≠ a) →
      Good {p | f p ≤ a} fun n => ∑ p ∈ Z.filter (fun p => f p ≤ a), if n = k p then 1 else 0 := by
  classical
  have cpt : ∀ a b, IsCompact (f ⁻¹' Icc a b) := fun a b => (isClosed_Icc.preimage hf.continuous).isCompact
  induction s using Nat.strong_induction_on with
  | _ s ih =>
  intro a ha hr
  rcases (Z.filter fun p => f p ≤ a).eq_empty_or_nonempty with he | he
  · -- below the first critical value the set is empty
    have none : ∀ p, Crit (𝓡 m) f p → ¬ f p ≤ a := fun p hp h => by
      have : p ∈ Z.filter fun p => f p ≤ a := Finset.mem_filter.2 ⟨(hZ p).2 hp, h⟩
      rw [he] at this; simp at this
    obtain ⟨b, hb⟩ := (isCompact_range hf.continuous).bddBelow
    have hb' : ∀ p, b ≤ f p := fun p => hb ⟨p, rfl⟩
    obtain ⟨-, h, -, -, -, h4, -⟩ := descend hf (min_le_right (b - 1) a) (cpt _ _) fun p hp hq => none p hq hp.2
    have : IsEmpty {p | f p ≤ a} := ⟨fun p => by
      have h5 : f (h 1 p.1) ≤ min (b - 1) a := h4 p.1 p.2
      linarith [hb' (h 1 p.1), min_le_left (b - 1) a]⟩
    rw [he]
    simp only [Finset.sum_empty]
    exact good_empty (X := {p | f p ≤ a})
  · obtain ⟨p₀, hp₀, hmax⟩ := Finset.exists_max_image _ f he
    obtain ⟨z0, l0⟩ := Finset.mem_filter.1 hp₀
    set c := f p₀ with hc
    have ca : c < a := lt_of_le_of_ne l0 (hr _ z0)
    have top : ∀ p ∈ Z, f p ≤ a → f p ≤ c := fun p hp h => hmax p (Finset.mem_filter.2 ⟨hp, h⟩)
    have near : ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < ε ∧ c + ε < a ∧ ∀ p ∈ Z, f p < c → f p < c - ε := by
      have h1 : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ p ∈ Z, f p < c → f p < c - ε := by
        refine (Finset.eventually_all Z).2 fun p _ => ?_
        by_cases h : f p < c
        · filter_upwards [Ioo_mem_nhdsGT (sub_pos.2 h)] with ε hε _
          linarith [hε.2]
        · exact Eventually.of_forall fun _ h' => absurd h' h
      filter_upwards [h1, Ioo_mem_nhdsGT (sub_pos.2 ca)] with ε h1 h2
      exact ⟨h2.1, by linarith [h2.2], h1⟩
    obtain ⟨ε₀, e0, e1, e2⟩ := near.exists
    let J : Type := {p // p ∈ Z.filter fun p => f p = c}
    have hJ (j : J) : j.1 ∈ Z ∧ f j.1 = c := Finset.mem_filter.1 j.2
    have := pass hf e0 (cpt _ _) (J := J) (p := fun j => j.1) Subtype.val_injective (k := fun j => k j.1)
      (fun j => (hJ j).2) (fun j => hn _ ((hZ _).1 (hJ j).1)) fun q hq h => by
        have h1 := (hZ q).2 h
        have h2 : f q ≤ c := top q h1 (hq.2.trans e1.le)
        have h3 : ¬ f q < c := fun h4 => absurd (e2 q h1 h4) (not_lt.2 hq.1)
        exact ⟨⟨q, Finset.mem_filter.2 ⟨h1, le_antisymm h2 (not_lt.1 h3)⟩⟩, rfl⟩
    obtain ⟨ε, ⟨e, Φ, c1, c2, c3, -, c5⟩, d0, d1, d2⟩ := (this.and near).exists
    have low : ∀ p ∈ Z, f p ≤ c - ε ↔ f p ≤ a ∧ f p ≠ c := fun p hp => by
      constructor
      · intro h; exact ⟨by linarith, fun h' => by linarith⟩
      · rintro ⟨h1, h2⟩; exact (d2 p hp (lt_of_le_of_ne (top p hp h1) h2)).le
    have reg : ∀ p ∈ Z, f p ≠ c - ε := fun p hp h => by
      have := d2 p hp (by linarith); linarith
    have less : (Z.filter fun p => f p ≤ c - ε).card < s := by
      rw [← ha]
      refine Finset.card_lt_card (Finset.ssubset_iff_of_subset (fun p hp => ?_) |>.2 ⟨p₀, hp₀, fun h => ?_⟩)
      · obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hp
        exact Finset.mem_filter.2 ⟨h1, ((low p h1).1 h2).1⟩
      · have := (Finset.mem_filter.1 h).2; linarith
    have g1 := ih _ less _ rfl reg
    have g2 := (many (isClosed_le hf.continuous continuous_const) c1
      (fun j => Set.disjoint_left.2 fun x hx => (c2 j hx).2) c3 g1 Finset.univ).2
    have eu : (⋃ j ∈ (Finset.univ : Finset J), e j) = ⋃ j, e j := by ext x; simp
    rw [eu] at g2
    have g3 := g2.equiv (Retract.equiv c5).some
    have g4 := g3.equiv (Retract.equiv (descend hf d1.le (cpt _ _) fun p hp h => by
      have := top p ((hZ p).2 h) hp.2; linarith [hp.1])).some
    convert g4 using 2 with n
    rw [Finset.sum_coe_sort (Z.filter fun p => f p = c) fun p => if n = k p then 1 else 0,
      ← Finset.sum_filter_add_sum_filter_not (Z.filter fun p => f p ≤ a) (fun p => f p ≠ c),
      Finset.filter_filter, Finset.filter_filter]
    congr 2
    · exact Finset.filter_congr fun p hp => (low p hp).symm
    · refine Finset.filter_congr fun p hp => ?_
      constructor
      · rintro ⟨-, h⟩; exact not_not.1 h
      · intro h; exact ⟨h.le.trans ca.le, not_not.2 h⟩

/-- Part (c). -/
theorem complex [CompactSpace M] {f : M → ℝ} (hf : ContMDiff (𝓡 m) 𝓘(ℝ) ∞ f) {k : M → ℕ}
    (hn : ∀ p, Crit (𝓡 m) f p → Nondeg (m := m) f p (k p)) :
    Good M fun n => Nat.card {p // Crit (𝓡 m) f p ∧ k p = n} := by
  classical
  let Z := (finite_crit hf fun p h => ⟨_, hn p h⟩).toFinset
  have hZ : ∀ p, p ∈ Z ↔ Crit (𝓡 m) f p := fun p => by simp [Z]
  obtain ⟨b, hb⟩ := (isCompact_range hf.continuous).bddAbove
  have hb' : ∀ p, f p < b + 1 := fun p => by linarith [hb ⟨p, rfl⟩]
  have g := levels hf hn Z hZ _ (b + 1) rfl fun p _ => (hb' p).ne
  have hu : {p | f p ≤ b + 1} = univ := eq_univ_of_forall fun p => (hb' p).le
  rw [hu, Finset.filter_true_of_mem fun p _ => (hb' p).le] at g
  convert g.equiv (Homeomorph.Set.univ M).symm.toHomotopyEquiv using 2 with n
  rw [← Finset.card_filter, ← Nat.card_eq_finsetCard]
  exact Nat.card_congr (Equiv.subtypeEquivRight fun p => by rw [Finset.mem_filter, hZ, eq_comm (a := n)])

open Arche.Lessons.Singular in
/-- Part (d), Step 6. -/
theorem homology {F : Type} [Field F] {N : ℕ → ℕ} (h : Good M N) {B : ℕ} (hB : ∀ n, B ≤ n → N n = 0) :
    (∀ n, Module.Finite F (Chains.HAbs F M n) ∧ Module.finrank F (Chains.HAbs F M n) ≤ N n) ∧
      ∑ n ∈ Finset.range B, (-1 : ℤ) ^ n * N n =
        ∑ n ∈ Finset.range B, (-1 : ℤ) ^ n * Module.finrank F (Chains.HAbs F M n) := by
  obtain ⟨K, t, C, ⟨u⟩, hC⟩ := h
  have fin := fun n => (hC n).1
  let i (n) : Chains.HAbs F M n ≃ₗ[F] Chains.HAbs F K n := LinearEquiv.ofBijective _ (Homotopy.partB (R := F) u n)
  have := Cellular.certificate.2.2.1 F K C B fun n hn => by
    have := hB n hn
    rw [← (hC n).2] at this
    exact (Finite.card_eq_zero_iff).1 this
  obtain ⟨-, -, c3, c4, -, c6⟩ := Cellular.certificate.1 F K C
  simp only [fun n => (hC n).2] at this
  refine ⟨fun n => ⟨?_, (i n).finrank_eq ▸ this.1 n⟩, ?_⟩
  · obtain ⟨b, -⟩ := c4 n (c3 n).some
    have : Module.Finite F (CellChains.Cel F C n) := Module.Finite.of_basis b
    have := Module.Finite.equiv (c6 n).some
    exact Module.Finite.equiv (i n).symm
  · rw [this.2]
    exact Finset.sum_congr rfl fun n _ => by rw [(i n).finrank_eq]

/-- `top.morse.handle.proof`. Parts (a) to (d). `Nondeg f p k`: the point `p` is critical and in a chart
around it the matrix of the second derivatives is invertible with `k` negative eigenvalues. -/
theorem certificate {m : ℕ} {M : Type} [TopologicalSpace M] [ChartedSpace (V m) M] [IsManifold (𝓡 m) ∞ M]
    [T2Space M] [SecondCountableTopology M] {f : M → ℝ} (hf : ContMDiff (𝓡 m) 𝓘(ℝ) ∞ f) :
    -- (a)
    (∀ a b : ℝ, a < b → IsCompact (f ⁻¹' Icc a b) → (∀ p ∈ f ⁻¹' Icc a b, ¬ Crit (𝓡 m) f p) →
      Retract {p | f p ≤ a} {p | f p ≤ b}) ∧
    -- (b)
    (∀ c ε₀ : ℝ, 0 < ε₀ → IsCompact (f ⁻¹' Icc (c - ε₀) (c + ε₀)) → ∀ (s : ℕ) (p : Fin s → M) (k : Fin s → ℕ),
      Injective p → (∀ j, f (p j) = c) → (∀ j, Nondeg (m := m) f (p j) (k j)) →
      (∀ q ∈ f ⁻¹' Icc (c - ε₀) (c + ε₀), Crit (𝓡 m) f q → ∃ j, q = p j) →
      ∃ ε₁ > 0, ∀ ε, 0 < ε → ε < ε₁ → ∃ (e : Fin s → Set M) (Φ : ∀ j, C(D (k j), M)),
        (∀ j, IsCell {q | f q ≤ c - ε} (e j) (Φ j)) ∧
        (∀ j, e j ⊆ {q | f q ≤ c + ε} \ {q | f q ≤ c - ε}) ∧ (∀ i j, i ≠ j → Disjoint (e i) (e j)) ∧
        (∀ A ⊆ {q | f q ≤ c - ε} ∪ ⋃ j, e j, IsClosed A ↔
          IsClosed (A ∩ {q | f q ≤ c - ε}) ∧ ∀ j, IsClosed (Φ j ⁻¹' A)) ∧
        Retract ({q | f q ≤ c - ε} ∪ ⋃ j, e j) {q | f q ≤ c + ε}) ∧
    (∀ [CompactSpace M] (k : M → ℕ), (∀ p, Crit (𝓡 m) f p → Nondeg (m := m) f p (k p)) →
      -- (c)
      {p | Crit (𝓡 m) f p}.Finite ∧
      (∃ (K : Type) (_ : TopologicalSpace K) (C : CW.{0, 0} K), Nonempty (M ≃ₕ K) ∧ Finite (Σ n, C.Cell n) ∧
        ∀ n, Nat.card (C.Cell n) = Nat.card {p // Crit (𝓡 m) f p ∧ k p = n}) ∧
      -- (d)
      ∀ (F : Type) [Field F],
        (∀ n, Module.Finite F (Singular.Chains.HAbs F M n) ∧
          Module.finrank F (Singular.Chains.HAbs F M n) ≤ Nat.card {p // Crit (𝓡 m) f p ∧ k p = n}) ∧
        (∀ n, m < n → Nat.card {p // Crit (𝓡 m) f p ∧ k p = n} = 0) ∧
        ∑ n ∈ Finset.range (m + 1), (-1 : ℤ) ^ n * Nat.card {p // Crit (𝓡 m) f p ∧ k p = n} =
          ∑ n ∈ Finset.range (m + 1), (-1 : ℤ) ^ n * Module.finrank F (Singular.Chains.HAbs F M n)) := by
  have : IsManifold (𝓡 m) 1 M := IsManifold.of_le (n := ∞) (by simp)
  refine ⟨fun a b h h1 h2 => descend hf h.le h1 h2, fun c ε₀ h0 hK s p k hp hc hn hq => ?_, fun k hk => ?_⟩
  · obtain ⟨ε₁, h1, h2⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 (pass hf h0 hK hp hc hn hq)
    exact ⟨ε₁, h1, fun ε a b => h2 ⟨a, b⟩⟩
  · have big : ∀ n, m + 1 ≤ n → Nat.card {p // Crit (𝓡 m) f p ∧ k p = n} = 0 := fun n hn => by
      have : IsEmpty {p // Crit (𝓡 m) f p ∧ k p = n} := ⟨fun ⟨p, h1, h2⟩ => by
        obtain ⟨l, h3, -⟩ := exists_form hf (hk p h1); omega⟩
      exact Nat.card_of_isEmpty
    have g := complex hf hk
    refine ⟨finite_crit hf fun p h => ⟨_, hk p h⟩, ?_, fun F _ => ?_⟩
    · obtain ⟨K, t, C, u, h⟩ := g
      refine ⟨K, t, C, u, ?_, fun n => (h n).2⟩
      have := fun n => (h n).1
      refine Finite.of_surjective (α := Σ n : Fin (m + 1), C.Cell n) (fun c => ⟨c.1, c.2⟩) ?_
      rintro ⟨n, e⟩
      by_cases hn : n < m + 1
      · exact ⟨⟨⟨n, hn⟩, e⟩, rfl⟩
      · have h0 := (h n).2.trans (big n (not_lt.1 hn))
        exact ((Finite.card_eq_zero_iff).1 h0).elim e
    · obtain ⟨h1, h2⟩ := homology (F := F) g big
      exact ⟨h1, big, h2⟩

end Arche.Lessons.ManifoldForms.Handle
