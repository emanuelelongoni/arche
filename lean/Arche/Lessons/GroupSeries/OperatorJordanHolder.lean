import Arche.Lessons.GroupSeries.SchreierRefinement
import Arche.Lessons.GroupSeries.OperatorIsomorphisms

/-!
The refinement theorem and the Jordan–Hölder theorem for groups with operators: all four parts by
the grid of butterflies, and the uniqueness of the factors once more by the diamond, with induction
on the length.
-/

namespace Arche.Lessons.GroupSeries.OperatorJordanHolder

open Arche.Lessons.GroupSeries.Defs Arche.Lessons.GroupSeries.Tools
open Arche.Lessons.GroupSeries.SchreierRefinement Arche.Lessons.GroupSeries.OperatorIsomorphisms

universe u v w

section Statements

variable {W : Type w} {G : Type u} [Group G]

/-- grp.series.operator-composition-series: `W`-equivalent series, of one or of two `W`-groups. -/
def OpEquivalent {G' : Type v} [Group G'] (op : W → G →* G) (op' : W → G' →* G') (S : Series G)
    (T : Series G') : Prop :=
  ∃ σ : Fin S.length ≃ Fin T.length, ∀ i, OpFactorIso op op' (S.term i.castSucc) (S.term i.succ)
    (T.term (σ i).castSucc) (T.term (σ i).succ)

/-- grp.series.operator-composition-series: `T` is a `W`-refinement of `S`. -/
def OpRefines (op : W → G →* G) (T S : Series G) : Prop := IsOpSeries op T ∧ T.Refines S

/-- grp.series.operator-jordan-holder: the claim, for the `W`-group `G`. -/
structure Claim (op : W → G →* G) : Prop where
  /-- Part 1. -/
  unrefinable : ∀ S : Series G, IsOpSeries op S → S.Strict →
    (IsOpComposition op S ↔ ¬ ∃ T : Series G, IsOpSeries op T ∧ T.ProperlyRefines S)
  /-- Part 2. -/
  schreier : ∀ S T : Series G, IsOpSeries op S → IsOpSeries op T → 1 ≤ S.length → 1 ≤ T.length →
    (∃ S' T' : Series G, OpRefines op S' S ∧ OpRefines op T' T ∧ OpEquivalent op op S' T') ∧
    (S.Strict → T.Strict → ∃ S' T' : Series G, OpRefines op S' S ∧ OpRefines op T' T ∧
      OpEquivalent op op S' T' ∧ S'.Strict ∧ T'.Strict)
  /-- Part 3. -/
  jordan_holder : ∀ S T : Series G, IsOpComposition op S → IsOpComposition op T →
    OpEquivalent op op S T ∧ S.length = T.length
  /-- Part 4. -/
  bound : ∀ S T : Series G, IsOpComposition op S → IsOpSeries op T →
    Nat.card {i : Fin T.length // T.term i.succ ≠ T.term i.castSucc} ≤ S.length

end Statements

section Common

variable {W : Type w} {G : Type u} [Group G] {op : W → G →* G} {G' : Type v} [Group G']
  {op' : W → G' →* G'}

theorem isOpSeries_iff {S : Series G} : IsOpSeries op S ↔
    (∀ i < S.length, ((tm S (i + 1)).subgroupOf (tm S i)).Normal) ∧ ∀ i, Admissible op (tm S i) :=
  and_congr isSubnormal_iff ⟨fun h _ => h _, fun h i => tm_val S i ▸ h i⟩

theorem isOpComposition_iff {S : Series G} : IsOpComposition op S ↔
    (∀ i, Admissible op (tm S i)) ∧ ∀ i < S.length, OpSimpleFactor op (tm S i) (tm S (i + 1)) := by
  have h : (∀ i : Fin S.length, OpSimpleFactor op (S.term i.castSucc) (S.term i.succ)) ↔
      ∀ i < S.length, OpSimpleFactor op (tm S i) (tm S (i + 1)) := by
    simp only [term_succ, term_castSucc, Fin.forall_iff]
  rw [IsOpComposition, isOpSeries_iff, h]
  exact ⟨fun h => ⟨h.1.2, h.2⟩, fun h => ⟨⟨fun i hi => (h.2 i hi).1, h.1⟩, h.2⟩⟩

theorem strict_of_composition {S : Series G} (h : IsOpComposition op S) : S.Strict :=
  strict_iff.2 fun i hi => ((isOpComposition_iff.1 h).2 i hi).2.1.ne

theorem opEquivalent_of_param {ι : Type*} {S : Series G} {T : Series G'} (e : ι ≃ Fin S.length)
    (e' : ι ≃ Fin T.length) (h : ∀ x, OpFactorIso op op' (tm S (e x)) (tm S (e x + 1))
      (tm T (e' x)) (tm T (e' x + 1))) : OpEquivalent op op' S T :=
  ⟨e.symm.trans e', fun i => by
    simpa only [term_succ, term_castSucc, Equiv.trans_apply, Equiv.apply_symm_apply]
      using h (e.symm i)⟩

theorem length_eq {S : Series G} {T : Series G'} (h : OpEquivalent op op' S T) :
    S.length = T.length := let ⟨σ, _⟩ := h; by simpa using Fintype.card_congr σ

theorem reduced_admissible {S : Series G} (h : ∀ i, Admissible op (tm S i)) (i : ℕ) :
    Admissible op (tm (reduced S) i) := h _

theorem reduced_isOpSeries {S : Series G} (h : IsOpSeries op S) : IsOpSeries op (reduced S) :=
  ⟨reduced_isSubnormal h.1, fun _ => (isOpSeries_iff.1 h).2 _⟩

/-- Trivial factors are matched with trivial ones, so the others are matched among themselves. -/
theorem reduced_opEquivalent {S : Series G} {T : Series G'} (h : OpEquivalent op op' S T) :
    OpEquivalent op op' (reduced S) (reduced T) := by
  obtain ⟨σ, h⟩ := h
  simp only [term_succ, term_castSucc] at h
  obtain ⟨e, he⟩ := exists_reduced_pos S
  obtain ⟨e', he'⟩ := exists_reduced_pos T
  let τ : {i : Fin S.length // tm S (i + 1) ≠ tm S i} ≃
      {i : Fin T.length // tm T (i + 1) ≠ tm T i} := σ.subtypeEquiv fun i => by
    rw [← not_iff_not, not_not, not_not]
    have a := factorIso_le_iff (factorIso_of_op (h i))
    exact ⟨fun hh => le_antisymm (tm_antitone T (Nat.le_succ _)) (a.1 hh.ge),
      fun hh => le_antisymm (tm_antitone S (Nat.le_succ _)) (a.2 hh.ge)⟩
  refine opEquivalent_of_param (Equiv.refl _) ((e.toEquiv.trans τ).trans e'.symm.toEquiv)
    fun k => ?_
  have h1 := he k
  have h2 := he' (e'.symm (τ (e k)))
  rw [OrderIso.apply_symm_apply] at h2
  exact opFactorIso_congr (h (e k).1) h1.1.symm h1.2.symm h2.1.symm h2.2.symm

/-- A `W`-group that is `W`-isomorphic to a `W`-simple one is `W`-simple. -/
theorem isOpSimple_of_iso (φ : G ≃* G') (hφ : IsOpHom op op' φ.toMonoidHom) (h : IsOpSimple op') :
    IsOpSimple op := by
  have := h.1
  refine ⟨φ.toEquiv.nontrivial, fun N hN aN => ?_⟩
  have e : (N.map φ.toMonoidHom).comap φ.toMonoidHom = N :=
    Subgroup.comap_map_eq_self_of_injective φ.injective N
  rcases h.2 _ (hN.map _ φ.surjective) (admissible_map hφ aN) with h' | h'
  · left
    rw [← e, h', MonoidHom.comap_bot]
    exact (MonoidHom.ker_eq_bot_iff _).2 φ.injective
  · right
    rw [← e, h', Subgroup.comap_top]

theorem opSimpleFactor_of_iso {H K : Subgroup G} {H' K' : Subgroup G'} (hK : K ≤ H)
    (aK : Admissible op K) (hK' : K' ≤ H') (aK' : Admissible op' K')
    (h : OpFactorIso op op' H K H' K') (hs : OpSimpleFactor op' H' K') : OpSimpleFactor op H K := by
  obtain ⟨a, b, c, d, φ, h⟩ := h
  rw [opSimpleFactor_iff hK' d (admissible_comap (subtype_isOpHom d) aK')] at hs
  rw [opSimpleFactor_iff hK c (admissible_comap (subtype_isOpHom c) aK)]
  refine isOpSimple_of_iso φ (fun w x => ?_) hs
  obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective x
  obtain ⟨y, hy⟩ := QuotientGroup.mk_surjective (φ (QuotientGroup.mk x))
  exact (h w x y hy.symm).trans (congrArg (quotOp (subOp op' H' d) (K'.subgroupOf H')
    (admissible_comap (subtype_isOpHom d) aK') w) hy)

/-- A normal `W`-subgroup `D` of `H` lies in `K` or satisfies `KD = H`, if `H / K` is `W`-simple. -/
theorem le_or_sup_eq {H K D : Subgroup G} (hs : OpSimpleFactor op H K) (aK : Admissible op K)
    (hD : D ≤ H) (nD : (D.subgroupOf H).Normal) (aD : Admissible op D) : D ≤ K ∨ K ⊔ D = H := by
  have hn : ((K ⊔ D).subgroupOf H).Normal := by
    rw [Subgroup.subgroupOf_sup hs.2.1.le hD]
    have := hs.1
    exact Subgroup.sup_normal _ _
  exact (hs.2.2 _ le_sup_left (sup_le hs.2.1.le hD) hn (admissible_sup aK aD)).imp
    (fun h => sup_eq_left.1 h) id

end Common

section ProofA

variable {W : Type w} {G : Type u} [Group G] {op : W → G →* G}

/-- The series `S` with the subgroup `K` inserted after the term `Gᵢ`. -/
def insertAfter (S : Series G) (i : ℕ) (hi : i < S.length) (K : Subgroup G) (h1 : K ≤ tm S i)
    (h2 : tm S (i + 1) ≤ K) : Series G :=
  mkSeries (S.length + 1) (fun k => if k ≤ i then tm S k else if k = i + 1 then K else tm S (k - 1))
    (by simp) (by rw [ite_eq_right (by omega), ite_eq_right (by omega)]; exact tm_length S)
    fun k _ => by
      rcases lt_trichotomy k i with h | rfl | h
      · rw [ite_eq_left (show k + 1 ≤ i by omega), ite_eq_left h.le]; exact tm_antitone S k.le_succ
      · rw [ite_eq_right (by omega), ite_eq_left rfl, ite_eq_left le_rfl]; exact h1
      · rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
        split_ifs with h'
        · subst h'; exact h2
        · exact tm_antitone S (by omega)

/-- Part 1, first direction: a normal `W`-subgroup strictly between two terms can be inserted. -/
theorem exists_refinement {S : Series G} (hS : IsOpSeries op S) {i : ℕ} (hi : i < S.length)
    {K : Subgroup G} (h1 : K < tm S i) (h2 : tm S (i + 1) < K) (hn : (K.subgroupOf (tm S i)).Normal)
    (hK : Admissible op K) : ∃ T : Series G, IsOpSeries op T ∧ T.ProperlyRefines S := by
  obtain ⟨n, a⟩ := isOpSeries_iff.1 hS
  let T := insertAfter S i hi K h1.le h2.le
  have t1 : ∀ k ≤ i, tm T k = tm S k := fun k hk =>
    (tm_mkSeries (by omega)).trans (ite_eq_left hk)
  have t2 : tm T (i + 1) = K :=
    (tm_mkSeries (by omega)).trans ((ite_eq_right (by omega)).trans (ite_eq_left rfl))
  have t3 : ∀ k, i + 1 ≤ k → k ≤ S.length → tm T (k + 1) = tm S k := fun k hk hk' =>
    (tm_mkSeries (by omega)).trans ((ite_eq_right (by omega)).trans (ite_eq_right (by omega)))
  refine ⟨T, isOpSeries_iff.2 ⟨fun k (hk : k < S.length + 1) => ?_, fun k => ?_⟩,
    refines_iff.2 ⟨fun k => if k ≤ i then k else k + 1, by simp, ite_eq_right (by omega),
      fun k _ => ?_, fun k hk => ?_⟩, ⟨i + 1, Nat.succ_lt_succ (Nat.lt_succ_of_lt hi)⟩, fun k => ?_⟩
  · rcases lt_trichotomy k i with h | rfl | h
    · rw [t1 _ h, t1 _ h.le]; exact n k (by omega)
    · rw [t2, t1 _ le_rfl]; exact hn
    · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' (show 1 ≤ k by omega)
      rw [t3 (k + 1) (by omega) (by omega)]
      rcases (show k = i ∨ i + 1 ≤ k by omega) with rfl | h'
      · rw [t2]; exact normal_mono (n k hi) h1.le
      · rw [t3 k h' (by omega)]; exact n k (by omega)
  · change Admissible op (ite _ _ _)
    split_ifs
    exacts [a _, hK, a _]
  · dsimp only; split_ifs <;> omega
  · dsimp only
    split_ifs with h
    · exact (t1 k h).symm
    · exact (t3 k (by omega) hk).symm
  · rw [← tm_val T, ← tm_val S]
    change tm T (i + 1) ≠ _
    rw [t2]
    rcases Nat.lt_or_ge i k with h | h
    · exact fun e => h2.not_ge (e ▸ tm_antitone S h)
    · exact fun e => h1.not_ge (e ▸ tm_antitone S h)

/-- Positions `a ≤ b` of a series with different terms: the first step after `a` that descends. -/
theorem exists_step {T : Series G} {a b : ℕ} (hab : a ≤ b) (h : tm T b ≠ tm T a) :
    ∃ k, a ≤ k ∧ k < b ∧ tm T k = tm T a ∧ tm T (k + 1) ≠ tm T k := by
  induction b, hab using Nat.le_induction with
  | base => exact absurd rfl h
  | succ b hab ih =>
    by_cases h' : tm T b = tm T a
    · exact ⟨b, hab, b.lt_succ_self, h', h' ▸ h⟩
    · obtain ⟨k, h1, h2, h3⟩ := ih h'
      exact ⟨k, h1, by omega, h3⟩

/-- The stretch of a refinement in which a position lies. -/
theorem exists_stretch {j : ℕ → ℕ} {n t : ℕ} (h0 : j 0 = 0) (ht : t < j n) :
    ∃ i < n, j i ≤ t ∧ t < j (i + 1) := by
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases h : t < j n
    · obtain ⟨i, hi, h'⟩ := ih h; exact ⟨i, by omega, h'⟩
    · exact ⟨n, n.lt_succ_self, by omega, ht⟩

/-- Part 1, second direction: the first new term of a stretch gives a normal `W`-subgroup of a
factor. -/
theorem no_refinement {S T : Series G} (hS : IsOpComposition op S) (hT : IsOpSeries op T)
    (h : T.ProperlyRefines S) : False := by
  obtain ⟨n, a⟩ := isOpSeries_iff.1 hT
  obtain ⟨hr, t, ht⟩ := h
  obtain ⟨j, h0, hl, hj, hj'⟩ := refines_iff.1 hr
  have hne : ∀ i ≤ S.length, tm T t ≠ tm S i := fun i hi => by
    have := ht ⟨i, Nat.lt_succ_of_le hi⟩
    rwa [← tm_val, ← tm_val] at this
  have hlt : (t : ℕ) < j S.length := by
    rw [hl]
    refine lt_of_le_of_ne (Nat.le_of_lt_succ t.2) fun e => hne _ le_rfl ?_
    rw [e, tm_length, tm_length]
  obtain ⟨i, hi, h1, h2⟩ := exists_stretch h0 hlt
  obtain ⟨k, k1, k2, k3, k4⟩ := exists_step (T := T) h1 (by rw [← hj' i hi.le]; exact hne i hi.le)
  have hk : k < T.length := by
    by_contra hc
    exact k4 (by rw [tm_of_le T (by omega), tm_of_le T (by omega)])
  rw [← hj' i hi.le] at k3
  have hs := (isOpComposition_iff.1 hS).2 i hi
  have hb : tm S (i + 1) ≤ tm T (k + 1) := by
    rw [hj' (i + 1) hi]; exact tm_antitone T (by omega)
  have hu := tm_antitone T k.le_succ
  have hnk := n k hk
  rw [k3] at hu hnk k4
  rcases hs.2.2 (tm T (k + 1)) hb hu hnk (a _) with e | e
  · refine hne (i + 1) hi (le_antisymm (e ▸ tm_antitone T (Nat.succ_le_of_lt k2)) ?_)
    rw [hj' (i + 1) hi]; exact tm_antitone T h2.le
  · exact k4 e

theorem unrefinable (S : Series G) (hS : IsOpSeries op S) (h : S.Strict) :
    IsOpComposition op S ↔ ¬ ∃ T : Series G, IsOpSeries op T ∧ T.ProperlyRefines S := by
  refine ⟨fun h ⟨T, hT, hr⟩ => no_refinement h hT hr, fun hno => ?_⟩
  obtain ⟨n, a⟩ := isOpSeries_iff.1 hS
  refine isOpComposition_iff.2 ⟨a, fun i hi => ⟨n i hi,
    lt_of_le_of_ne (tm_antitone S i.le_succ) (strict_iff.1 h i hi), fun X h1 h2 hn hX => ?_⟩⟩
  by_contra hc
  rw [not_or] at hc
  exact hno (exists_refinement hS hi (lt_of_le_of_ne h2 hc.2) (lt_of_le_of_ne' h1 hc.1) hn hX)

/-- Part 2: in each cell of the grid both wings are `W`-isomorphic to the body. -/
theorem cell_opSwap {S T : Series G} (hS : IsOpSeries op S) (hT : IsOpSeries op T) {i j : ℕ}
    (hi : i < S.length) (hj : j < T.length) : OpFactorIso op op (cell S T i j)
      (cell S T i (j + 1)) (cell T S j i) (cell T S j (i + 1)) := by
  obtain ⟨n, a⟩ := isOpSeries_iff.1 hS
  obtain ⟨m, b⟩ := isOpSeries_iff.1 hT
  have h := wingIso (tm_antitone S i.le_succ) (tm_antitone T j.le_succ) (n i hi) (m j hj)
    (a i) (a (i + 1)) (b j) (b (j + 1))
  have h' := wingIso (tm_antitone T j.le_succ) (tm_antitone S i.le_succ) (m j hj) (n i hi)
    (b j) (b (j + 1)) (a i) (a (i + 1))
  rw [inf_comm (tm T j), inf_comm (tm T (j + 1)), inf_comm (tm T j) (tm S (i + 1)), sup_comm] at h'
  refine opFactorIso_trans (opFactorIso_symm (opFactorIso_of_inclusion h))
    (opFactorIso_congr (opFactorIso_of_inclusion h') rfl rfl ?_ ?_)
  · rw [cell, inf_comm]
  · rw [cell, inf_comm]

theorem grid_isOpSeries {S T : Series G} (hS : IsOpSeries op S) (hT : IsOpSeries op T)
    (h : 1 ≤ T.length) : IsOpSeries op (grid S T h) :=
  ⟨grid_isSubnormal hS.1 hT.1 h, fun _ => admissible_sup ((isOpSeries_iff.1 hS).2 _)
    (admissible_inf ((isOpSeries_iff.1 hS).2 _) ((isOpSeries_iff.1 hT).2 _))⟩

/-- The swap `(i, j) ↦ (j, i)` of the cells is the bijection of the positions. -/
theorem grid_opEquivalent {S T : Series G} (hS : IsOpSeries op S) (hT : IsOpSeries op T)
    (h : 1 ≤ S.length) (h' : 1 ≤ T.length) : OpEquivalent op op (grid S T h') (grid T S h) := by
  refine opEquivalent_of_param (S := grid S T h') (T := grid T S h)
    (finProdFinEquiv (m := S.length) (n := T.length))
    ((Equiv.prodComm _ _).trans (finProdFinEquiv (m := T.length) (n := S.length))) ?_
  rintro ⟨i, j⟩
  change OpFactorIso op op (tm _ (j + T.length * i)) (tm _ (j + T.length * i + 1))
    (tm _ (i + S.length * j)) (tm _ (i + S.length * j + 1))
  rw [add_right_comm, add_right_comm (i : ℕ), tm_grid S T h' i.2 j.2.le, tm_grid S T h' i.2 j.2,
    tm_grid T S h j.2 i.2.le, tm_grid T S h j.2 i.2]
  exact cell_opSwap hS hT i.2 j.2

theorem length_le_of_refines {S T : Series G} (h : T.Refines S) : S.length ≤ T.length := by
  obtain ⟨j, hj, _⟩ := h
  have := Fintype.card_le_of_injective j hj.injective
  simpa using this

theorem eq_of_refines {S T : Series G} (h : T.Refines S) (h' : S.Refines T) : T = S := by
  have hl := le_antisymm (length_le_of_refines h) (length_le_of_refines h')
  obtain ⟨j, h0, hl', hj, hj'⟩ := refines_iff.1 h
  have h1 : ∀ i ≤ S.length, i ≤ j i := fun i => by
    induction i with
    | zero => omega
    | succ i ih => intro hi; have := hj i hi; have := ih (by omega); omega
  have h2 : ∀ k i, i + k = S.length → j i ≤ i := fun k => by
    induction k with
    | zero => intro i hi; obtain rfl : i = S.length := hi; omega
    | succ k ih =>
      intro i hi; have := hj i (by omega); have := ih (i + 1) (by omega); omega
  refine (series_ext hl fun i hi => ?_).symm
  rw [hj' i hi, le_antisymm (h2 (S.length - i) i (by omega)) (h1 i hi)]

/-- Part 3, the main step: without its repeated terms, a `W`-refinement of a `W`-composition series
is the series itself, because no term is new. -/
theorem reduced_eq {S T : Series G} (hS : IsOpComposition op S) (hT : IsOpSeries op T)
    (h : T.Refines S) : reduced T = S := by
  have hs := strict_of_composition hS
  have hr := reduced_refines hs h
  refine eq_of_refines hr (refines_of_strict (reduced_strict T) hs fun k => ?_)
  by_contra hc
  exact no_refinement hS (reduced_isOpSeries hT) ⟨hr, k, fun i e => hc ⟨i, e⟩⟩

theorem length_of_subsingleton [Subsingleton G] {S : Series G} (h : S.Strict) : S.length = 0 := by
  by_contra hc
  exact strict_iff.1 h 0 (by omega) (Subsingleton.elim _ _)

theorem jordan_holder (S T : Series G) (hS : IsOpComposition op S) (hT : IsOpComposition op T) :
    OpEquivalent op op S T := by
  rcases subsingleton_or_nontrivial G with hG | hG
  · have h1 := length_of_subsingleton (strict_of_composition hS)
    have h2 := length_of_subsingleton (strict_of_composition hT)
    exact ⟨finCongr (h1.trans h2.symm), fun i => absurd i.2 (by omega)⟩
  · have h := reduced_opEquivalent (grid_opEquivalent hS.1 hT.1 (one_le_length S) (one_le_length T))
    rwa [reduced_eq hS (grid_isOpSeries hS.1 hT.1 _) (grid_refines _),
      reduced_eq hT (grid_isOpSeries hT.1 hS.1 _) (grid_refines _)] at h

theorem card_steps (T : Series G) :
    Nat.card {i : Fin T.length // tm T (i + 1) ≠ tm T i} = (reduced T).length := by
  obtain ⟨e, _⟩ := exists_reduced_pos T
  rw [← Nat.card_congr e.toEquiv, Nat.card_fin]

/-- Part 4: a non-trivial factor of `T` gives a non-trivial factor in its stretch of a refinement,
and different factors have different stretches. -/
theorem card_steps_le {T T' : Series G} (h : T'.Refines T) :
    Nat.card {i : Fin T.length // tm T (i + 1) ≠ tm T i} ≤
      Nat.card {i : Fin T'.length // tm T' (i + 1) ≠ tm T' i} := by
  obtain ⟨j, h0, hl, hj, hj'⟩ := refines_iff.1 h
  have hm : ∀ a b, a ≤ b → b ≤ T.length → j a ≤ j b := fun a b hab => by
    induction b, hab using Nat.le_induction with
    | base => exact fun _ => le_rfl
    | succ b _ ih => exact fun hb => (ih (by omega)).trans (hj b hb).le
  have hk : ∀ i : {i : Fin T.length // tm T (i + 1) ≠ tm T i}, ∃ k, j i.1 ≤ k ∧ k < j (i.1 + 1) ∧
      tm T' (k + 1) ≠ tm T' k := fun ⟨i, hi⟩ => by
    obtain ⟨k, h1, h2, _, h3⟩ := exists_step (T := T') (hj i i.2).le
      (by rw [← hj' _ i.2.le, ← hj' _ i.2]; exact hi)
    exact ⟨k, h1, h2, h3⟩
  choose k h1 h2 h3 using hk
  refine Nat.card_le_card_of_injective (fun i => ⟨⟨k i, (h2 i).trans_le
    ((hm _ _ i.1.2 le_rfl).trans hl.le)⟩, h3 i⟩) fun a b hab => ?_
  have e : k a = k b := congrArg (fun x => (x.1 : ℕ)) hab
  refine Subtype.ext (Fin.ext ?_)
  have a1 := h1 a; have a2 := h2 a; have b1 := h1 b; have b2 := h2 b
  rcases lt_trichotomy (a.1 : ℕ) b.1 with h | h | h
  · have := hm (a.1 + 1) b.1 h b.1.2.le; omega
  · exact h
  · have := hm (b.1 + 1) a.1 h a.1.2.le; omega

theorem bound (S T : Series G) (hS : IsOpComposition op S) (hT : IsOpSeries op T) :
    Nat.card {i : Fin T.length // T.term i.succ ≠ T.term i.castSucc} ≤ S.length := by
  simp only [term_succ, term_castSucc]
  rcases subsingleton_or_nontrivial G with hG | hG
  · have : IsEmpty {i : Fin T.length // tm T (i + 1) ≠ tm T i} :=
      ⟨fun i => i.2 (Subsingleton.elim _ _)⟩
    simp
  · have h := reduced_opEquivalent (grid_opEquivalent hS.1 hT (one_le_length S) (one_le_length T))
    rw [reduced_eq hS (grid_isOpSeries hS.1 hT _) (grid_refines _)] at h
    rw [length_eq h, ← card_steps]
    exact card_steps_le (grid_refines _)

/-- grp.series.operator-jordan-holder.proof-repeat-the-butterfly-argument -/
theorem by_butterflies (op : W → G →* G) : Claim op where
  unrefinable := unrefinable
  schreier S T hS hT h h' :=
    ⟨⟨grid S T h', grid T S h, ⟨grid_isOpSeries hS hT h', grid_refines h'⟩,
      ⟨grid_isOpSeries hT hS h, grid_refines h⟩, grid_opEquivalent hS hT h h'⟩,
    fun sS sT => ⟨reduced (grid S T h'), reduced (grid T S h),
      ⟨reduced_isOpSeries (grid_isOpSeries hS hT h'), reduced_refines sS (grid_refines h')⟩,
      ⟨reduced_isOpSeries (grid_isOpSeries hT hS h), reduced_refines sT (grid_refines h)⟩,
      reduced_opEquivalent (grid_opEquivalent hS hT h h'), reduced_strict _, reduced_strict _⟩⟩
  jordan_holder S T hS hT := ⟨jordan_holder S T hS hT, length_eq (jordan_holder S T hS hT)⟩
  bound := bound

end ProofA

section ProofB

variable {W : Type w} {G : Type u} [Group G] {op : W → G →* G}

/-- `l` is the list of the pairs `(Hᵢ, Hᵢ₊₁)` of a `W`-composition series `H = H₀ > H₁ > ⋯ > 1` of
the `W`-subgroup `H` of `G`. -/
inductive Chain (op : W → G →* G) : List (Subgroup G × Subgroup G) → Subgroup G → Prop
  | nil : Chain op [] ⊥
  | cons {H K : Subgroup G} {l : List (Subgroup G × Subgroup G)} : Admissible op H →
      OpSimpleFactor op H K → Chain op l K → Chain op ((H, K) :: l) H

/-- Two lists of factors correspond under a bijection, up to `W`-isomorphism. -/
def Matching (op : W → G →* G) (l m : List (Subgroup G × Subgroup G)) : Prop :=
  ∃ σ : Fin l.length ≃ Fin m.length, ∀ i, OpFactorIso op op l[i].1 l[i].2 m[σ i].1 m[σ i].2

theorem Matching.trans {l m n : List (Subgroup G × Subgroup G)} (h : Matching op l m)
    (h' : Matching op m n) : Matching op l n :=
  let ⟨σ, h⟩ := h; let ⟨τ, h'⟩ := h'; ⟨σ.trans τ, fun i => opFactorIso_trans (h i) (h' (σ i))⟩

theorem Matching.cons {l m : List (Subgroup G × Subgroup G)} {a b : Subgroup G × Subgroup G}
    (h : OpFactorIso op op a.1 a.2 b.1 b.2) (h' : Matching op l m) :
    Matching op (a :: l) (b :: m) := by
  obtain ⟨σ, hσ⟩ := h'
  refine ⟨((finSuccEquiv l.length).trans (Equiv.optionCongr σ)).trans
    (finSuccEquiv m.length).symm, fun i => ?_⟩
  refine Fin.cases ?_ (fun i => ?_) i
  · simpa using h
  · simpa using hσ i

/-- The factors of the two sides of a diamond, in the opposite order. -/
theorem Matching.swap {l : List (Subgroup G × Subgroup G)} {a b c d : Subgroup G × Subgroup G}
    (h : OpFactorIso op op a.1 a.2 d.1 d.2) (h' : OpFactorIso op op b.1 b.2 c.1 c.2)
    (hl : ∀ x ∈ l, OpFactorIso op op x.1 x.2 x.1 x.2) :
    Matching op (a :: b :: l) (c :: d :: l) := by
  refine ⟨Equiv.swap (0 : Fin (l.length + 2)) 1, fun i => ?_⟩
  refine Fin.cases ?_ (fun i => Fin.cases ?_ (fun i => ?_) i) i
  · simpa using h
  · have : Equiv.swap (0 : Fin (l.length + 2)) 1 (Fin.succ 0) = 0 := Equiv.swap_apply_right _ _
    simpa [this] using h'
  · have : Equiv.swap (0 : Fin (l.length + 2)) 1 i.succ.succ = i.succ.succ :=
      Equiv.swap_apply_of_ne_of_ne (Fin.succ_ne_zero _)
        (fun h => Fin.succ_ne_zero _ (Fin.succ_injective _ h))
    simpa [this] using hl _ (List.getElem_mem i.2)

theorem Chain.admissible {l : List (Subgroup G × Subgroup G)} {H : Subgroup G}
    (h : Chain op l H) : Admissible op H := by
  cases h with
  | nil => exact admissible_bot
  | cons h _ _ => exact h

theorem Chain.refl {l : List (Subgroup G × Subgroup G)} {H : Subgroup G} (h : Chain op l H) :
    ∀ x ∈ l, OpFactorIso op op x.1 x.2 x.1 x.2 := by
  induction h with
  | nil => simp
  | cons h hs hc ih =>
    intro x hx
    rcases List.mem_cons.1 hx with rfl | hx
    · exact opFactorIso_refl hs.1 h hc.admissible
    · exact ih x hx

/-- One side of the diamond: if `H / K` is `W`-simple and `D ⊴ H` is not contained in `K`, then
`D / (D ⊓ K) ≅ H / K`, and `D / (D ⊓ K)` is `W`-simple. -/
theorem side {H K D : Subgroup G} (hs : OpSimpleFactor op H K) (aH : Admissible op H)
    (aK : Admissible op K) (hD : D ≤ H) (nD : (D.subgroupOf H).Normal) (aD : Admissible op D)
    (h : ¬ D ≤ K) : OpFactorIso op op D (D ⊓ K) H K ∧ OpSimpleFactor op D (D ⊓ K) := by
  have e := (le_or_sup_eq hs aK hD nD aD).resolve_left h
  have i := opFactorIso_of_inclusion (inclusionIso_second hs.1 hs.2.1.le hD e.ge aK aD aH)
  exact ⟨i, opSimpleFactor_of_iso inf_le_left (admissible_inf aD aK) hs.2.1.le aK i hs⟩

/-- A normal `W`-subgroup `D` of a `W`-group `M` with a `W`-composition series has one: the terms
`D ⊓ Mᵢ`, without repetitions. This does not use the Jordan–Hölder theorem. -/
theorem Chain.exists_of_normal {l : List (Subgroup G × Subgroup G)} {M : Subgroup G}
    (h : Chain op l M) : ∀ D ≤ M, (D.subgroupOf M).Normal → Admissible op D →
      ∃ d, Chain op d D := by
  induction h with
  | nil => intro D hD _ _; rw [le_bot_iff.1 hD]; exact ⟨[], .nil⟩
  | @cons M K l aM hs hc ih =>
    intro D hD nD aD
    have nD' : ((D ⊓ K).subgroupOf K).Normal := normalIn_iff.2 fun g hg k hk _ =>
      ⟨normalIn_iff.1 nD g (hs.2.1.le hg) k hk.1 (hD hk.1), K.mul_mem (K.mul_mem hg hk.2)
        (K.inv_mem hg)⟩
    obtain ⟨d, hd⟩ := ih (D ⊓ K) inf_le_right nD' (admissible_inf aD hc.admissible)
    by_cases h : D ≤ K
    · rw [inf_eq_left.2 h] at hd; exact ⟨d, hd⟩
    · exact ⟨_, .cons aD (side hs aM hc.admissible hD nD aD h).2 hd⟩

/-- `P(n)`, by induction on the length `n` of the first series, for all `W`-subgroups `H`. -/
theorem diamond_induction (n : ℕ) : ∀ (H : Subgroup G) (l m : List (Subgroup G × Subgroup G)),
    l.length = n → Chain op l H → Chain op m H → Matching op l m := by
  induction n with
  | zero =>
    intro H l m hl hc hc'
    obtain rfl := List.length_eq_zero_iff.1 hl
    cases hc
    cases hc' with
    | nil => exact ⟨Equiv.refl _, fun i => i.elim0⟩
    | cons _ hs _ => exact absurd hs.2.1 not_lt_bot
  | succ n ih =>
    intro H l m hl hc hc'
    cases hc with
    | nil => simp at hl
    | @cons _ M l aH hM hcM =>
      have hl' : l.length = n := by simpa using hl
      cases hc' with
      | nil => exact absurd hM.2.1 not_lt_bot
      | @cons _ N m _ hN hcN =>
        by_cases hMN : M = N
        · subst hMN
          exact .cons (opFactorIso_refl hM.1 aH hcM.admissible) (ih M l m hl' hcM hcN)
        · have aM := hcM.admissible
          have aN := hcN.admissible
          have h1 : ¬ N ≤ M := fun h =>
            (hN.2.2 M h hM.2.1.le hM.1 aM).elim hMN hM.2.1.ne
          have h2 : ¬ M ≤ N := fun h =>
            (hM.2.2 N h hN.2.1.le hN.1 aN).elim (fun e => hMN e.symm) hN.2.1.ne
          obtain ⟨i1, s1⟩ := side hM aH aM hN.2.1.le hN.1 aN h1
          obtain ⟨i2, s2⟩ := side hN aH aN hM.2.1.le hM.1 aM h2
          rw [inf_comm] at i1 s1
          obtain ⟨d, hd⟩ := hcM.exists_of_normal (M ⊓ N) inf_le_left s2.1 (admissible_inf aM aN)
          have e1 := ih M l _ hl' hcM (.cons aM s2 hd)
          have hd' : ((N, M ⊓ N) :: d).length = n := by
            obtain ⟨σ, _⟩ := e1
            have := Fintype.card_congr σ
            simp only [Fintype.card_fin, List.length_cons] at this ⊢
            omega
          have e2 := ih N _ m hd' (.cons aN s1 hd) hcN
          have e3 : Matching op ((H, M) :: (M, M ⊓ N) :: d) ((H, N) :: (N, M ⊓ N) :: d) :=
            .swap (opFactorIso_symm i1) i2 hd.refl
          exact ((Matching.cons (opFactorIso_refl hM.1 aH aM) e1).trans e3).trans
            (.cons (opFactorIso_refl hN.1 aH aN) e2)

/-- The factors of a `W`-composition series of `G`, from the term `Gₖ` on. -/
theorem chain_of_series {S : Series G} (hS : IsOpComposition op S) (n : ℕ) : ∀ k,
    k + n = S.length → Chain op (List.ofFn fun i : Fin n => (tm S (k + i), tm S (k + i + 1)))
      (tm S k) := by
  obtain ⟨a, h⟩ := isOpComposition_iff.1 hS
  induction n with
  | zero => intro k hk; rw [tm_of_le S (by omega), List.ofFn_zero]; exact .nil
  | succ n ih =>
    intro k hk
    rw [List.ofFn_succ]
    refine .cons (a k) (h k (by omega)) ?_
    have := ih (k + 1) (by omega)
    simpa only [Fin.val_succ, add_assoc, add_comm 1, Fin.val_zero, zero_add, add_zero] using this

/-- grp.series.operator-jordan-holder.proof-repeat-the-diamond-induction -/
theorem by_diamonds (op : W → G →* G) (S T : Series G) (hS : IsOpComposition op S)
    (hT : IsOpComposition op T) : OpEquivalent op op S T := by
  have h1 := chain_of_series hS S.length 0 (zero_add _)
  have h2 := chain_of_series hT T.length 0 (zero_add _)
  rw [tm_zero] at h1 h2
  obtain ⟨σ, h⟩ := diamond_induction _ ⊤ _ _ rfl h1 h2
  refine ⟨((finCongr (List.length_ofFn)).symm.trans σ).trans (finCongr (List.length_ofFn)),
    fun i => ?_⟩
  have := h ((finCongr (List.length_ofFn)).symm i)
  simpa [term_succ, term_castSucc] using this

end ProofB

end Arche.Lessons.GroupSeries.OperatorJordanHolder
