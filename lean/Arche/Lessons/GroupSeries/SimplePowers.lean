import Mathlib.Algebra.Group.Subgroup.Finite
import Mathlib.Order.SupIndep
import Arche.Lessons.GroupSeries.Tools
import Arche.Lessons.Series.OnePlaceInEachRow

/-!
# Internal direct products of copies of a simple group

The chain of partial products of an internal direct product of simple groups is a composition series,
and by the theorem of Jordan and Hölder it determines the factors and their number.
-/

namespace Arche.Lessons.GroupSeries.SimplePowers

open Arche.Lessons.GroupSeries.Defs Arche.Lessons.GroupSeries.Tools

universe u v w

/-- grp.products.internal-product-of-many: `Q` is the internal direct product of the normal
subgroups `T₁, …, T_k`, which are independent and generate `Q`. -/
structure IsInternalProduct {Q : Type u} [Group Q] {k : ℕ} (T : Fin k → Subgroup Q) : Prop where
  normal : ∀ i, (T i).Normal
  indep : iSupIndep T
  generate : ⨆ i, T i = ⊤

/-- `K` is normal in `H`, and the factor `H / K` is isomorphic to `R`. -/
def FactorLike {G : Type u} [Group G] (H K : Subgroup G) (R : Type v) [Group R] : Prop :=
  FactorHas (fun Q _ => Nonempty (Q ≃* R)) H K

section FactorLike

variable {G : Type u} [Group G] {G' : Type u} [Group G'] {R : Type v} [Group R]

theorem factorLike_of_iso {H K : Subgroup G} {H' K' : Subgroup G'} (h : FactorIso H K H' K')
    (h' : FactorLike H' K' R) : FactorLike H K R :=
  let ⟨a, _, ⟨e⟩⟩ := h; let ⟨_, ⟨e'⟩⟩ := h'; ⟨a, ⟨e.trans e'⟩⟩

theorem factorLike_simple [IsSimpleGroup R] {H K : Subgroup G} (h : FactorLike H K R) :
    FactorHas (fun Q _ => IsSimpleGroup Q) H K :=
  let ⟨a, ⟨e⟩⟩ := h
  have := e.toEquiv.nontrivial
  ⟨a, IsSimpleGroup.isSimpleGroup_of_surjective e.symm.toMonoidHom e.symm.surjective⟩

theorem factorLike_unique {H K : Subgroup G} {R' : Type w} [Group R'] (h : FactorLike H K R)
    (h' : FactorLike H K R') : Nonempty (R ≃* R') :=
  let ⟨_, ⟨e⟩⟩ := h; let ⟨_, ⟨e'⟩⟩ := h'; ⟨e.symm.trans e'⟩

end FactorLike

/-- grp.series.jordan-holder, from the certificate `Series/OnePlaceInEachRow.lean`. -/
theorem jordan_holder {G : Type u} [Group G] {S T : Series G} (hS : S.IsComposition)
    (hT : T.IsComposition) : S.Equivalent T := by
  let conv (U : Series G) (hU : U.IsComposition) :
      Arche.Lessons.Series.OnePlaceInEachRow.CompositionSeries G U.length :=
    ⟨U.term, U.first, U.last, fun i => ⟨U.step i, (hU i).1, (hU i).2⟩⟩
  obtain ⟨-, σ, h⟩ := Arche.Lessons.Series.OnePlaceInEachRow.onePlaceInEachRow (conv S hS) (conv T hT)
  exact ⟨σ, fun i => ⟨(hS i).1, (hT (σ i)).1, h i⟩⟩

section Coordinates

variable {Q : Type u} [Group Q] {S : Type v} [Group S] {k : ℕ}

/-- An isomorphism with an external product carries the coordinate subgroups to the factors of an
internal direct product. -/
theorem exists_internal (e : Q ≃* (Fin k → S)) :
    ∃ T : Fin k → Subgroup Q, IsInternalProduct T ∧ ∀ i, Nonempty (T i ≃* S) := by
  let f (i : Fin k) : S →* Q := e.symm.toMonoidHom.comp (MonoidHom.mulSingle (fun _ => S) i)
  have ef (i : Fin k) (s : S) : e (f i s) = Pi.mulSingle i s := e.apply_symm_apply _
  refine ⟨fun i => (f i).range, ⟨fun i => ⟨?_⟩, iSupIndep_def.2 fun i => ?_, ?_⟩, fun i => ⟨?_⟩⟩
  · rintro _ ⟨s, rfl⟩ q
    refine ⟨e q i * s * (e q i)⁻¹, e.injective ?_⟩
    rw [ef, map_mul e, map_mul e, map_inv e, ef]
    funext j
    by_cases h : j = i
    · subst h; simp
    · simp [Pi.mulSingle_eq_of_ne h]
  · rw [Subgroup.disjoint_def]
    rintro _ ⟨s, rfl⟩ hs
    have hle : ⨆ j, ⨆ _ : j ≠ i, (f j).range ≤
        ((Pi.evalMonoidHom (fun _ => S) i).comp e.toMonoidHom).ker := by
      refine iSup₂_le fun j hj => ?_
      rintro _ ⟨t, rfl⟩
      change e (f j t) i = 1
      rw [ef, Pi.mulSingle_eq_of_ne hj.symm]
    have h1 : e (f i s) i = 1 := hle hs
    rw [ef, Pi.mulSingle_eq_same] at h1
    rw [h1, map_one]
  · rw [eq_top_iff]
    have h : Subgroup.pi Set.univ (fun _ : Fin k => (⊤ : Subgroup S)) ≤
        (⨆ i, (f i).range).comap e.symm.toMonoidHom := by
      rw [Subgroup.pi_le_iff]
      rintro i _ ⟨s, -, rfl⟩
      exact Subgroup.mem_iSup_of_mem i ⟨s, rfl⟩
    intro q _
    have := h (x := e q) fun _ _ => Subgroup.mem_top _
    rw [Subgroup.mem_comap] at this
    change e.symm (e q) ∈ _ at this
    rwa [e.symm_apply_apply] at this
  · refine (MonoidHom.ofInjective (f := f i) ?_).symm
    exact e.symm.injective.comp (Pi.mulSingle_injective (M := fun _ : Fin k => S) i)

end Coordinates

section Chain

variable {Q : Type u} [Group Q] {k : ℕ} {T : Fin k → Subgroup Q}

/-- The partial product `P_j = T₁ ⋯ T_j`. -/
def partialProduct (T : Fin k → Subgroup Q) (j : ℕ) : Subgroup Q := ⨆ l : {l : Fin k // (l : ℕ) < j}, T l

theorem partialProduct_zero : partialProduct T 0 = ⊥ :=
  iSup_eq_bot.2 fun l => absurd l.2 (Nat.not_lt_zero _)

theorem partialProduct_last (hT : IsInternalProduct T) : partialProduct T k = ⊤ :=
  top_unique (hT.generate ▸ iSup_le fun i => le_iSup_of_le ⟨i, i.2⟩ le_rfl)

theorem partialProduct_mono : Monotone (partialProduct T) := fun _ _ h =>
  iSup_le fun l => le_iSup_of_le ⟨l, lt_of_lt_of_le l.2 h⟩ le_rfl

theorem partialProduct_normal (hT : IsInternalProduct T) (j : ℕ) : (partialProduct T j).Normal := by
  have (l : {l : Fin k // (l : ℕ) < j}) : (T l).Normal := hT.normal l
  exact Subgroup.iSup_normal _

/-- `P_{j+1} = P_j T_{j+1}` and `P_j ∩ T_{j+1} = 1`, so `P_{j+1} / P_j ≅ T_{j+1}` by the second
isomorphism theorem. -/
theorem partialProduct_factor (hT : IsInternalProduct T) {R : Type v} [Group R]
    (hR : ∀ i, Nonempty (T i ≃* R)) {j : ℕ} (hj : j < k) :
    FactorLike (partialProduct T (j + 1)) (partialProduct T j) R := by
  have hle : T ⟨j, hj⟩ ≤ partialProduct T (j + 1) := le_iSup_of_le ⟨⟨j, hj⟩, j.lt_succ_self⟩ le_rfl
  have hs : partialProduct T (j + 1) ≤ partialProduct T j ⊔ T ⟨j, hj⟩ := by
    refine iSup_le fun ⟨l, hl⟩ => ?_
    rcases (Nat.lt_succ_iff_lt_or_eq.1 hl) with h | h
    · exact le_sup_of_le_left (le_iSup_of_le ⟨l, h⟩ le_rfl)
    · obtain rfl : l = ⟨j, hj⟩ := Fin.ext h
      exact le_sup_right
  have hd : T ⟨j, hj⟩ ⊓ partialProduct T j = ⊥ := by
    refine disjoint_iff.1 ((iSupIndep_def.1 hT.indep ⟨j, hj⟩).mono_right (iSup_le fun l => ?_))
    exact le_iSup₂_of_le l.1 (fun h => (h ▸ l.2).ne rfl) le_rfl
  have h := factorIso_second (normal_of_normal (partialProduct_normal hT j))
    (partialProduct_mono j.le_succ) hle hs
  rw [hd] at h
  obtain ⟨n, ⟨e⟩⟩ := factor_bot_equiv (T ⟨j, hj⟩)
  obtain ⟨e'⟩ := hR ⟨j, hj⟩
  exact factorLike_of_iso (factorIso_symm h) ⟨n, ⟨e.trans e'⟩⟩

/-- The chain `Q = P_k ≥ P_{k-1} ≥ ⋯ ≥ P₀ = 1`. -/
def chain (hT : IsInternalProduct T) : Series Q :=
  mkSeries k (fun j => partialProduct T (k - j)) (partialProduct_last hT)
    (by rw [Nat.sub_self, partialProduct_zero]) fun _ _ => partialProduct_mono (by omega)

theorem chain_factor (hT : IsInternalProduct T) {R : Type v} [Group R]
    (hR : ∀ i, Nonempty (T i ≃* R)) (j : Fin (chain hT).length) :
    FactorLike ((chain hT).term j.castSucc) ((chain hT).term j.succ) R := by
  have hj : (j : ℕ) < k := j.2
  have := partialProduct_factor hT hR (j := k - (j + 1)) (by omega)
  rwa [show k - (j + 1) + 1 = k - j by omega] at this

/-- Every composition series of a product of `k` copies of `R` has `k` factors, all isomorphic to
`R`. -/
theorem composition_of_product (hT : IsInternalProduct T) {R : Type v} [Group R] [IsSimpleGroup R]
    (hR : ∀ i, Nonempty (T i ≃* R)) {D : Series Q} (hD : D.IsComposition) :
    D.length = k ∧ ∀ j : Fin D.length, FactorLike (D.term j.castSucc) (D.term j.succ) R := by
  have h := jordan_holder hD (T := chain hT) fun j => factorLike_simple (chain_factor hT hR j)
  exact ⟨length_eq_of_equivalent h, fun j =>
    let ⟨σ, hσ⟩ := h; factorLike_of_iso (hσ j) (chain_factor hT hR (σ j))⟩

/-- The number of factors and the simple group do not depend on the decomposition. -/
theorem product_unique (hT : IsInternalProduct T) {R : Type v} [Group R] [IsSimpleGroup R]
    (hR : ∀ i, Nonempty (T i ≃* R)) (hk : 1 ≤ k) {k' : ℕ} {T' : Fin k' → Subgroup Q}
    (hT' : IsInternalProduct T') {R' : Type w} [Group R'] [IsSimpleGroup R']
    (hR' : ∀ i, Nonempty (T' i ≃* R')) : k' = k ∧ Nonempty (R' ≃* R) := by
  have h := composition_of_product hT' hR' (D := chain hT) fun j =>
    factorLike_simple (chain_factor hT hR j)
  exact ⟨h.1.symm, factorLike_unique (h.2 ⟨0, hk⟩) (chain_factor hT hR ⟨0, hk⟩)⟩

end Chain

section Glue

variable {G : Type u} [Group G]

/-- The place `k₀ + ⋯ + k_{i-1}` at which the block `i` begins. -/
def offset (k : ℕ → ℕ) (i : ℕ) : ℕ := ∑ l ∈ Finset.range i, k l

theorem offset_succ (k : ℕ → ℕ) (i : ℕ) : offset k (i + 1) = offset k i + k i :=
  Finset.sum_range_succ _ _

theorem offset_mono (k : ℕ → ℕ) : Monotone (offset k) :=
  monotone_nat_of_le_succ fun i => by rw [offset_succ]; omega

/-- Every place before the end lies in a block. -/
theorem exists_block (k : ℕ → ℕ) (n p : ℕ) (hp : p < offset k n) :
    ∃ i < n, ∃ j < k i, p = offset k i + j := by
  induction n with
  | zero => simp [offset] at hp
  | succ n ih =>
    rcases lt_or_ge p (offset k n) with h | h
    · obtain ⟨i, hi, j, hj, e⟩ := ih h
      exact ⟨i, by omega, j, hj, e⟩
    · rw [offset_succ] at hp
      exact ⟨n, by omega, p - offset k n, by omega, by omega⟩

/-- Chains `f i 0, …, f i (k i)`, each beginning where the one before it ends, make one chain. -/
theorem exists_glued (k : ℕ → ℕ) (t : ℕ → Subgroup G) (f : ℕ → ℕ → Subgroup G) (n : ℕ)
    (h0 : ∀ i < n, f i 0 = t i) (h1 : ∀ i < n, f i (k i) = t (i + 1)) :
    ∃ g : ℕ → Subgroup G, (∀ i ≤ n, g (offset k i) = t i) ∧
      ∀ i < n, ∀ j ≤ k i, g (offset k i + j) = f i j := by
  induction n with
  | zero => exact ⟨fun _ => t 0, fun i hi => by rw [Nat.le_zero.1 hi], fun i hi => absurd hi (by omega)⟩
  | succ n ih =>
    obtain ⟨g, hg, hg'⟩ := ih (fun i hi => h0 i (by omega)) fun i hi => h1 i (by omega)
    have key : ∀ j ≤ k n, (fun p => if p ≤ offset k n then g p else f n (p - offset k n))
        (offset k n + j) = f n j := fun j _ => by
      dsimp only
      split_ifs with h
      · obtain rfl : j = 0 := by omega
        rw [add_zero, hg n le_rfl, h0 n (by omega)]
      · rw [Nat.add_sub_cancel_left]
    refine ⟨fun p => if p ≤ offset k n then g p else f n (p - offset k n), fun i hi => ?_,
      fun i hi j hj => ?_⟩
    · rcases Nat.le_succ_iff.1 hi with h | rfl
      · exact (ite_eq_left (offset_mono k h)).trans (hg i h)
      · rw [offset_succ, key _ le_rfl, h1 n (by omega)]
    · rcases Nat.lt_succ_iff_lt_or_eq.1 hi with h | rfl
      · have := offset_mono k (Nat.succ_le_of_lt h)
        rw [Nat.succ_eq_add_one, offset_succ] at this
        exact (ite_eq_left (by omega)).trans (hg' i h j hj)
      · exact key j hj

end Glue

end Arche.Lessons.GroupSeries.SimplePowers
