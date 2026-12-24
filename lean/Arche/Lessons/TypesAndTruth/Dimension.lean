import Mathlib.SetTheory.Cardinal.Arithmetic
import Mathlib.Order.Zorn
import Mathlib.Data.Set.Card
import Mathlib.Tactic

/-!
# Bases for a closure with the exchange property

Step 3 of `logic.types.strongly-minimal.proof`, which uses only a few properties of `acl`.
-/

namespace Arche.Lessons.TypesAndTruth.Dimension
open Set Cardinal

variable {M : Type*}

/-- The properties of the algebraic closure that are used for bases. -/
structure Closure (cl : Set M → Set M) : Prop where
  subset : ∀ A, A ⊆ cl A
  mono : ∀ {A B}, A ⊆ B → cl A ⊆ cl B
  idem : ∀ A, cl (cl A) ⊆ cl A
  finitary : ∀ {A c}, c ∈ cl A → ∃ F ⊆ A, F.Finite ∧ c ∈ cl F
  exchange : ∀ {A b c}, c ∈ cl (insert b A) → c ∉ cl A → b ∈ cl (insert c A)

/-- No element lies in the closure of the others. -/
def Indep (cl : Set M → Set M) (B : Set M) : Prop := ∀ b ∈ B, b ∉ cl (B \ {b})
/-- An independent set whose closure is everything. -/
def IsBasis (cl : Set M → Set M) (B : Set M) : Prop := Indep cl B ∧ cl B = Set.univ

variable {cl : Set M → Set M} (h : Closure cl)
include h

lemma Indep.mono {A B : Set M} (hB : Indep cl B) (s : A ⊆ B) : Indep cl A := fun b hb hc =>
  hB b (s hb) (h.mono (sdiff_subset_sdiff_left s) hc)

/-- A set is independent if all its finite subsets are. -/
lemma indep_of_finite {B : Set M} (hB : ∀ F ⊆ B, F.Finite → Indep cl F) : Indep cl B := by
  intro b hb hc
  obtain ⟨F, hF, hf, hc⟩ := h.finitary hc
  refine hB (insert b F) (insert_subset hb (hF.trans sdiff_subset)) (hf.insert b) b
    (mem_insert _ _) (h.mono (by intro x hx; exact ⟨mem_insert_of_mem _ hx, (hF hx).2⟩) hc)

/-- An independent set stays independent if an element outside its closure is added. -/
lemma Indep.insert {B : Set M} (hB : Indep cl B) {c : M} (hc : c ∉ cl B) :
    Indep cl (insert c B) := by
  have hcB : c ∉ B := fun k => hc (h.subset _ k)
  rintro b (rfl | hb) k
  · rw [insert_sdiff_of_mem _ (mem_singleton _), sdiff_singleton_eq_self hcB] at k; exact hc k
  · have ne : c ≠ b := fun e => hcB (e ▸ hb)
    rw [insert_sdiff_of_notMem _ (by simpa using ne)] at k
    have := h.exchange k (hB b hb)
    rw [insert_sdiff_singleton, insert_eq_of_mem hb] at this
    exact hc this

/-- There is a basis. -/
lemma exists_basis : ∃ B, IsBasis cl B := by
  obtain ⟨B, hB⟩ := zorn_subset {B | Indep cl B} (by
    intro c hc chain
    refine ⟨⋃₀ c, indep_of_finite h fun F hF hf => ?_, fun s hs => subset_sUnion_of_mem hs⟩
    rcases c.eq_empty_or_nonempty with rfl | ne
    · rw [sUnion_empty, subset_empty_iff] at hF; rw [hF]; rintro b ⟨⟩
    · obtain ⟨B, hB, hFB⟩ := DirectedOn.exists_mem_subset_of_finite_of_subset_sUnion ne
        chain.directedOn hf hF
      exact (hc hB).mono h hFB)
  refine ⟨B, hB.prop, eq_univ_of_forall fun c => ?_⟩
  by_contra hc
  exact hc (h.subset _ (hB.le_of_ge (hB.prop.insert h hc) (subset_insert _ _) (mem_insert _ _)))

/-- Exchanging `j` elements: for `c₁, …, cⱼ` in the independent set `B'` there are `|B| - j`
elements of `B` that together with them have the closure `M`. -/
lemma replace {B B' : Set M} (hB : cl B = Set.univ) (fB : B.Finite) (hB' : Indep cl B')
    (C : Finset M) : ↑C ⊆ B' → C.card ≤ B.ncard →
      ∃ K ⊆ B, K.ncard + C.card = B.ncard ∧ cl (↑C ∪ K) = Set.univ := by
  classical
  induction C using Finset.induction_on with
  | empty => exact fun _ _ => ⟨B, Subset.rfl, by simp, by simpa using hB⟩
  | @insert c C hc ih =>
    intro hC hcard
    rw [Finset.card_insert_of_notMem hc] at hcard
    rw [Finset.coe_insert, insert_subset_iff] at hC
    obtain ⟨K, hK, h1, h2⟩ := ih hC.2 (by omega)
    have fK : K.Finite := fB.subset hK
    -- a smallest part of `K` whose closure with `C` contains `c`
    have ex : ∃ n, ∃ K' ⊆ K, K'.ncard = n ∧ c ∈ cl (↑C ∪ K') := ⟨_, K, Subset.rfl, rfl, by simp [h2]⟩
    obtain ⟨K', hK', h3, h4⟩ := Nat.find_spec ex
    have ne : K'.Nonempty := by
      by_contra h0
      rw [not_nonempty_iff_eq_empty] at h0
      rw [h0, union_empty] at h4
      exact hB' c hC.1 (h.mono (by intro x hx; exact ⟨hC.2 hx, by rintro rfl; exact hc hx⟩) h4)
    obtain ⟨b, hb⟩ := ne
    have h5 : c ∉ cl (↑C ∪ K' \ {b}) := fun h' => Nat.find_min ex (m := (K' \ {b}).ncard)
      (by rw [← h3]; exact ncard_sdiff_singleton_lt_of_mem hb (fK.subset hK'))
      ⟨_, sdiff_subset.trans hK', rfl, h'⟩
    have h6 : b ∈ cl (insert c (↑C ∪ K' \ {b})) := h.exchange (by
      rwa [← union_insert, insert_sdiff_singleton, insert_eq_of_mem hb]) h5
    refine ⟨K \ {b}, sdiff_subset.trans hK, ?_, ?_⟩
    · rw [Finset.card_insert_of_notMem hc]
      have := ncard_sdiff_singleton_add_one (hK' hb) fK
      omega
    · refine eq_univ_of_univ_subset (h2 ▸ (h.mono ?_).trans (h.idem _))
      rw [Finset.coe_insert]
      have s : insert c (↑C ∪ K' \ {b}) ⊆ insert c ↑C ∪ K \ {b} := by
        rw [insert_union]
        exact insert_subset_insert (union_subset_union_right _ (sdiff_subset_sdiff_left hK'))
      rintro x (hx | hx)
      · exact h.subset _ (.inl (.inr hx))
      · by_cases hxb : x = b
        · rw [hxb]; exact h.mono s h6
        · exact h.subset _ (.inr ⟨hx, hxb⟩)

lemma basis_le_finite {B B' : Set M} (hB : IsBasis cl B) (hB' : IsBasis cl B') (fB : B.Finite) :
    B'.Finite ∧ B'.ncard ≤ B.ncard := by
  have key : ∀ C : Finset M, ↑C ⊆ B' → C.card ≤ B.ncard := by
    intro C hC
    by_contra hlt
    -- `r` of the elements have the closure `M`, and there is one more
    obtain ⟨C', hC', hcard⟩ := Finset.exists_subset_card_eq (not_le.1 hlt).le
    obtain ⟨K, hK, h1, h2⟩ := replace h hB.2 fB hB'.1 C'
      ((Finset.coe_subset.2 hC').trans hC) hcard.le
    have : K = ∅ := (ncard_eq_zero (fB.subset hK)).1 (by omega)
    rw [this, union_empty] at h2
    obtain ⟨c, hc, hc'⟩ := Finset.exists_mem_notMem_of_card_lt_card (s := C') (t := C) (by omega)
    exact hB'.1 c (hC hc) (h.mono (by intro x hx; exact ⟨hC (hC' hx), by rintro rfl; exact hc' hx⟩)
      (h2 ▸ mem_univ c))
  have f : B'.Finite := by
    by_contra inf
    obtain ⟨C, hC, hcard⟩ := Set.Infinite.exists_subset_card_eq inf (B.ncard + 1)
    have := key C hC; omega
  refine ⟨f, ?_⟩
  have := key f.toFinset (by simp)
  rwa [← ncard_eq_toFinset_card _ f] at this

lemma basis_le_infinite {B B' : Set M} (hB : IsBasis cl B) (hB' : IsBasis cl B')
    (iB : B.Infinite) : #B' ≤ #B := by
  choose F h1 h2 h3 using fun b : B => h.finitary (hB'.2 ▸ mem_univ b.1 : b.1 ∈ cl B')
  -- the union of the finite sets `F b` is `B'`
  have e : B' = ⋃ b, F b := by
    refine Subset.antisymm (fun c hc => ?_) (iUnion_subset h1)
    by_contra hn
    refine hB'.1 c hc (h.mono (A := ⋃ b, F b) (by intro x hx; exact ⟨iUnion_subset h1 hx, by
      rintro rfl; exact hn hx⟩) (h.idem _ (h.mono (A := B) (fun b hb => ?_) (hB.2 ▸ mem_univ c))))
    exact h.mono (subset_iUnion F ⟨b, hb⟩) (h3 ⟨b, hb⟩)
  have : ℵ₀ ≤ #B := by rw [aleph0_le_mk_iff]; exact iB.to_subtype
  calc #B' = #(⋃ b, F b) := by rw [← e]
    _ ≤ Cardinal.sum fun b => #(F b) := mk_iUnion_le_sum_mk
    _ ≤ Cardinal.sum fun _ : B => ℵ₀ := sum_le_sum _ _ fun b => ((h2 b).mk_lt_aleph0).le
    _ = #B * ℵ₀ := by simp
    _ = #B := mul_eq_left this this aleph0_ne_zero

/-- Two bases have the same cardinality. -/
lemma basis_card {B B' : Set M} (hB : IsBasis cl B) (hB' : IsBasis cl B') : #B = #B' := by
  by_cases f : B.Finite
  · obtain ⟨f', h1⟩ := basis_le_finite h hB hB' f
    obtain ⟨-, h2⟩ := basis_le_finite h hB' hB f'
    rw [← cast_ncard f, ← cast_ncard f', le_antisymm h2 h1]
  · have f' : ¬ B'.Finite := fun f' => f (basis_le_finite h hB' hB f').1
    exact le_antisymm (basis_le_infinite h hB' hB f') (basis_le_infinite h hB hB' f)

end Arche.Lessons.TypesAndTruth.Dimension
