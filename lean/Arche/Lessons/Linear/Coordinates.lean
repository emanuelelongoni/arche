import Mathlib.LinearAlgebra.LinearIndependent.Lemmas
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! Roman I, finite settings and the choice step for arbitrary vector spaces. -/
namespace Arche.Coordinates

abbrev Signal := ℚ × ℚ

def L : Signal := (1, 0)
def R : Signal := (0, 1)
def M : Signal := (1, 1)
def D : Signal := (1, -1)

def old (p : Signal) : Signal := p.1 • L + p.2 • R
def midSide (p : Signal) : Signal := p.1 • M + p.2 • D
def spare (p : ℚ × ℚ × ℚ) : Signal := p.1 • L + midSide p.2

theorem readOld (p : Signal) : old p = p := by
  ext <;> simp [old, L, R]

theorem channels (p : Signal) : midSide p = (p.1 + p.2, p.1 - p.2) := by
  ext <;> simp [midSide, M, D, sub_eq_add_neg]

/-- Add, then subtract, to isolate the two settings. -/
theorem separate (p : Signal) (x y : ℚ) (h : midSide p = (x, y)) :
    p = ((x+y)/2, (x-y)/2) := by
  rw [channels, Prod.mk.injEq] at h
  have add : x+y = 2*p.1 := by rw [← h.1, ← h.2]; ring
  have sub : x-y = 2*p.2 := by rw [← h.1, ← h.2]; ring
  rw [add, sub]
  ext <;> dsimp <;> ring

theorem recover (x y : ℚ) :
    (∃! p, old p = (x, y)) ∧ (∃! p, midSide p = (x, y)) ∧
    old (x, y) = (x, y) ∧ midSide ((x+y)/2, (x-y)/2) = (x, y) := by
  have check : midSide ((x+y)/2, (x-y)/2) = (x, y) := by
    rw [channels]
    ext <;> dsimp <;> ring
  exact ⟨⟨_, readOld (x,y), fun p h => (readOld p).symm.trans h⟩,
    ⟨_, check, fun p h => separate p x y h⟩, readOld _, check⟩

theorem recording :
    (3 : ℚ) • D = (3, -3) ∧ old (8, 2) = (8, 2) ∧ midSide (5, 3) = (8, 2) ∧
    (∀ p, old p = 0 ↔ p = 0) ∧ (∀ p, midSide p = 0 ↔ p = 0) := by
  refine ⟨?_, readOld _, ?_, fun p => by rw [readOld], fun p => ⟨?_, ?_⟩⟩
  · ext <;> norm_num [D]
  · rw [channels]; norm_num
  · intro h
    change p = (0, 0)
    simpa using separate p 0 0 h
  · rintro rfl
    simp [channels]

theorem spareWitness : L ≠ M ∧ L ≠ D ∧ M ≠ D ∧ L ≠ 0 ∧ M ≠ 0 ∧ D ≠ 0 ∧
    (∀ v, ∃ p, spare p = v) ∧ M + D = (2, 0) ∧ M + D = (2 : ℚ) • L ∧
    spare (2, -1, -1) = 0 ∧ spare (0, 0, 0) = 0 ∧
    (¬ ∀ p, spare p = 0 → p = 0) ∧ ¬ Function.Injective spare := by
  have hit : ∀ v, ∃ p, spare p = v := by
    rintro ⟨x, y⟩
    refine ⟨(0, (x+y)/2, (x-y)/2), ?_⟩
    simp [spare, (recover x y).2.2.2]
  have sum : M + D = (2, 0) := by ext <;> norm_num [M, D]
  have pair : M + D = (2 : ℚ) • L := by rw [sum]; ext <;> norm_num [L]
  have muted : spare (2, -1, -1) = 0 := by
    change (2 : ℚ) • L + ((-1 : ℚ) • M + (-1 : ℚ) • D) = 0
    rw [← pair, ← smul_add, neg_one_smul, add_neg_cancel]
  have silent : spare (0, 0, 0) = 0 := by simp [spare, midSide]
  have diff : ((2, -1, -1) : ℚ × ℚ × ℚ) ≠ 0 := by decide
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, hit, sum, pair, muted, silent,
    fun h => diff (h _ muted), fun h => diff (h (muted.trans silent.symm))⟩ <;> decide

/-- Both desks on every input, the recording and the failure test. -/
theorem mix :
    (∀ x y : ℚ, (∃! p, old p = (x, y)) ∧ (∃! p, midSide p = (x, y)) ∧
      old (x, y) = (x, y) ∧ midSide ((x+y)/2, (x-y)/2) = (x, y)) ∧
    ((3 : ℚ) • D = (3, -3) ∧ old (8, 2) = (8, 2) ∧ midSide (5, 3) = (8, 2) ∧
      (∀ p, old p = 0 ↔ p = 0) ∧ (∀ p, midSide p = 0 ↔ p = 0)) ∧
    (L ≠ M ∧ L ≠ D ∧ M ≠ D ∧ L ≠ 0 ∧ M ≠ 0 ∧ D ≠ 0 ∧
      (∀ v, ∃ p, spare p = v) ∧ M + D = (2, 0) ∧ M + D = (2 : ℚ) • L ∧
      spare (2, -1, -1) = 0 ∧ spare (0, 0, 0) = 0 ∧
      (¬ ∀ p, spare p = 0 → p = 0) ∧ ¬ Function.Injective spare) :=
  ⟨recover, recording, spareWitness⟩

theorem labelsMatter : old (5, 3) = (5, 3) ∧ midSide (5, 3) = (8, 2) ∧
    old (5, 3) ≠ midSide (5, 3) := by
  have first := readOld (5, 3)
  have second := recording.2.2.1
  exact ⟨first, second, by rw [first, second]; decide⟩

open Finsupp Submodule Set

variable {K V I : Type*} [Field K] [AddCommGroup V] [Module K V]

theorem subtract (b : I → V) (c d : I →₀ K) :
    linearCombination K b (c-d) = linearCombination K b c - linearCombination K b d := by
  classical
  let s := c.support ∪ d.support
  have pad (f : I →₀ K) (h : f.support ⊆ s) :
      linearCombination K b f = ∑ i ∈ s, f i • b i :=
    Finsupp.sum_of_support_subset f h (fun i a => a • b i) (by simp)
  rw [pad (c-d) Finsupp.support_sub, pad c Finset.subset_union_left,
    pad d Finset.subset_union_right]
  simp only [Finsupp.sub_apply, sub_smul, Finset.sum_sub_distrib]

/-- The basis test. No bound on the number of labels. -/
theorem settings (K : Type*) [Field K] [Module K V] (b : I → V) :
    (span K (range b) = ⊤ ∧ LinearIndependent K b) ↔
      ∀ v, ∃! c : I →₀ K, linearCombination K b c = v := by
  constructor
  · rintro ⟨hs, hi⟩ v
    -- Produce one legal setting.
    have hv : v ∈ span K (range b) := hs.symm ▸ (mem_top : v ∈ (⊤ : Submodule K V))
    rw [← range_linearCombination] at hv
    obtain ⟨d, hd⟩ := hv
    refine ⟨d, hd, fun c hc => ?_⟩
    -- Subtract on the padded support. Apply the zero test there.
    apply sub_eq_zero.mp
    apply (linearIndependent_iff.mp hi) (c-d)
    rw [subtract, hc, hd, sub_self]
  · intro h
    -- Reverse. Existence gives spanning. Only uniqueness at zero is needed.
    refine ⟨?_, linearIndependent_iff.mpr fun c hc => ?_⟩
    · rw [← range_linearCombination, eq_top_iff]
      exact fun v _ => (h v).exists
    · exact (h 0).unique hc (map_zero _)

/-- The first label is true. Read a pair of entries in exactly this order. -/
def sliderPair (l r : Signal) (i : Bool) : Signal := if i then l else r

theorem pairSum (l r : Signal) (c : Bool →₀ ℚ) :
    linearCombination ℚ (sliderPair l r) c = c true • l + c false • r := by
  rw [linearCombination_apply,
    Finsupp.sum_of_support_subset c (Finset.subset_univ _) _ (by simp), Fintype.sum_bool]
  rfl

theorem pairTest (l r : Signal)
    (test : ∀ v : Signal, ∃! p : Signal, p.1 • l + p.2 • r = v) :
    span ℚ (range (sliderPair l r)) = ⊤ ∧ LinearIndependent ℚ (sliderPair l r) := by
  apply (settings ℚ _).mpr
  intro v
  obtain ⟨p, hp, hu⟩ := test v
  -- Assign the pair back to its two labels.
  refine ⟨equivFunOnFinite.symm (fun i : Bool => if i then p.1 else p.2), ?_, ?_⟩
  · dsimp only
    rw [pairSum]
    exact hp
  · intro c hc
    rw [pairSum] at hc
    -- Read both entries from a competing setting.
    have h := hu (c true, c false) hc
    ext i
    cases i
    · exact congrArg Prod.snd h
    · exact congrArg Prod.fst h

theorem bothBases :
    (span ℚ (range (sliderPair L R)) = ⊤ ∧ LinearIndependent ℚ (sliderPair L R)) ∧
    (span ℚ (range (sliderPair M D)) = ⊤ ∧ LinearIndependent ℚ (sliderPair M D)) :=
  ⟨pairTest L R fun v => (recover v.1 v.2).1,
   pairTest M D fun v => (recover v.1 v.2).2.1⟩

theorem emptyDesk (K : Type*) [Field K] [Module K V] (v : Empty → V) [Subsingleton V] :
    span K (range v) = ⊤ ∧ LinearIndependent K v := by
  apply (settings K v).mpr
  intro x
  refine ⟨0, ?_, ?_⟩
  · dsimp only
    rw [map_zero]
    exact Subsingleton.elim _ _
  · intro c _
    ext i
    exact isEmptyElim i

/-- Inspect a finite part of a chain union inside just one candidate. -/
theorem gather {C : Set (Set V)} (chain : IsChain (· ⊆ ·) C) (ne : C.Nonempty)
    (hi : ∀ B ∈ C, LinearIndepOn K id B) : LinearIndepOn K id (⋃₀ C) := by
  apply linearIndepOn_of_finite
  intro t ht ft
  obtain ⟨B, hB, hsub⟩ :=
    DirectedOn.exists_mem_subset_of_finite_of_subset_sUnion ne chain.directedOn ft ht
  exact (hi B hB).mono hsub

/-- Use Zorn only to take a maximal member, then test vectors outside its span. -/
theorem between (J A : Set V) (hj : LinearIndepOn K id J) (hja : J ⊆ A)
    (ha : span K A = ⊤) :
    ∃ B, J ⊆ B ∧ B ⊆ A ∧ LinearIndepOn K id B ∧ span K B = ⊤ := by
  let P := {B : Set V | B ⊆ A ∧ LinearIndepOn K id B}
  have bound : ∀ C ⊆ P, IsChain (· ⊆ ·) C → C.Nonempty → ∃ U ∈ P, ∀ B ∈ C, B ⊆ U := by
    intro C hc chain ne
    exact ⟨⋃₀ C, ⟨sUnion_subset fun _ h => (hc h).1,
      gather chain ne fun _ h => (hc h).2⟩, fun _ h => subset_sUnion_of_mem h⟩
  obtain ⟨B, hJB, maxB⟩ := zorn_subset_nonempty P bound J ⟨hja, hj⟩
  refine ⟨B, hJB, maxB.prop.1, maxB.prop.2, ?_⟩
  have cover : A ⊆ span K B := by
    intro v hv
    by_contra outside
    have larger : insert v B ∈ P :=
      ⟨insert_subset hv maxB.prop.1, maxB.prop.2.id_insert outside⟩
    exact outside (subset_span (maxB.mem_of_prop_insert larger))
  exact top_unique (ha ▸ (span_le.mpr cover : span K A ≤ span K B))

def pulse (i k : ℕ) : ℚ := if i = k then 1 else 0

/-- Solo position k. Check both cases of support membership. -/
theorem solo (c : ℕ →₀ ℚ) (k : ℕ) : linearCombination ℚ pulse c k = c k := by
  rw [linearCombination_apply, Finsupp.sum, Finset.sum_apply, Finset.sum_eq_single k]
  · simp [pulse]
  · intro i _ h
    simp [pulse, h]
  · intro hk
    simp [Finsupp.notMem_support_iff.mp hk]

theorem independent : LinearIndependent ℚ pulse := by
  refine linearIndependent_iff.mpr fun c h => ?_
  ext k
  rw [← solo, h]
  rfl

theorem tracks (v : ℕ → ℚ) :
    v ∈ span ℚ (range pulse) ↔ (Function.support v).Finite := by
  rw [← range_linearCombination]
  constructor
  · rintro ⟨c, rfl⟩
    refine c.support.finite_toSet.subset fun k hk => ?_
    change linearCombination ℚ pulse c k ≠ 0 at hk
    rw [solo] at hk
    exact Finsupp.mem_support_iff.mpr hk
  · intro hv
    refine ⟨Finsupp.ofSupportFinite v hv, ?_⟩
    funext k
    rw [solo]
    rfl

theorem missed : (fun _ : ℕ => (1 : ℚ)) ∉ span ℚ (range pulse) := by
  rw [← range_linearCombination]
  rintro ⟨c, hc⟩
  obtain ⟨k, hk⟩ := Infinite.exists_notMem_finset c.support
  have h := congrFun hc k
  rw [solo, Finsupp.notMem_support_iff.mp hk] at h
  exact zero_ne_one h

theorem track : LinearIndependent ℚ pulse ∧
    (∀ v : ℕ → ℚ, v ∈ span ℚ (range pulse) ↔ (Function.support v).Finite) ∧
    (fun _ : ℕ => (1 : ℚ)) ∉ span ℚ (range pulse) :=
  ⟨independent, tracks, missed⟩

end Arche.Coordinates
