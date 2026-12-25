import Arche.Lessons.First.W4Topology.Kuratowski
import Arche.Lessons.Rings.MaximalIdeals
import Mathlib.RingTheory.Spectrum.Prime.Topology
import Mathlib.Tactic

/-! # When does a prime ideal touch a set of prime ideals?

Certificate for `ring.spec.touching.proof`. The operation `c` is defined by the intersection of
prime ideals alone. The topology comes from Kuratowski's rules (`top.nearness.kuratowski`), not from
Mathlib's topology on the spectrum. At the end the two are shown to be the same. -/

namespace Arche.Lessons.Next.N1Shape.Touching

open Set Topology Arche.Lessons.First.W4Topology.Kuratowski

universe u
variable {R : Type u} [CommRing R]

/-- `⋂ A`: the elements that lie in every prime ideal of `A`. -/
def common (A : Set (PrimeSpectrum R)) : Ideal R where
  carrier := {x | ∀ P ∈ A, x ∈ P.asIdeal}
  zero_mem' P _ := P.asIdeal.zero_mem
  add_mem' ha hb P hP := P.asIdeal.add_mem (ha P hP) (hb P hP)
  smul_mem' r _ ha P hP := P.asIdeal.mul_mem_left r (ha P hP)

theorem mem_common {A : Set (PrimeSpectrum R)} {x : R} :
    x ∈ common A ↔ ∀ P ∈ A, x ∈ P.asIdeal := Iff.rfl

/-- `P` touches `A` if `⋂ A ⊆ P`. -/
def Touches (P : PrimeSpectrum R) (A : Set (PrimeSpectrum R)) : Prop := common A ≤ P.asIdeal

/-- The set of all points that touch `A`. -/
def c (A : Set (PrimeSpectrum R)) : Set (PrimeSpectrum R) := {P | Touches P A}

/-- The prime ideals that contain `I`. -/
def V (I : Ideal R) : Set (PrimeSpectrum R) := {P | I ≤ P.asIdeal}

/-- The prime ideals that do not contain `a`. -/
def D (a : R) : Set (PrimeSpectrum R) := {P | a ∉ P.asIdeal}

theorem common_empty : common (∅ : Set (PrimeSpectrum R)) = ⊤ :=
  top_unique fun _ _ _ hP => hP.elim

theorem common_anti {A B : Set (PrimeSpectrum R)} (h : A ⊆ B) : common B ≤ common A :=
  fun _ hx P hP => hx P (h hP)

/-- Step 1. -/
theorem c_empty : c (∅ : Set (PrimeSpectrum R)) = ∅ := by
  apply eq_empty_of_forall_notMem
  intro P hP
  apply P.isPrime.ne_top
  exact top_unique (common_empty (R := R) ▸ hP)

/-- Step 1. -/
theorem subset_c (A : Set (PrimeSpectrum R)) : A ⊆ c A := fun P hP _ hx => hx P hP

/-- Step 1. -/
theorem common_c (A : Set (PrimeSpectrum R)) : common (c A) = common A :=
  le_antisymm (common_anti (subset_c A)) fun _ hx _ hP => hP hx

/-- Step 1. -/
theorem c_c (A : Set (PrimeSpectrum R)) : c (c A) = c A := by
  ext P
  change common (c A) ≤ _ ↔ common A ≤ _
  rw [common_c]

/-- Step 2: the fourth rule. -/
theorem c_union (A B : Set (PrimeSpectrum R)) : c (A ∪ B) = c A ∪ c B := by
  apply Subset.antisymm
  · intro P hP
    by_contra h
    obtain ⟨hA, hB⟩ := not_or.1 h
    obtain ⟨f, hf, hfP⟩ := not_le_iff_exists_mem_notMem.1 (show ¬ common A ≤ P.asIdeal from hA)
    obtain ⟨g, hg, hgP⟩ := not_le_iff_exists_mem_notMem.1 (show ¬ common B ≤ P.asIdeal from hB)
    have hfg : f * g ∈ common (A ∪ B) := by
      rintro Q (hQ | hQ)
      · exact Q.asIdeal.mul_mem_right g (hf Q hQ)
      · exact Q.asIdeal.mul_mem_left f (hg Q hQ)
    exact (P.isPrime.mem_or_mem (hP hfg)).elim hfP hgP
  · rintro P (hP | hP)
    · exact (common_anti subset_union_left).trans hP
    · exact (common_anti subset_union_right).trans hP

theorem rules : Rules (c : Set (PrimeSpectrum R) → Set (PrimeSpectrum R)) :=
  ⟨c_empty, subset_c, c_c, c_union⟩

/-- Step 3: the fixed sets are the sets `V I`. -/
theorem fixed_iff (A : Set (PrimeSpectrum R)) : c A = A ↔ ∃ I : Ideal R, A = V I := by
  constructor
  · intro h
    exact ⟨common A, h.symm⟩
  · rintro ⟨I, rfl⟩
    have hI : I ≤ common (V I) := fun x hx P hP => hP hx
    exact Subset.antisymm (fun P hP => hI.trans hP) (subset_c _)

/-- Step 4. -/
theorem compl_D (a : R) : (D a)ᶜ = V (Ideal.span {a}) := by
  ext P
  change ¬ a ∉ P.asIdeal ↔ Ideal.span {a} ≤ P.asIdeal
  rw [not_not, Ideal.span_singleton_le_iff_mem]

/-- Step 4. -/
theorem compl_V (I : Ideal R) : (V I)ᶜ = ⋃ a ∈ I, D a := by
  ext P
  simp only [mem_iUnion, exists_prop]
  exact not_le_iff_exists_mem_notMem (p := I) (q := P.asIdeal)

/-- Step 4. -/
theorem D_inter (a b : R) : D a ∩ D b = D (a * b) := by
  ext P
  change a ∉ P.asIdeal ∧ b ∉ P.asIdeal ↔ a * b ∉ P.asIdeal
  rw [P.isPrime.mul_mem_iff_mem_or_mem, not_or]

/-- Step 5: `⋂ {Q} = Q`. -/
theorem common_singleton (Q : PrimeSpectrum R) : common {Q} = Q.asIdeal := by
  ext x
  exact ⟨fun h => h Q rfl, fun h P hP => by rwa [mem_singleton_iff.1 hP]⟩

/-- Step 5. -/
theorem touches_singleton (P Q : PrimeSpectrum R) : Touches P {Q} ↔ Q.asIdeal ≤ P.asIdeal := by
  unfold Touches
  rw [common_singleton]

/-- Step 5. -/
theorem fixed_singleton (P : PrimeSpectrum R) : c {P} = {P} ↔ P.asIdeal.IsMaximal := by
  constructor
  · intro h
    by_contra hmax
    obtain ⟨M, hM, hle⟩ := Arche.Rings.MaximalIdeals.above P.asIdeal P.isPrime.ne_top
    have hmem : (⟨M, hM.isPrime⟩ : PrimeSpectrum R) ∈ c {P} := (touches_singleton _ _).2 hle
    rw [h, mem_singleton_iff] at hmem
    exact hmax (hmem ▸ hM)
  · intro h
    refine Subset.antisymm (fun Q hQ => ?_) (subset_c _)
    exact PrimeSpectrum.ext (h.eq_of_le Q.isPrime.ne_top ((touches_singleton _ _).1 hQ)).symm

/-- Certifies `ring.spec.touching.proof`, parts (a), (b) and (c). -/
theorem touching (R : Type u) [CommRing R] :
    Rules (c : Set (PrimeSpectrum R) → Set (PrimeSpectrum R)) ∧
    (∃! t : TopologicalSpace (PrimeSpectrum R), ∀ A, @closure _ t A = c A) ∧
    ∀ t : TopologicalSpace (PrimeSpectrum R), (∀ A, @closure _ t A = c A) →
      (∀ F, IsClosed[t] F ↔ ∃ I : Ideal R, F = V I) ∧
      (∀ a : R, IsOpen[t] (D a)) ∧
      (∀ U, IsOpen[t] U → ∃ S : Set R, U = ⋃ a ∈ S, D a) ∧
      (∀ a b : R, D a ∩ D b = D (a * b)) ∧
      (∀ P Q : PrimeSpectrum R, Touches P {Q} ↔ Q.asIdeal ≤ P.asIdeal) ∧
      ∀ P : PrimeSpectrum R, IsClosed[t] {P} ↔ P.asIdeal.IsMaximal := by
  obtain ⟨h1, h2⟩ := kuratowski.{u}.2 (PrimeSpectrum R) c rules
  refine ⟨rules, h1, fun t ht => ?_⟩
  have closed : ∀ F, IsClosed[t] F ↔ ∃ I : Ideal R, F = V I := fun F =>
    (h2 t ht F).trans (fixed_iff F)
  refine ⟨closed, fun a => ?_, fun U hU => ?_, D_inter, touches_singleton,
    fun P => (h2 t ht _).trans (fixed_singleton P)⟩
  · rw [← @isClosed_compl_iff _ t]
    exact (closed _).2 ⟨_, compl_D a⟩
  · rw [← @isClosed_compl_iff _ t] at hU
    obtain ⟨I, hI⟩ := (closed _).1 hU
    exact ⟨I, by rw [← compl_compl U, hI, compl_V]; rfl⟩

/-- In Mathlib's topology on the spectrum the closure is `c` as well. So it is the topology of the
theorem. -/
theorem closure_eq (A : Set (PrimeSpectrum R)) : closure A = c A := by
  have h : ∀ F : Set (PrimeSpectrum R), IsClosed F ↔ c F = F := fun F =>
    (PrimeSpectrum.isClosed_iff_zeroLocus_ideal F).trans (fixed_iff F).symm
  apply Subset.antisymm
  · exact closure_minimal (subset_c A) ((h _).2 (c_c A))
  · rw [← (h _).1 (isClosed_closure (s := A))]
    exact rules.mono subset_closure

end Arche.Lessons.Next.N1Shape.Touching
