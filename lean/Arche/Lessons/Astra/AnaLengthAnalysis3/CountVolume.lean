import Mathlib

/-! Count the cosets of the integer matrix image using two exact Borel tilings. -/

set_option autoImplicit false

namespace Arche.Lessons.Astra.AnaLengthAnalysis3.CountVolume

open Set MeasureTheory Matrix
open scoped ENNReal Function

noncomputable section

abbrev Z (n : ℕ) := Fin n → ℤ
abbrev V (n : ℕ) := Fin n → ℝ
variable {n : ℕ}

def embed : Z n →+ V n where
  toFun v i := (v i : ℝ)
  map_zero' := by ext; simp
  map_add' := by intros; ext; simp

def shift (v : Z n) (E : Set (V n)) := {x | x - embed v ∈ E}

def Tile (L : AddSubgroup (Z n)) (E : Set (V n)) : Prop :=
  MeasurableSet E ∧ ∀ x : V n, ∃! v : L, x - embed v.val ∈ E

private lemma shift_meas (v : Z n) {E : Set (V n)} (h : MeasurableSet E) :
    MeasurableSet (shift v E) := h.preimage (measurable_id.sub measurable_const)

private lemma shift_vol (v : Z n) (E : Set (V n)) : volume (shift v E) = volume E := by
  simpa only [shift, sub_eq_add_neg, preimage] using measure_preimage_add_right volume (-embed v) E

private lemma by_parts {L : AddSubgroup (Z n)} {E F : Set (V n)}
    (he : MeasurableSet E) (hf : Tile L F) :
    volume E = ∑' l : L, volume (E ∩ shift l.val F) := by
  let D := fun l : L => E ∩ shift l.val F
  have eq : E = ⋃ l : L, D l := by
    refine Subset.antisymm (fun x hx => ?_) (iUnion_subset fun _ => inter_subset_left)
    obtain ⟨l,hl,-⟩ := hf.2 x
    exact mem_iUnion.mpr ⟨l,hx,hl⟩
  have dis : Pairwise (Disjoint on D) := by
    intro l k ne
    exact disjoint_left.mpr fun x h g => ne ((hf.2 x).unique h.2 g.2)
  exact (congrArg volume eq).trans (measure_iUnion dis fun l => he.inter (shift_meas l.val hf.1))

/-- Step 1. Cut into intersections, translate each piece and sum over the opposite shifts. -/
theorem equal_volume {L : AddSubgroup (Z n)} {E F : Set (V n)}
    (he : Tile L E) (hf : Tile L F) : volume E = volume F := by
  rw [by_parts he.1 hf, by_parts hf.1 he, ← (Equiv.neg L).tsum_eq (fun l : L =>
    volume (F ∩ shift l.val E))]
  apply tsum_congr
  intro l
  rw [← shift_vol (-l.val) (E ∩ shift l.val F)]
  apply congrArg volume
  ext x
  simp [shift, sub_eq_add_neg, and_comm]

def Q (n : ℕ) : Set (V n) := univ.pi (fun _ => Ico (0 : ℝ) 1)

lemma Q_meas : MeasurableSet (Q n) := MeasurableSet.univ_pi fun _ => measurableSet_Ico

lemma Q_vol : volume (Q n) = 1 := by
  unfold Q
  rw [Real.volume_pi_Ico (a := fun _ => 0) (b := fun _ => 1)]
  simp

lemma cube (x : V n) : ∃! v : Z n, x - embed v ∈ Q n := by
  refine ⟨fun i => ⌊x i⌋, fun i _ => ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩, ?_⟩
  intro v hv
  funext i
  have h : x i - (v i : ℝ) ∈ Ico (0 : ℝ) 1 := hv i trivial
  exact (Int.floor_eq_iff.mpr ⟨sub_nonneg.mp h.1, by linarith [h.2]⟩).symm

def lattice (A : Matrix (Fin n) (Fin n) ℤ) := A.mulVecLin.range.toAddSubgroup

def linear (A : Matrix (Fin n) (Fin n) ℤ) := ((Int.castRingHom ℝ).mapMatrix A).mulVecLin

lemma det_linear (A : Matrix (Fin n) (Fin n) ℤ) : LinearMap.det (linear A) = (A.det : ℝ) := by
  rw [linear, Matrix.det_mulVecLin, ← RingHom.map_det]
  rfl

lemma compat (A : Matrix (Fin n) (Fin n) ℤ) (v : Z n) :
    linear A (embed v) = embed (A.mulVecLin v) := by
  funext i
  exact ((Int.castRingHom ℝ).map_mulVec A v i).symm

/-- Step 2. Carry the integer cubes through the invertible real linear map. -/
theorem first (A : Matrix (Fin n) (Fin n) ℤ) (h : A.det ≠ 0) :
    Tile (lattice A) (linear A '' Q n) ∧ volume (linear A '' Q n) = ENNReal.ofReal |(A.det : ℝ)| := by
  have hn : LinearMap.det (linear A) ≠ 0 := by rw [det_linear]; exact_mod_cast h
  let e := (linear A).equivOfDetNeZero hn
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · exact e.toContinuousLinearEquiv.toHomeomorph.measurableEmbedding.measurableSet_image' Q_meas
  · intro x
    obtain ⟨y,rfl⟩ := e.surjective x
    obtain ⟨v,hv,un⟩ := cube y
    refine ⟨⟨_,show A.mulVecLin v ∈ lattice A from ⟨v,rfl⟩⟩, ?_, ?_⟩
    · exact ⟨_,hv,by rw [map_sub, compat]; rfl⟩
    · rintro ⟨w,z,rfl⟩ ⟨q,hq,hq'⟩
      have eq : q = y - embed z := by
        apply e.injective
        change linear A q = linear A _
        rw [map_sub, compat]
        exact hq'
      apply Subtype.ext
      exact congrArg A.mulVecLin (un z (by rw [eq] at hq; exact hq))
  · rw [volume.addHaar_image_linearMap, Q_vol, mul_one, det_linear]

/-- One shifted cube per coset, with the representative chosen by Quotient.out. -/
def reps (L : AddSubgroup (Z n)) : Set (V n) :=
  ⋃ q : Z n ⧸ L, shift q.out (Q n)

private lemma decomp (L : AddSubgroup (Z n)) (v : Z n) :
    ∃! l : L, ∃ q : Z n ⧸ L, q.out + l.val = v := by
  let c : Z n ⧸ L := v
  have hc : (c.out : Z n ⧸ L) = (v : Z n ⧸ L) := QuotientAddGroup.out_eq' c
  let l : L := ⟨-c.out + v, QuotientAddGroup.eq.mp hc⟩
  have hl : c.out + l.val = v := add_neg_cancel_left _ _
  refine ⟨l, ⟨c,hl⟩, ?_⟩
  rintro k ⟨q,hq⟩
  have e : c = q := by
    change (v : Z n ⧸ L) = q
    rw [← hq, QuotientAddGroup.mk_add_of_mem _ k.property, QuotientAddGroup.out_eq']
  apply Subtype.ext
  apply add_left_cancel (a := c.out)
  rw [hl,e,hq]

/-- Step 3. Countable additivity gives the extended cardinal, even before
we know that the index is finite. -/
theorem second (L : AddSubgroup (Z n)) :
    Tile L (reps L) ∧ volume (reps L) = (ENat.card (Z n ⧸ L) : ℝ≥0∞) := by
  let F := fun q : Z n ⧸ L => shift q.out (Q n)
  have hm (q) : MeasurableSet (F q) := shift_meas _ Q_meas
  refine ⟨⟨MeasurableSet.iUnion hm, ?_⟩, ?_⟩
  · intro x
    obtain ⟨v,hv,un⟩ := cube x
    have iff (l : L) : x - embed l.val ∈ reps L ↔ ∃ q : Z n ⧸ L, q.out + l.val = v := by
      unfold reps
      rw [mem_iUnion]
      apply exists_congr
      intro q
      change x - embed l.val - embed q.out ∈ Q n ↔ _
      rw [sub_sub, add_comm (embed l.val), ← map_add]
      exact ⟨un _,fun e => by rw [e]; exact hv⟩
    simp_rw [iff]
    exact decomp L v
  · have dis : Pairwise (Disjoint on F) := by
      intro p q ne
      refine disjoint_left.mpr fun x hp hq => ne ?_
      have e : p.out = q.out := (cube x).unique hp hq
      exact (QuotientAddGroup.out_eq' p).symm.trans
        ((congrArg (QuotientAddGroup.mk (s := L)) e).trans (QuotientAddGroup.out_eq' q))
    change volume (⋃ q, F q) = _
    rw [measure_iUnion dis hm]
    simp only [F, shift_vol, Q_vol, ENNReal.tsum_const, mul_one]

/-- The number of cosets is forced by the equality of the two tile volumes. -/
theorem certificate (A : Matrix (Fin n) (Fin n) ℤ) (h : A.det ≠ 0) :
    (lattice A).index = A.det.natAbs := by
  obtain ⟨t₁,v₁⟩ := first A h
  obtain ⟨t₂,v₂⟩ := second (lattice A)
  have eq := (v₂.symm.trans (equal_volume t₂ t₁)).trans v₁
  have fin : Finite (Z n ⧸ lattice A) := by
    by_contra! hi
    rw [ENat.card_eq_top.mpr hi] at eq
    simp at eq
  rw [ENat.card_eq_coe_natCard] at eq
  rw [AddSubgroup.index_eq_card]
  have hcast : |(A.det : ℝ)| = (A.det.natAbs : ℝ) := by simp
  rw [hcast, ENNReal.ofReal_natCast] at eq
  exact_mod_cast eq

end
end Arche.Lessons.Astra.AnaLengthAnalysis3.CountVolume
