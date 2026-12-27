import Mathlib

/-! Local geometry of the two-triangle band in Step 1 of top.knots.seifert.proof.
The planar chart can be any nonsingular affine change of coordinates. -/
namespace Arche.Lessons.Astra.TopKnotsLTopologyCategories1.Band
open Set Topology
noncomputable section

abbrev Plane := ℝ × ℝ
abbrev Space := Plane × ℝ
abbrev Chart := Plane ≃ᵃ[ℝ] Plane

def I : Set ℝ := Icc 0 1
def square : Set Plane := I ×ˢ I
def first : Set Plane := {p | 0 ≤ p.2 ∧ p.2 ≤ p.1 ∧ p.1 ≤ 1}
def second : Set Plane := {p | 0 ≤ p.1 ∧ p.1 ≤ p.2 ∧ p.2 ≤ 1}

lemma triangles : square = first ∪ second ∧
    first ∩ second = (fun t : ℝ => (t,t)) '' I := by
  constructor
  · ext ⟨x,y⟩
    simp only [square,mem_prod,I,mem_Icc,mem_union,first,second,mem_ofPred_eq]
    constructor
    · rintro ⟨⟨hx,hx'⟩,hy,hy'⟩
      rcases le_total y x with le|le
      · exact .inl ⟨hy,le,hx'⟩
      · exact .inr ⟨hx,le,hy'⟩
    · rintro (⟨a,b,c⟩|⟨a,b,c⟩) <;> constructor <;> constructor <;> linarith
  · ext ⟨x,y⟩
    constructor
    · rintro ⟨⟨hy,h,hx⟩,⟨z,k,_⟩⟩
      exact ⟨x,⟨z,hx⟩,Prod.ext rfl (le_antisymm k h)⟩
    · rintro ⟨t,⟨l,h⟩,e⟩
      rw [← e]
      exact ⟨⟨l,le_rfl,h⟩,l,le_rfl,h⟩

/-- The first upward strand has height 2 when high, 1 when under. -/
def height (high : Bool) (y : ℝ) := if high then 2-y else 1+y

def band (e : Chart) (high : Bool) (p : Plane) : Space :=
  (e (p.1, |p.1-p.2|),height high p.2)

variable (e : Chart) (high : Bool)

theorem embedding : IsEmbedding (band e high) := by
  let recover : Space → Plane := fun p =>
    ((e.symm p.1).1, if high then 2-p.2 else p.2-1)
  have inv : Function.LeftInverse recover (band e high) := by
    intro p
    cases high <;> simp [recover,band,height]
  apply inv.isEmbedding
  · have := e.symm.continuous_of_finiteDimensional
    cases high <;> simp only [recover, Bool.false_eq_true, ite_false, ite_true] <;> fun_prop
  · have := e.continuous_of_finiteDimensional
    unfold band height
    cases high <;> simp only [Bool.false_eq_true, ite_false, ite_true] <;> fun_prop

def horiz : Plane →ᵃ[ℝ] ℝ := AffineMap.fst
def vert : Plane →ᵃ[ℝ] ℝ := AffineMap.snd

def face (right : Bool) : Plane →ᵃ[ℝ] Space :=
  (e.toAffineMap.comp (horiz.prod (if right then horiz - vert else vert - horiz))).prod
    (if high then AffineMap.const ℝ Plane 2 - vert else AffineMap.const ℝ Plane 1 + vert)

/-- The two triangular halves are affine, meeting precisely on the lower-left
to lower-right segment. -/
theorem pieces :
    EqOn (band e high) (face e high true) first ∧
    EqOn (band e high) (face e high false) second ∧
    band e high '' first ∩ band e high '' second =
      (fun t => (e (t,0),height high t)) '' I := by
  refine ⟨?_,?_,?_⟩
  · intro p hp
    rw [band,abs_of_nonneg (sub_nonneg.mpr hp.2.1)]
    cases high <;> rfl
  · intro p hp
    rw [band,abs_of_nonpos (sub_nonpos.mpr hp.2.1), neg_sub]
    cases high <;> rfl
  · rw [← image_inter (embedding e high).injective, triangles.2, image_image]
    simp [band]

lemma heights {t : ℝ} (ht : t ∈ I) : 1 ≤ height high t ∧ height high t ≤ 2 := by
  rcases ht with ⟨l,h⟩
  cases high <;> simp [height] <;> constructor <;> linarith

theorem above : band e high '' square ⊆ {p : Space | 1 ≤ p.2 ∧ p.2 ≤ 2} := by
  rintro _ ⟨p,hp,rfl⟩
  exact heights high hp.2

/-- Positions along the two attachments, increasing in the direction
of the smoothed arcs. -/
def edge (right : Bool) (t : ℝ) : Plane :=
  if right then (1,1-t) else (0,t)

lemma edge_mem (right : Bool) {t : ℝ} (ht : t ∈ I) : edge right t ∈ square := by
  rcases ht with ⟨l,h⟩
  cases right <;> simp [edge,square,I] <;> constructor <;> linarith

lemma edge_rule (right : Bool) {t : ℝ} (ht : t ∈ I) :
    band e high (edge right t) =
      (e (if right then 1 else 0,t),height high (edge right t).2) := by
  cases right <;> simp [band,edge,abs_of_nonneg ht.1]

/-- Full wall from a disc at height b up to the tilted attachment. -/
def wall (right : Bool) (b : ℝ) : Set Space :=
  {p | ∃ t ∈ I, p.1 = e (if right then 1 else 0,t) ∧
    b ≤ p.2 ∧ p.2 ≤ height high (edge right t).2}

theorem attachment (right : Bool) {b : ℝ} (hb : b < 0) :
    (band e high '' square) ∩ wall e high right b =
      (fun t => band e high (edge right t)) '' I := by
  ext p
  constructor
  · rintro ⟨⟨⟨x,y⟩,h,rfl⟩,t,ht,eq,_⟩
    change e (x,|x-y|) = _ at eq
    have a := Prod.mk.inj (e.injective eq)
    have hy : y ∈ I := h.2
    refine ⟨t,ht,congrArg (band e high) ?_⟩
    obtain ⟨rfl,rfl⟩ := a
    cases right
    · simp [edge,abs_of_nonneg hy.1]
    · simp [edge,abs_of_nonneg (sub_nonneg.mpr hy.2)]
  · rintro ⟨t,ht,rfl⟩
    refine ⟨⟨_,edge_mem right ht,rfl⟩,t,ht,?_,?_,le_rfl⟩
    · exact congrArg Prod.fst (edge_rule e high right ht)
    · exact (le_trans (by linarith : b ≤ 1) (heights high (edge_mem right ht).2).1)

/-- Counterclockwise traversal of the model square gives two upward strands
and the two attachments in the direction opposite to the disc boundaries. -/
theorem orientation (t : ℝ) (ht : t ∈ I) :
    band e high (t,0) = (e (t,t),height high 0) ∧
    band e high (1,t) = (e (1,1-t),height high t) ∧
    band e high (1-t,1) = (e (1-t,t),height high 1) ∧
    band e high (0,1-t) = (e (0,1-t),height high (1-t)) ∧
    |height high 0 - height high 1| = 1 := by
  cases high <;> norm_num [band,height,abs_of_nonneg ht.1,
    abs_of_nonneg (sub_nonneg.mpr ht.2), abs_of_nonpos (sub_nonpos.mpr ht.2)]

theorem disc : Nonempty (square ≃ₜ (band e high '' square)) ∧
    IsCompact (band e high '' square) ∧
    Disjoint (band e high '' square) {p : Space | p.2 ≤ 0} := by
  refine ⟨⟨(embedding e high).homeomorphImage square⟩,
    (isCompact_Icc.prod isCompact_Icc).image (embedding e high).continuous,?_⟩
  exact Set.disjoint_left.mpr fun _ hp h => not_lt_of_ge h (lt_of_lt_of_le zero_lt_one (above e high hp).1)

def patch (l r : ℝ) := (band e high '' square) ∪ wall e high false l ∪ wall e high true r

lemma projects (l r : ℝ) (p : Space) (hp : p ∈ patch e high l r) :
    p.1 ∈ e '' square := by
  rcases hp with ((⟨⟨x,y⟩,⟨⟨a,b⟩,c,d⟩,rfl⟩ | ⟨t,ht,h,_⟩) | ⟨t,ht,h,_⟩)
  · refine ⟨(x,|x-y|),⟨⟨a,b⟩,abs_nonneg _,abs_le.mpr ⟨?_,?_⟩⟩,rfl⟩ <;>
      dsimp at * <;> linarith
  · exact ⟨(0,t),⟨⟨le_rfl,zero_le_one⟩,ht⟩,h.symm⟩
  · exact ⟨(1,t),⟨⟨zero_le_one,le_rfl⟩,ht⟩,h.symm⟩

theorem separate (e' : Chart) (high' : Bool) (l r l' r' : ℝ)
    (h : Disjoint (e '' square) (e' '' square)) :
    Disjoint (patch e high l r) (patch e' high' l' r') :=
  Set.disjoint_left.mpr fun p a b => Set.disjoint_left.mp h
    (projects e high l r p a) (projects e' high' l' r' p b)

theorem local_band : (type_of% triangles) ∧ (type_of% embedding) ∧ (type_of% pieces) ∧
    (type_of% above) ∧ (type_of% attachment) ∧ (type_of% orientation) ∧
    (type_of% disc) ∧ (type_of% separate) :=
  ⟨triangles,embedding,pieces,above,attachment,orientation,disc,separate⟩

end
end Arche.Lessons.Astra.TopKnotsLTopologyCategories1.Band
