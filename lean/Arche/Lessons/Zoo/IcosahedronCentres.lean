import Mathlib
import Arche.Lessons.Linear.SolidModels
import Arche.Lessons.Zoo.IcosahedronCells

namespace Arche.Lessons.Zoo.IcosahedronRotations
open Matrix MulAction Arche.Lessons.Linear RotationGroupsOfSolids
open scoped Pointwise
attribute [local instance] RotationGroupsOfSolids.action
noncomputable section
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 100000
local notation "V" => (Fin 3 → ℝ)
local notation "G" => (Rot ico)
local notation "φ" => Real.goldenRatio
attribute [local instance] vectorAction
attribute [local instance] cellAction

-- census (i)
/-- grp.zoo.a5-icosahedron.proof-act-on-five-inscribed-cubes. Average of the corners. -/
def centre (n : ℕ) (s : Set V) : V := (1/(n:ℝ)) • ∑ᶠ x ∈ s, x

/-- grp.zoo.a5-icosahedron.proof-act-on-five-inscribed-cubes. An edge average. -/
theorem midpoint {x y : V} (e : edge x y) :
    centre 2 {x,y} = (1/2:ℝ) • (x+y) := by
  unfold centre
  rw [finsum_mem_insert _ (show x ∉ ({y} : Set V) from apart e) (Set.finite_singleton _),
    finsum_mem_singleton]
  norm_num

/-- grp.zoo.a5-icosahedron.proof-act-on-five-inscribed-cubes. Equivariance of averaging. -/
theorem centreMove (n : ℕ) (g : G) {s : Set V} (h : s.Finite) :
    centre n (g • s) = g • centre n s := by
  change centre n (g.val.val.mulVec '' s) = g.val.val *ᵥ centre n s
  unfold centre
  have inj : Function.Injective g.val.val.mulVec := MulAction.injective g
  rw [finsum_mem_image inj.injOn,mulVec_smul]
  exact congrArg _ (g.val.val.mulVecLin.toAddMonoidHom.map_finsum_mem (fun x => x) h).symm

/-- grp.zoo.a5-icosahedron.proof-act-on-five-inscribed-cubes. The diagonal face centre. -/
def c₀ : V := fun _ => (1+φ)/3
/-- grp.zoo.a5-icosahedron.proof-act-on-five-inscribed-cubes. The vertical midpoint. -/
def z : V := ![0,0,φ]

/-- grp.zoo.a5-icosahedron.proof-act-on-five-inscribed-cubes. The corner sum for the positive face. -/
theorem faceSum : centre 3 F₀ = c₀ := by
  have a : u 0 ∉ ({u 1,u 5} : Set V) := by simp [u,funext_iff,Fin.forall_fin_succ]
  have b : u 1 ∉ ({u 5} : Set V) := by norm_num [u,funext_iff,Fin.forall_fin_succ]
  rw [F₀,centre,finsum_mem_insert _ a (by simp),finsum_mem_insert _ b (by simp),finsum_mem_singleton]
  funext i; fin_cases i <;> norm_num [u,c₀] <;> ring

/-- grp.zoo.a5-icosahedron.proof-act-on-five-inscribed-cubes. The midpoint for the vertical axis. -/
theorem edgeSum : centre 2 E₀ = z := by
  rw [E₀,midpoint (show edge (u 0) (u 4) from ((neighbours _).mpr ⟨3,rfl⟩).2)]
  funext i; fin_cases i <;> norm_num [u,z] ; ring

/-- grp.zoo.a5-icosahedron.proof-act-on-five-inscribed-cubes. The supporting plane picks out precisely the corners. -/
def plane (s : Set V) (p : V) := ∀ x ∈ ico, x ∈ s ↔ x ⬝ᵥ p = p ⬝ᵥ p

/-- grp.zoo.a5-icosahedron.proof-act-on-five-inscribed-cubes. For the base face the test is the sum of coordinates. -/
theorem facePlane : plane F₀ c₀ := by
  intro x hx
  have pos := Real.one_lt_goldenRatio
  have test : x ⬝ᵥ c₀ = c₀ ⬝ᵥ c₀ ↔ x 0 + x 1 + x 2 = 1+φ := by
    have non : (1+φ)/3 ≠ 0 := by linarith
    simp only [dotProduct,Fin.sum_univ_three,c₀,← add_mul,mul_left_inj' non]
    constructor <;> intro h <;> linarith
  rw [test]
  rcases hx with ⟨i,rfl⟩|⟨i,rfl⟩ <;> fin_cases i <;>
    norm_num [F₀,u,funext_iff,Fin.forall_fin_succ] <;> grind

/-- grp.zoo.a5-icosahedron.proof-act-on-five-inscribed-cubes. For the base edge the test is the third coordinate. -/
theorem edgePlane : plane E₀ z := by
  intro x hx
  have pos := Real.one_lt_goldenRatio
  have test : x ⬝ᵥ z = z ⬝ᵥ z ↔ x 2 = φ := by
    simp [dotProduct,Fin.sum_univ_three,z,mul_left_inj' Real.goldenRatio_pos.ne']
  rw [test]
  rcases hx with ⟨i,rfl⟩|⟨i,rfl⟩ <;> fin_cases i <;>
    norm_num [E₀,u,funext_iff,Fin.forall_fin_succ] <;> grind


/-- grp.zoo.a5-icosahedron.proof-act-on-five-inscribed-cubes. Transport the plane and squared radius by transitivity. -/
theorem geometry {n : ℕ} (hn : n = 2 ∨ n = 3) {s : Set V} (hs : s ∈ cells n)
    {p : V} (hp : centre n s = p) (h : plane s p) {t : Set V} (ht : t ∈ cells n) :
    plane t (centre n t) ∧ centre n t ⬝ᵥ centre n t = p ⬝ᵥ p := by
  obtain ⟨g,rfl⟩ := (facesAndEdges hn hs).1.ge ht
  change plane (g • s) (centre n (g • s)) ∧ centre n (g • s) ⬝ᵥ centre n (g • s) = _
  rw [centreMove n g (finI.subset hs.1),hp]
  refine ⟨?_,dot g.val p p⟩
  intro x hx
  let y := g⁻¹ • x
  have eq : g • y = x := smul_inv_smul _ _
  have mem : x ∈ g • s ↔ y ∈ s := by
    constructor
    · rintro ⟨a,ha,e⟩
      exact (MulAction.injective g (eq.trans e.symm)).symm ▸ ha
    · exact fun hy => ⟨y,hy,eq⟩
  have dy : (g • y) ⬝ᵥ (g • p) = y ⬝ᵥ p := dot g.val y p
  rw [eq] at dy
  rw [mem,h y (moves _ hx),dy,show (g • p) ⬝ᵥ (g • p) = _ from dot g.val p p]

/-- grp.zoo.a5-icosahedron.proof-act-on-five-inscribed-cubes. Every cell is cut out by its centre. -/
theorem supportPlane {n : ℕ} (hn : n = 2 ∨ n = 3) {s : Set V} (hs : s ∈ cells n) :
    plane s (centre n s) := by
  rcases hn with rfl|rfl
  · exact (geometry (Or.inl rfl) baseEdge edgeSum edgePlane hs).1
  · exact (geometry (Or.inr rfl) baseFace faceSum facePlane hs).1

/-- grp.zoo.a5-icosahedron.proof-act-on-five-inscribed-cubes. Equal centres give equal cells. -/
theorem uniqueCentre {n : ℕ} (hn : n = 2 ∨ n = 3) : Set.InjOn (centre n) (cells n) := by
  intro s hs t ht eq
  ext x
  by_cases hx : x ∈ ico
  · rw [supportPlane hn hs x hx,supportPlane hn ht x hx,eq]
  · exact iff_of_false (mt (@hs.1 x) hx) (mt (@ht.1 x) hx)

/-- grp.zoo.a5-icosahedron.proof-act-on-five-inscribed-cubes. The stabiliser of a cell equals that of its centre. -/
theorem sameStab {n : ℕ} (hn : n = 2 ∨ n = 3) {s : Set V} (hs : s ∈ cells n) :
    stabilizer G (centre n s) = stabilizer G s := by
  ext g
  change g • centre n s = centre n s ↔ g • s = s
  rw [← centreMove n g (finI.subset hs.1)]
  exact ⟨uniqueCentre hn (cellMove g hs) hs,congrArg _⟩

/-- grp.zoo.a5-icosahedron.proof-act-on-five-inscribed-cubes. Antipodes are vertices. -/
theorem opposite {x : V} (hx : x ∈ ico) : -x ∈ ico := by
  rcases hx with ⟨i,rfl⟩|⟨i,rfl⟩
  · exact Or.inr ⟨i,rfl⟩
  · rw [neg_neg]; exact Or.inl ⟨i,rfl⟩

/-- grp.zoo.a5-icosahedron.proof-act-on-five-inscribed-cubes. The opposite cell has opposite centre. -/
theorem oppositeCell {n : ℕ} {s : Set V} (hs : s ∈ cells n) :
    ∃ t ∈ cells n, centre n t = -centre n s := by
  refine ⟨Neg.neg '' s,⟨Set.image_subset_iff.mpr (fun _ hx => opposite (hs.1 hx)),
    (Set.ncard_image_of_injective _ neg_injective).trans hs.2.1,?_⟩,?_⟩
  · rintro _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩ ne
    unfold edge
    rw [neg_sub_neg]
    exact swapEdge (hs.2.2 hx hy (fun e => ne (congrArg _ e)))
  · unfold centre
    rw [finsum_mem_image neg_injective.injOn,finsum_mem_neg_distrib (fun x => x) (finI.subset hs.1),smul_neg]

/-- grp.zoo.a5-icosahedron.proof-act-on-five-inscribed-cubes. Centres indexed by cell size. -/
def points (n : ℕ) := centre n '' cells n

/-- grp.zoo.a5-icosahedron.proof-act-on-five-inscribed-cubes. The three ingredients for pairing points and counting their stabilisers. -/
structure Shell (P : Set V) (p : ℕ) : Prop where
  fin : P.Finite
  neg : ∀ {x}, x ∈ P → -x ∈ P
  antipodal : ∀ {x}, x ∈ P → x ≠ -x
  equal : ∀ {x y}, x ∈ P → y ∈ P → x ⬝ᵥ x = y ⬝ᵥ y
  size : ∀ {x}, x ∈ P → Nat.card (stabilizer G x) = p
  prime : p.Prime

/-- grp.zoo.a5-icosahedron.proof-act-on-five-inscribed-cubes. A positive squared radius excludes a self-antipodal point. -/
theorem distinctNeg {x : V} (h : 0 < x ⬝ᵥ x) : x ≠ -x := by
  intro e
  have a := congrArg (fun y => y ⬝ᵥ x) e
  rw [neg_dotProduct] at a
  linarith

/-- grp.zoo.a5-icosahedron.proof-act-on-five-inscribed-cubes. Vertex shell. -/
theorem vertexShell : Shell ico 5 :=
  ⟨finI,opposite,fun hx => distinctNeg (by rw [radius hx]; positivity),
    fun hx hy => (radius hx).trans (radius hy).symm,atVertex,by decide⟩

/-- grp.zoo.a5-icosahedron.proof-act-on-five-inscribed-cubes. Midpoint and face-centre shells. -/
theorem cellShell {n : ℕ} (hn : n = 2 ∨ n = 3) : Shell (points n) n := by
  have radial : ∃ r : ℝ, 0 < r ∧ ∀ x ∈ points n, x ⬝ᵥ x = r := by
    have pos := Real.goldenRatio_pos
    rcases hn with rfl|rfl
    · refine ⟨z ⬝ᵥ z,by norm_num [z,dotProduct,Fin.sum_univ_three]; positivity,?_⟩
      rintro _ ⟨s,hs,rfl⟩
      exact (geometry (Or.inl rfl) baseEdge edgeSum edgePlane hs).2
    · refine ⟨c₀ ⬝ᵥ c₀,by simp [c₀,dotProduct]; positivity,?_⟩
      rintro _ ⟨s,hs,rfl⟩
      exact (geometry (Or.inr rfl) baseFace faceSum facePlane hs).2
  obtain ⟨r,hr,h⟩ := radial
  refine ⟨(finCells n).image _,?_,fun hx => distinctNeg (by rw [h _ hx]; exact hr),
    fun hx hy => (h _ hx).trans (h _ hy).symm,?_,by rcases hn with rfl|rfl <;> decide⟩
  · rintro _ ⟨s,hs,rfl⟩
    exact oppositeCell hs
  · rintro _ ⟨s,hs,rfl⟩
    rw [sameStab hn hs]
    exact (facesAndEdges hn hs).2.1

/-- grp.zoo.a5-icosahedron.proof-act-on-five-inscribed-cubes. Axes as antipodal pairs. -/
def line (x : V) : Set V := {x,-x}

/-- grp.zoo.a5-icosahedron.proof-act-on-five-inscribed-cubes. Agreement with the model's edge axes. -/
theorem modelAxes : axes = line '' points 2 := by
  ext a
  constructor
  · rintro ⟨x,hx,y,hy,e,rfl⟩
    exact ⟨_,⟨_,pairCell hx hy e,rfl⟩,by rw [midpoint e]; rfl⟩
  · rintro ⟨_,⟨s,hs,rfl⟩,rfl⟩
    obtain ⟨x,y,ne,rfl⟩ := Set.ncard_eq_two.mp hs.2.1
    have e := hs.2.2 (Set.mem_insert _ _) (Set.mem_insert_of_mem _ rfl) ne
    exact ⟨x,hs.1 (by simp),y,hs.1 (by simp),e,by rw [midpoint e]; rfl⟩


-- census (ii)
/-- grp.zoo.a5-icosahedron.proof-act-on-five-inscribed-cubes. Count a disjoint union of uniform blocks. -/
theorem blocks {X Y : Type} {t : Set X} (fin : t.Finite) (f : X → Set Y)
    (dis : t.PairwiseDisjoint f) {n : ℕ} (size : ∀ i ∈ t, (f i).ncard = n) (pos : n ≠ 0) :
    (⋃ i ∈ t, f i).ncard = t.ncard * n := by
  rw [fin.ncard_biUnion (fun i hi => Set.finite_of_ncard_ne_zero ((size i hi).trans_ne pos)) dis,
    finsum_mem_congr (s := t) (t := t) rfl size,finsum_mem_eq_finite_toFinset_sum _ fin]
  simp [Set.ncard_eq_toFinset_card _ fin]

/-- grp.zoo.a5-icosahedron.proof-act-on-five-inscribed-cubes. Changing sign does not change the axis. -/
theorem lineNeg (x : V) : line (-x) = line x := by
  rw [line,neg_neg,Set.pair_comm]; rfl

/-- grp.zoo.a5-icosahedron.proof-act-on-five-inscribed-cubes. Each point names its unique axis. -/
theorem lineOf {x y : V} (h : x ∈ line y) : line x = line y := by
  rcases h with rfl|rfl
  · rfl
  · exact lineNeg _

/-- grp.zoo.a5-icosahedron.proof-act-on-five-inscribed-cubes. Pair opposite points on each shell. -/
theorem axisCount {P : Set V} {p : ℕ} (h : Shell P p) :
    P.ncard = (line '' P).ncard * 2 := by
  have eq : (⋃ a ∈ line '' P, id a) = P := by
    ext x; simp only [Set.mem_iUnion,Set.mem_image,id_eq]
    constructor
    · rintro ⟨_,⟨y,hy,rfl⟩,rfl|rfl⟩
      · exact hy
      · exact h.neg hy
    · exact fun hx => ⟨_,⟨x,hx,rfl⟩,Or.inl rfl⟩
  rw [← congrArg Set.ncard eq]
  apply blocks (h.fin.image line) id _ _ (by decide)
  · rintro _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩ ne
    exact Set.disjoint_left.mpr fun _ a b => ne ((lineOf a).symm.trans (lineOf b))
  · rintro _ ⟨x,hx,rfl⟩
    exact Set.ncard_eq_two.mpr ⟨_,_,h.antipodal hx,rfl⟩

/-- grp.zoo.a5-icosahedron.proof-act-on-five-inscribed-cubes. Six vertex axes, ten face axes and fifteen edge axes. -/
theorem axisCounts : (line '' ico).ncard = 6 ∧ (line '' points 3).ncard = 10 ∧ axes.ncard = 15 := by
  have a := axisCount vertexShell
  have b := axisCount (cellShell (Or.inr rfl))
  have c := axisCount (cellShell (Or.inl rfl))
  rw [vertices] at a
  rw [points,Set.InjOn.ncard_image (uniqueCentre (Or.inr rfl)),cellCounts.2] at b
  rw [← modelAxes,points,Set.InjOn.ncard_image (uniqueCentre (Or.inl rfl)),cellCounts.1] at c
  unfold points
  omega


