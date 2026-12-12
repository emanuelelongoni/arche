import Mathlib
import Arche.Lessons.Linear.SolidModels
import Arche.Lessons.Zoo.IcosahedronCensus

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

-- triples
/-- grp.zoo.a5-icosahedron.proof-act-on-five-inscribed-cubes. Horizontal coordinate midpoints. -/
def xx : V := ![φ,0,0]
/-- grp.zoo.a5-icosahedron.proof-act-on-five-inscribed-cubes. Second horizontal midpoint. -/
def yy : V := ![0,φ,0]

/-- grp.zoo.a5-icosahedron.proof-act-on-five-inscribed-cubes. Images of axes are axes of the images. -/
theorem moveLine (g : G) (x : V) : g • line x = line (g • x) := by
  change g.val.val.mulVec '' {x,-x} = _
  rw [Set.image_insert_eq,Set.image_singleton,mulVec_neg]
  rfl

/-- grp.zoo.a5-icosahedron.proof-act-on-five-inscribed-cubes. All edge axes are obtained by moving the vertical edge. -/
theorem axisOrbit : orbit G (line z) = axes := by
  rw [modelAxes]
  ext a
  constructor
  · rintro ⟨g,rfl⟩
    refine ⟨_,⟨_,cellMove g baseEdge,rfl⟩,?_⟩
    rw [centreMove 2 g (finI.subset baseEdge.1),edgeSum,← moveLine]
  · rintro ⟨_,⟨s,hs,rfl⟩,rfl⟩
    obtain ⟨g,rfl⟩ := (facesAndEdges (Or.inl rfl) baseEdge).1.ge hs
    refine ⟨g,?_⟩
    change g • line z = line (centre 2 (g • E₀))
    rw [centreMove 2 g (finI.subset baseEdge.1),edgeSum,moveLine]

/-- grp.zoo.a5-icosahedron.proof-act-on-five-inscribed-cubes. The coordinate cycle sends z to x. -/
theorem cycleZ : C • z = xx := by
  change cyc.val *ᵥ z = xx
  norm_num [funext_iff,Fin.forall_fin_succ,cyc,mulVec,dotProduct,Fin.sum_univ_three,z,xx]
/-- grp.zoo.a5-icosahedron.proof-act-on-five-inscribed-cubes. The coordinate cycle sends x to y. -/
theorem cycleX : C • xx = yy := by
  change cyc.val *ᵥ xx = yy
  norm_num [funext_iff,Fin.forall_fin_succ,cyc,mulVec,dotProduct,Fin.sum_univ_three,xx,yy]
/-- grp.zoo.a5-icosahedron.proof-act-on-five-inscribed-cubes. The coordinate cycle sends y to z. -/
theorem cycleY : C • yy = z := by
  change cyc.val *ᵥ yy = z
  norm_num [funext_iff,Fin.forall_fin_succ,cyc,mulVec,dotProduct,Fin.sum_univ_three,yy,z]

/-- grp.zoo.a5-icosahedron.proof-act-on-five-inscribed-cubes. Perpendicularity in the exact form used by triples. -/
def perp (a b : Set V) := ∀ x ∈ a, ∀ y ∈ b, x ⬝ᵥ y = 0

/-- grp.zoo.a5-icosahedron.proof-act-on-five-inscribed-cubes. Check perpendicularity on representatives. -/
theorem perpLine (x y : V) : perp (line x) (line y) ↔ x ⬝ᵥ y = 0 := by
  refine ⟨fun h => h x (Or.inl rfl) y (Or.inl rfl),?_⟩
  rintro h _ (rfl|rfl) _ (rfl|rfl) <;> simp [neg_dotProduct,dotProduct_neg,h]

/-- grp.zoo.a5-icosahedron.proof-act-on-five-inscribed-cubes. The three families, sorted by absolute third coordinate. -/
theorem families {x : V} (hx : x ∈ ico) :
    (x 2 = 0 ∧ (x 0)^2 = 1 ∧ (x 1 = φ ∨ x 1 = -φ)) ∨
    ((x 2)^2 = 1 ∧ x 1 = 0 ∧ (x 0 = φ ∨ x 0 = -φ)) ∨ (x 2)^2 = φ^2 := by
  rcases hx with ⟨i,rfl⟩|⟨i,rfl⟩ <;> fin_cases i <;> norm_num [u]

/-- grp.zoo.a5-icosahedron.proof-act-on-five-inscribed-cubes. Opposite third coordinates rule out the long coordinate. At height zero
the long y coordinates agree. At heights ±1 the long x coordinates agree. -/
theorem horizontal {x y : V} (hx : x ∈ ico) (hy : y ∈ ico) (h : edge x y)
    (hz : x 2 + y 2 = 0) :
    line ((1/2:ℝ) • (x+y)) = line xx ∨ line ((1/2:ℝ) • (x+y)) = line yy := by
  have pos := Real.one_lt_goldenRatio
  have q : (x 2)^2 = (y 2)^2 := by rw [eq_neg_of_add_eq_zero_left hz,neg_sq]
  have d : (x 0-y 0)^2 + (x 1-y 1)^2 + (x 2-y 2)^2 = 4 := by
    simpa only [edge,dotProduct,Fin.sum_univ_three,Pi.sub_apply,pow_two] using h
  have shortZ : (x 2)^2 ≠ φ^2 := by
    rw [eq_neg_of_add_eq_zero_right hz] at d
    nlinarith [sq_nonneg (x 0-y 0),sq_nonneg (x 1-y 1)]
  rcases families hx with ⟨a,b,c⟩|⟨a,b,c⟩|a
  · right
    have e : y 2 = 0 := by linarith
    have ⟨_,f,k⟩ := (families hy).resolve_right (by rintro (⟨j,_,_⟩|j) <;> nlinarith)
    have same : x 1 = y 1 := by
      rcases c with c|c <;> rcases k with k|k <;> nlinarith [sq_nonneg (x 0-y 0)]
    have opp : x 0 + y 0 = 0 := by rw [same,a,e] at d; nlinarith [sq_nonneg (x 0+y 0)]
    rcases c with c|c
    · congr 1; funext i; fin_cases i <;> norm_num [yy] <;> linarith
    · rw [← lineNeg yy]; congr 1; funext i; fin_cases i <;> norm_num [yy] <;> linarith
  · left
    rcases families hy with ⟨e,_,_⟩|⟨_,f,k⟩|e
    · nlinarith
    · have same : x 0 = y 0 := by
        rw [eq_neg_of_add_eq_zero_right hz] at d
        nlinarith [sq_nonneg (x 0-y 0)]
      rcases c with c|c
      · congr 1; funext i; fin_cases i <;> norm_num [xx] <;> linarith
      · rw [← lineNeg xx]; congr 1; funext i; fin_cases i <;> norm_num [xx] <;> linarith
    · exact (shortZ (q.trans e)).elim
  · exact (shortZ a).elim


/-- grp.zoo.a5-icosahedron.proof-act-on-five-inscribed-cubes. Rotations preserve the axis set. -/
theorem moveAxis (g : G) {a : Set V} (ha : a ∈ axes) : g • a ∈ axes := by
  obtain ⟨h,rfl⟩ := axisOrbit.ge ha
  exact axisOrbit.le ⟨g*h,mul_smul g h _⟩

/-- grp.zoo.a5-icosahedron.proof-act-on-five-inscribed-cubes. Symmetry of perpendicularity. -/
theorem perpSymm {a b : Set V} (h : perp a b) : perp b a :=
  fun y hy x hx => (dotProduct_comm y x).trans (h x hx y hy)

/-- grp.zoo.a5-icosahedron.proof-act-on-five-inscribed-cubes. Transport perpendicularity. -/
theorem movePerp (g : G) {a b : Set V} (h : perp a b) : perp (g • a) (g • b) := by
  rintro _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩
  exact (dot g.val x y).trans (h x hx y hy)

/-- grp.zoo.a5-icosahedron.proof-act-on-five-inscribed-cubes. No edge axis is perpendicular to itself. -/
theorem irr {a : Set V} (ha : a ∈ axes) : ¬perp a a := by
  obtain ⟨g,rfl⟩ := axisOrbit.ge ha
  intro h
  have e := h _ ⟨z,Or.inl rfl,rfl⟩ _ ⟨z,Or.inl rfl,rfl⟩
  have k := (dot g.val z z).symm.trans e
  norm_num [z,dotProduct,Fin.sum_univ_three] at k
  linarith [Real.sqrt_nonneg 5]

/-- grp.zoo.a5-icosahedron.proof-act-on-five-inscribed-cubes. At the vertical axis the two partners are precisely x and y. -/
theorem vertical : line z ∈ axes ∧ line xx ∈ axes ∧ line yy ∈ axes ∧
    perp (line z) (line xx) ∧ perp (line z) (line yy) ∧ perp (line xx) (line yy) ∧
    ∀ a ∈ axes, perp (line z) a → a = line xx ∨ a = line yy := by
  have hz : line z ∈ axes := axisOrbit.le (mem_orbit_self _)
  have hx := moveAxis C hz
  rw [moveLine,cycleZ] at hx
  have hy := moveAxis C hx
  rw [moveLine,cycleX] at hy
  refine ⟨hz,hx,hy,?_,?_,?_,?_⟩
  · norm_num [perpLine,z,xx,dotProduct,Fin.sum_univ_three]
  · norm_num [perpLine,z,yy,dotProduct,Fin.sum_univ_three]
  · norm_num [perpLine,xx,yy,dotProduct,Fin.sum_univ_three]
  · rintro _ ⟨x,hx,y,hy,e,rfl⟩ h
    apply horizontal hx hy e
    have d := (perpLine z ((1/2:ℝ) • (x+y))).mp h
    norm_num [z,dotProduct,Fin.sum_univ_three,Real.goldenRatio_pos.ne'] at d
    exact d

/-- grp.zoo.a5-icosahedron.proof-act-on-five-inscribed-cubes. At every edge axis there are exactly two partners, themselves perpendicular. -/
theorem partners {a : Set V} (ha : a ∈ axes) :
    ∃ b ∈ axes, ∃ c ∈ axes, perp a b ∧ perp a c ∧ perp b c ∧
      ∀ d ∈ axes, perp a d → d = b ∨ d = c := by
  obtain ⟨g,rfl⟩ := axisOrbit.ge ha
  obtain ⟨_,hx,hy,h,k,l,all⟩ := vertical
  refine ⟨_,moveAxis g hx,_,moveAxis g hy,movePerp g h,movePerp g k,movePerp g l,?_⟩
  intro d hd p
  have q := movePerp g⁻¹ p
  change perp (g⁻¹ • g • line z) _ at q
  rw [inv_smul_smul] at q
  simpa only [smul_inv_smul] using (all _ (moveAxis g⁻¹ hd) q).imp
    (congrArg (fun s : Set V => g • s)) (congrArg (fun s : Set V => g • s))


/-- grp.zoo.a5-icosahedron.proof-act-on-five-inscribed-cubes. Class of the equal-or-perpendicular relation. -/
def starOf (a : Set V) := {b ∈ axes | b = a ∨ perp a b}

/-- grp.zoo.a5-icosahedron.proof-act-on-five-inscribed-cubes. Each class consists of the axis and its two partners. -/
theorem starEq {a b c : Set V} (ha : a ∈ axes) (hb : b ∈ axes) (hc : c ∈ axes)
    (p : perp a b) (q : perp a c) (all : ∀ d ∈ axes, perp a d → d = b ∨ d = c) :
    starOf a = {a,b,c} := by
  ext d
  constructor
  · rintro ⟨hd,rfl|h⟩
    · exact Or.inl rfl
    · exact Or.inr (all d hd h)
  · rintro (rfl|rfl|rfl)
    · exact ⟨ha,Or.inl rfl⟩
    · exact ⟨hb,Or.inr p⟩
    · exact ⟨hc,Or.inr q⟩

/-- grp.zoo.a5-icosahedron.proof-act-on-five-inscribed-cubes. Each class is a triple, including perpendicularity between the partners. -/
theorem starTriple {a : Set V} (ha : a ∈ axes) : starOf a ∈ triples := by
  obtain ⟨b,hb,c,hc,p,q,r,all⟩ := partners ha
  have ab : a ≠ b := by rintro rfl; exact irr ha p
  have ac : a ≠ c := by rintro rfl; exact irr ha q
  have bc : b ≠ c := by rintro rfl; exact irr hb r
  refine ⟨fun _ h => h.1,?_,?_,?_⟩ <;> rw [starEq ha hb hc p q all]
  · simp
  · exact Set.ncard_eq_three.mpr ⟨_,_,_,ab,ac,bc,rfl⟩
  · rintro _ (rfl|rfl|rfl) _ (rfl|rfl|rfl) ne <;>
      first | exact (ne rfl).elim | exact p | exact q | exact r | exact perpSymm p |
        exact perpSymm q | exact perpSymm r

/-- grp.zoo.a5-icosahedron.proof-act-on-five-inscribed-cubes. Any triple containing an axis fills its class. -/
theorem uniqueTriple {t : Set (Set V)} (ht : t ∈ triples) {a : Set V} (ha : a ∈ t) :
    t = starOf a := by
  have h := starTriple (ht.1 ha)
  refine Set.eq_of_subset_of_ncard_le ?_ (by rw [ht.2.2.1,h.2.2.1]) h.2.1
  intro b hb
  exact ⟨ht.1 hb,or_iff_not_imp_left.mpr fun ne => ht.2.2.2 ha hb (Ne.symm ne)⟩

/-- grp.zoo.a5-icosahedron.proof-act-on-five-inscribed-cubes. The coordinate triple. -/
def T : Set (Set V) := {line z,line xx,line yy}

/-- grp.zoo.a5-icosahedron.proof-act-on-five-inscribed-cubes. The vertical class is the coordinate triple. -/
theorem firstTriple : T ∈ triples := by
  obtain ⟨hz,hx,hy,p,q,_,all⟩ := vertical
  rw [T,← starEq hz hx hy p q all]; exact starTriple hz

/-- grp.zoo.a5-icosahedron.proof-act-on-five-inscribed-cubes. Fifteen axes partition into classes of three. -/
theorem fiveTriples : triples.ncard = 5 := by
  have fin : axes.Finite := Set.finite_of_ncard_ne_zero (axisCounts.2.2.trans_ne (by decide))
  have ft : triples.Finite := fin.powerset.subset fun _ ht => ht.1
  have dis : triples.PairwiseDisjoint id := by
    intro t ht u hu ne
    exact Set.disjoint_left.mpr fun _ a b => ne ((uniqueTriple ht a).trans (uniqueTriple hu b).symm)
  have eq : (⋃ t ∈ triples, id t) = axes := by
    ext a
    simp only [Set.mem_iUnion,id_eq]
    exact ⟨fun ⟨_,ht,ha⟩ => ht.1 ha,fun ha => ⟨_,starTriple ha,ha,Or.inl rfl⟩⟩
  have h := blocks ft id dis (n := 3) (fun _ ht => ht.2.2.1) (by decide)
  rw [eq,axisCounts.2.2] at h
  omega


