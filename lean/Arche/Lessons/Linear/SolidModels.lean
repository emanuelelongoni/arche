import Mathlib
import Arche.Lessons.Linear.PolesOfRotationGroup
import Arche.Lessons.Linear.PoleCountingEquation

/-! The coordinate models of the solids and the statements of the three catalogue
isomorphisms. This file continues the namespace of RotationGroupsOfSolids, so the
declarations keep their names. The certificates of grp.zoo.a4-tetrahedron, grp.zoo.s4-cube and
grp.zoo.a5-icosahedron import them, and RotationGroupsOfSolids imports those certificates.
-/

namespace Arche.Lessons.Linear.RotationGroupsOfSolids

open Matrix PolesOfRotationGroup PoleCountingEquation MulAction
noncomputable section
open scoped Pointwise
local notation "J" => Fin 3
local notation "V" => (Fin 3 → ℝ)
local notation "M" => Matrix (Fin 3) (Fin 3) ℝ
local notation "S" => specialOrthogonalGroup (Fin 3) ℝ

/-- grp.linear.rotation-groups-of-the-solids. The ambient action. -/
local instance action : MulAction S V where
  smul := act
  one_smul x := one_mulVec x
  mul_smul g h x := (mulVec_mulVec x g.val h.val).symm

/-- grp.linear.rotation-groups-of-the-solids. Setwise stabilizer, also defined for infinite sets. -/
def Rot (X : Set V) : Subgroup S := stabilizer S X

/-- grp.linear.rotation-groups-of-the-solids. Matrix convention. -/
theorem memRot (g : S) (X : Set V) : g ∈ Rot X ↔ g.val.mulVec '' X = X := Iff.rfl

/-- grp.linear.rotation-groups-of-the-solids. Finite injective self-maps are onto. -/
theorem onto {X : Set V} (fin : X.Finite) (g : S) (h : Set.MapsTo g.val.mulVec X X) :
    g ∈ Rot X := by
  have inj : Function.Injective g.val.mulVec := MulAction.injective g
  exact (fin.injOn_iff_bijOn_of_mapsTo h |>.mp inj.injOn).image_eq

/-- grp.linear.rotation-groups-of-the-solids. Restriction determines a matrix on a spanning set. -/
theorem finiteRot {X : Set V} (fin : X.Finite) (span : Submodule.span ℝ X = ⊤) :
    Finite (Rot X) := by
  let := fin.to_subtype
  let f : Rot X → X → X := fun g x =>
    ⟨g.val.val *ᵥ x.val, ((memRot _ _).mp g.property).le ⟨x, x.property, rfl⟩⟩
  apply Finite.of_injective f
  intro g h eq
  have he : Set.EqOn g.val.val.mulVecLin h.val.val.mulVecLin X :=
    fun x hx => congrArg Subtype.val (congrFun eq ⟨x,hx⟩)
  exact Subtype.ext (Subtype.ext (ext_of_mulVec_single fun i =>
    LinearMap.eqOn_span he (x := Pi.single i 1) (by rw [span]; trivial)))

/-- grp.linear.rotation-groups-of-the-solids. Conjugation tested by membership. -/
theorem transport (X : Set V) (A : M) (ha : A ∈ orthogonalGroup J ℝ)
    (c : ℝ) (hc : c ≠ 0) (g : S) :
    ∃ h : S, h.val = Aᵀ * g.val * A ∧
      (g ∈ Rot ((fun x => c • (A *ᵥ x)) '' X) ↔ h ∈ Rot X) := by
  have l := (mem_orthogonalGroup_iff' _ _).mp ha
  have r := (mem_orthogonalGroup_iff _ _).mp ha
  obtain ⟨hg, hd⟩ := mem_specialOrthogonalGroup_iff.mp g.property
  have ht : Aᵀ ∈ orthogonalGroup J ℝ := by
    rw [mem_orthogonalGroup_iff', transpose_transpose]; exact r
  have ok : Aᵀ * g.val * A ∈ S := by
    rw [mem_specialOrthogonalGroup_iff, det_mul, det_mul, hd, mul_one, ← det_mul, l, det_one]
    exact ⟨mul_mem (mul_mem ht hg) ha, rfl⟩
  let f : V → V := fun x => c • (A *ᵥ x)
  have inj : Function.Injective f := by
    intro x y he
    have e : A *ᵥ x = A *ᵥ y := smul_right_injective _ hc he
    simpa [mulVec_mulVec,l] using congrArg Aᵀ.mulVec e
  refine ⟨⟨_,ok⟩,rfl,?_⟩
  rw [memRot, memRot]
  change _ ↔ (Aᵀ * g.val * A).mulVec '' X = X
  conv_rhs => rw [← Set.image_eq_image inj]
  simp only [Set.image_image, f, mulVec_smul, mulVec_mulVec, ← Matrix.mul_assoc, r, one_mul]

/-- grp.linear.rotation-groups-of-the-solids. Coordinate unit vectors. -/
def e (i : J) : V := Pi.single i 1

/-- grp.linear.rotation-groups-of-the-solids. Cube corners. -/
def cube : Set V := {x | ∀ i, x i = 1 ∨ x i = -1}

/-- grp.linear.rotation-groups-of-the-solids. Octahedral vertices. -/
def oct : Set V := {x | ∃ i, x = e i ∨ x = -e i}

/-- grp.linear.rotation-groups-of-the-solids. Signed columns in SO(3). -/
def Signed (g : S) := ∀ i, g.val *ᵥ e i ∈ oct

/-- grp.linear.rotation-groups-of-the-solids. Orthogonal dot products. -/
theorem dot (g : S) (x y : V) : (g.val *ᵥ x) ⬝ᵥ (g.val *ᵥ y) = x ⬝ᵥ y := by
  have h := (mem_orthogonalGroup_iff' _ _).mp (mem_specialOrthogonalGroup_iff.mp g.property).1
  rw [← vecMul_transpose, ← dotProduct_mulVec, mulVec_mulVec,h,one_mulVec]

/-- grp.linear.rotation-groups-of-the-solids. The sign choices are finite. -/
theorem cubeFin : cube.Finite := by
  let f : (J → Bool) → V := fun b i => if b i then 1 else -1
  apply (Set.finite_range f).subset
  intro x hx
  refine ⟨fun i => decide (x i = 1), ?_⟩
  funext i
  rcases hx i with h|h <;> norm_num [f,h]

/-- grp.linear.rotation-groups-of-the-solids. Reading columns from the octahedron. -/
theorem octSigned (g : S) : g ∈ Rot oct ↔ Signed g := by
  constructor
  · intro h i
    exact ((memRot _ _).mp h).le ⟨e i, ⟨i,Or.inl rfl⟩,rfl⟩
  · intro h
    have fin : oct.Finite := by
      apply ((Set.finite_range e).union (Set.finite_range fun i => -e i)).subset
      rintro x ⟨i,rfl|rfl⟩
      · exact Or.inl ⟨i,rfl⟩
      · exact Or.inr ⟨i,rfl⟩
    apply onto fin
    rintro x ⟨i,rfl|rfl⟩
    · exact h i
    · rw [mulVec_neg]
      obtain ⟨j,hj⟩ := h i
      exact ⟨j,by rcases hj with hj|hj <;> simp [hj]⟩

/-- grp.linear.rotation-groups-of-the-solids. A unit half-difference has one nonzero entry. -/
theorem unitDiff (u : V) (hu : u ⬝ᵥ u = 1)
    (h : ∀ i, u i = 0 ∨ u i = 1 ∨ u i = -1) : u ∈ oct := by
  rw [dotProduct,Fin.sum_univ_three] at hu
  rcases h 0 with a|a|a <;> rcases h 1 with b|b|b <;> rcases h 2 with c|c|c <;>
    norm_num [a,b,c] at hu
  all_goals
    first
    | refine ⟨0, ?_⟩; simp [funext_iff,Fin.forall_fin_succ,e,Pi.single_apply,a,b,c]; done
    | refine ⟨1, ?_⟩; simp [funext_iff,Fin.forall_fin_succ,e,Pi.single_apply,a,b,c]; done
    | refine ⟨2, ?_⟩; simp [funext_iff,Fin.forall_fin_succ,e,Pi.single_apply,a,b,c]

/-- grp.linear.rotation-groups-of-the-solids. Step cube. Differences of adjacent
corners, and signed coordinates via dot products with the images of axes. -/
theorem cubeStep : Rot cube = Rot oct ∧ ∀ g : S, g ∈ Rot cube ↔ Signed g := by
  have eq : Rot cube = Rot oct := by
    apply le_antisymm
    · intro g hg
      apply (octSigned g).mpr
      intro i
      apply unitDiff
      · rw [dot]; simp [e]
      let x : V := fun _ => 1
      have hx : x ∈ cube := fun _ => Or.inl rfl
      have hy : x - (2:ℝ) • e i ∈ cube := by
        intro j
        by_cases h : j = i <;> norm_num [x,e,Pi.single_apply,h]
      have maps := Set.mapsTo_iff_image_subset.mpr ((memRot _ _).mp hg).le
      intro j
      have a := maps hx j
      have b := maps hy j
      rw [mulVec_sub,mulVec_smul,Pi.sub_apply,Pi.smul_apply,smul_eq_mul] at b
      rcases a with a|a <;> rcases b with b|b <;>
        first | left; linarith | right; left; linarith | right; right; linarith
    · intro g hg
      apply onto cubeFin
      intro x hx i
      obtain ⟨y,⟨j,hj⟩,hy⟩ := ((memRot _ _).mp hg).ge (show e i ∈ oct from ⟨i,Or.inl rfl⟩)
      have hd := dot g x y
      rw [hy,e,dotProduct_single_one] at hd
      rw [hd]
      rcases hj with rfl|rfl
      · simpa [e,dotProduct_single_one] using hx j
      · rw [dotProduct_neg,e,dotProduct_single_one]
        rcases hx j with h|h <;> simp [h]
  exact ⟨eq,by rw [eq]; exact octSigned⟩

/-- grp.linear.rotation-groups-of-the-solids. Generator D₁. -/
def d₁ : S := ⟨!![1,0,0; 0,-1,0; 0,0,-1], by
  rw [mem_specialOrthogonalGroup_iff, mem_orthogonalGroup_iff']
  constructor
  · ext i j; fin_cases i <;> fin_cases j <;> norm_num [Matrix.mul_apply,Fin.sum_univ_three]
  · norm_num [det_fin_three]⟩

/-- grp.linear.rotation-groups-of-the-solids. Generator D₂. -/
def d₂ : S := ⟨!![-1,0,0; 0,1,0; 0,0,-1], by
  rw [mem_specialOrthogonalGroup_iff, mem_orthogonalGroup_iff']
  constructor
  · ext i j; fin_cases i <;> fin_cases j <;> norm_num [Matrix.mul_apply,Fin.sum_univ_three]
  · norm_num [det_fin_three]⟩

/-- grp.linear.rotation-groups-of-the-solids. Generator D₃. -/
def d₃ : S := ⟨!![-1,0,0; 0,-1,0; 0,0,1], by
  rw [mem_specialOrthogonalGroup_iff, mem_orthogonalGroup_iff']
  constructor
  · ext i j; fin_cases i <;> fin_cases j <;> norm_num [Matrix.mul_apply,Fin.sum_univ_three]
  · norm_num [det_fin_three]⟩

/-- grp.linear.rotation-groups-of-the-solids. Generator C. -/
def cyc : S := ⟨!![0,0,1; 1,0,0; 0,1,0], by
  rw [mem_specialOrthogonalGroup_iff, mem_orthogonalGroup_iff']
  constructor
  · ext i j; fin_cases i <;> fin_cases j <;> norm_num [Matrix.mul_apply,Fin.sum_univ_three]
  · norm_num [det_fin_three]⟩

local notation "φ" => Real.goldenRatio
local notation "ψ" => (Real.goldenRatio - 1)

/-- grp.linear.rotation-groups-of-the-solids. The short coordinate. -/
theorem short : ψ = φ⁻¹ := by
  rw [Real.inv_goldenRatio]; linarith [Real.goldenRatio_add_goldenConj]

/-- grp.linear.rotation-groups-of-the-solids. Tetrahedral vertices. -/
def tetra : Set V := {![1,1,1],![1,-1,-1],![-1,1,-1],![-1,-1,1]}

/-- grp.linear.rotation-groups-of-the-solids. Antipodal completion. -/
def both {n : ℕ} (v : Fin n → V) : Set V := Set.range v ∪ Set.range (fun i => -v i)

/-- grp.linear.rotation-groups-of-the-solids. Icosahedral representatives in cycle order. -/
def u : Fin 6 → V := ![![0,1,φ], ![1,φ,0], ![-1,φ,0], ![-φ,0,1], ![0,-1,φ], ![φ,0,1]]

/-- grp.linear.rotation-groups-of-the-solids. Dodecahedral representatives in cycle order. -/
def w : Fin 10 → V := ![![1,1,1], ![0,φ,ψ], ![-1,1,1], ![-ψ,0,φ], ![ψ,0,φ],
  ![1,-1,1], ![φ,ψ,0], ![0,φ,-ψ], ![-φ,ψ,0], ![-1,-1,1]]

/-- grp.linear.rotation-groups-of-the-solids. Icosahedron. -/
def ico := both u

/-- grp.linear.rotation-groups-of-the-solids. Dodecahedron. -/
def dod := both w

/-- grp.linear.rotation-groups-of-the-solids. Orthogonality and determinant by expansion. -/
def turn : S := ⟨!![ψ/2,-φ/2,1/2; φ/2,1/2,ψ/2; -1/2,ψ/2,φ/2], by
  rw [mem_specialOrthogonalGroup_iff, mem_orthogonalGroup_iff']
  constructor
  · ext i j; fin_cases i <;> fin_cases j <;>
      norm_num [Matrix.mul_apply,Fin.sum_univ_three,Matrix.one_apply] <;>
      linarith [Real.goldenRatio_sq]
  · norm_num [det_fin_three]
    linarith [Real.goldenRatio_sq, congrArg (fun x : ℝ => φ*x) Real.goldenRatio_sq]⟩

/-- grp.linear.rotation-groups-of-the-solids. Check generators on representatives. -/
theorem onBoth {n : ℕ} (v : Fin n → V) (g : S) (t : Fin n → Fin n)
    (h : ∀ i, g.val *ᵥ v i = v (t i) ∨ g.val *ᵥ v i = -v (t i)) :
    g ∈ Rot (both v) := by
  apply onto ((Set.finite_range v).union (Set.finite_range _))
  rintro x (⟨i,rfl⟩|⟨i,rfl⟩)
  · exact (h i).imp (fun a => ⟨t i,a.symm⟩) (fun a => ⟨t i,a.symm⟩)
  · rw [mulVec_neg]
    rcases h i with a|a <;> rw [a]
    · exact Or.inr ⟨t i,rfl⟩
    · rw [neg_neg]; exact Or.inl ⟨t i,rfl⟩

/-- grp.linear.rotation-groups-of-the-solids. First cycle and fixed point. -/
def nextI : Fin 6 → Fin 6 := ![0,2,3,4,5,1]

/-- grp.linear.rotation-groups-of-the-solids. Step generators, R on I. -/
theorem turnI (i : Fin 6) : turn.val *ᵥ u i = u (nextI i) := by
  funext j
  fin_cases i <;> fin_cases j <;>
    norm_num [turn,u,nextI,mulVec,dotProduct,Fin.sum_univ_three] <;>
    linarith [Real.goldenRatio_sq]

/-- grp.linear.rotation-groups-of-the-solids. Both coordinate lists span, by
taking half differences (or sums) of representatives. -/
theorem spans {n : ℕ} (v : Fin n → V) (a b : J → Fin n) (s : J → ℝ)
    (h : ∀ i, e i = (1/2:ℝ) • (v (a i) + s i • v (b i))) :
    Submodule.span ℝ (Set.range v) = ⊤ := by
  let L := Submodule.span ℝ (Set.range v)
  have incl (i : Fin n) : v i ∈ L := Submodule.subset_span (Set.mem_range_self i)
  apply top_unique
  rw [← (Pi.basisFun ℝ J).span_eq]
  apply Submodule.span_le.mpr
  rintro _ ⟨i,rfl⟩
  rw [Pi.basisFun_apply]
  change e i ∈ L
  rw [h]
  exact L.smul_mem _ (L.add_mem (incl _) (L.smul_mem _ (incl _)))

/-- grp.linear.rotation-groups-of-the-solids. The cycle fixes the spanning set after five turns. -/
theorem turnOrder : orderOf turn = 5 := by
  have sp := spans u ![1,0,3] ![2,4,5] ![-1,-1,1] (by
    intro i; funext j; fin_cases i <;> fin_cases j <;> norm_num [e,u,Pi.single_apply])
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  apply orderOf_eq_prime
  · have eq : Set.EqOn (turn^5 : S).val.mulVecLin (1 : S).val.mulVecLin (Set.range u) := by
      rintro _ ⟨i,rfl⟩
      change (turn^5 : S).val *ᵥ u i = (1:M) *ᵥ u i
      have step (g : S) (k : Fin 6) : (g * turn : S).val *ᵥ u k = g.val *ᵥ u (nextI k) := by
        rw [← turnI]; exact (mulVec_mulVec _ _ _).symm
      simp only [pow_succ,pow_zero,step]
      congr 2
      fin_cases i <;> rfl
    exact Subtype.ext (ext_of_mulVec_single fun i =>
      LinearMap.eqOn_span eq (x := Pi.single i 1) (by rw [sp]; trivial))
  · intro eq
    have hh := turnI 1
    rw [eq] at hh
    have := congrFun hh 0
    norm_num [u,nextI] at this

/-- grp.linear.rotation-groups-of-the-solids. Coordinate cycle order. -/
theorem cycOrder : orderOf cyc = 3 := by
  apply orderOf_eq_prime
  · apply Subtype.ext
    rw [pow_succ,sq]
    change (cyc.val * cyc.val) * cyc.val = (1:M)
    ext i j; fin_cases i <;> fin_cases j <;> norm_num [cyc,Matrix.mul_apply,Fin.sum_univ_three]
  · intro eq
    have := congrArg (fun g : S => g.val 0 0) eq
    norm_num [cyc] at this

/-- grp.linear.rotation-groups-of-the-solids. The five proposed generators. -/
def gens : Set S := {d₁,d₂,d₃,cyc,turn}

/-- grp.linear.rotation-groups-of-the-solids. Step generators, coordinate checks. -/
theorem onI : gens ⊆ Rot ico := by
  rintro g (rfl|rfl|rfl|rfl|rfl)
  · apply onBoth u d₁ ![0,2,1,5,4,3]
    intro i; fin_cases i <;> norm_num [funext_iff,Fin.forall_fin_succ,d₁,u,mulVec,dotProduct,Fin.sum_univ_three]
  · apply onBoth u d₂ ![4,2,1,3,0,5]
    intro i; fin_cases i <;> norm_num [funext_iff,Fin.forall_fin_succ,d₂,u,mulVec,dotProduct,Fin.sum_univ_three]
  · apply onBoth u d₃ ![4,1,2,5,0,3]
    intro i; fin_cases i <;> norm_num [funext_iff,Fin.forall_fin_succ,d₃,u,mulVec,dotProduct,Fin.sum_univ_three]
  · apply onBoth u cyc ![5,0,4,2,3,1]
    intro i; fin_cases i <;> norm_num [funext_iff,Fin.forall_fin_succ,cyc,u,mulVec,dotProduct,Fin.sum_univ_three]
  · exact onBoth u turn nextI fun i => Or.inl (turnI i)

/-- grp.linear.rotation-groups-of-the-solids. Orbit-stabilizer on vectors. -/
theorem countOrbit (G : Subgroup S) (p : V) :
    Nat.card (orbit G p) * Nat.card (stab G p) = Nat.card G := by
  let f : stabilizer G p ≃ stab G p :=
    { toFun := fun a => ⟨a.val.val,a.val.property,a.property⟩
      invFun := fun a => ⟨⟨a.val,a.property.1⟩,a.property.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [← Nat.card_congr f, ← Nat.card_prod]
  exact Nat.card_congr (orbitProdStabilizerEquivGroup G p)

/-- grp.linear.rotation-groups-of-the-solids. Squared distance four. -/
def edge (x y : V) := (x-y) ⬝ᵥ (x-y) = 4

/-- grp.linear.rotation-groups-of-the-solids. Cube long diagonals as antipodal pairs. -/
def diagonals : Set (Set V) := (fun x => ({x,-x} : Set V)) '' cube

/-- grp.linear.rotation-groups-of-the-solids. Edge axes are represented by
the opposite midpoints on the sphere of edge midpoints. -/
def axes : Set (Set V) := {a | ∃ x ∈ ico, ∃ y ∈ ico, edge x y ∧
  a = { (1/2:ℝ) • (x+y), -((1/2:ℝ) • (x+y)) }}

/-- grp.linear.rotation-groups-of-the-solids. The triples acted on in the A5 quote. -/
def triples : Set (Set (Set V)) := {t | t ⊆ axes ∧ t.Finite ∧ t.ncard = 3 ∧
  t.Pairwise (fun a b => ∀ x ∈ a, ∀ y ∈ b, x ⬝ᵥ y = 0)}

/-- grp.linear.rotation-groups-of-the-solids. Quote grp.zoo.a4-tetrahedron. -/
def tetraAction : Prop :=
  ∃ (f : Rot tetra ≃* alternatingGroup (Fin 4)) (v : Fin 4 ≃ ↥tetra),
    ∀ g i, g.val.val *ᵥ (v i).val = (v ((f g).val i)).val

/-- grp.linear.rotation-groups-of-the-solids. Quote grp.zoo.s4-cube. -/
def cubeAction : Prop :=
  ∃ (f : Rot cube ≃* Equiv.Perm (Fin 4)) (v : Fin 4 ≃ ↥diagonals),
    ∀ g i, g.val.val.mulVec '' (v i).val = (v (f g i)).val

/-- grp.linear.rotation-groups-of-the-solids. Quote grp.zoo.a5-icosahedron. -/
def icoAction : Prop :=
  ∃ (f : Rot ico ≃* alternatingGroup (Fin 5)) (v : Fin 5 ≃ ↥triples),
    ∀ g i, Set.image g.val.val.mulVec '' (v i).val = (v ((f g).val i)).val

/-- Three columns. The certificates of the cube and of the tetrahedron use it. -/
def cols (a b c : V) : M := (Matrix.of ![a,b,c])ᵀ

/-- Two matrices that agree on three columns of nonzero determinant are equal. -/
theorem agree {A B : M} {a b c : V} (hd : (cols a b c).det ≠ 0)
    (ha : A *ᵥ a = B *ᵥ a) (hb : A *ᵥ b = B *ᵥ b) (hc : A *ᵥ c = B *ᵥ c) :
    A = B := by
  have h : A * cols a b c = B * cols a b c := by
    ext i j
    fin_cases j
    · exact congrFun ha i
    · exact congrFun hb i
    · exact congrFun hc i
  simpa only [Matrix.mul_assoc, mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hd), mul_one]
    using congrArg (· * (cols a b c)⁻¹) h

end
end Arche.Lessons.Linear.RotationGroupsOfSolids
