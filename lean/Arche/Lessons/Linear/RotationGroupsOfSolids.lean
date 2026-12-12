import Mathlib
import Arche.Lessons.Linear.PolesOfRotationGroup
import Arche.Lessons.Linear.PoleCountingEquation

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
/-- grp.linear.false-cube-rotations-faithful-on-face-pairs.witness. By linearity
fixing an unordered pair amounts to sending its positive member to either member. -/
def FixPairs (g : S) := ∀ i, g.val *ᵥ e i = e i ∨ g.val *ᵥ e i = -e i

/-- grp.linear.false-cube-rotations-faithful-on-face-pairs.witness. Half turn
and full kernel, without the additional quotient identification. -/
theorem facePairs :
    d₁ ∈ Rot cube ∧ d₁ ≠ 1 ∧ FixPairs d₁ ∧
    ∀ g : S, g ∈ Rot cube ∧ FixPairs g ↔ g = 1 ∨ g = d₁ ∨ g = d₂ ∨ g = d₃ := by
  have mem (g : S) (h : FixPairs g) : g ∈ Rot cube :=
    (cubeStep.2 g).mpr fun i => ⟨i,h i⟩
  have fixes : ∀ g : S, g = 1 ∨ g = d₁ ∨ g = d₂ ∨ g = d₃ → FixPairs g := by
    rintro g (rfl|rfl|rfl|rfl) i <;> fin_cases i <;>
      norm_num [d₁,d₂,d₃,e,mulVec_single_one,funext_iff,Fin.forall_fin_succ,Pi.single_apply,col,Matrix.one_apply]
  have h := fixes d₁ (by simp)
  refine ⟨mem _ h, ?_, h, fun g => ⟨fun ⟨_,hg⟩ => ?_,fun k => ⟨mem _ (fixes g k),fixes g k⟩⟩⟩
  · intro eq
    have := congrArg (fun g : S => g.val 1 1) eq
    norm_num [d₁] at this
  · have colSign (j : J) : ∃ t : ℝ, (t = 1 ∨ t = -1) ∧ ∀ i, g.val i j = t * e j i := by
      have hh := hg j
      rw [e,mulVec_single_one] at hh
      rcases hh with hh|hh
      · exact ⟨1,Or.inl rfl,fun i => by rw [one_mul]; exact congrFun hh i⟩
      · exact ⟨-1,Or.inr rfl,fun i => by rw [neg_one_mul]; exact congrFun hh i⟩
    obtain ⟨a,ha,ea⟩ := colSign 0
    obtain ⟨b,hb,eb⟩ := colSign 1
    obtain ⟨c,hc,ec⟩ := colSign 2
    have mat : g.val = !![a,0,0; 0,b,0; 0,0,c] := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [ea,eb,ec,e]
    have det := (mem_specialOrthogonalGroup_iff.mp g.property).2
    rw [mat,det_fin_three] at det
    rcases ha with rfl|rfl <;> rcases hb with rfl|rfl <;> rcases hc with rfl|rfl <;>
      norm_num at det
    · left; apply Subtype.ext; rw [mat]; ext i j; fin_cases i <;> fin_cases j <;> simp
    · exact Or.inr (Or.inl (Subtype.ext mat))
    · exact Or.inr (Or.inr (Or.inl (Subtype.ext mat)))
    · exact Or.inr (Or.inr (Or.inr (Subtype.ext mat)))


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

/-- grp.linear.rotation-groups-of-the-solids. The diagonal subgroup. -/
def four : Subgroup S where
  carrier := {g | g ∈ Rot cube ∧ FixPairs g}
  one_mem' := (facePairs.2.2.2 _).mpr (Or.inl rfl)
  mul_mem' := by
    rintro g h ⟨gm,gf⟩ ⟨hm,hf⟩
    refine ⟨mul_mem gm hm, fun i => ?_⟩
    change (g.val * h.val) *ᵥ e i = _ ∨ (g.val * h.val) *ᵥ e i = _
    rw [← mulVec_mulVec]
    rcases hf i with a|a
    · rw [a]; exact gf i
    · rw [a,mulVec_neg]; rcases gf i with b|b <;> simp [b]
  inv_mem' := by
    rintro g ⟨gm,gf⟩
    refine ⟨inv_mem gm, fun i => ?_⟩
    have eq := inv_smul_smul g (e i)
    change (g⁻¹).val *ᵥ (g.val *ᵥ e i) = e i at eq
    rcases gf i with a|a
    · rw [a] at eq; exact Or.inl eq
    · rw [a,mulVec_neg] at eq; exact Or.inr (neg_eq_iff_eq_neg.mp eq)

/-- grp.linear.rotation-groups-of-the-solids. Count the four distinct diagonals. -/
theorem fourCard : Nat.card four = 4 := by
  let f : Fin 4 → S := ![1,d₁,d₂,d₃]
  have inj : Function.Injective f := by
    intro i j h
    have a := congrArg (fun g : S => g.val 0 0) h
    have b := congrArg (fun g : S => g.val 1 1) h
    fin_cases i <;> fin_cases j <;> first | rfl | solve | norm_num [f,d₁,d₂,d₃] at a | norm_num [f,d₁,d₂,d₃] at b
  have eq : (four : Set S) = Set.range f := by
    ext g
    change g ∈ Rot cube ∧ FixPairs g ↔ _
    rw [facePairs.2.2.2]
    constructor
    · rintro (rfl|rfl|rfl|rfl)
      · exact ⟨0,rfl⟩
      · exact ⟨1,rfl⟩
      · exact ⟨2,rfl⟩
      · exact ⟨3,rfl⟩
    · rintro ⟨i,rfl⟩
      fin_cases i <;> simp [f]
  change Nat.card ↥(four : Set S) = 4
  rw [eq, Nat.card_congr (Equiv.ofInjective f inj).symm, Nat.card_fin]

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


/-- grp.linear.rotation-groups-of-the-solids. Step generators. Lagrange gives
divisibility by 4, 3 and 5, forcing the whole group. -/
theorem generators (size : Nat.card (Rot ico) = 60) : Subgroup.closure gens = Rot ico := by
  let H := Subgroup.closure gens
  have le : H ≤ Rot ico := (Subgroup.closure_le _).mpr onI
  have fin : Finite (Rot ico) := (Nat.card_pos_iff.mp (by omega : 0 < Nat.card (Rot ico))).2
  have sub : four ≤ H := by
    intro g hg
    rcases (facePairs.2.2.2 g).mp hg with rfl|rfl|rfl|rfl
    · exact H.one_mem
    all_goals exact Subgroup.subset_closure (by simp [gens])
  have dv := Subgroup.card_dvd_of_le sub
  rw [fourCard] at dv
  have div (g : S) (hg : g ∈ gens) : orderOf g ∣ Nat.card H := by
    let a : H := ⟨g,Subgroup.subset_closure hg⟩
    change orderOf a.val ∣ _
    rw [Subgroup.orderOf_coe]; exact orderOf_dvd_natCard a
  have c := div cyc (by simp [gens])
  have t := div turn (by simp [gens])
  rw [cycOrder] at c
  rw [turnOrder] at t
  have pos := Nat.pos_of_dvd_of_pos (Subgroup.card_dvd_of_le le) (by omega)
  apply Subgroup.eq_of_le_of_card_ge le
  have sixty : 60 ∣ Nat.card H := by omega
  exact size.le.trans (Nat.le_of_dvd pos sixty)

/-- grp.linear.rotation-groups-of-the-solids. Step dual, two cycles plus antipodes. -/
theorem turnD (i : Fin 10) : turn.val *ᵥ w i = w (![1,2,3,4,0,6,7,8,9,5] i) := by
  funext j
  fin_cases i <;> fin_cases j <;>
    norm_num [turn,w,mulVec,dotProduct,Fin.sum_univ_three] <;> linarith [Real.goldenRatio_sq]

/-- grp.linear.rotation-groups-of-the-solids. Step dual. Check all five generators. -/
theorem dual (gen : Subgroup.closure gens = Rot ico) : Rot ico ≤ Rot dod := by
  rw [← gen,Subgroup.closure_le]
  rintro g (rfl|rfl|rfl|rfl|rfl)
  · apply onBoth w d₁ ![2,1,0,4,3,9,8,7,6,5]
    intro i; fin_cases i <;> norm_num [funext_iff,Fin.forall_fin_succ,d₁,w,mulVec,dotProduct,Fin.sum_univ_three]
  · apply onBoth w d₂ ![5,7,9,3,4,0,8,1,6,2]
    intro i; fin_cases i <;> norm_num [funext_iff,Fin.forall_fin_succ,d₂,w,mulVec,dotProduct,Fin.sum_univ_three]
  · apply onBoth w d₃ ![9,7,5,4,3,2,6,1,8,0]
    intro i; fin_cases i <;> norm_num [funext_iff,Fin.forall_fin_succ,d₃,w,mulVec,dotProduct,Fin.sum_univ_three]
  · apply onBoth w cyc ![0,4,5,8,6,9,1,3,7,2]
    intro i; fin_cases i <;> norm_num [funext_iff,Fin.forall_fin_succ,cyc,w,mulVec,dotProduct,Fin.sum_univ_three]
  · exact onBoth w turn ![1,2,3,4,0,6,7,8,9,5] fun i => Or.inl (turnD i)

/-- grp.linear.rotation-groups-of-the-solids. D spans by three corner differences. -/
theorem finiteD : Finite (Rot dod) := by
  apply finiteRot (X := both w) ((Set.finite_range w).union (Set.finite_range _))
  have sp := spans w ![0,0,0] ![2,5,9] ![-1,-1,1] (by
    intro i; funext j; fin_cases i <;> fin_cases j <;> norm_num [e,w,Pi.single_apply])
  exact top_unique (sp.ge.trans (Submodule.span_mono Set.subset_union_left))

/-- grp.linear.rotation-groups-of-the-solids. Extract a unit pole with the
stated stabilizer size from the sorted table. -/
theorem poleSize (K : Subgroup S) [Finite K] (n : ℕ) (hn : n ∈ sortedOrders K) :
    ∃ p : V, p ⬝ᵥ p = 1 ∧ Nat.card (stab K p) = n := by
  unfold sortedOrders at hn
  rw [Multiset.mem_sort,Multiset.mem_map] at hn
  obtain ⟨q,_,rfl⟩ := hn
  let _ := poleAction K
  obtain ⟨_,_,_,hp,_⟩ := q.out.property
  refine ⟨q.out.val,hp,?_⟩
  let f : stabilizer K q.out ≃ stab K q.out.val :=
    { toFun := fun a => ⟨a.val.val, a.val.property,
        congrArg Subtype.val (show a.val • q.out = q.out from a.property)⟩
      invFun := fun a => ⟨⟨a.val, a.property.1⟩, Subtype.ext a.property.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  exact Nat.card_congr f.symm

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

/-- grp.linear.rotation-groups-of-the-solids. The first and fourth generators do not commute. -/
theorem noncommute : d₁ * cyc ≠ cyc * d₁ := by
  intro eq
  have hh := congrArg (fun g : S => g.val 1 0) eq
  change (d₁.val * cyc.val) 1 0 = (cyc.val * d₁.val) 1 0 at hh
  norm_num [d₁,cyc,Matrix.mul_apply,Fin.sum_univ_three] at hh


/-- grp.linear.rotation-groups-of-the-solids. Element order spectrum. -/
def orders (G : Type) [Group G] := Set.range (orderOf : G → ℕ)

/-- grp.linear.rotation-groups-of-the-solids. Step equal. The two small-orbit
rows contradict noncommutation and the catalogue spectrum respectively. -/
theorem equal (size : Nat.card (Rot ico) = 60) (spec : orders (Rot ico) = {1,2,3,5})
    (le : Rot ico ≤ Rot dod) : Rot ico = Rot dod := by
  let K := Rot dod
  let G := Rot ico
  have fin : Finite K := finiteD
  have lb : 60 ≤ Nat.card K := size.ge.trans (Subgroup.card_le_of_le le)
  have cyclic (p : V) (hp : p ⬝ᵥ p = 1) : IsCyclic (stab K p) := by
    rw [((polesOfRotationGroup K).2.2.2.1 p hp).2.1]
    infer_instance
  apply Subgroup.eq_of_le_of_card_ge le
  change Nat.card K ≤ Nat.card (Rot ico)
  rw [size]
  have table := (poleCountingEquation K (by omega)).2.2.2
  rcases table with ⟨row,_,_⟩|⟨n,hn,row,card,_,_⟩|⟨_,h,_⟩|⟨_,h,_⟩|⟨_,h,_⟩
  · obtain ⟨p,hp,hs⟩ := poleSize K (Nat.card K) (by simp [row])
    have eq : stab K p = K := Subgroup.eq_of_le_of_card_ge (fun _ hg => hg.1) hs.ge
    have ck := cyclic p hp
    rw [eq] at ck
    let _ : CommGroup K := IsCyclic.commGroup
    let a : K := ⟨d₁,le (onI (by simp [gens]))⟩
    let b : K := ⟨cyc,le (onI (by simp [gens]))⟩
    exact (noncommute (congrArg Subtype.val (mul_comm a b))).elim
  · obtain ⟨p,hp,hs⟩ := poleSize K n (by simp [row])
    have two := countOrbit K p
    rw [hs,card] at two
    have ok := Nat.eq_of_mul_eq_mul_right (by omega : 0 < n) two
    have sub : orbit G p ⊆ orbit K p := by
      rintro _ ⟨g,rfl⟩
      exact ⟨⟨g.val,le g.property⟩,rfl⟩
    have small := (Nat.card_mono (show (orbit K p).Finite from
      Set.finite_range (fun g : K => g • p)) sub).trans ok.le
    have prod := countOrbit G p
    rw [show Nat.card G = 60 from size] at prod
    have big : Nat.card (stab G p) = 60 ∨ Nat.card (stab G p) = 30 := by
      interval_cases h : Nat.card (orbit G p) <;> omega
    have ck := cyclic p hp
    have cg : IsCyclic (stab G p) := Subgroup.isCyclic_of_le
      (show stab G p ≤ stab K p from fun _ hg => ⟨le hg.1,hg.2⟩)
    obtain ⟨a,ha⟩ := IsCyclic.exists_ofOrder_eq_natCard (α := stab G p)
    let b : G := ⟨a.val,a.property.1⟩
    have h : orderOf b ∈ orders (Rot ico) := ⟨b,rfl⟩
    rw [spec, ← Subgroup.orderOf_coe b, show b.val = a.val from rfl,
      Subgroup.orderOf_coe, ha] at h
    rcases big with hbig|hbig <;> rw [hbig] at h <;> norm_num at h
  all_goals omega


/-- grp.linear.rotation-groups-of-the-solids. Auxiliary catalogue calculation.
Enumerate partitions into nontrivial cycle lengths with total at most five. -/
theorem types (s : Multiset ℕ) (bound : s.sum ≤ 5) (lo : ∀ a ∈ s, 2 ≤ a) :
    (s.sum ≤ 4 → s.lcm = 1 ∨ s.lcm = 2 ∨ s.lcm = 3 ∨ s.lcm = 4) ∧
    ((-1 : ℤˣ) ^ (s.sum + s.card) = 1 →
      s.lcm = 1 ∨ s.lcm = 2 ∨ s.lcm = 3 ∨ (s.lcm = 5 ∧ s.sum = 5)) := by
  obtain ⟨l,rfl⟩ := Quotient.exists_rep s
  change (l : Multiset ℕ).sum ≤ 5 at bound
  change ∀ a ∈ (l : Multiset ℕ), 2 ≤ a at lo
  change ((l : Multiset ℕ).sum ≤ 4 → _ ) ∧ _
  match l with
  | [] => simp
  | [a] =>
    have ha := lo a (by simp)
    simp at bound
    interval_cases a <;> decide
  | [a,b] =>
    have ha := lo a (by simp)
    have hb := lo b (by simp)
    simp at bound
    have ub : a ≤ 3 := by omega
    have vb : b ≤ 3 := by omega
    interval_cases a <;> interval_cases b <;> first | omega | decide
  | a::b::c::t =>
    have ha := lo a (by simp)
    have hb := lo b (by simp)
    have hc := lo c (by simp)
    simp at bound
    omega

/-- grp.linear.rotation-groups-of-the-solids. Apply cycle sign and lcm formulas. -/
theorem evenTypes {n : ℕ} (hn : n ≤ 5) (a : alternatingGroup (Fin n)) :
    orderOf a = 1 ∨ orderOf a = 2 ∨ orderOf a = 3 ∨ (orderOf a = 5 ∧ n = 5) := by
  have bound := a.val.sum_cycleType_le
  rw [Fintype.card_fin] at bound
  have sign := Equiv.Perm.mem_alternatingGroup.mp a.property
  rw [Equiv.Perm.sign_of_cycleType] at sign
  have ht := (types a.val.cycleType (bound.trans hn)
    (fun _ h => Equiv.Perm.two_le_of_mem_cycleType h)).2 sign
  rw [Equiv.Perm.lcm_cycleType, Subgroup.orderOf_coe] at ht
  omega

/-- grp.linear.rotation-groups-of-the-solids. Orders one, two and three occur by Cauchy. -/
theorem smallOrders (G : Type) [Group G] [Finite G] (h : 6 ∣ Nat.card G) :
    ({1,2,3} : Set ℕ) ⊆ orders G := by
  rintro n (rfl|rfl|rfl)
  · exact ⟨1,orderOf_one⟩
  · exact exists_prime_orderOf_dvd_card' 2 (dvd_trans (by decide : 2 ∣ 6) h)
  · exact exists_prime_orderOf_dvd_card' 3 (dvd_trans (by decide : 3 ∣ 6) h)

/-- grp.linear.rotation-groups-of-the-solids. Auxiliary results quoted in catalogue
from grp.zoo.a4-elements-and-classes, grp.zoo.s4-cycle-types and grp.zoo.a5-classes. -/
theorem spectra :
    orders (alternatingGroup (Fin 4)) = {1,2,3} ∧
    orders (Equiv.Perm (Fin 4)) = {1,2,3,4} ∧
    orders (alternatingGroup (Fin 5)) = {1,2,3,5} := by
  have a : Nat.card (alternatingGroup (Fin 4)) = 12 := by
    rw [nat_card_alternatingGroup,Nat.card_fin]; rfl
  have b : Nat.card (Equiv.Perm (Fin 4)) = 24 := by
    rw [Nat.card_perm,Nat.card_fin]; rfl
  have c : Nat.card (alternatingGroup (Fin 5)) = 60 := by
    rw [nat_card_alternatingGroup,Nat.card_fin]; rfl
  refine ⟨Set.Subset.antisymm ?_ (smallOrders _ (by rw [a]; decide)),
    Set.Subset.antisymm ?_ ?_, Set.Subset.antisymm ?_ ?_⟩
  · rintro _ ⟨x,rfl⟩
    simpa using evenTypes (by decide : 4 ≤ 5) x
  · rintro _ ⟨x,rfl⟩
    have bound := x.sum_cycleType_le
    rw [Fintype.card_fin] at bound
    have ht := (types x.cycleType (by omega)
      (fun _ h => Equiv.Perm.two_le_of_mem_cycleType h)).1 bound
    simpa [Equiv.Perm.lcm_cycleType] using ht
  · have sub := smallOrders (Equiv.Perm (Fin 4)) (by rw [b]; decide)
    rintro n (rfl|rfl|rfl|rfl)
    · exact sub (by simp)
    · exact sub (by simp)
    · exact sub (by simp)
    · refine ⟨finRotate 4, (orderOf_eq_iff (by decide : 0 < 4)).mpr ⟨?_,?_⟩⟩
      · ext i; fin_cases i <;> rfl
      · intro m hm hp
        interval_cases m <;> intro eq <;> have := Equiv.congr_fun eq 0 <;> revert this <;> decide
  · rintro _ ⟨x,rfl⟩
    simpa using evenTypes (by decide : 5 ≤ 5) x
  · have sub := smallOrders (alternatingGroup (Fin 5)) (by rw [c]; decide)
    rintro n (rfl|rfl|rfl|rfl)
    · exact sub (by simp)
    · exact sub (by simp)
    · exact sub (by simp)
    · have : Fact (Nat.Prime 5) := ⟨by decide⟩
      exact exists_prime_orderOf_dvd_card' 5 (G := alternatingGroup (Fin 5)) (by rw [c]; decide)

/-- grp.linear.rotation-groups-of-the-solids. Squared distance four. -/
def edge (x y : V) := (x-y) ⬝ᵥ (x-y) = 4

/-- grp.linear.rotation-groups-of-the-solids. Scaled sum of a triangular face. -/
def face (z : V) : Prop := ∃ x ∈ ico, ∃ y ∈ ico, ∃ t ∈ ico,
  edge x y ∧ edge y t ∧ edge x t ∧ x + y + t = φ^2 • z

/-- grp.linear.rotation-groups-of-the-solids. Rotations preserve the face-sum relation. -/
theorem moveFace (g : S) (hg : g ∈ Rot ico) {z : V} (hz : face z) :
    face (g.val *ᵥ z) := by
  obtain ⟨x,hx,y,hy,t,ht,a,b,c,d⟩ := hz
  have maps := Set.mapsTo_iff_image_subset.mpr ((memRot _ _).mp hg).le
  have keep (v r : V) (h : edge v r) : edge (g.val *ᵥ v) (g.val *ᵥ r) := by
    unfold edge; rw [← mulVec_sub,dot]; exact h
  refine ⟨_,maps hx,_,maps hy,_,maps ht,keep _ _ a,keep _ _ b,keep _ _ c,?_⟩
  rw [← mulVec_add,← mulVec_add,d,mulVec_smul]

/-- grp.linear.rotation-groups-of-the-solids. Step face-sums. Move the initial
triple along the first cycle, then permute coordinates and change two signs. -/
theorem faceSums : ∀ z ∈ dod, face z := by
  have h0 : face (w 0) := by
    have mem (i : Fin 6) : u i ∈ ico := Or.inl ⟨i,rfl⟩
    refine ⟨_,mem 0,_,mem 1,_,mem 5,?_,?_,?_,?_⟩
    · norm_num [edge,u,dotProduct,Fin.sum_univ_three]; linarith [Real.goldenRatio_sq]
    · norm_num [edge,u,dotProduct,Fin.sum_univ_three]; linarith [Real.goldenRatio_sq]
    · norm_num [edge,u,dotProduct,Fin.sum_univ_three]; linarith [Real.goldenRatio_sq]
    · funext i; fin_cases i <;> norm_num [u,w,Real.goldenRatio_sq] <;> ring
  have via (g : S) (hg : g ∈ gens) {x z : V} (hx : face x) (eq : g.val *ᵥ x = z) : face z :=
    eq ▸ moveFace g (onI hg) hx
  have h1 : face (w 1) := via turn (by simp [gens]) h0 (turnD 0)
  have h2 : face (w 2) := via turn (by simp [gens]) h1 (turnD 1)
  have h4 : face (w 4) := via cyc (by simp [gens]) h1 (by
      funext j; fin_cases j <;> norm_num [w,cyc,mulVec,dotProduct,Fin.sum_univ_three])
  have h6 : face (w 6) := via cyc (by simp [gens]) h4 (by
      funext j; fin_cases j <;> norm_num [w,cyc,mulVec,dotProduct,Fin.sum_univ_three])
  rintro z (⟨i,rfl⟩|⟨i,rfl⟩) <;> fin_cases i
  · exact h0
  · exact h1
  · exact h2
  · change face (w 3)
    exact via d₃ (by simp [gens]) h4 (by
      funext j; fin_cases j <;> norm_num [w,d₃,mulVec,dotProduct,Fin.sum_univ_three])
  · exact h4
  · change face (w 5)
    exact via d₃ (by simp [gens]) h2 (by
      funext j; fin_cases j <;> norm_num [w,d₃,mulVec,dotProduct,Fin.sum_univ_three])
  · exact h6
  · change face (w 7)
    exact via d₂ (by simp [gens]) h1 (by
      funext j; fin_cases j <;> norm_num [w,d₂,mulVec,dotProduct,Fin.sum_univ_three])
  · change face (w 8)
    exact via d₂ (by simp [gens]) h6 (by
      funext j; fin_cases j <;> norm_num [w,d₂,mulVec,dotProduct,Fin.sum_univ_three])
  · change face (w 9)
    exact via d₃ (by simp [gens]) h0 (by
      funext j; fin_cases j <;> norm_num [w,d₃,mulVec,dotProduct,Fin.sum_univ_three])
  · change face (-w 0)
    exact via d₁ (by simp [gens]) h2 (by
      funext j; fin_cases j <;> norm_num [w,d₁,mulVec,dotProduct,Fin.sum_univ_three])
  · change face (-w 1)
    exact via d₁ (by simp [gens]) h1 (by
      funext j; fin_cases j <;> norm_num [w,d₁,mulVec,dotProduct,Fin.sum_univ_three])
  · change face (-w 2)
    exact via d₁ (by simp [gens]) h0 (by
      funext j; fin_cases j <;> norm_num [w,d₁,mulVec,dotProduct,Fin.sum_univ_three])
  · change face (-w 3)
    exact via d₁ (by simp [gens]) h4 (by
      funext j; fin_cases j <;> norm_num [w,d₁,mulVec,dotProduct,Fin.sum_univ_three])
  · change face (-w 4)
    exact via d₂ (by simp [gens]) h4 (by
      funext j; fin_cases j <;> norm_num [w,d₂,mulVec,dotProduct,Fin.sum_univ_three])
  · change face (-w 5)
    exact via d₂ (by simp [gens]) h0 (by
      funext j; fin_cases j <;> norm_num [w,d₂,mulVec,dotProduct,Fin.sum_univ_three])
  · change face (-w 6)
    exact via d₃ (by simp [gens]) h6 (by
      funext j; fin_cases j <;> norm_num [w,d₃,mulVec,dotProduct,Fin.sum_univ_three])
  · change face (-w 7)
    exact via d₃ (by simp [gens]) h1 (by
      funext j; fin_cases j <;> norm_num [w,d₃,mulVec,dotProduct,Fin.sum_univ_three])
  · change face (-w 8)
    exact via d₁ (by simp [gens]) h6 (by
      funext j; fin_cases j <;> norm_num [w,d₁,mulVec,dotProduct,Fin.sum_univ_three])
  · change face (-w 9)
    exact via d₂ (by simp [gens]) h2 (by
      funext j; fin_cases j <;> norm_num [w,d₂,mulVec,dotProduct,Fin.sum_univ_three])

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

/-- grp.linear.rotation-groups-of-the-solids. Isomorphisms transport spectra. -/
theorem transfer {G H : Type} [Group G] [Group H] (f : G ≃* H) :
    orders G = orders H := by
  apply Set.Subset.antisymm
  · rintro _ ⟨x,rfl⟩; exact ⟨f x,f.orderOf_eq x⟩
  · rintro _ ⟨x,rfl⟩; exact ⟨f.symm x,f.symm.orderOf_eq x⟩

/-- grp.linear.rotation-groups-of-the-solids. The tetrahedron and its negative
give the eight cube corners. -/
theorem corners : tetra ∪ (fun v => -v) '' tetra = cube := by
  apply Set.Subset.antisymm
  · have sub : tetra ⊆ cube := by
      rintro x (rfl|rfl|rfl|rfl) i <;> fin_cases i <;> norm_num
    rintro x (hx|⟨y,hy,rfl⟩)
    · exact sub hx
    · intro i
      rcases sub hy i with a|a <;> simp [a]
  · intro x hx
    have mem : x ∈ tetra ∪ (fun v => -v) '' tetra ↔ x ∈ tetra ∨ -x ∈ tetra := by
      simp only [Set.mem_union,Set.mem_image,neg_eq_iff_eq_neg,exists_eq_right]
    rw [mem]
    rcases hx 0 with a|a <;> rcases hx 1 with b|b <;> rcases hx 2 with c|c <;>
      norm_num [tetra,funext_iff,Fin.forall_fin_succ,a,b,c]

/-- grp.linear.rotation-groups-of-the-solids. Catalogue step, including part 4.
The three actions are explicit inputs in the SO(3) convention. -/
theorem catalogue (ht : tetraAction) (hc : cubeAction) (hi : icoAction) :
    Nat.card (Rot tetra) = 12 ∧ Nat.card (Rot cube) = 24 ∧ Nat.card (Rot ico) = 60 ∧
    orders (Rot tetra) = {1,2,3} ∧ orders (Rot cube) = {1,2,3,4} ∧
    orders (Rot ico) = {1,2,3,5} := by
  obtain ⟨ft,_⟩ := ht
  obtain ⟨fc,_⟩ := hc
  obtain ⟨fi,_⟩ := hi
  refine ⟨?_,?_,?_,(transfer ft).trans spectra.1,(transfer fc).trans spectra.2.1,
    (transfer fi).trans spectra.2.2⟩
  · rw [Nat.card_congr ft.toEquiv,nat_card_alternatingGroup,Nat.card_fin]; rfl
  · rw [Nat.card_congr fc.toEquiv,Nat.card_perm,Nat.card_fin]; rfl
  · rw [Nat.card_congr fi.toEquiv,nat_card_alternatingGroup,Nat.card_fin]; rfl

/-- grp.linear.rotation-groups-of-the-solids and
grp.linear.rotation-groups-of-the-solids.proof-reduce-to-three-groups-by-duality.
Conditional on the three quoted equivariant isomorphisms, with Euler's
identification included in the interpretation of the icosahedral quote.
The geometric terminology about faces and duality is represented by coordinates,
not a formal theory of polyhedra. -/
theorem rotationGroupsOfSolids (ht : tetraAction) (hc : cubeAction) (hi : icoAction) :
    (∀ X : Set V, X.Finite → Submodule.span ℝ X = ⊤ → Finite (Rot X)) ∧
    (∀ (X : Set V) (A : M), A ∈ orthogonalGroup J ℝ → ∀ c : ℝ, c ≠ 0 → ∀ g : S,
      ∃ h : S, h.val = Aᵀ * g.val * A ∧
        (g ∈ Rot ((fun x => c • (A *ᵥ x)) '' X) ↔ h ∈ Rot X)) ∧
    (tetraAction ∧ Nat.card (Rot tetra) = 12) ∧
    (Rot cube = Rot oct ∧ (∀ g : S, g ∈ Rot cube ↔ Signed g) ∧
      cubeAction ∧ Nat.card (Rot cube) = 24) ∧
    (Rot ico = Rot dod ∧ icoAction ∧ Nat.card (Rot ico) = 60) ∧
    (orders (Rot tetra) = {1,2,3} ∧ orders (Rot cube) = {1,2,3,4} ∧
      orders (Rot ico) = {1,2,3,5}) ∧
    tetra ∪ (fun v => -v) '' tetra = cube ∧ ∀ z ∈ dod, face z := by
  -- preliminaries
  have fin := fun (X : Set V) => finiteRot (X := X)
  have conj := transport
  -- cube
  have pair := cubeStep
  -- catalogue
  obtain ⟨nt,nc,ni,ot,oc,oi⟩ := catalogue ht hc hi
  -- generators
  have gen := generators ni
  -- dual
  have incl := dual gen
  -- equal
  have eq := equal ni oi incl
  -- face-sums
  have sums := faceSums
  exact ⟨fin,conj,⟨ht,nt⟩,⟨pair.1,pair.2,hc,nc⟩,⟨eq,hi,ni⟩,⟨ot,oc,oi⟩,corners,sums⟩

end
end Arche.Lessons.Linear.RotationGroupsOfSolids
