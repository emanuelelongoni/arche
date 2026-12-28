import Arche.Lessons.Linear.SymmetryGroupsOfSolids

/-! The rotation group of the regular dodecahedron acts on its five inscribed cubes as `A₅`, and the
full symmetry group is the product of the rotation group and the central inversion. The twenty
vertices are the centres of the faces of an icosahedron, up to scale. -/

namespace Arche.Lessons.Catalogue.Actions.DodecahedronSymmetries

open Matrix MulAction Arche.Lessons.Linear Arche.Lessons.Zoo RotationGroupsOfSolids
open scoped Pointwise
attribute [local instance] RotationGroupsOfSolids.action
noncomputable section
set_option maxHeartbeats 800000
set_option synthInstance.maxHeartbeats 100000
local notation "V" => (Fin 3 → ℝ)
local notation "M" => Matrix (Fin 3) (Fin 3) ℝ
local notation "G" => (Rot ico)
local notation "φ" => Real.goldenRatio
local notation "T" => IcosahedronRotations.T
attribute [local instance] Arche.Lessons.Zoo.IcosahedronRotations.vectorAction
attribute [local instance] Arche.Lessons.Zoo.IcosahedronRotations.cellAction
attribute [local instance] Arche.Lessons.Zoo.IcosahedronRotations.tripleAction

/-- The corners of a cube in space: the image of the standard cube under a similarity. -/
def IsCube (Q : Set V) : Prop :=
  ∃ A ∈ orthogonalGroup (Fin 3) ℝ, ∃ c : ℝ, c ≠ 0 ∧ ∃ t : V,
    Q = (fun x => c • (A *ᵥ x) + t) '' cube

/-- The inscribed cubes: the cubes whose corners are vertices of the dodecahedron. -/
def Inscribed : Set (Set V) := {Q | Q ⊆ dod ∧ IsCube Q}

/-! ### The standard cube and the triple of coordinate axes -/

theorem cube_neg {x : V} (hx : x ∈ cube) : -x ∈ cube := fun i => by
  rcases hx i with h | h <;> simp [h]

theorem dod_neg {x : V} (hx : x ∈ dod) : -x ∈ dod := by
  rcases hx with ⟨i, rfl⟩ | ⟨i, rfl⟩
  · exact Or.inr ⟨i, rfl⟩
  · exact Or.inl ⟨i, (neg_neg _).symm⟩

theorem cube_sub_dod : cube ⊆ dod := by
  have h (i : Fin 4) : Arche.Lessons.Zoo.CubeRotations.corner i ∈ dod := by
    fin_cases i
    · exact Or.inl ⟨0, rfl⟩
    · exact Or.inl ⟨2, rfl⟩
    · exact Or.inl ⟨5, rfl⟩
    · refine Or.inr ⟨9, ?_⟩
      funext j
      fin_cases j <;> norm_num [w, Arche.Lessons.Zoo.CubeRotations.corner]
  rw [Arche.Lessons.Zoo.CubeRotations.corners]
  rintro x (⟨i, rfl⟩ | ⟨i, rfl⟩)
  · exact h i
  · exact dod_neg (h i)

/-- Only `0` is perpendicular to all corners of the cube. -/
theorem cube_perp {s : V} (h : ∀ x ∈ cube, x ⬝ᵥ s = 0) : s = 0 := by
  have a := h ![1, 1, 1] (by intro i; fin_cases i <;> simp)
  have b := h ![-1, 1, 1] (by intro i; fin_cases i <;> simp)
  have c := h ![1, -1, 1] (by intro i; fin_cases i <;> simp)
  simp [dotProduct, Fin.sum_univ_three] at a b c
  funext i
  fin_cases i
  · change s 0 = 0; linarith
  · change s 1 = 0; linarith
  · change s 2 = 0; linarith

/-- The three coordinate axes, as pairs of opposite midpoints of edges of the icosahedron. -/
theorem triple_eq (a : Set V) :
    a ∈ T ↔ ∃ i, a = IcosahedronRotations.line (φ • e i) := by
  have h0 : φ • e 0 = IcosahedronRotations.xx := by
    funext j; fin_cases j <;> simp [e, IcosahedronRotations.xx]
  have h1 : φ • e 1 = IcosahedronRotations.yy := by
    funext j; fin_cases j <;> simp [e, IcosahedronRotations.yy]
  have h2 : φ • e 2 = IcosahedronRotations.z := by
    funext j; fin_cases j <;> simp [e, IcosahedronRotations.z]
  rw [Fin.exists_fin_succ, Fin.exists_fin_two]
  change _ ↔ a = IcosahedronRotations.line (φ • e 0) ∨ a = IcosahedronRotations.line (φ • e 1) ∨
    a = IcosahedronRotations.line (φ • e 2)
  rw [h0, h1, h2]
  change a = _ ∨ a = _ ∨ a = _ ↔ _
  tauto

/-- A rotation of the icosahedron keeps the triple of coordinate axes exactly when it keeps the
cube whose faces these axes cross. -/
theorem fixes_iff (g : G) : g • T = T ↔ g • cube = cube := by
  have scale (i : Fin 3) : g • (φ • e i) = φ • (g.val.val *ᵥ e i) := by
    change g.val.val *ᵥ (φ • e i) = _
    exact mulVec_smul g.val.val φ (e i)
  have right : g • cube = cube ↔ Signed g.val := cubeStep.2 g.val
  rw [right]
  constructor
  · intro h i
    have m : g • IcosahedronRotations.line (φ • e i) ∈ g • T :=
      ⟨_, (triple_eq _).mpr ⟨i, rfl⟩, rfl⟩
    rw [h, triple_eq] at m
    obtain ⟨j, hj⟩ := m
    rw [IcosahedronRotations.moveLine, scale] at hj
    have k : φ • (g.val.val *ᵥ e i) ∈ IcosahedronRotations.line (φ • e j) := hj.le (Or.inl rfl)
    refine ⟨j, k.imp (fun q => ?_) fun q => ?_⟩
    · exact smul_right_injective V Real.goldenRatio_pos.ne' q
    · exact smul_right_injective V Real.goldenRatio_pos.ne' (q.trans (smul_neg φ (e j)).symm)
  · intro h
    obtain ⟨j, hj⟩ := h 0
    have m : g • IcosahedronRotations.line (φ • e 0) ∈ T := by
      rw [IcosahedronRotations.moveLine, scale, triple_eq]
      refine ⟨j, ?_⟩
      rcases hj with q | q <;> rw [q]
      rw [smul_neg, IcosahedronRotations.lineNeg]
    have m' : g • IcosahedronRotations.line (φ • e 0) ∈ g • T :=
      ⟨_, (triple_eq _).mpr ⟨0, rfl⟩, rfl⟩
    exact (IcosahedronRotations.uniqueTriple
      (IcosahedronRotations.moveTriple g IcosahedronRotations.firstTriple) m').trans
      (IcosahedronRotations.uniqueTriple IcosahedronRotations.firstTriple m).symm

/-- So images of the cube correspond to images of the triple. -/
theorem same_iff (a b : G) : a • T = b • T ↔ a • cube = b • cube := by
  have l : (b⁻¹ * a) • T = T ↔ a • T = b • T := by
    rw [mul_smul]; exact inv_smul_eq_iff
  have r : (b⁻¹ * a) • cube = cube ↔ a • cube = b • cube := by
    rw [mul_smul]; exact inv_smul_eq_iff
  rw [← l, ← r, fixes_iff]

/-! ### There are at most five inscribed cubes -/

/-- The coordinates of the ten representatives, `(a, b)` for `a + b φ`. -/
def W : Fin 10 → Fin 3 → ℤ × ℤ :=
  ![![(1,0),(1,0),(1,0)], ![(0,0),(0,1),(-1,1)], ![(-1,0),(1,0),(1,0)], ![(1,-1),(0,0),(0,1)],
    ![(-1,1),(0,0),(0,1)], ![(1,0),(-1,0),(1,0)], ![(0,1),(-1,1),(0,0)], ![(0,0),(0,1),(1,-1)],
    ![(0,-1),(-1,1),(0,0)], ![(-1,0),(-1,0),(1,0)]]

theorem w_eq (i : Fin 10) (j : Fin 3) : w i j = ((W i j).1 : ℝ) + ((W i j).2 : ℝ) * φ := by
  fin_cases i <;> fin_cases j <;> norm_num [w, W] <;> ring

/-- The dot product `A + B φ` of two representatives. -/
def dotA (i k : Fin 10) : ℤ := ∑ j, ((W i j).1 * (W k j).1 + (W i j).2 * (W k j).2)
def dotB (i k : Fin 10) : ℤ :=
  ∑ j, ((W i j).1 * (W k j).2 + (W i j).2 * (W k j).1 + (W i j).2 * (W k j).2)

theorem w_dot (i k : Fin 10) : w i ⬝ᵥ w k = (dotA i k : ℝ) + (dotB i k : ℝ) * φ := by
  simp only [dotProduct, dotA, dotB, w_eq]
  push_cast
  rw [Finset.sum_mul, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  linear_combination ((W i j).2 : ℝ) * ((W k j).2 : ℝ) * Real.goldenRatio_sq

theorem golden_zero {a b : ℤ} (h : (a : ℝ) + b * φ = 0) : a = 0 ∧ b = 0 := by
  have hb : b = 0 := by
    by_contra ne
    have ne' : (b : ℝ) ≠ 0 := by exact_mod_cast ne
    refine Real.goldenRatio_irrational ⟨-(a : ℚ) / b, ?_⟩
    push_cast
    rw [div_eq_iff ne']
    linarith
  subst hb
  refine ⟨?_, rfl⟩
  simpa using h

/-- Two representatives whose dot product is `1` or `-1`, as two neighbours or two corners across a
face of a cube. -/
abbrev Near (i k : Fin 10) : Prop := (dotA i k = 1 ∨ dotA i k = -1) ∧ dotB i k = 0

theorem near_of_dot {i k : Fin 10} (h : w i ⬝ᵥ w k = 1 ∨ w i ⬝ᵥ w k = -1) : Near i k := by
  rw [w_dot] at h
  rcases h with h | h
  · have := golden_zero (a := dotA i k - 1) (b := dotB i k) (by push_cast; linarith)
    exact ⟨Or.inl (by omega), this.2⟩
  · have := golden_zero (a := dotA i k + 1) (b := dotB i k) (by push_cast; linarith)
    exact ⟨Or.inr (by omega), this.2⟩

theorem dod_norm {x : V} (hx : x ∈ dod) : x ⬝ᵥ x = 3 := by
  have h (i : Fin 10) : w i ⬝ᵥ w i = 3 := by
    have : ∀ i, dotA i i = 3 ∧ dotB i i = 0 := by decide +kernel
    rw [w_dot, (this i).1, (this i).2]
    norm_num
  rcases hx with ⟨i, rfl⟩ | ⟨i, rfl⟩
  · exact h i
  · change (-w i) ⬝ᵥ (-w i) = 3
    rw [neg_dotProduct_neg, h]

/-- The sets of four representatives that are pairwise near: there are five of them. -/
def stars : Finset (Finset (Fin 10)) :=
  (Finset.univ.powersetCard 4).filter fun J => ∀ i ∈ J, ∀ k ∈ J, i ≠ k → Near i k

theorem card_stars : stars.card = 5 := by decide +kernel

/-- The points of a set of representatives and their opposites. -/
def points (J : Finset (Fin 10)) : Set V := {x | ∃ j ∈ J, x = w j ∨ x = -w j}

theorem orth_dot {A : M} (hA : A ∈ orthogonalGroup (Fin 3) ℝ) (x y : V) :
    (A *ᵥ x) ⬝ᵥ (A *ᵥ y) = x ⬝ᵥ y := by
  have h := (mem_orthogonalGroup_iff' _ _).mp hA
  rw [← vecMul_transpose, ← dotProduct_mulVec, mulVec_mulVec, h, one_mulVec]

/-- Every inscribed cube consists of four near representatives and their opposites. -/
theorem inscribed_sub : Inscribed ⊆ points '' (stars : Set (Finset (Fin 10))) := by
  rintro Q ⟨sub, A, hA, c, hc, t, rfl⟩
  have mem (x : V) (hx : x ∈ cube) : c • (A *ᵥ x) + t ∈ dod := sub ⟨x, hx, rfl⟩
  -- the centre of the cube is the origin
  have ht : t = 0 := by
    have back : A *ᵥ (Aᵀ *ᵥ t) = t := by
      rw [mulVec_mulVec, (mem_orthogonalGroup_iff _ _).mp hA, one_mulVec]
    have zero : Aᵀ *ᵥ t = 0 := by
      apply cube_perp
      intro x hx
      have p := dod_norm (mem x hx)
      have q := dod_norm (mem (-x) (cube_neg hx))
      rw [mulVec_neg, smul_neg] at q
      simp only [add_dotProduct, dotProduct_add, neg_dotProduct, dotProduct_neg,
        dotProduct_comm t] at p q
      have r : (c • (A *ᵥ x)) ⬝ᵥ t = 0 := by linarith
      rw [smul_dotProduct, smul_eq_mul] at r
      have r' := (mul_eq_zero.mp r).resolve_left hc
      rwa [← back, orth_dot hA] at r'
    rw [← back, zero, mulVec_zero]
  subst ht
  simp only [add_zero] at mem ⊢
  have dots (x y : V) : (c • (A *ᵥ x)) ⬝ᵥ (c • (A *ᵥ y)) = c * c * (x ⬝ᵥ y) := by
    rw [smul_dotProduct, dotProduct_smul, orth_dot hA, smul_eq_mul, smul_eq_mul, mul_assoc]
  let u := Arche.Lessons.Zoo.CubeRotations.corner
  have hu (i : Fin 4) : u i ∈ cube := by
    rw [Arche.Lessons.Zoo.CubeRotations.corners]; exact Or.inl ⟨i, rfl⟩
  have cc : c * c = 1 := by
    have h := dod_norm (mem _ (hu 0))
    rw [dots] at h
    norm_num [u, Arche.Lessons.Zoo.CubeRotations.corner, dotProduct, Fin.sum_univ_three] at h
    linarith
  have idx (i : Fin 4) : ∃ j, c • (A *ᵥ u i) = w j ∨ c • (A *ᵥ u i) = -w j := by
    rcases mem _ (hu i) with ⟨j, h⟩ | ⟨j, h⟩
    · exact ⟨j, Or.inl h.symm⟩
    · exact ⟨j, Or.inr h.symm⟩
  choose j hj using idx
  have near (i k : Fin 4) (ne : i ≠ k) : Near (j i) (j k) := by
    apply near_of_dot
    have h := dots (u i) (u k)
    have val : u i ⬝ᵥ u k = 1 ∨ u i ⬝ᵥ u k = -1 := by
      fin_cases i <;> fin_cases k <;> first | exact absurd rfl ne |
        norm_num [u, Arche.Lessons.Zoo.CubeRotations.corner, dotProduct, Fin.sum_univ_three]
    rw [cc, one_mul] at h
    rw [← h] at val
    rcases hj i with a | a <;> rcases hj k with b | b <;> rw [a, b] at val <;>
      (try simp only [neg_dotProduct, dotProduct_neg, neg_neg, neg_eq_iff_eq_neg] at val) <;>
      tauto
  have irr : ∀ i : Fin 10, ¬ Near i i := by decide +kernel
  have inj : Function.Injective j := by
    intro i k h
    by_contra ne
    have := near i k ne
    rw [h] at this
    exact irr _ this
  refine ⟨Finset.univ.image j, ?_, ?_⟩
  · change _ ∈ stars
    rw [stars, Finset.mem_filter, Finset.mem_powersetCard]
    refine ⟨⟨Finset.subset_univ _, ?_⟩, ?_⟩
    · rw [Finset.card_image_of_injective _ inj, Finset.card_univ, Fintype.card_fin]
    · intro a ha b hb ne
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp ha
      obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hb
      exact near i k fun h => ne (by rw [h])
  · ext x
    constructor
    · rintro ⟨_, ha, hx⟩
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp ha
      have pos : c • (A *ᵥ u i) ∈ (fun x => c • (A *ᵥ x)) '' cube := ⟨_, hu i, rfl⟩
      have neg : -(c • (A *ᵥ u i)) ∈ (fun x => c • (A *ᵥ x)) '' cube :=
        ⟨_, cube_neg (hu i), by simp only [mulVec_neg, smul_neg]⟩
      rcases hj i with a | a <;> rw [a] at pos neg <;> rcases hx with rfl | rfl
      · exact pos
      · exact neg
      · rwa [neg_neg] at neg
      · exact pos
    · rintro ⟨y, hy, rfl⟩
      rw [Arche.Lessons.Zoo.CubeRotations.corners] at hy
      rcases hy with ⟨i, rfl⟩ | ⟨i, rfl⟩
      · exact ⟨j i, Finset.mem_image_of_mem _ (Finset.mem_univ _), hj i⟩
      · refine ⟨j i, Finset.mem_image_of_mem _ (Finset.mem_univ _), ?_⟩
        change c • (A *ᵥ (-u i)) = _ ∨ c • (A *ᵥ (-u i)) = _
        rw [mulVec_neg, smul_neg]
        rcases hj i with a | a <;> rw [a]
        · exact Or.inr rfl
        · exact Or.inl (neg_neg _)

/-! ### The action on the five cubes -/

/-- The statement on the action, for a group of rotations. -/
def ActsAsA5 (H : Subgroup (specialOrthogonalGroup (Fin 3) ℝ)) : Prop :=
  ∃ (f : H ≃* alternatingGroup (Fin 5)) (v : Fin 5 ≃ ↥Inscribed),
    ∀ g i, g.val.val.mulVec '' (v i).val = (v ((f g).val i)).val

theorem duality : Rot ico = Rot dod := rotationGroupsOfSolids.2.2.2.2.1.1

/-- The action on the triples of axes, carried over to the cubes. -/
theorem acts : ActsAsA5 (Rot ico) ∧ Inscribed.ncard = 5 := by
  obtain ⟨f, v, hv⟩ := icoActs
  choose a ha using fun i => IcosahedronRotations.inscribed.2 (v i).val (v i).property
  let q (i : Fin 5) : Set V := a i • cube
  have inj : Function.Injective q := by
    intro i k h
    apply v.injective
    apply Subtype.ext
    rw [← ha i, ← ha k]
    exact (same_iff _ _).mpr h
  have mem : Set.range q ⊆ Inscribed := by
    rintro _ ⟨i, rfl⟩
    refine ⟨?_, (a i).val.val, (mem_specialOrthogonalGroup_iff.mp (a i).val.property).1, 1,
      one_ne_zero, 0, ?_⟩
    · have h : (a i).val ∈ Rot dod := duality ▸ (a i).property
      exact (Set.image_mono cube_sub_dod).trans ((memRot _ _).mp h).le
    · simp only [one_smul, add_zero]
      rfl
  have five : (Set.range q).ncard = 5 := by
    rw [← Nat.card_coe_set_eq, Nat.card_congr (Equiv.ofInjective q inj).symm, Nat.card_fin]
  have fin : (points '' (stars : Set (Finset (Fin 10)))).Finite :=
    (Finset.finite_toSet stars).image _
  have le : Inscribed.ncard ≤ 5 := by
    refine (Set.ncard_le_ncard inscribed_sub fin).trans ?_
    refine (Set.ncard_image_le (Finset.finite_toSet stars)).trans ?_
    rw [Set.ncard_coe_finset, card_stars]
  have eq : Set.range q = Inscribed :=
    Set.eq_of_subset_of_ncard_le mem (le.trans five.ge) (fin.subset inscribed_sub)
  refine ⟨⟨f, (Equiv.ofInjective q inj).trans (Equiv.subtypeEquivRight (Set.ext_iff.mp eq)), ?_⟩,
    eq ▸ five⟩
  intro g i
  change g • a i • cube = a ((f g).val i) • cube
  have h : g • (v i).val = (v ((f g).val i)).val := hv g i
  rw [← ha, ← ha] at h
  have h' : (g * a i) • T = a ((f g).val i) • T := (mul_smul g (a i) T).trans h
  exact (mul_smul g (a i) cube).symm.trans ((same_iff _ _).mp h')

/-! ### All symmetries -/

/-- A map of space that keeps distances and carries the vertices onto the vertices fixes the centre,
so it is orthogonal. -/
theorem symmetry_orthogonal (F : V → V)
    (iso : ∀ x y, (F x - F y) ⬝ᵥ (F x - F y) = (x - y) ⬝ᵥ (x - y)) (onto : F '' dod = dod) :
    ∃ g : SymmetryGroupsOfSolids.Sym dod, ∀ x, F x = g.val.val *ᵥ x := by
  have dist (d : V) (hd : d ∈ dod) : (F 0 - d) ⬝ᵥ (F 0 - d) = 3 := by
    obtain ⟨d', h', rfl⟩ := onto.ge hd
    rw [iso, zero_sub, neg_dotProduct_neg, dod_norm h']
  have zero : F 0 = 0 := by
    apply cube_perp
    intro x hx
    have hd := cube_sub_dod hx
    have p := dist x hd
    have q := dist (-x) (dod_neg hd)
    have n := dod_norm hd
    rw [sub_neg_eq_add] at q
    simp only [sub_dotProduct, dotProduct_sub, add_dotProduct, dotProduct_add,
      dotProduct_comm (F 0) x] at p q
    linarith
  have norm (x : V) : F x ⬝ᵥ F x = x ⬝ᵥ x := by
    have := iso x 0
    rwa [zero, sub_zero, sub_zero] at this
  have dots (x y : V) : F x ⬝ᵥ F y = x ⬝ᵥ y := by
    have h := iso x y
    simp only [sub_dotProduct, dotProduct_sub, norm, dotProduct_comm (F y) (F x),
      dotProduct_comm y x] at h
    linarith
  let B : M := Matrix.of fun i j => F (e j) i
  have entry (x : V) (j : Fin 3) : (Bᵀ *ᵥ F x) j = x j := by
    change F (e j) ⬝ᵥ F x = x j
    rw [dots, e, single_one_dotProduct]
  have hB : B ∈ orthogonalGroup (Fin 3) ℝ := by
    rw [mem_orthogonalGroup_iff']
    ext i j
    change F (e i) ⬝ᵥ F (e j) = _
    rw [dots, e, e, single_one_dotProduct, Matrix.one_apply, Pi.single_apply]
  have form (x : V) : F x = B *ᵥ x := by
    have h : Bᵀ *ᵥ F x = x := funext (entry x)
    conv_rhs => rw [← h, mulVec_mulVec, (mem_orthogonalGroup_iff _ _).mp hB, one_mulVec]
  refine ⟨⟨⟨B, hB⟩, ?_⟩, form⟩
  rw [SymmetryGroupsOfSolids.memSym]
  exact (Set.image_congr fun x _ => (form x).symm).trans onto

/-- Only the identity commutes with every permutation of five points. -/
theorem centre_trivial : ∀ c : Equiv.Perm (Fin 5), (∀ s, c * s = s * c) → c = 1 := by
  decide +kernel

open SymmetryGroupsOfSolids in
/-- Atom: `grp.actions.dodecahedron-is-a5.proof-dualise-and-adjoin-central-inversion`.
The rotations of the dodecahedron act faithfully on its five inscribed cubes, as the alternating
group; its symmetries are orthogonal maps about the centre; their group is the internal direct
product of the rotation group and the central group of order two generated by `x ↦ -x`; it has order
120 and is not isomorphic to the symmetric group on five points. -/
theorem dodecahedron :
    (Inscribed.ncard = 5 ∧ ActsAsA5 (Rot dod)) ∧
    (∀ F : V → V, (∀ x y, (F x - F y) ⬝ᵥ (F x - F y) = (x - y) ⬝ᵥ (x - y)) → F '' dod = dod →
      ∃ g : Sym dod, ∀ x, F x = g.val.val *ᵥ x) ∧
    Split dod ∧ (∀ g h : Sym dod, h.val = z → g * h = h * g) ∧
    Nat.card (Sym dod) = 120 ∧ ¬ Nonempty (Sym dod ≃* Equiv.Perm (Fin 5)) := by
  obtain ⟨split, _, size⟩ := splitStep dod fun _ => dod_neg
  have central (g h : Sym dod) (hh : h.val = z) : g * h = h * g := by
    apply Subtype.ext
    apply Subtype.ext
    change g.val.val * h.val.val = h.val.val * g.val.val
    rw [hh]
    change g.val.val * (-1 : M) = -1 * g.val.val
    simp
  refine ⟨⟨acts.2, duality ▸ acts.1⟩, symmetry_orthogonal, split, central, ?_, ?_⟩
  · rw [size, ← duality, rotationGroupsOfSolids.2.2.2.2.1.2.2]
  · rintro ⟨f⟩
    let c : Sym dod := ⟨z, split.1⟩
    have one : f c = 1 := by
      apply centre_trivial
      intro s
      obtain ⟨g, rfl⟩ := f.surjective s
      rw [← map_mul, ← map_mul, central g c rfl]
    have hc : c = 1 := f.injective (one.trans (map_one f).symm)
    have := congrArg (fun g : Sym dod => g.val.val 0 0) hc
    change (-1 : M) 0 0 = (1 : M) 0 0 at this
    norm_num at this

end
end Arche.Lessons.Catalogue.Actions.DodecahedronSymmetries
