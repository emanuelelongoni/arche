import Arche.Lessons.Catalogue.Actions.SharedA03
import Arche.Lessons.Zoo.CubeRotations

/-! The colourings of the faces, the vertices and the edges of a cube, up to rotation. The 24
rotations are listed as signed permutation matrices and sorted into five kinds. -/

namespace Arche.Lessons.Catalogue.Actions.CubeColourings

open Matrix MulAction Arche.Lessons.Linear RotationGroupsOfSolids
attribute [local instance] RotationGroupsOfSolids.action

noncomputable section
set_option synthInstance.maxHeartbeats 100000
local notation "V" => (Fin 3 → ℝ)
local notation "M" => Matrix (Fin 3) (Fin 3) ℝ

/-! ### The finite list -/

/-- A permutation of the coordinates and a choice of the signs to change. -/
abbrev Code := Equiv.Perm (Fin 3) × (Fin 3 → Bool)

/-- Change a sign or not. -/
def flip (b : Bool) (a : SignType) : SignType := if b then -a else a

/-- The number of sign changes is even for an even permutation and odd for an odd one. -/
abbrev Rotation (c : Code) : Prop :=
  (Equiv.Perm.sign c.1 = 1 ↔ (c.2 0 ^^ c.2 1 ^^ c.2 2) = false)

/-- The rotations in the list. -/
abbrev List24 := {c : Code // Rotation c}

/-- Points with coordinates `0`, `1`, `-1`, of which `m` are not `0`. -/
abbrev Pt (m : ℕ) := {x : Fin 3 → SignType // (Finset.univ.filter fun i => x i ≠ 0).card = m}

/-- Permute the coordinates, then change signs. -/
def move (c : Code) : Equiv.Perm (Fin 3 → SignType) where
  toFun x := fun i => flip (c.2 i) (x (c.1⁻¹ i))
  invFun y := fun j => flip (c.2 (c.1 j)) (y (c.1 j))
  left_inv x := funext fun j => by
    change flip (c.2 (c.1 j)) (flip (c.2 (c.1 j)) (x (c.1⁻¹ (c.1 j)))) = x j
    rw [show c.1⁻¹ (c.1 j) = j from c.1.symm_apply_apply j]
    generalize c.2 _ = b
    generalize x j = a
    revert a b; decide
  right_inv y := funext fun i => by
    change flip (c.2 i) (flip (c.2 (c.1 (c.1⁻¹ i))) (y (c.1 (c.1⁻¹ i)))) = y i
    rw [show c.1 (c.1⁻¹ i) = i from c.1.apply_symm_apply i]
    generalize c.2 _ = b
    generalize y i = a
    revert a b; decide

theorem move_mem (m : ℕ) (c : Code) (x : Fin 3 → SignType) :
    (Finset.univ.filter fun i => x i ≠ 0).card = m ↔
      (Finset.univ.filter fun i => move c x i ≠ 0).card = m := by
  have : (Finset.univ.filter fun i => move c x i ≠ 0).card =
      (Finset.univ.filter fun i => x i ≠ 0).card := by
    refine Finset.card_equiv c.1⁻¹ fun i => ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    change flip (c.2 i) (x (c.1⁻¹ i)) ≠ 0 ↔ _
    generalize c.2 _ = b
    generalize x _ = a
    revert a b; decide
  rw [this]

/-- The permutation of the points with `m` entries that are not `0`. -/
def turnPt (m : ℕ) (c : Code) : Equiv.Perm (Pt m) :=
  (move c).subtypeEquiv (move_mem m c)

/-- Sort the list by the permutation of the coordinates and the number of sign changes:
`0` the identity; `1` quarter turns; `2` half turns about a coordinate axis; `3` third turns about a
diagonal; `4` half turns about the line through two midpoints of opposite edges. -/
def kind (c : List24) : Fin 5 :=
  if c.1.1 = 1 then (if c.1.2 = fun _ => false then 0 else 2)
  else if Equiv.Perm.sign c.1.1 = 1 then 3
  else if ∃ l, c.1.1 l = l ∧ c.1.2 l = false then 1 else 4

/-- The numbers of cycles on the points with one, three and two entries that are not `0`. -/
def table : ℕ → Fin 5 → ℕ
  | 1 => ![6, 3, 4, 2, 3]
  | 3 => ![8, 2, 4, 4, 4]
  | _ => ![12, 3, 6, 4, 7]

instance (m : ℕ) (c : Code) : DecidableRel (Equiv.Perm.SameCycle.setoid (turnPt m c)).r :=
  inferInstanceAs (DecidableRel (Equiv.Perm.SameCycle (turnPt m c)))

/-- All members of one kind have the same cycle counts. -/
theorem cycles_faces : ∀ c : List24,
    Fintype.card (Quotient (Equiv.Perm.SameCycle.setoid (turnPt 1 c.1))) = table 1 (kind c) := by
  decide +kernel

theorem cycles_vertices : ∀ c : List24,
    Fintype.card (Quotient (Equiv.Perm.SameCycle.setoid (turnPt 3 c.1))) = table 3 (kind c) := by
  decide +kernel

theorem cycles_edges : ∀ c : List24,
    Fintype.card (Quotient (Equiv.Perm.SameCycle.setoid (turnPt 2 c.1))) = table 2 (kind c) := by
  decide +kernel

/-- The five kinds have `1, 6, 3, 8, 6` members. -/
theorem members : ∀ j : Fin 5, (Finset.univ.filter fun c : List24 => kind c = j).card =
    (![1, 6, 3, 8, 6] : Fin 5 → ℕ) j := by
  decide +kernel

theorem card_list : Nat.card List24 = 24 := by
  rw [Nat.card_eq_fintype_card]
  decide +kernel

/-! ### The matrices -/

/-- The sign as a real number. -/
def sg (b : Bool) : ℝ := if b then -1 else 1

/-- The signed permutation matrix: permute the coordinates, then change signs. -/
def mat (c : Code) : M := diagonal (fun i => sg (c.2 i)) * (c.1⁻¹).permMatrix ℝ

theorem mat_apply (c : Code) (v : V) (i : Fin 3) : (mat c *ᵥ v) i = sg (c.2 i) * v (c.1⁻¹ i) := by
  rw [mat, ← mulVec_mulVec, permMatrix_mulVec, mulVec_diagonal]
  rfl

theorem mat_orthogonal (c : Code) : mat c ∈ orthogonalGroup (Fin 3) ℝ := by
  have p : (c.1⁻¹).permMatrix ℝ * ((c.1⁻¹).permMatrix ℝ)ᵀ = 1 := by
    rw [transpose_permMatrix, ← permMatrix_mul, inv_inv, mul_inv_cancel, permMatrix_one]
  have d : diagonal (fun i => sg (c.2 i)) * (diagonal (fun i => sg (c.2 i)))ᵀ = 1 := by
    rw [diagonal_transpose, diagonal_mul_diagonal, ← diagonal_one]
    congr 1
    funext i
    cases c.2 i <;> norm_num [sg]
  rw [mem_orthogonalGroup_iff, mat, transpose_mul, Matrix.mul_assoc,
    ← Matrix.mul_assoc (Equiv.Perm.permMatrix ℝ c.1⁻¹), p, Matrix.one_mul, d]

theorem mat_det (c : Code) (h : Rotation c) : (mat c).det = 1 := by
  rw [mat, det_mul, det_diagonal, det_permutation, Fin.prod_univ_three, Equiv.Perm.sign_inv]
  rcases Int.units_eq_one_or (Equiv.Perm.sign c.1) with s | s
  · have := h.mp s
    rw [s]
    revert this
    cases c.2 0 <;> cases c.2 1 <;> cases c.2 2 <;> norm_num [sg]
  · have : ¬ (c.2 0 ^^ c.2 1 ^^ c.2 2) = false := fun k => by
      have := h.mpr k
      rw [s] at this
      exact absurd this (by decide)
    rw [s]
    revert this
    cases c.2 0 <;> cases c.2 1 <;> cases c.2 2 <;> norm_num [sg]

/-- The real point. -/
def real (x : Fin 3 → SignType) : V := fun i => (x i : ℝ)

theorem real_injective : Function.Injective real := by
  intro x y h
  funext i
  have e : ((x i : SignType) : ℝ) = (y i : ℝ) := congrFun h i
  revert e
  generalize x i = a
  generalize y i = b
  cases a <;> cases b <;> norm_num

/-- The matrix moves the real points as the list says. -/
theorem mat_real (c : Code) (x : Fin 3 → SignType) : mat c *ᵥ real x = real (move c x) := by
  funext i
  rw [mat_apply]
  change sg (c.2 i) * ((x (c.1⁻¹ i) : SignType) : ℝ) = ((flip (c.2 i) (x (c.1⁻¹ i)) : SignType) : ℝ)
  generalize x _ = a
  cases c.2 i <;> cases a <;> norm_num [sg, flip]

/-- The rotation of the cube in the list. -/
def rot (c : List24) : Rot cube :=
  ⟨⟨mat c.1, mem_specialOrthogonalGroup_iff.mpr ⟨mat_orthogonal c.1, mat_det c.1 c.2⟩⟩, by
    apply onto cubeFin
    intro x hx i
    change (mat c.1 *ᵥ x) i = 1 ∨ (mat c.1 *ᵥ x) i = -1
    rw [mat_apply]
    rcases hx (c.1.1⁻¹ i) with h | h <;> rw [h] <;> cases c.1.2 i <;> norm_num [sg]⟩

/-- Different members of the list move the point `(1, 0, 0)`, `(0, 1, 0)` or `(0, 0, 1)`
differently. -/
theorem codes_differ : ∀ c d : Code, (∀ x, move c x = move d x) → c = d := by
  rintro ⟨σ, s⟩ ⟨τ, t⟩ h
  have perm : σ = τ := by
    refine Equiv.ext fun j => ?_
    by_contra ne
    have e := congrFun (h (Pi.single j 1)) (σ j)
    change flip (s (σ j)) ((Pi.single j 1 : Fin 3 → SignType) (σ⁻¹ (σ j))) =
      flip (t (σ j)) ((Pi.single j 1 : Fin 3 → SignType) (τ⁻¹ (σ j))) at e
    have k : τ⁻¹ (σ j) ≠ j := fun k => ne ((τ.apply_symm_apply (σ j)).symm.trans (congrArg τ k))
    rw [show σ⁻¹ (σ j) = j from σ.symm_apply_apply j, Pi.single_eq_same, Pi.single_eq_of_ne k] at e
    revert e
    generalize s _ = a
    generalize t _ = b
    revert a b; decide
  subst perm
  refine Prod.ext rfl (funext fun i => ?_)
  have e := congrFun (h fun _ => 1) i
  change flip (s i) 1 = flip (t i) 1 at e
  change s i = t i
  revert e
  generalize s i = a
  generalize t i = b
  revert a b; decide

/-- The list is the whole rotation group: 24 different rotations in a group of order 24. -/
theorem rot_bijective : Function.Bijective rot := by
  have : Finite (Rot cube) := Nat.finite_of_card_ne_zero (by
    rw [Arche.Lessons.Zoo.CubeRotations.order]; decide)
  refine (Nat.bijective_iff_injective_and_card rot).mpr
    ⟨?_, by rw [card_list, Arche.Lessons.Zoo.CubeRotations.order]⟩
  intro c d h
  have e : mat c.1 = mat d.1 := congrArg (fun g : Rot cube => g.val.val) h
  refine Subtype.ext (codes_differ _ _ fun x => real_injective ?_)
  rw [← mat_real, ← mat_real, e]

/-! ### Faces, vertices and edges of the real cube -/

/-- The midpoints of the edges: one coordinate `0`, the other two `1` or `-1`. -/
def mid : Set V := {x | ∃ i, x i = 0 ∧ ∀ j, j ≠ i → x j = 1 ∨ x j = -1}

theorem read (m : ℕ) (v : V) (h : ∀ i, v i = 0 ∨ v i = 1 ∨ v i = -1)
    (n : (Finset.univ.filter fun i => v i ≠ 0).card = m) : ∃ x : Pt m, real x.1 = v := by
  classical
  have ex (i : Fin 3) : ∃ a : SignType, (a : ℝ) = v i ∧ (a ≠ 0 ↔ v i ≠ 0) := by
    rcases h i with k | k | k <;> rw [k]
    · exact ⟨0, by simp⟩
    · exact ⟨1, by simp⟩
    · exact ⟨-1, by simp⟩
  choose x hx nz using ex
  exact ⟨⟨x, by simp only [nz]; exact n⟩, funext hx⟩

theorem range_faces : Set.range (fun x : Pt 1 => real x.1) = oct := by
  apply Set.Subset.antisymm
  · rintro _ ⟨x, rfl⟩
    have all : ∀ x : Pt 1, ∃ i, x.1 = Pi.single i 1 ∨ x.1 = -Pi.single i 1 := by decide +kernel
    obtain ⟨i, h | h⟩ := all x
    · refine ⟨i, Or.inl (funext fun j => ?_)⟩
      simp only [real, h, e, Pi.single_apply]
      split_ifs <;> simp
    · refine ⟨i, Or.inr (funext fun j => ?_)⟩
      simp only [real, h, e, Pi.neg_apply, Pi.single_apply]
      split_ifs <;> simp
  · rintro v ⟨i, rfl | rfl⟩
    · refine read 1 _ (fun j => ?_) ?_
      · by_cases k : j = i <;> simp [e, k]
      · rw [Finset.card_eq_one]
        exact ⟨i, by ext j; simp [e, Pi.single_apply]⟩
    · refine read 1 _ (fun j => ?_) ?_
      · by_cases k : j = i <;> simp [e, k]
      · rw [Finset.card_eq_one]
        exact ⟨i, by ext j; simp [e, Pi.single_apply]⟩

theorem range_vertices : Set.range (fun x : Pt 3 => real x.1) = cube := by
  apply Set.Subset.antisymm
  · rintro _ ⟨x, rfl⟩ i
    have all : ∀ (x : Pt 3) (i : Fin 3), x.1 i = 1 ∨ x.1 i = -1 := by decide +kernel
    rcases all x i with h | h <;> simp [real, h]
  · intro v hv
    refine read 3 v (fun j => Or.inr (hv j)) ?_
    rw [Finset.filter_true_of_mem fun i _ => by rcases hv i with h | h <;> rw [h] <;> norm_num]
    rfl

theorem range_edges : Set.range (fun x : Pt 2 => real x.1) = mid := by
  apply Set.Subset.antisymm
  · rintro _ ⟨x, rfl⟩
    have all : ∀ x : Pt 2, ∃ i, x.1 i = 0 ∧ ∀ j, j ≠ i → x.1 j = 1 ∨ x.1 j = -1 := by
      decide +kernel
    obtain ⟨i, h, k⟩ := all x
    exact ⟨i, by simp [real, h], fun j hj => by rcases k j hj with a | a <;> simp [real, a]⟩
  · rintro v ⟨i, h, k⟩
    refine read 2 v (fun j => ?_) ?_
    · by_cases hj : j = i
      · exact Or.inl (hj ▸ h)
      · exact Or.inr (k j hj)
    · have : (Finset.univ.filter fun j => v j ≠ 0) = Finset.univ.erase i := by
        ext j
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, and_true]
        constructor
        · rintro a rfl
          exact a h
        · intro a
          rcases k j a with b | b <;> rw [b] <;> norm_num
      rw [this, Finset.card_erase_of_mem (Finset.mem_univ _)]
      rfl

/-- The rotation group keeps each of the three sets. -/
theorem kept (m : ℕ) (g : Rot cube) {v : V} (hv : v ∈ Set.range (fun x : Pt m => real x.1)) :
    g • v ∈ Set.range (fun x : Pt m => real x.1) := by
  obtain ⟨c, rfl⟩ := rot_bijective.2 g
  obtain ⟨x, rfl⟩ := hv
  exact ⟨turnPt m c.1 x, (mat_real c.1 x.1).symm⟩

/-- The six faces, named by their centres. -/
def Faces := ↥oct

/-- The eight vertices. -/
def Vertices := ↥cube

/-- The twelve edges, named by their midpoints. -/
def Edges := ↥mid

/-- A set that the rotation group keeps carries an action. -/
@[reducible] def restrict (F : Set V) (h : ∀ (g : Rot cube) (v : V), v ∈ F → g • v ∈ F) :
    MulAction (Rot cube) F where
  smul g x := ⟨g • x.1, h g x.1 x.2⟩
  one_smul x := Subtype.ext (one_smul (Rot cube) x.1)
  mul_smul g k x := Subtype.ext (mul_smul g k x.1)

instance : MulAction (Rot cube) Faces :=
  restrict oct fun g _ hv => range_faces.le (kept 1 g (range_faces.ge hv))

instance : MulAction (Rot cube) Vertices :=
  restrict cube fun g _ hv => range_vertices.le (kept 3 g (range_vertices.ge hv))

instance : MulAction (Rot cube) Edges :=
  restrict mid fun g _ hv => range_edges.le (kept 2 g (range_edges.ge hv))

/-- The action on colourings: `(g f)(x) = f (g⁻¹ x)`. -/
instance colouringAction (F : Type*) [MulAction (Rot cube) F] (K : Type*) :
    MulAction (Rot cube) (F → K) where
  smul g f := fun x => f (g⁻¹ • x)
  one_smul f := funext fun x => congrArg f (by rw [inv_one, one_smul])
  mul_smul g h f := funext fun x => congrArg f (by rw [_root_.mul_inv_rev, mul_smul])

/-! ### The count -/

/-- Orbit counting over the list, for a set that the list describes. -/
theorem count (m : ℕ) (F : Set V) [inst : MulAction (Rot cube) F]
    (act : ∀ (g : Rot cube) (x : F), (g • x : F).1 = g.val.val *ᵥ x.1)
    (hF : Set.range (fun x : Pt m => real x.1) = F)
    (cyc : ∀ c : List24,
      Fintype.card (Quotient (Equiv.Perm.SameCycle.setoid (turnPt m c.1))) = table m (kind c))
    (K : Type*) [Finite K] :
    Nat.card (orbitRel.Quotient (Rot cube) (F → K)) * 24 =
      ∑ j : Fin 5, (![1, 6, 3, 8, 6] : Fin 5 → ℕ) j * Nat.card K ^ table m j := by
  classical
  have inj : Function.Injective (fun x : Pt m => real x.1) :=
    real_injective.comp Subtype.val_injective
  let ε : Pt m ≃ F := (Equiv.ofInjective _ inj).trans 
    (Equiv.subtypeEquivRight fun v => Set.ext_iff.mp hF v)
  have hε (c : List24) (x : Pt m) : ε (turnPt m c.1 x) = rot c • ε x :=
    Subtype.ext ((act (rot c) (ε x)).trans (mat_real c.1 x.1)).symm
  have : Finite F := Finite.of_equiv _ ε
  have : Finite (Rot cube) := Nat.finite_of_card_ne_zero (by
    rw [Arche.Lessons.Zoo.CubeRotations.order]; decide)
  have := Fintype.ofFinite (Rot cube)
  have fixed (c : List24) : Nat.card (fixedBy (F → K) (rot c)) = Nat.card K ^ table m (kind c) := by
    rw [← cyc c, ← Nat.card_eq_fintype_card, ← SharedA03.card_invariant]
    refine Nat.card_congr ((Equiv.arrowCongr ε.symm (Equiv.refl K)).subtypeEquiv fun f => ?_)
    change (fun y => f ((rot c)⁻¹ • y)) = f ↔ ∀ x, f (ε (turnPt m c.1 x)) = f (ε x)
    constructor
    · intro h x
      rw [hε]
      have : f ((rot c)⁻¹ • rot c • ε x) = f (rot c • ε x) := congrFun h (rot c • ε x)
      rw [inv_smul_smul] at this
      exact this.symm
    · intro h
      funext y
      have := h (ε.symm ((rot c)⁻¹ • y))
      rw [hε, ε.apply_symm_apply, smul_inv_smul] at this
      exact this.symm
  have orbits := SharedA03.orbit_counting (Rot cube) (F → K)
  rw [Arche.Lessons.Zoo.CubeRotations.order] at orbits
  rw [← orbits, ← (Equiv.ofBijective rot rot_bijective).sum_comp]
  change ∑ c : List24, Nat.card (fixedBy (F → K) (rot c)) = _
  rw [Finset.sum_congr rfl fun c _ => fixed c, ← Finset.sum_fiberwise Finset.univ kind]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.sum_congr rfl fun c hc => by rw [(Finset.mem_filter.mp hc).2],
    Finset.sum_const, members, smul_eq_mul]

/-- Atom: `grp.actions.cube-colourings.proof-sort-the-rotations-by-axis`.
The numbers of colourings of the faces, the vertices and the edges of a cube in `k` colours, up to
the rotations of the cube. -/
theorem cube_colourings (K : Type*) [Finite K] (k : ℚ) (hk : k = Nat.card K) :
    (Nat.card (orbitRel.Quotient (Rot cube) (Faces → K)) : ℚ) =
      1 / 24 * (k ^ 6 + 3 * k ^ 4 + 12 * k ^ 3 + 8 * k ^ 2) ∧
    (Nat.card (orbitRel.Quotient (Rot cube) (Vertices → K)) : ℚ) =
      1 / 24 * (k ^ 8 + 17 * k ^ 4 + 6 * k ^ 2) ∧
    (Nat.card (orbitRel.Quotient (Rot cube) (Edges → K)) : ℚ) =
      1 / 24 * (k ^ 12 + 6 * k ^ 7 + 3 * k ^ 6 + 8 * k ^ 4 + 6 * k ^ 3) := by
  have a := congrArg (Nat.cast (R := ℚ)) (count 1 (F := oct)
    (inst := inferInstanceAs (MulAction (Rot cube) Faces)) (fun _ _ => rfl) range_faces cycles_faces K)
  have b := congrArg (Nat.cast (R := ℚ)) (count 3 (F := cube)
    (inst := inferInstanceAs (MulAction (Rot cube) Vertices)) (fun _ _ => rfl) range_vertices cycles_vertices K)
  have c := congrArg (Nat.cast (R := ℚ)) (count 2 (F := mid)
    (inst := inferInstanceAs (MulAction (Rot cube) Edges)) (fun _ _ => rfl) range_edges cycles_edges K)
  simp [Fin.sum_univ_five, table, ← hk] at a b c
  exact ⟨(eq_div_of_mul_eq (by norm_num) a).trans (by ring),
    (eq_div_of_mul_eq (by norm_num) b).trans (by ring),
    (eq_div_of_mul_eq (by norm_num) c).trans (by ring)⟩

end
end Arche.Lessons.Catalogue.Actions.CubeColourings
