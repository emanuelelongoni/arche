import Arche.Developments.Treatises.Table3

namespace Arche.Developments.Treatises.Table4
open MulAction Pointwise Matrix Table Table2 Table3
attribute [local instance] starRingOfComm

/-! ### The thirteen axes, and pairs of faces -/

/-- The axes through faces, -/
def faceAxes : Finset (Finset Pt) := {ends 1 0 0, ends 0 1 0, ends 0 0 1}
/-- through corners, -/
def cornerAxes : Finset (Finset Pt) := {ends 1 1 1, ends 1 1 (-1), ends 1 (-1) 1, ends (-1) 1 1}
/-- and through edges. -/
def edgeAxes : Finset (Finset Pt) :=
  {ends 1 1 0, ends 1 (-1) 0, ends 1 0 1, ends 1 0 (-1), ends 0 1 1, ends 0 1 (-1)}

theorem orbit_list {X : Type*} [MulAction Turn X] [DecidableEq X] (x : X) (s : Finset X)
    (h1 : ∀ n, t n • x ∈ s) (h2 : ∀ y ∈ s, ∃ n, t n • x = y) : orbit Turn x = s := by
  ext y
  constructor
  · rintro ⟨A, rfl⟩
    obtain ⟨n, rfl⟩ := t_surj A
    exact h1 n
  · intro hy
    obtain ⟨n, hn⟩ := h2 y hy
    exact ⟨t n, hn⟩

/-- "It has thirteen axes: three through faces, four through corners, six through edges." Every turn
but the one that does nothing has exactly one of the thirteen as its axis, and each of them occurs. In
each family every axis can be brought to every other. -/
theorem thirteen :
    orbit Turn (ends 0 0 1) = (faceAxes : Set (Finset Pt)) ∧ faceAxes.card = 3 ∧
    orbit Turn (ends 1 1 1) = (cornerAxes : Set (Finset Pt)) ∧ cornerAxes.card = 4 ∧
    orbit Turn (ends 1 1 0) = (edgeAxes : Set (Finset Pt)) ∧ edgeAxes.card = 6 ∧
    (faceAxes ∪ cornerAxes ∪ edgeAxes).card = 13 ∧
    (∀ g : Turn, g ≠ 1 → ∃! s, s ∈ faceAxes ∪ cornerAxes ∪ edgeAxes ∧ ∀ v ∈ s, g • v = v) ∧
    ∀ s ∈ faceAxes ∪ cornerAxes ∪ edgeAxes, ∃ g : Turn, g ≠ 1 ∧ ∀ v ∈ s, g • v = v := by
  refine ⟨orbit_list _ _ (by decide +kernel) (by decide +kernel), by decide +kernel,
    orbit_list _ _ (by decide +kernel) (by decide +kernel), by decide +kernel,
    orbit_list _ _ (by decide +kernel) (by decide +kernel), by decide +kernel, by decide +kernel,
    fun g hg => ?_, ?_⟩
  · obtain ⟨n, rfl⟩ := t_surj g
    have hn : n ≠ 0 := fun h => hg (h ▸ t_zero)
    have key : ∀ n : Fin 24, n ≠ 0 → ∃ s ∈ faceAxes ∪ cornerAxes ∪ edgeAxes,
        (∀ v ∈ s, t n • v = v) ∧ ∀ r ∈ faceAxes ∪ cornerAxes ∪ edgeAxes,
          (∀ v ∈ r, t n • v = v) → r = s := by decide +kernel
    obtain ⟨s, h1, h2, h3⟩ := key n hn
    exact ⟨s, ⟨h1, h2⟩, fun r hr => h3 r hr.1 hr.2⟩
  · have key : ∀ s ∈ faceAxes ∪ cornerAxes ∪ edgeAxes, ∃ n : Fin 24, n ≠ 0 ∧ ∀ v ∈ s, t n • v = v := by
      decide +kernel
    intro s hs
    obtain ⟨n, h0, h⟩ := key s hs
    exact ⟨t n, fun e => h0 (t_inj (e.trans t_zero.symm)), h⟩

/-- The six faces, given by their middles. -/
abbrev Face : Type := orbit Turn (pt 0 0 1)

theorem face_mark (j : Fin 11) : mark (K j) Face = table 6 j := by
  rw [(alike_orbit _ things.2.2.2.2.2.2.1).mark, the_table]

theorem pos_mark (j : Fin 11) : mark (K j) Turn = table 0 j := by
  rw [← the_table]
  exact Alike.mark ((alike_cosets (1 : Turn)).trans (by
    have : stabilizer Turn (1 : Turn) = K 0 := by
      ext g; simp [K]
    rw [this]; exact ⟨Equiv.refl _, fun _ _ => rfl⟩)) _

/-- The middles of the faces, in a list. -/
def sixFaces : Finset Pt := {pt 1 0 0, pt (-1) 0 0, pt 0 1 0, pt 0 (-1) 0, pt 0 0 1, pt 0 0 (-1)}

/-- The point opposite. -/
def opp (v : Pt) : Pt := pt (-v 0) (-v 1) (-v 2)

/-- "36 = 6 + 6 + 24." The marks of the pairs of faces, their three pieces, what the pieces are, and
"no turn but the one that does nothing leaves a face and a neighbour alone". -/
theorem faces :
    orbit Turn (pt 0 0 1) = (sixFaces : Set Pt) ∧
    (∀ j, mark (K j) Face = (![6, 2, 0, 0, 0, 0, 2, 0, 0, 0, 0] : Fin 11 → ℕ) j) ∧
    (∀ j, mark (K j) (Face × Face) = (![36, 4, 0, 0, 0, 0, 4, 0, 0, 0, 0] : Fin 11 → ℕ) j) ∧
    Alike Turn (Face × Face) ((Face ⊕ Face) ⊕ Turn) ∧
    ((sixFaces ×ˢ sixFaces).filter fun p => p.2 = p.1).card = 6 ∧
    ((sixFaces ×ˢ sixFaces).filter fun p => p.2 = opp p.1).card = 6 ∧
    ((sixFaces ×ˢ sixFaces).filter fun p => p.2 ≠ p.1 ∧ p.2 ≠ opp p.1).card = 24 ∧
    (∀ p ∈ sixFaces ×ˢ sixFaces, ∀ q ∈ sixFaces ×ˢ sixFaces, (∃ g : Turn, g • p = q) ↔
      ((p.2 = p.1 ↔ q.2 = q.1) ∧ (p.2 = opp p.1 ↔ q.2 = opp q.1))) ∧
    ∀ p ∈ sixFaces ×ˢ sixFaces, p.2 ≠ p.1 → p.2 ≠ opp p.1 → ∀ g : Turn, g • p = p → g = 1 := by
  refine ⟨orbit_list _ _ (by decide +kernel) (by decide +kernel),
    fun j => by rw [face_mark]; revert j; decide,
    fun j => by rw [mark_prod, face_mark]; revert j; decide, (marks _ _).mpr fun j => ?_,
    by decide +kernel, by decide +kernel, by decide +kernel, ?_, ?_⟩
  · rw [mark_prod, mark_sum, mark_sum, face_mark, pos_mark]; revert j; decide
  · have key : ∀ p ∈ sixFaces ×ˢ sixFaces, ∃ n, t n • p = if p.2 = p.1 then (pt 0 0 1, pt 0 0 1)
        else if p.2 = opp p.1 then (pt 0 0 1, pt 0 0 (-1)) else (pt 0 0 1, pt 1 0 0) := by
      decide +kernel
    have keep : ∀ p ∈ sixFaces ×ˢ sixFaces, ∀ n, ((t n • p).2 = (t n • p).1 ↔ p.2 = p.1) ∧
        ((t n • p).2 = opp (t n • p).1 ↔ p.2 = opp p.1) := by decide +kernel
    intro p hp q hq
    constructor
    · rintro ⟨g, rfl⟩
      obtain ⟨n, rfl⟩ := t_surj g
      exact ⟨(keep p hp n).1.symm, (keep p hp n).2.symm⟩
    · rintro ⟨h1, h2⟩
      obtain ⟨n, hn⟩ := key p hp
      obtain ⟨m, hm⟩ := key q hq
      simp only [h1, h2] at hn
      exact ⟨(t m)⁻¹ * t n, by rw [mul_smul, hn, ← hm, inv_smul_smul]⟩
  · have key : ∀ p ∈ sixFaces ×ˢ sixFaces, p.2 ≠ p.1 → p.2 ≠ opp p.1 → ∀ n, t n • p = p → n = 0 := by
      decide +kernel
    intro p hp h1 h2 g hg
    obtain ⟨n, rfl⟩ := t_surj g
    rw [key p hp h1 h2 n hg, t_zero]

/-- The eight corners. -/
def corners : Finset Pt := (Finset.univ : Finset (Bool × Bool × Bool)).image fun s =>
  pt (if s.1 then 1 else -1) (if s.2.1 then 1 else -1) (if s.2.2 then 1 else -1)

/-- "For the corners that is three, and 8 · 3 = 24": for any two corners there are three turns that carry
the one to the other. -/
theorem eight_corners :
    orbit Turn (pt 1 1 1) = (corners : Set Pt) ∧ corners.card = 8 ∧
    (∀ v ∈ corners, Nat.card (stabilizer Turn v) = 3) ∧
    ∀ v ∈ corners, ∀ w ∈ corners, Nat.card {g : Turn // g • v = w} = 3 := by
  have key : ∀ v ∈ corners, ∀ w ∈ corners,
      (Finset.univ.filter fun n => t n • v = w).card = 3 := by decide +kernel
  have h : ∀ v ∈ corners, ∀ w ∈ corners, Nat.card {g : Turn // g • v = w} = 3 := fun v hv w hw => by
    refine Eq.trans ?_ (key v hv w hw)
    rw [← Fintype.card_subtype, ← Nat.card_eq_fintype_card]
    exact (Nat.card_congr (number.subtypeEquiv fun n => Iff.rfl)).symm
  exact ⟨orbit_list _ _ (by decide +kernel) (by decide +kernel), by decide +kernel,
    fun v hv => h v hv v hv, h⟩

/-- The number of families for the turns of the cube, with 24 in the denominator. -/
theorem orbits_cube (X : Type*) [MulAction Turn X] [Finite X] :
    (Nat.card (orbitRel.Quotient Turn X) : ℚ) =
      1 / 24 * ∑ g : Turn, (Nat.card {x : X // g • x = x} : ℚ) := by
  have h := orbits (G := Turn) X
  rw [card_turn] at h
  exact_mod_cast h

/-! ### The turns of space -/

/-- The solid cube `[-1, 1]³` in space. -/
def solid : Set (Fin 3 → ℝ) := {x | ∀ i, |x i| ≤ 1}

/-- The rotations of space that carry the solid cube onto itself. -/
def RealTurn : Subgroup (specialOrthogonalGroup (Fin 3) ℝ) where
  carrier := {A | (fun v => A.1 *ᵥ v) '' solid = solid}
  one_mem' := by simp
  mul_mem' := fun {A B} hA hB => by
    have e : (fun v => (A * B).1 *ᵥ v) = (fun v => A.1 *ᵥ v) ∘ fun v => B.1 *ᵥ v :=
      funext fun v => (mulVec_mulVec v A.1 B.1).symm
    change (fun v => (A * B).1 *ᵥ v) '' solid = solid
    rw [e, Set.image_comp, show (fun v => B.1 *ᵥ v) '' solid = solid from hB]
    exact hA
  inv_mem' := fun {A} hA => by
    have e : (fun v => A⁻¹.1 *ᵥ v) ∘ (fun v => A.1 *ᵥ v) = id := funext fun v => by
      change A⁻¹.1 *ᵥ (A.1 *ᵥ v) = v
      rw [mulVec_mulVec, show A⁻¹.1 * A.1 = 1 from congrArg Subtype.val (inv_mul_cancel A),
        one_mulVec]
    change (fun v => A⁻¹.1 *ᵥ v) '' solid = solid
    conv_lhs => rw [← show (fun v => A.1 *ᵥ v) '' solid = solid from hA]
    rw [← Set.image_comp, e, Set.image_id]

theorem mem_real (B : Matrix (Fin 3) (Fin 3) ℝ) :
    B ∈ specialOrthogonalGroup (Fin 3) ℝ ↔ B * Bᵀ = 1 ∧ B.det = 1 := by
  rw [mem_specialOrthogonalGroup_iff, mem_orthogonalGroup_iff]

theorem cast_mem (A : Matrix (Fin 3) (Fin 3) ℤ) :
    A.map (Int.cast : ℤ → ℝ) ∈ specialOrthogonalGroup (Fin 3) ℝ ↔
      A ∈ specialOrthogonalGroup (Fin 3) ℤ := by
  have hdet : (A.map (Int.cast : ℤ → ℝ)).det = (A.det : ℝ) := ((Int.castRingHom ℝ).map_det A).symm
  have hmul : A.map (Int.cast : ℤ → ℝ) * (A.map (Int.cast : ℤ → ℝ))ᵀ =
      (A * Aᵀ).map (Int.cast : ℤ → ℝ) := by
    rw [← transpose_map]; exact (Matrix.map_mul (f := Int.castRingHom ℝ)).symm
  have hone : (1 : Matrix (Fin 3) (Fin 3) ℤ).map (Int.cast : ℤ → ℝ) = 1 :=
    Matrix.map_one _ Int.cast_zero Int.cast_one
  rw [mem_real, mem_turn, hdet, hmul, ← hone]
  refine and_congr ⟨fun h => Matrix.map_injective Int.cast_injective h, fun h => by rw [h]⟩ ?_
  exact_mod_cast Iff.rfl

theorem turn_solid (A : Turn) (v : Fin 3 → ℝ) (hv : v ∈ solid) :
    A.1.map (Int.cast : ℤ → ℝ) *ᵥ v ∈ solid := by
  obtain ⟨n, rfl⟩ := t_surj A
  intro i
  have key : ∀ n i, ∃ k, tab n i = six k := by decide +kernel
  obtain ⟨k, hk⟩ := key n i
  have e : ((t n).1.map (Int.cast : ℤ → ℝ) *ᵥ v) i = ∑ j, ((tab n i j : ℤ) : ℝ) * v j := rfl
  rw [e, hk, Fin.sum_univ_three]
  have := hv 0
  have := hv 1
  have := hv 2
  fin_cases k <;> simpa [six]

/-- A turn with whole entries, as a turn of space. -/
def toReal : Turn →* RealTurn where
  toFun A := ⟨⟨A.1.map Int.cast, (cast_mem A.1).mpr A.2⟩, by
    change (fun v => A.1.map (Int.cast : ℤ → ℝ) *ᵥ v) '' solid = solid
    refine Set.Subset.antisymm (Set.image_subset_iff.mpr fun v hv => turn_solid A v hv)
      fun v hv => ⟨_, turn_solid A⁻¹ v hv, ?_⟩
    change A.1.map (Int.cast : ℤ → ℝ) *ᵥ (A⁻¹.1.map (Int.cast : ℤ → ℝ) *ᵥ v) = v
    have h : A.1 * A⁻¹.1 = 1 := congrArg Subtype.val (mul_inv_cancel A)
    rw [mulVec_mulVec, show A.1.map (Int.cast : ℤ → ℝ) * A⁻¹.1.map (Int.cast : ℤ → ℝ) =
      (A.1 * A⁻¹.1).map (Int.cast : ℤ → ℝ) from (Matrix.map_mul (f := Int.castRingHom ℝ)).symm, h,
      Matrix.map_one _ Int.cast_zero Int.cast_one, one_mulVec]⟩
  map_one' := Subtype.ext (Subtype.ext (Matrix.map_one _ Int.cast_zero Int.cast_one))
  map_mul' A B := Subtype.ext (Subtype.ext (Matrix.map_mul (f := Int.castRingHom ℝ)))

/-- A row of length one whose entries have absolute values with sum at most one is `±` a unit row. -/
theorem whole_row (a b c : ℝ) (h : a * a + b * b + c * c = 1) (h' : |a| + |b| + |c| ≤ 1) :
    ∃ z : ℤ, (z : ℝ) = a := by
  have sq : ∀ x : ℝ, |x| * |x| = x * x := abs_mul_abs_self
  have ha := abs_nonneg a
  have hb := abs_nonneg b
  have hc := abs_nonneg c
  rw [← sq a, ← sq b, ← sq c] at h
  have e : |a| * (1 - |a|) = 0 := by
    have h1 : 0 ≤ |a| * (1 - |a|) := mul_nonneg ha (by linarith)
    have h2 : 0 ≤ |b| * (1 - |b|) := mul_nonneg hb (by linarith)
    have h3 : 0 ≤ |c| * (1 - |c|) := mul_nonneg hc (by linarith)
    nlinarith
  rcases mul_eq_zero.mp e with e | e
  · exact ⟨0, by rw [abs_eq_zero.mp e]; simp⟩
  · rcases abs_eq (by norm_num : (0 : ℝ) ≤ 1) |>.mp (by linarith : |a| = 1) with e | e
    · exact ⟨1, by rw [e]; simp⟩
    · exact ⟨-1, by rw [e]; simp⟩

theorem toReal_surj : Function.Surjective toReal := by
  rintro ⟨⟨B, hB⟩, hs⟩
  have hs' : (fun v => B *ᵥ v) '' solid = solid := hs
  have norm : ∀ i, B i 0 * B i 0 + B i 1 * B i 1 + B i 2 * B i 2 = 1 := fun i => by
    have h := congrFun (congrFun ((mem_real B).mp hB).1 i) i
    rw [Matrix.one_apply_eq, Matrix.mul_apply, Fin.sum_univ_three] at h
    exact h
  have sum : ∀ i, |B i 0| + |B i 1| + |B i 2| ≤ 1 := fun i => by
    have hv : (fun j => if 0 ≤ B i j then (1 : ℝ) else -1) ∈ solid := fun j => by
      dsimp only; split_ifs <;> simp
    have h := (hs' ▸ Set.mem_image_of_mem (fun v => B *ᵥ v) hv : _ ∈ solid) i
    have e : ∀ x : ℝ, x * (if 0 ≤ x then (1 : ℝ) else -1) = |x| := fun x => by
      split_ifs with hx
      · rw [abs_of_nonneg hx, mul_one]
      · rw [abs_of_neg (not_le.mp hx)]; ring
    have e' : (B *ᵥ fun j => if 0 ≤ B i j then (1 : ℝ) else -1) i = |B i 0| + |B i 1| + |B i 2| := by
      rw [Matrix.mulVec, dotProduct, Fin.sum_univ_three, e, e, e]
    exact (e' ▸ (le_abs_self _).trans h :)
  have ints : ∀ i j, ∃ z : ℤ, (z : ℝ) = B i j := fun i j => by
    have n := norm i
    have s := sum i
    fin_cases j
    · exact whole_row _ _ _ n s
    · exact whole_row (B i 1) (B i 0) (B i 2) (by linarith) (by linarith)
    · exact whole_row (B i 2) (B i 0) (B i 1) (by linarith) (by linarith)
  choose A hA using ints
  have e : (Matrix.of A).map (Int.cast : ℤ → ℝ) = B := by ext i j; exact hA i j
  exact ⟨⟨Matrix.of A, (cast_mem _).mp (e ▸ hB)⟩, Subtype.ext (Subtype.ext e)⟩

/-- "A cube can be turned in 24 ways so that it fills the same space as before", and the matrices of
integers used in these files are exactly these turns of space. -/
theorem real_turns : Nat.card RealTurn = 24 ∧
    ∃ f : Turn ≃* RealTurn, ∀ A : Turn, (f A).1.1 = A.1.map (Int.cast : ℤ → ℝ) := by
  have inj : Function.Injective toReal := fun A B h => Subtype.ext
    (Matrix.map_injective Int.cast_injective (congrArg (fun C : RealTurn => C.1.1) h))
  let f := MulEquiv.ofBijective toReal ⟨inj, toReal_surj⟩
  exact ⟨by rw [← Nat.card_congr f.toEquiv, card_turn], f, fun _ => rfl⟩

end Arche.Developments.Treatises.Table4
