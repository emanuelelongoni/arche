import Arche.Lessons.SurfaceWords.Symmetries

/-! A map with 168 symmetries: x.top.surfaces.klein-map.solution.

`Γ` is the group of the matrices with determinant 1 over the field with 7 elements modulo its centre,
which consists of `1` and `-1` (`mk_eq`). -/

open Equiv Equiv.Perm Finset Matrix
open Arche.Lessons.Graphs.Genus Arche.Lessons.SurfaceWords.Orbits
open Arche.Lessons.SurfaceWords.Symmetries
namespace Arche.Lessons.SurfaceWords.KleinMap
noncomputable section

instance : Fact (Nat.Prime 7) := ⟨by norm_num⟩

abbrev SL := Matrix.SpecialLinearGroup (Fin 2) (ZMod 7)
abbrev Γ := Matrix.ProjectiveSpecialLinearGroup (Fin 2) (ZMod 7)
abbrev mk : SL →* Γ := QuotientGroup.mk' (Subgroup.center SL)

/-- The centre consists of `1` and `-1`. -/
lemma center_iff (A : SL) : A ∈ Subgroup.center SL ↔ A = 1 ∨ A = -1 := by
  rw [Matrix.SpecialLinearGroup.mem_center_iff]
  constructor
  · rintro ⟨r, hr, h⟩
    have : r = 1 ∨ r = -1 := by
      rw [Fintype.card_fin] at hr; clear h; revert hr; revert r; decide
    rcases this with rfl | rfl
    · left; ext i j; rw [← h]; simp
    · right; ext i j; rw [← h]; fin_cases i <;> fin_cases j <;> simp
  · rintro (rfl | rfl)
    · exact ⟨1, by simp, by simp⟩
    · exact ⟨-1, by simp, by ext i j; fin_cases i <;> fin_cases j <;> simp⟩

/-- `Γ` is the group of the matrices modulo `±1`. -/
lemma mk_eq (A B : SL) : mk A = mk B ↔ A = B ∨ A = -B := by
  rw [← inv_mul_eq_one, ← map_inv, ← map_mul, QuotientGroup.mk'_apply, QuotientGroup.eq_one_iff,
    center_iff, inv_mul_eq_iff_eq_mul, inv_mul_eq_iff_eq_mul, mul_one, mul_neg, mul_one,
    eq_comm, eq_comm (a := B)]
  exact or_congr Iff.rfl ⟨fun h => by rw [← h, neg_neg], fun h => by rw [h, neg_neg]⟩

/-- The group has 168 elements. -/
lemma card_Γ : Nat.card Γ = 168 := by
  have c : Nat.card (Subgroup.center SL) = 2 := by
    have : ((Subgroup.center SL : Subgroup SL) : Set SL) = {1, -1} := by
      ext A; simpa using center_iff A
    change Nat.card ((Subgroup.center SL : Subgroup SL) : Set SL) = 2
    rw [this, Nat.card_coe_set_eq, Set.ncard_pair (by decide)]
  have s : Nat.card SL = 336 := by
    rw [Matrix.card_SL_field]
    simp [Fin.prod_univ_succ]
  have := Subgroup.card_eq_card_quotient_mul_card_subgroup (Subgroup.center SL)
  rw [c, s] at this
  change 336 = Nat.card Γ * 2 at this
  omega

def X : SL := ⟨!![0, -1; 1, 0], by decide⟩
def Y : SL := ⟨!![0, -1; 1, 1], by decide⟩
/-- The matrix with the entries `1 k; 0 1`. -/
def U (k : ZMod 7) : SL := ⟨!![1, k; 0, 1], by simp⟩
/-- The matrix with the entries `1 0; k 1`. -/
def L (k : ZMod 7) : SL := ⟨!![1, 0; k, 1], by simp⟩
def x : Γ := mk X
def y : Γ := mk Y

lemma U_pow (n : ℕ) : U 1 ^ n = U n := by
  induction n with
  | zero => rw [pow_zero, Nat.cast_zero]; decide
  | succ n ih =>
    rw [pow_succ, ih]; apply Subtype.ext
    change (U n).1 * (U 1).1 = _
    simp [U, add_comm]

lemma L_pow (n : ℕ) : L 1 ^ n = L n := by
  induction n with
  | zero => rw [pow_zero, Nat.cast_zero]; decide
  | succ n ih =>
    rw [pow_succ, ih]; apply Subtype.ext
    change (L n).1 * (L 1).1 = _
    simp [L]

/-- Row operations: a subgroup that contains the two matrices `1 1; 0 1` and `1 0; 1 1` is
everything. -/
lemma row_operations (H : Subgroup SL) (hU : U 1 ∈ H) (hL : L 1 ∈ H) : H = ⊤ := by
  have u (k : ZMod 7) : U k ∈ H := by
    rw [← ZMod.natCast_zmod_val k, ← U_pow]; exact H.pow_mem hU _
  have l (k : ZMod 7) : L k ∈ H := by
    rw [← ZMod.natCast_zmod_val k, ← L_pow]; exact H.pow_mem hL _
  -- If the lower left entry is not 0, make the upper left entry 1 and then the lower left one 0.
  have main (A : SL) (h : A.1 1 0 ≠ 0) : A ∈ H := by
    have d : A.1 0 0 * A.1 1 1 - A.1 0 1 * A.1 1 0 = 1 := by rw [← det_fin_two]; exact A.2
    let k := (1 - A.1 0 0) / A.1 1 0
    have hk : A.1 0 0 + k * A.1 1 0 = 1 := by simp only [k]; field_simp; ring
    have e : A = U (-k) * (L (A.1 1 0) * U (A.1 0 1 + k * A.1 1 1)) := by
      ext i j
      change A.1 i j = ((U (-k)).1 * ((L (A.1 1 0)).1 * (U (A.1 0 1 + k * A.1 1 1)).1)) i j
      fin_cases i <;> fin_cases j <;> simp [U, L]
      · linear_combination hk
      · linear_combination (k * A.1 1 1) * hk - k * d
      · linear_combination - A.1 1 1 * hk + d
    rw [e]
    exact H.mul_mem (u _) (H.mul_mem (l _) (u _))
  refine (Subgroup.eq_top_iff' H).mpr fun A => ?_
  by_cases h : A.1 1 0 = 0
  · have d : A.1 0 0 * A.1 1 1 - A.1 0 1 * A.1 1 0 = 1 := by rw [← det_fin_two]; exact A.2
    have : L 1 * A ∈ H := main _ (by
      have : (L 1 * A).1 1 0 = A.1 0 0 := by
        change ((L 1).1 * A.1) 1 0 = _
        simp [L, Matrix.mul_apply, Fin.sum_univ_two, h]
      rw [this]; rintro h0; rw [h, h0] at d; simp at d)
    exact (H.mul_mem_cancel_left (l 1)).mp this
  · exact main A h

/-- Step 1: `x` and `y` generate the group. -/
lemma generate : Subgroup.closure {x, y} = (⊤ : Subgroup Γ) := by
  let H : Subgroup SL := (Subgroup.closure ({x, y} : Set Γ)).comap mk
  have hx : x ∈ Subgroup.closure ({x, y} : Set Γ) := Subgroup.subset_closure (by simp)
  have hy : y ∈ Subgroup.closure ({x, y} : Set Γ) := Subgroup.subset_closure (by simp)
  have xy : mk (U 1) = x * y := by
    rw [x, y, ← map_mul, mk_eq]; right; decide
  have hU : U 1 ∈ H := by
    change mk (U 1) ∈ Subgroup.closure ({x, y} : Set Γ)
    rw [xy]; exact mul_mem hx hy
  have hL : L 1 ∈ H := by
    have : mk (L 1) = x * (mk (U 1))⁻¹ * x⁻¹ := by
      rw [x, ← map_inv, ← map_inv, ← map_mul, ← map_mul, mk_eq]; left; decide
    change mk (L 1) ∈ Subgroup.closure ({x, y} : Set Γ)
    rw [this]; exact mul_mem (mul_mem hx (inv_mem hU)) (inv_mem hx)
  have := row_operations H hU hL
  refine (Subgroup.eq_top_iff' _).mpr fun a => ?_
  obtain ⟨A, rfl⟩ := QuotientGroup.mk'_surjective _ a
  have : A ∈ H := by rw [this]; trivial
  exact this

instance : Fintype Γ := Fintype.ofFinite Γ
instance : DecidableEq Γ := Classical.decEq Γ

/-- `σ(d) = dy`. -/
def σ : Perm Γ := Equiv.mulRight y
/-- `α(d) = dx`. -/
def α : Perm Γ := Equiv.mulRight x

lemma x_sq : x ^ 2 = 1 := by rw [x, ← map_pow, ← map_one mk, mk_eq]; right; decide
lemma x_ne : x ≠ 1 := by rw [x, ← map_one mk, Ne, mk_eq]; decide

/-- Step 1. This is a map. -/
theorem isMap : IsMap σ α where
  nonempty := ⟨1⟩
  sq := by
    ext d
    change d * x * x = d
    rw [mul_assoc, ← pow_two, x_sq, mul_one]
  free d := by
    change d * x ≠ d
    simpa using x_ne
  conn := by
    intro a b
    have h : a⁻¹ * b ∈ (Subgroup.closure {x, y}).toSubmonoid := by rw [generate]; trivial
    rw [Subgroup.closure_toSubmonoid_of_finite] at h
    suffices ∀ w ∈ Submonoid.closure {x, y}, ∀ a, Relation.ReflTransGen
        (fun c d => σ c = d ∨ α c = d) a (a * w) by simpa using this _ h a
    intro w hw
    induction hw using Submonoid.closure_induction with
    | mem w hw =>
      intro a
      rcases hw with rfl | rfl
      · exact .single (Or.inr rfl)
      · exact .single (Or.inl rfl)
    | one => intro a; rw [mul_one]
    | mul u v _ _ hu hv => intro a; rw [← mul_assoc]; exact (hu a).trans (hv _)

/-- The cycles of `d ↦ dc` have the length of the order of `c`. -/
lemma cycles (c : Γ) : z (Equiv.mulRight c) * orderOf c = 168 := by
  rw [z_eq, ← card_Γ]
  refine (uniform (cyc (Equiv.mulRight c)) _ fun b => ?_).symm
  obtain ⟨d, rfl⟩ := Quotient.exists_rep b
  refine (len_mk (Equiv.mulRight c) d).trans ?_
  apply Function.minimalPeriod_eq_minimalPeriod_iff.mpr
  intro n
  unfold Function.IsPeriodicPt Function.IsFixedPt
  have a : (⇑(Equiv.mulRight c))^[n] d = d * c ^ n := by
    rw [Equiv.Perm.iterate_eq_pow, Equiv.pow_mulRight]; rfl
  have b : (fun x => c * x)^[n] 1 = c ^ n := by rw [mul_left_iterate]; exact mul_one _
  rw [a, b, mul_eq_left]

/-- Step 2. There are 56 vertices, 84 edges and 24 faces. -/
theorem numbers : z σ = 56 ∧ z α = 84 ∧ z (σ * α) = 24 := by
  have oy : orderOf y = 3 := orderOf_eq_prime
    (by rw [y, ← map_pow, ← map_one mk, mk_eq]; right; decide)
    (by rw [y, ← map_one mk, Ne, mk_eq]; decide)
  have ox : orderOf x = 2 := orderOf_eq_prime x_sq x_ne
  have oxy : orderOf (x * y) = 7 := orderOf_eq_prime
    (by rw [x, y, ← map_mul, ← map_pow, ← map_one mk, mk_eq]; right; decide)
    (by rw [x, y, ← map_mul, ← map_one mk, Ne, mk_eq]; decide)
  have φ : σ * α = Equiv.mulRight (x * y) := by ext d; exact mul_assoc d x y
  have h1 := cycles y
  have h2 := cycles x
  have h3 := cycles (x * y)
  rw [oy] at h1; rw [ox] at h2; rw [oxy, ← φ] at h3
  change z σ * 3 = 168 at h1
  change z α * 2 = 168 at h2
  omega

/-- The genus is 3. -/
theorem genus_three : HasGenus σ α 3 := by
  obtain ⟨a, b, c⟩ := numbers
  rw [HasGenus, a, b, c]; norm_num

/-- Step 3. For each `c` the map `d ↦ cd` is a symmetry. -/
def left (c : Γ) : symmetries σ α := ⟨Equiv.mulLeft c, by
  constructor <;> ext d
  · exact (mul_assoc c d y).symm
  · exact (mul_assoc c d x).symm⟩

/-- x.top.surfaces.klein-map.solution. This is a map, it has 56 vertices, 84 edges and 24 faces, its
genus is 3, and it has exactly `168 = 84 (3 - 1)` symmetries. -/
theorem klein_map : Nat.card Γ = 168 ∧ IsMap σ α ∧ (z σ = 56 ∧ z α = 84 ∧ z (σ * α) = 24) ∧
    HasGenus σ α 3 ∧ Nat.card (symmetries σ α) = 168 ∧ 168 = 84 * (3 - 1) := by
  refine ⟨card_Γ, isMap, numbers, genus_three, le_antisymm ?_ ?_, by norm_num⟩
  · exact symmetries_bound isMap genus_three (by norm_num)
  · rw [← card_Γ]
    refine Nat.card_le_card_of_injective left fun a b e => ?_
    have := DFunLike.congr_fun (congrArg Subtype.val e) (1 : Γ)
    simpa [left] using this

end
end Arche.Lessons.SurfaceWords.KleinMap
