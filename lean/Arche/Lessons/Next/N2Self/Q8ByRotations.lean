import Arche.Lessons.Next.N2Self.Quaternion

/-! # The automorphisms of the quaternion group are the rotations of the cube

Steps 3 to 5 of `grp.self.q8-by-rotations`, and the four parts of `grp.zoo.q8-automorphisms`. The
model of the group and Steps 1 and 2 are in `Quaternion.lean`. -/

namespace Arche.Lessons.Next.N2Self.Q8ByRotations

open Matrix Arche.Lessons.Linear.RotationGroupsOfSolids Arche.Lessons.Zoo.CubeRotations
open Arche.Lessons.Next.N2Self.Quaternion
open Subgroup (zpowers)
noncomputable section

/-! ## Orders and generators -/

theorem el_ne_neg (x : Q8) : -x ≠ x := fun h =>
  neg_one_ne (mul_right_cancel (b := x) (by rw [neg_one_mul, one_mul, h]))

theorem order_el (u : ↥oct) : orderOf (el u) = 4 := by
  have s : el u ^ 2 = -1 := by rw [pow_two, sq_el]
  refine orderOf_eq_prime_pow (p := 2) (n := 1) ?_ ?_
  · rw [pow_one, s]; exact neg_one_ne
  · rw [show 2 ^ (1 + 1) = 2 * 2 from rfl, pow_mul, s]; simp

/-- The elements of order four are the six at the points of the cube. -/
theorem order_four {x : Q8} : orderOf x = 4 ↔ ∃ u, x = el u := by
  constructor
  · intro h
    rcases cases x with rfl | rfl | hu
    · rw [orderOf_one] at h; exact absurd h (by decide)
    · have : orderOf (-1 : Q8) ∣ 2 := orderOf_dvd_of_pow_eq_one (by simp)
      rw [h] at this; exact absurd this (by decide)
    · exact hu
  · rintro ⟨u, rfl⟩; exact order_el u

theorem inv_el (u : ↥oct) : (el u)⁻¹ = -el u := by
  rw [inv_eq_iff_mul_eq_one, mul_neg, sq_el, neg_neg]

theorem A_mul_B : A * B = C := mat_injective (by
  rw [mat_mul, mat_ABC.1, mat_ABC.2.1, mat_ABC.2.2]; exact table.2.1.1)

/-- The quoted `grp.zoo.q8-generators`: an automorphism is determined by its values at `A` and `B`. -/
theorem determined {f g : MulAut Q8} (hA : f A = g A) (hB : f B = g B) : f = g := by
  have neg : f (-1) = g (-1) := by
    rw [← sq_el (pt 0)]; change f (A * A) = g (A * A); rw [map_mul, map_mul, hA]
  have hC : f C = g C := by rw [← A_mul_B, map_mul, map_mul, hA, hB]
  have gen : ∀ i, f (el (pt i)) = g (el (pt i)) := by
    intro i; fin_cases i
    · exact hA
    · exact hB
    · exact hC
  apply MulEquiv.ext
  intro x
  rcases cases x with rfl | rfl | ⟨u, rfl⟩
  · rw [map_one, map_one]
  · exact neg
  · obtain ⟨i, rfl | rfl⟩ := point_cases u
    · exact gen i
    · rw [el_opp, ← neg_one_mul, map_mul, map_mul, neg, gen]

/-- `f(-I) = -I`, since `-I` is the only element of order two; so `f(-x) = -f(x)`. -/
theorem aut_neg (f : MulAut Q8) (x : Q8) : f (-x) = -f x := by
  have one : f (-1) = -1 := by
    have sq : f (-1) * f (-1) = 1 := by rw [← map_mul]; simp
    rcases cases (f (-1)) with h | h | ⟨u, h⟩
    · exact (neg_one_ne (f.injective (h.trans (map_one f).symm))).elim
    · exact h
    · rw [h, sq_el] at sq; exact (neg_one_ne sq).elim
  rw [← neg_one_mul, map_mul, one, neg_one_mul]

/-! ## Step 3: there are no others -/

theorem pt_ne {i j : Fin 3} (h : i ≠ j) : pt i ≠ pt j ∧ pt i ≠ opp (pt j) := by
  constructor <;> intro k <;> have := congrFun (congrArg Subtype.val k) i <;>
    simp [pt, opp, e, h] at this

/-- A matrix of determinant one whose columns are orthonormal and lie at the six points is a rotation
of the cube. -/
theorem rotation_of_columns (a b c : ↥oct) (ab : a.1 ⬝ᵥ b.1 = 0) (ac : a.1 ⬝ᵥ c.1 = 0)
    (bc : b.1 ⬝ᵥ c.1 = 0) (det : (cols a.1 b.1 c.1).det = 1) :
    ∃ ρ : Rot cube, rot ρ = cols a.1 b.1 c.1 := by
  refine ⟨⟨⟨cols a.1 b.1 c.1, mem_specialOrthogonalGroup_iff.mpr
    ⟨orth a.2 b.2 c.2 ab ac bc, det⟩⟩, (cubeStep.2 _).mpr fun i => ?_⟩, rfl⟩
  rw [e, mulVec_single_one]
  fin_cases i
  · exact a.2
  · exact b.2
  · exact c.2

theorem triple (x y : Fin 3 → ℝ) : (cols x y (x ⨯₃ y)).det = (x ⨯₃ y) ⬝ᵥ (x ⨯₃ y) := by
  simp [cols, det_fin_three, cross_apply]
  ring

theorem cols_first (a b c : Fin 3 → ℝ) : cols a b c *ᵥ e 0 = a := by
  rw [e, mulVec_single_one]; rfl

theorem cols_second (a b c : Fin 3 → ℝ) : cols a b c *ᵥ e 1 = b := by
  rw [e, mulVec_single_one]; rfl

/-- The matrix with columns `u, v, u × v` is a rotation of the cube. It sends `e₁` to `u` and `e₂` to
`v`. -/
theorem rotation_of_pair (u v : ↥oct) (h : v ≠ u) (h' : v ≠ opp u) :
    ∃ ρ : Rot cube, rot ρ = cols u.1 v.1 (u.1 ⨯₃ v.1) ∧ turn ρ (pt 0) = u ∧ turn ρ (pt 1) = v := by
  have uv := (perpendicular h h').1
  have det : (cols u.1 v.1 (cross u v h h').1).det = 1 :=
    (triple u.1 v.1).trans (unitAxis (cross u v h h').2)
  have p : u.1 ⬝ᵥ (cross u v h h').1 = 0 := dot_self_cross u.1 v.1
  have q : v.1 ⬝ᵥ (cross u v h h').1 = 0 := dot_cross_self u.1 v.1
  obtain ⟨ρ, hρ⟩ := rotation_of_columns u v (cross u v h h') uv p q det
  have a : (turn ρ (pt 0)).1 = u.1 := by
    rw [turn_val, hρ]; exact cols_first _ _ _
  have b : (turn ρ (pt 1)).1 = v.1 := by
    rw [turn_val, hρ]; exact cols_second _ _ _
  exact ⟨ρ, hρ, Subtype.ext a, Subtype.ext b⟩

/-- Exactly one automorphism sends `A` to `x` and `B` to `y`, and it comes from a rotation. -/
theorem exactly_one (u v : ↥oct) (h : v ≠ u) (h' : v ≠ opp u) :
    ∃ ρ : Rot cube, (star ρ A = el u ∧ star ρ B = el v) ∧
      ∀ f : MulAut Q8, f A = el u ∧ f B = el v → f = star ρ := by
  obtain ⟨ρ, -, hu, hv⟩ := rotation_of_pair u v h h'
  have a : star ρ A = el u := (star_el ρ _).trans (congrArg el hu)
  have b : star ρ B = el v := (star_el ρ _).trans (congrArg el hv)
  exact ⟨ρ, ⟨a, b⟩, fun f hf => determined (hf.1.trans a.symm) (hf.2.trans b.symm)⟩

/-- The images of `A` and `B` have order four and are neither equal nor opposite. -/
theorem images (f : MulAut Q8) :
    ∃ u v, f A = el u ∧ f B = el v ∧ v ≠ u ∧ v ≠ opp u := by
  obtain ⟨u, hu⟩ := order_four.mp ((f.orderOf_eq A).trans (order_el _))
  obtain ⟨v, hv⟩ := order_four.mp ((f.orderOf_eq B).trans (order_el _))
  obtain ⟨n, n'⟩ := pt_ne (show (1 : Fin 3) ≠ 0 by decide)
  refine ⟨u, v, hu, hv, ?_, ?_⟩
  · rintro rfl
    exact n (el_injective (f.injective (hv.trans hu.symm)))
  · rintro rfl
    rw [el_opp, ← hu, ← aut_neg] at hv
    exact n' (el_injective ((f.injective hv).trans (el_opp _).symm))

theorem star_surjective : Function.Surjective star := by
  intro f
  obtain ⟨u, v, hu, hv, h, h'⟩ := images f
  obtain ⟨ρ, -, only⟩ := exactly_one u v h h'
  exact ⟨ρ, (only f ⟨hu, hv⟩).symm⟩

/-- `ρ ↦ ρ*` is an isomorphism from the rotations of the cube to `Aut(Q₈)`. -/
def starEquiv : Rot cube ≃* MulAut Q8 :=
  MulEquiv.ofBijective star ⟨star_injective, star_surjective⟩

/-- There are `6 · 4` pairs, and each belongs to exactly one automorphism. -/
theorem card_aut : Nat.card (MulAut Q8) = 24 := by
  have apart (p : Pairs) : (⟨p.2.1, p.2.2.1⟩ : ↥oct) ≠ p.1 ∧ (⟨p.2.1, p.2.2.1⟩ : ↥oct) ≠ opp p.1 :=
    ⟨fun k => p.2.2.2 (Or.inl (congrArg Subtype.val k)),
      fun k => p.2.2.2 (Or.inr (congrArg Subtype.val k))⟩
  choose F hF _ using fun p : Pairs => exactly_one p.1 ⟨p.2.1, p.2.2.1⟩ (apart p).1 (apart p).2
  have bij : Function.Bijective fun p => star (F p) := by
    constructor
    · rintro ⟨u, v⟩ ⟨u', v'⟩ k
      have a := (hF ⟨u, v⟩).1.symm.trans ((DFunLike.congr_fun k A).trans (hF ⟨u', v'⟩).1)
      have b := (hF ⟨u, v⟩).2.symm.trans ((DFunLike.congr_fun k B).trans (hF ⟨u', v'⟩).2)
      obtain rfl := el_injective a
      have := congrArg Subtype.val (el_injective b)
      exact congrArg _ (Subtype.ext this)
    · intro f
      obtain ⟨u, v, hu, hv, h, h'⟩ := images f
      let p : Pairs := ⟨u, v.1, v.2, by
        rintro (k | k)
        · exact h (Subtype.ext k)
        · exact h' (Subtype.ext k)⟩
      exact ⟨p, determined ((hF p).1.trans hu.symm) ((hF p).2.trans hv.symm)⟩
  rw [← Nat.card_congr (Equiv.ofBijective _ bij), countPairs]

/-! ## Step 4: the inner automorphisms -/

/-- `A, B, C` as a list. -/
def gen (i : Fin 3) : Q8 := el (pt i)

/-- Conjugation by one of `A, B, C` fixes it and negates the other two. -/
theorem conj_gen (i j : Fin 3) :
    MulAut.conj (gen i) (gen j) = if j = i then gen j else -gen j := by
  rw [MulAut.conj_apply]
  split_ifs with h
  · rw [h, mul_inv_cancel_right]
  · -- `ab = -ba`, from Step 1
    obtain ⟨n, n'⟩ := pt_ne h
    obtain ⟨m, m'⟩ := pt_ne (Ne.symm h)
    have anti : gen i * gen j = -(gen j * gen i) := by
      rw [gen, gen, (step_one _ _).2.2 n n', (step_one _ _).2.2 m m', ← el_opp]
      exact congrArg el (Subtype.ext (cross_anticomm _ _).symm)
    rw [anti, neg_mul, mul_inv_cancel_right]

/-- The half turn about an axis. -/
def signs (i j : Fin 3) : ℝ := if j = i then 1 else -1

theorem half_turn (i : Fin 3) :
    ∃ ρ : Rot cube, rot ρ = diagonal (signs i) ∧ star ρ = MulAut.conj (gen i) := by
  have mem : diagonal (signs i) ∈ specialOrthogonalGroup (Fin 3) ℝ := by
    rw [mem_specialOrthogonalGroup_iff, mem_orthogonalGroup_iff, diagonal_transpose,
      diagonal_mul_diagonal, det_diagonal]
    constructor
    · rw [← diagonal_one]
      congr 1
      funext j
      unfold signs; split_ifs <;> norm_num
    · fin_cases i <;> simp [signs, Fin.prod_univ_three]
  have col (j : Fin 3) : diagonal (signs i) *ᵥ e j = signs i j • e j := by
    funext k
    rw [mulVec_diagonal]
    by_cases h : k = j <;> simp [e, h]
  have hg : (⟨_, mem⟩ : specialOrthogonalGroup (Fin 3) ℝ) ∈ Rot cube := by
    apply (cubeStep.2 _).mpr
    intro j
    change diagonal (signs i) *ᵥ e j ∈ oct
    rw [col]
    unfold signs; split_ifs
    · exact ⟨j, Or.inl (one_smul _ _)⟩
    · exact ⟨j, Or.inr (by simp)⟩
  refine ⟨⟨_, hg⟩, rfl, ?_⟩
  have same (j : Fin 3) : star ⟨⟨_, mem⟩, hg⟩ (gen j) = MulAut.conj (gen i) (gen j) := by
    rw [conj_gen, gen, star_el]
    have h : (turn ⟨⟨_, mem⟩, hg⟩ (pt j)).1 = signs i j • e j := col j
    unfold signs at h
    split_ifs at h ⊢
    · exact congrArg el (Subtype.ext (h.trans (one_smul _ _)))
    · rw [← el_opp]
      exact congrArg el (Subtype.ext (h.trans (by simp [opp, pt])))
  exact determined (same 0) (same 1)

theorem conj_neg (x : Q8) : MulAut.conj (-x) = MulAut.conj x := MulEquiv.ext fun y => by
  rw [MulAut.conj_apply, MulAut.conj_apply, neg_mul, inv_neg, neg_mul_neg]

/-- The group of inner automorphisms. -/
abbrev Inn : Subgroup (MulAut Q8) := (MulAut.conj (G := Q8)).range

/-- There are four inner automorphisms: an element and its negative give the same conjugation, and
`I, -I` give the identity. -/
theorem mem_inn {f : MulAut Q8} : f ∈ Inn ↔ f = 1 ∨ ∃ i, f = MulAut.conj (gen i) := by
  constructor
  · rintro ⟨x, rfl⟩
    rcases cases x with rfl | rfl | ⟨u, rfl⟩
    · exact Or.inl (map_one _)
    · exact Or.inl (by rw [conj_neg, map_one])
    · obtain ⟨i, rfl | rfl⟩ := point_cases u
      · exact Or.inr ⟨i, rfl⟩
      · exact Or.inr ⟨i, by rw [el_opp, conj_neg]; rfl⟩
  · rintro (rfl | ⟨i, rfl⟩)
    · exact one_mem _
    · exact ⟨_, rfl⟩

theorem conj_gen_injective {i k : Fin 3} (h : MulAut.conj (gen i) = MulAut.conj (gen k)) :
    i = k := by
  by_contra n
  have := DFunLike.congr_fun h (gen i)
  rw [conj_gen, conj_gen, ite_eq_left rfl, ite_eq_right n] at this
  exact el_ne_neg _ this.symm

theorem conj_gen_ne_one (i : Fin 3) : MulAut.conj (gen i) ≠ 1 := by
  intro h
  obtain ⟨j, hj⟩ := exists_ne i
  have := DFunLike.congr_fun h (gen j)
  rw [conj_gen, ite_eq_right hj] at this
  exact el_ne_neg _ this

theorem card_inn : Nat.card Inn = 4 := by
  let F : Option (Fin 3) → Inn
    | none => 1
    | some i => ⟨MulAut.conj (gen i), _, rfl⟩
  have bij : Function.Bijective F := by
    constructor
    · rintro (_ | i) (_ | k) h
      · rfl
      · exact (conj_gen_ne_one k (congrArg Subtype.val h).symm).elim
      · exact (conj_gen_ne_one i (congrArg Subtype.val h)).elim
      · exact congrArg some (conj_gen_injective (congrArg Subtype.val h))
    · rintro ⟨f, hf⟩
      rcases mem_inn.mp hf with rfl | ⟨i, rfl⟩
      · exact ⟨none, rfl⟩
      · exact ⟨some i, rfl⟩
  rw [← Nat.card_congr (Equiv.ofBijective F bij)]
  simp

/-- Each inner automorphism has square one, so the four form a Klein four-group. -/
theorem klein : IsKleinFour Inn := by
  have sq (f : Inn) : f ^ 2 = 1 := by
    obtain ⟨f, hf⟩ := f
    apply Subtype.ext
    change f ^ 2 = 1
    rcases mem_inn.mp hf with rfl | ⟨i, rfl⟩
    · exact one_pow 2
    · rw [← map_pow, pow_two, gen, sq_el, conj_neg, map_one]
  have non : Nontrivial Inn := by
    have : Finite Inn := Nat.finite_of_card_ne_zero (by rw [card_inn]; decide)
    exact Finite.one_lt_card_iff_nontrivial.mp (by rw [card_inn]; decide)
  exact ⟨card_inn, (Nat.dvd_prime Nat.prime_two).mp (Monoid.exponent_dvd_of_forall_pow_eq_one sq)
    |>.resolve_left fun h => not_subsingleton Inn (Monoid.exp_eq_one_iff.mp h)⟩

/-- The quoted `grp.homs.inner-automorphisms`: `Inn(Q₈)` is isomorphic to `Q₈ / Z(Q₈)`. -/
theorem inn_quotient : Nonempty (Inn ≃* Q8 ⧸ Subgroup.center Q8) := by
  have ker : (MulAut.conj (G := Q8)).ker = Subgroup.center Q8 := by
    ext x
    rw [MonoidHom.mem_ker, Subgroup.mem_center_iff]
    constructor
    · intro h y
      have := DFunLike.congr_fun h y
      rw [MulAut.conj_apply] at this
      exact (mul_inv_eq_iff_eq_mul.mp this).symm
    · intro h
      apply MulEquiv.ext
      intro y
      rw [MulAut.conj_apply, ← h y, mul_inv_cancel_right]; rfl
  exact ⟨((QuotientGroup.quotientMulEquivOfEq ker.symm).trans
    (QuotientGroup.quotientKerEquivRange _)).symm⟩

/-! ## Step 5: the three axes -/

/-- The subgroups `⟨A⟩, ⟨B⟩, ⟨C⟩`. -/
def axisGroup (i : Fin 3) : Subgroup Q8 := zpowers (gen i)

theorem zpowers_neg (u : ↥oct) : zpowers (-el u) = zpowers (el u) := by
  rw [← inv_el, Subgroup.zpowers_inv]

/-- An element of order four on the axis `i` is `±` the generator. -/
theorem on_axis {u : ↥oct} {i : Fin 3} (h : el u ∈ axisGroup i) : u = pt i ∨ u = opp (pt i) := by
  obtain ⟨k, hk⟩ := point_cases u
  have mem : gen k ∈ axisGroup i := by
    rcases hk with rfl | rfl
    · exact h
    · rw [el_opp] at h
      have := inv_mem h
      rwa [inv_neg, inv_el, neg_neg] at this
  have fixed : MulAut.conj (gen i) (gen k) = gen k := by
    obtain ⟨n, hn⟩ := Subgroup.mem_zpowers_iff.mp mem
    rw [MulAut.conj_apply, ← hn, ← _root_.zpow_one_add, add_comm, _root_.zpow_add_one, mul_inv_cancel_right]
  have : k = i := by
    by_contra n
    rw [conj_gen, ite_eq_right n] at fixed
    exact el_ne_neg _ fixed
  exact this ▸ hk

theorem axisGroup_injective : Function.Injective axisGroup := by
  intro i j h
  have : el (pt i) ∈ axisGroup j := h ▸ Subgroup.mem_zpowers (gen i)
  by_contra n
  exact (on_axis this).elim (pt_ne n).1 (pt_ne n).2

/-- They are the subgroups of order four. -/
theorem card_four (H : Subgroup Q8) : Nat.card H = 4 ↔ ∃ i, H = axisGroup i := by
  have card (u) : Nat.card (zpowers (el u)) = 4 := by rw [Nat.card_zpowers, order_el]
  constructor
  · intro h
    have fin : Finite H := Nat.finite_of_card_ne_zero (by rw [h]; decide)
    have ex : ∃ u, el u ∈ H := by
      by_contra none
      push Not at none
      have sub : (H : Set Q8) ⊆ {1, -1} := by
        intro x hx
        rcases cases x with rfl | rfl | ⟨u, rfl⟩
        · exact Or.inl rfl
        · exact Or.inr rfl
        · exact (none u hx).elim
      have le := Set.ncard_le_ncard sub (Set.toFinite _)
      have two := Set.ncard_insert_le (1 : Q8) {-1}
      rw [Set.ncard_singleton] at two
      have : (H : Set Q8).ncard = 4 := h
      omega
    obtain ⟨u, hu⟩ := ex
    have eq : zpowers (el u) = H :=
      Subgroup.eq_of_le_of_card_ge ((Subgroup.zpowers_le).mpr hu) (by rw [h, card])
    obtain ⟨i, rfl | rfl⟩ := point_cases u
    · exact ⟨i, eq.symm⟩
    · exact ⟨i, by rw [← eq, el_opp, zpowers_neg]; rfl⟩
  · rintro ⟨i, rfl⟩
    exact card _

theorem map_axis (f : MulAut Q8) (i : Fin 3) :
    (axisGroup i).map f.toMonoidHom = zpowers (f (gen i)) := MonoidHom.map_zpowers _ _

/-- Every automorphism is a rotation, and every rotation permutes the axes. -/
theorem moves_axes (f : MulAut Q8) (i : Fin 3) :
    ∃ j, (axisGroup i).map f.toMonoidHom = axisGroup j := by
  obtain ⟨ρ, rfl⟩ := star_surjective f
  rw [map_axis, gen, star_el]
  obtain ⟨j, h | h⟩ := point_cases (turn ρ (pt i))
  · exact ⟨j, by rw [h]; rfl⟩
  · exact ⟨j, by rw [h, el_opp, zpowers_neg]; rfl⟩

/-- The action on the three subgroups. -/
theorem axes_hom : ∃ θ : MulAut Q8 →* Equiv.Perm (Fin 3),
    ∀ f i, (axisGroup i).map f.toMonoidHom = axisGroup (θ f i) := by
  choose t ht using moves_axes
  have one (i) : t 1 i = i := axisGroup_injective ((ht 1 i).symm.trans (Subgroup.map_id _))
  have mul (f g : MulAut Q8) (i) : t (f * g) i = t f (t g i) := axisGroup_injective (by
    rw [← ht, ← ht, ← ht, Subgroup.map_map]; rfl)
  exact ⟨MonoidHom.toHomPerm
    { toFun := t, map_one' := funext one, map_mul' := fun f g => funext (mul f g) }, ht⟩

/-- A rotation that keeps each axis is a diagonal matrix with entries `±1` and determinant `1`: the
identity or one of the three half turns. -/
theorem keeps_axes {ρ : Rot cube} (h : ∀ i, turn ρ (pt i) = pt i ∨ turn ρ (pt i) = opp (pt i)) :
    rot ρ = 1 ∨ ∃ i, rot ρ = diagonal (signs i) := by
  have entry (i) : ∃ s : ℝ, (s = 1 ∨ s = -1) ∧ rot ρ *ᵥ e i = s • e i := by
    rcases h i with k | k <;> have k := congrArg Subtype.val k
    · exact ⟨1, Or.inl rfl, k.trans (one_smul _ _).symm⟩
    · exact ⟨-1, Or.inr rfl, k.trans (by simp [opp, pt])⟩
  choose s hs hm using entry
  have diag : rot ρ = diagonal s := by
    apply ext_of_mulVec_single
    intro i
    refine (hm i).trans ?_
    funext k
    rw [mulVec_diagonal]
    by_cases h : k = i <;> simp [e, h]
  have det : s 0 * s 1 * s 2 = 1 := by
    have := (mem_specialOrthogonalGroup_iff.mp ρ.1.2).2
    change (rot ρ).det = 1 at this
    rwa [diag, det_diagonal, Fin.prod_univ_three] at this
  rw [diag, ← diagonal_one]
  rcases hs 0 with a | a <;> rcases hs 1 with b | b <;> rcases hs 2 with c | c <;>
    rw [a, b, c] at det <;> norm_num at det
  · left; congr 1; funext i; fin_cases i <;> assumption
  · right; refine ⟨0, ?_⟩; congr 1; funext i; fin_cases i <;> simp [signs, a, b, c]
  · right; refine ⟨1, ?_⟩; congr 1; funext i; fin_cases i <;> simp [signs, a, b, c]
  · right; refine ⟨2, ?_⟩; congr 1; funext i; fin_cases i <;> simp [signs, a, b, c]

/-- The automorphisms that keep each of the three subgroups are the inner ones. -/
theorem kernel (f : MulAut Q8) :
    (∀ i, (axisGroup i).map f.toMonoidHom = axisGroup i) ↔ f ∈ Inn := by
  constructor
  · intro h
    obtain ⟨ρ, rfl⟩ := star_surjective f
    have keep (i) : turn ρ (pt i) = pt i ∨ turn ρ (pt i) = opp (pt i) := by
      apply on_axis
      rw [← h i, map_axis, gen, star_el]
      exact Subgroup.mem_zpowers _
    rcases keeps_axes keep with k | ⟨i, k⟩
    · have : ρ = 1 := Subtype.ext (Subtype.ext k)
      rw [this, map_one]
      exact one_mem _
    · obtain ⟨σ, hσ, c⟩ := half_turn i
      have : ρ = σ := Subtype.ext (Subtype.ext (k.trans hσ.symm))
      rw [this, c]
      exact ⟨_, rfl⟩
  · intro hf i
    rw [map_axis]
    rcases mem_inn.mp hf with rfl | ⟨k, rfl⟩
    · rfl
    · rw [conj_gen]
      split_ifs
      · rfl
      · exact zpowers_neg _

/-! ## The theorem -/

/-- `grp.self.q8-by-rotations`, proving `grp.zoo.q8-automorphisms`.
The first component is the isomorphism `ρ ↦ ρ*` with the rotations of the cube.
1. For `x, y` of order four with `y ≠ ±x` exactly one automorphism sends `A` to `x` and `B` to `y`,
   and every automorphism arises in this way. There are 24.
2. The inner automorphisms are the identity and the three maps that fix one of `A, B, C` and negate
   the other two. They form a Klein four-group, isomorphic to `Q₈ / Z(Q₈)`.
3. `⟨A⟩, ⟨B⟩, ⟨C⟩` are three different subgroups, and they are the subgroups of order four. The
   automorphisms permute them. This is a homomorphism onto `S₃` with the inner automorphisms as kernel.
4. `Aut(Q₈)` is isomorphic to `S₄`. -/
theorem q8_automorphisms :
    (∃ Φ : Rot cube ≃* MulAut Q8, ∀ ρ u, Φ ρ (el u) = el (turn ρ u)) ∧
    ((∀ x y : Q8, orderOf x = 4 → orderOf y = 4 → y ≠ x → y ≠ -x →
        ∃! f : MulAut Q8, f A = x ∧ f B = y) ∧
      (∀ f : MulAut Q8, orderOf (f A) = 4 ∧ orderOf (f B) = 4 ∧ f B ≠ f A ∧ f B ≠ -f A) ∧
      Nat.card {x : Q8 // orderOf x = 4} = 6 ∧ Nat.card (MulAut Q8) = 24) ∧
    ((∀ f : MulAut Q8, f ∈ Inn ↔ f = 1 ∨ (f A = A ∧ f B = -B ∧ f C = -C) ∨
        (f A = -A ∧ f B = B ∧ f C = -C) ∨ (f A = -A ∧ f B = -B ∧ f C = C)) ∧
      IsKleinFour Inn ∧ Nonempty (Inn ≃* Q8 ⧸ Subgroup.center Q8)) ∧
    ((axisGroup 0 = zpowers A ∧ axisGroup 1 = zpowers B ∧ axisGroup 2 = zpowers C) ∧
      Function.Injective axisGroup ∧ (∀ H : Subgroup Q8, Nat.card H = 4 ↔ ∃ i, H = axisGroup i) ∧
      ∃ θ : MulAut Q8 →* Equiv.Perm (Fin 3),
        (∀ f i, (axisGroup i).map f.toMonoidHom = axisGroup (θ f i)) ∧
        Function.Surjective θ ∧ θ.ker = Inn) ∧
    Nonempty (MulAut Q8 ≃* Equiv.Perm (Fin 4)) := by
  refine ⟨⟨starEquiv, star_el⟩, ⟨?_, ?_, ?_, card_aut⟩, ⟨?_, klein, inn_quotient⟩,
    ⟨⟨rfl, rfl, rfl⟩, axisGroup_injective, card_four, ?_⟩, ?_⟩
  · intro x y hx hy h h'
    obtain ⟨u, rfl⟩ := order_four.mp hx
    obtain ⟨v, rfl⟩ := order_four.mp hy
    obtain ⟨ρ, good, only⟩ := exactly_one u v (fun k => h (congrArg el k))
      (fun k => h' ((congrArg el k).trans (el_opp u)))
    exact ⟨_, good, only⟩
  · intro f
    obtain ⟨u, v, hu, hv, h, h'⟩ := images f
    rw [hu, hv]
    exact ⟨order_el _, order_el _, fun k => h (el_injective k),
      fun k => h' (el_injective (k.trans (el_opp u).symm))⟩
  · rw [← six]
    exact (Nat.card_congr (Equiv.ofBijective
      (fun u : ↥oct => (⟨el u, order_el u⟩ : {x : Q8 // orderOf x = 4}))
      ⟨fun u v h => el_injective (congrArg Subtype.val h), fun ⟨x, hx⟩ =>
        let ⟨u, hu⟩ := order_four.mp hx
        ⟨u, Subtype.ext hu.symm⟩⟩)).symm
  · intro f
    have a := conj_gen 0
    have b := conj_gen 1
    have c := conj_gen 2
    rw [mem_inn]
    constructor
    · rintro (h | ⟨i, rfl⟩)
      · exact Or.inl h
      · right
        fin_cases i
        · exact Or.inl ⟨a 0, a 1, a 2⟩
        · exact Or.inr (Or.inl ⟨b 0, b 1, b 2⟩)
        · exact Or.inr (Or.inr ⟨c 0, c 1, c 2⟩)
    · rintro (h | ⟨p, q, -⟩ | ⟨p, q, -⟩ | ⟨p, q, -⟩)
      · exact Or.inl h
      · exact Or.inr ⟨0, determined (p.trans (a 0).symm) (q.trans (a 1).symm)⟩
      · exact Or.inr ⟨1, determined (p.trans (b 0).symm) (q.trans (b 1).symm)⟩
      · exact Or.inr ⟨2, determined (p.trans (c 0).symm) (q.trans (c 1).symm)⟩
  · obtain ⟨θ, hθ⟩ := axes_hom
    have ker : θ.ker = Inn := by
      ext f
      rw [← kernel, MonoidHom.mem_ker]
      constructor
      · intro h i; rw [hθ, h]; rfl
      · intro h; exact Equiv.ext fun i => axisGroup_injective ((hθ f i).symm.trans (h i))
    refine ⟨θ, hθ, ?_, ker⟩
    -- the image has `24 / 4 = 6` elements
    have count := Subgroup.card_ker_mul_card_range θ
    rw [ker, card_inn, card_aut] at count
    have all : Nat.card (Equiv.Perm (Fin 3)) = 6 := by rw [Nat.card_perm, Nat.card_fin]; rfl
    exact MonoidHom.range_eq_top.mp (Subgroup.eq_top_of_card_eq _ (by omega))
  · obtain ⟨g, -⟩ := cubeAction_proved
    exact ⟨starEquiv.symm.trans g⟩

end

end Arche.Lessons.Next.N2Self.Q8ByRotations
