import Mathlib.Analysis.Complex.Isometry
import Mathlib.Analysis.Normed.Affine.MazurUlam
import Mathlib.Data.ZMod.QuotientGroup
import Mathlib.GroupTheory.Index
import Mathlib.Tactic

/-! Certificates for the fixed drills of `dev.grp.actions.orbit-map.fibres-are-cosets`. -/

set_option autoImplicit false

namespace Arche.Drills.Items.OrbitMapFibres

open MulAction Complex

/-! ### The square

The square is the one in the plane `ℂ` with the corners `A = 1`, `B = i`, `C = -1`, `D = -i` in order and the
centre `0`. Its symmetries are the maps of the plane that keep distances and carry the set of corners
onto itself. -/

/-- The corners `A, B, C, D` are `corner 0, …, corner 3`. -/
noncomputable def corner (k : Fin 4) : ℂ := I ^ (k : ℕ)

/-- The symmetries of the square. -/
def Sym : Set (ℂ ≃ᵢ ℂ) := {f | f '' Set.range corner = Set.range corner}

/-- `corner k` as a point of the unit circle. -/
noncomputable def unit (k : Fin 4) : Circle := ⟨corner k, by simp [corner, Submonoid.unitSphere]⟩

/-- The turn about the centre by `k` right angles. -/
noncomputable def turn (k : Fin 4) : ℂ ≃ᵢ ℂ := (rotation (unit k)).toIsometryEquiv

/-- The reflection in the diagonal `AC`, followed by `turn k`. -/
noncomputable def refl (k : Fin 4) : ℂ ≃ᵢ ℂ :=
  (conjLIE.trans (rotation (unit k))).toIsometryEquiv

theorem turn_apply (k : Fin 4) (z : ℂ) : turn k z = corner k * z := rfl

theorem refl_apply (k : Fin 4) (z : ℂ) : refl k z = corner k * (starRingEnd ℂ) z := rfl

theorem corner_zero : corner 0 = 1 := by simp [corner]

theorem corner_injective : Function.Injective corner := by
  intro j k h
  fin_cases j <;> fin_cases k <;> first
    | rfl
    | (exfalso; revert h; simp [corner, Complex.ext_iff, pow_succ]; done)
    | (exfalso; revert h; simp [corner, Complex.ext_iff, pow_succ]; norm_num)

theorem corner_mul (j k : Fin 4) : corner j * corner k = corner (j + k) := by
  fin_cases j <;> fin_cases k <;> simp [corner, pow_succ]

theorem corner_conj (k : Fin 4) : (starRingEnd ℂ) (corner k) = corner (-k) := by
  have h : -(0 : Fin 4) = 0 ∧ -(1 : Fin 4) = 3 ∧ -(2 : Fin 4) = 2 ∧ -(3 : Fin 4) = 1 := by decide
  obtain ⟨h0, h1, h2, h3⟩ := h
  match k with
  | 0 => rw [h0]; simp [corner]
  | 1 => rw [h1]; simp [corner, pow_succ]
  | 2 => rw [h2]; simp [corner]
  | 3 => rw [h3]; simp [corner, pow_succ]

theorem turn_corner (k j : Fin 4) : turn k (corner j) = corner (k + j) := by
  rw [turn_apply, corner_mul]

theorem refl_corner (k j : Fin 4) : refl k (corner j) = corner (k - j) := by
  rw [refl_apply, corner_conj, corner_mul, sub_eq_add_neg]

theorem sum_corner : ∑ k, corner k = 0 := by
  simp [corner, Fin.sum_univ_four, pow_succ]

/-- Every symmetry leaves the centre where it is. -/
theorem centre {f : ℂ ≃ᵢ ℂ} (hf : f ∈ Sym) : f 0 = 0 := by
  have h : ∀ k, ∃ j, corner j = f (corner k) := fun k => hf.le ⟨_, ⟨k, rfl⟩, rfl⟩
  choose σ hσ using h
  have inj : Function.Injective σ := fun j k e =>
    corner_injective (f.injective (by rw [← hσ, ← hσ, e]))
  have sum : ∑ k, f (corner k) = 0 := by
    simp only [← hσ]
    rw [(Finite.injective_iff_bijective.1 inj).sum_comp corner, sum_corner]
  have m : ∀ z : ℂ, f 0 = (f z + f (-z)) / 2 := by
    intro z
    have := f.map_midpoint z (-z)
    rw [midpoint_self_neg, midpoint_eq_smul_add] at this
    rw [this, invOf_eq_inv, Complex.real_smul]
    push_cast
    ring
  have h1 := m (corner 0)
  have h2 := m (corner 1)
  rw [show -corner 0 = corner 2 by simp [corner]] at h1
  rw [show -corner 1 = corner 3 by simp [corner, pow_succ]] at h2
  rw [Fin.sum_univ_four] at sum
  linear_combination (1 / 2 : ℂ) * h1 + (1 / 2 : ℂ) * h2 + (1 / 4 : ℂ) * sum

theorem turn_mem (k : Fin 4) : turn k ∈ Sym := by
  ext z
  constructor
  · rintro ⟨_, ⟨j, rfl⟩, rfl⟩
    exact ⟨_, (turn_corner k j).symm⟩
  · rintro ⟨j, rfl⟩
    exact ⟨_, ⟨j - k, rfl⟩, by rw [turn_corner, add_sub_cancel]⟩

theorem refl_mem (k : Fin 4) : refl k ∈ Sym := by
  ext z
  constructor
  · rintro ⟨_, ⟨j, rfl⟩, rfl⟩
    exact ⟨_, (refl_corner k j).symm⟩
  · rintro ⟨j, rfl⟩
    exact ⟨_, ⟨k - j, rfl⟩, by rw [refl_corner, sub_sub_cancel]⟩

/-- The symmetries are the four turns and the four reflections. -/
theorem mem_sym (f : ℂ ≃ᵢ ℂ) : f ∈ Sym ↔ ∃ k, f = turn k ∨ f = refl k := by
  constructor
  · intro hf
    let L := f.toRealLinearIsometryEquivOfMapZero (centre hf)
    have hL : ∀ z, L z = f z := fun _ => rfl
    obtain ⟨j, hj⟩ : ∃ j, corner j = f (corner 0) := hf.le ⟨_, ⟨0, rfl⟩, rfl⟩
    rw [corner_zero, ← hL] at hj
    obtain ⟨a, h | h⟩ := linear_isometry_complex L
    · have ha : (a : ℂ) = corner j := by rw [hj, h]; simp
      refine ⟨j, Or.inl (IsometryEquiv.ext fun z => ?_)⟩
      rw [turn_apply, ← hL, h, rotation_apply, ha]
    · have ha : (a : ℂ) = corner j := by rw [hj, h]; simp
      refine ⟨j, Or.inr (IsometryEquiv.ext fun z => ?_)⟩
      rw [refl_apply, ← hL, h, ← ha]
      rfl
  · rintro ⟨k, rfl | rfl⟩
    exacts [turn_mem k, refl_mem k]

theorem turn_ne_refl (j k : Fin 4) : turn j ≠ refl k := by
  intro h
  have h0 := congrArg (fun f : ℂ ≃ᵢ ℂ => f (corner 0)) h
  have h1 := congrArg (fun f : ℂ ≃ᵢ ℂ => f (corner 1)) h
  simp only [turn_corner, refl_corner] at h0 h1
  replace h0 := corner_injective h0
  replace h1 := corner_injective h1
  clear h
  revert h0 h1
  revert j k
  decide

/-- The symmetries that carry `A` to a given corner are one turn and one reflection. -/
theorem to_corner (j : Fin 4) : {f | f ∈ Sym ∧ f (corner 0) = corner j} = {turn j, refl j} := by
  ext f
  constructor
  · rintro ⟨hf, h⟩
    obtain ⟨k, rfl | rfl⟩ := (mem_sym f).1 hf
    · rw [turn_corner, add_zero] at h
      exact Or.inl (by rw [corner_injective h])
    · rw [refl_corner, sub_zero] at h
      exact Or.inr (by rw [corner_injective h]; rfl)
  · rintro (rfl | rfl)
    · exact ⟨turn_mem j, by rw [turn_corner, add_zero]⟩
    · exact ⟨refl_mem j, by rw [refl_corner, sub_zero]⟩

theorem ncard_sym : Sym.ncard = 8 := by
  have e : Sym = Set.range (Sum.elim turn refl) := by
    ext f
    rw [mem_sym]
    simp [exists_or, eq_comm]
  have inj : Function.Injective (Sum.elim turn refl) := by
    refine Function.Injective.sumElim ?_ ?_ turn_ne_refl
    · intro j k h
      have := congrArg (fun f : ℂ ≃ᵢ ℂ => f (corner 0)) h
      simpa [turn_corner, corner_injective.eq_iff] using this
    · intro j k h
      have := congrArg (fun f : ℂ ≃ᵢ ℂ => f (corner 0)) h
      simpa [refl_corner, corner_injective.eq_iff] using this
  rw [e, Set.ncard_range_of_injective inj]
  simp

/-- `dev.grp.actions.orbit-map.fibres-are-cosets/square-corner`. The square has `8` symmetries: `2` leave
`A` where it is, `2` carry `A` to `B`, `2` carry `A` to `C`, and none carries the centre to `A`.
They are four turns and four reflections. Each corner is reached from `A` by exactly one turn and exactly
one reflection. `turn 0` is the turn by nothing and `refl 0` the reflection in the diagonal `AC`: it leaves
`A` and `C` alone and exchanges `B` and `D`; these two are what leaves `A` alone. Every symmetry leaves the
centre where it is.
Last part, the same as permutations of the corners: `8` permutations carry neighbours to neighbours,
with the same three counts, and every symmetry permutes the corners by one of them. -/
theorem square_corner :
    (Sym.ncard = 8 ∧ {f | f ∈ Sym ∧ f (corner 0) = corner 0}.ncard = 2 ∧
      {f | f ∈ Sym ∧ f (corner 0) = corner 1}.ncard = 2 ∧
      {f | f ∈ Sym ∧ f (corner 0) = corner 2}.ncard = 2 ∧
      {f | f ∈ Sym ∧ f 0 = corner 0}.ncard = 0) ∧
    (∀ f : ℂ ≃ᵢ ℂ, f ∈ Sym ↔ ∃ k, f = turn k ∨ f = refl k) ∧
    (∀ j, (∃! k, turn k (corner 0) = corner j) ∧ ∃! k, refl k (corner 0) = corner j) ∧
    ((∀ z, turn 0 z = z) ∧ {f | f ∈ Sym ∧ f (corner 0) = corner 0} = {turn 0, refl 0} ∧
      refl 0 (corner 0) = corner 0 ∧ refl 0 (corner 2) = corner 2 ∧
      refl 0 (corner 1) = corner 3 ∧ refl 0 (corner 3) = corner 1) ∧
    (∀ f ∈ Sym, f 0 = 0) ∧
    (let P : Finset (Equiv.Perm (Fin 4)) :=
        Finset.univ.filter fun σ => ∀ i, σ (i + 1) = σ i + 1 ∨ σ (i + 1) = σ i - 1;
      (P.card = 8 ∧ (P.filter fun σ => σ 0 = 0).card = 2 ∧ (P.filter fun σ => σ 0 = 1).card = 2 ∧
        (P.filter fun σ => σ 0 = 2).card = 2) ∧
      ∀ f ∈ Sym, ∃ σ ∈ P, ∀ i, f (corner i) = corner (σ i)) := by
  have two : ∀ j, {f | f ∈ Sym ∧ f (corner 0) = corner j}.ncard = 2 := fun j => by
    rw [to_corner, Set.ncard_pair (turn_ne_refl j j)]
  refine ⟨⟨ncard_sym, two 0, two 1, two 2, ?_⟩, mem_sym, fun j => ⟨⟨j, ?_, ?_⟩, ⟨j, ?_, ?_⟩⟩,
    ⟨fun z => by rw [turn_apply, corner_zero, one_mul], to_corner 0, ?_, ?_, ?_, ?_⟩,
    fun f hf => centre hf, ⟨by decide, by decide, by decide, by decide⟩, fun f hf => ?_⟩
  · have : {f | f ∈ Sym ∧ f 0 = corner 0} = ∅ := by
      ext f
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and]
      intro hf h
      rw [centre hf, corner_zero] at h
      exact zero_ne_one h
    rw [this, Set.ncard_empty]
  · simp [turn_corner]
  · intro k hk
    simpa [turn_corner, corner_injective.eq_iff] using hk
  · simp [refl_corner]
  · intro k hk
    simpa [refl_corner, corner_injective.eq_iff] using hk
  · rw [refl_corner]; rfl
  · rw [refl_corner]; rfl
  · rw [refl_corner]; rfl
  · rw [refl_corner]; rfl
  · obtain ⟨k, rfl | rfl⟩ := (mem_sym f).1 hf
    · refine ⟨Equiv.addLeft k, ?_, fun i => turn_corner k i⟩
      simp [add_assoc]
    · refine ⟨Equiv.subLeft k, ?_, fun i => refl_corner k i⟩
      simp [sub_sub]

/-! ### Go, and come back -/

/-- `dev.grp.actions.orbit-map.fibres-are-cosets/from-z-to-y`. If `g • x = y` and `h • x = z`, then
`gh⁻¹` carries `z` to `y`, in every action of every group. `h⁻¹g`, `g⁻¹h` and `hg⁻¹` do not always. The
element `h⁻¹` carries `z` back to `x`, and `hg⁻¹` carries `y` to `z`. -/
theorem from_z_to_y :
    ((∀ (G X : Type*) [Group G] [MulAction G X] (g h : G) (x y z : X), g • x = y → h • x = z →
        (g * h⁻¹) • z = y) ∧
      (¬ ∀ (G X : Type) [Group G] [MulAction G X] (g h : G) (x y z : X), g • x = y → h • x = z →
        (h⁻¹ * g) • z = y) ∧
      (¬ ∀ (G X : Type) [Group G] [MulAction G X] (g h : G) (x y z : X), g • x = y → h • x = z →
        (g⁻¹ * h) • z = y) ∧
      (¬ ∀ (G X : Type) [Group G] [MulAction G X] (g h : G) (x y z : X), g • x = y → h • x = z →
        (h * g⁻¹) • z = y)) ∧
    (∀ (G X : Type*) [Group G] [MulAction G X] (g h : G) (x y z : X), g • x = y → h • x = z →
      h⁻¹ • z = x ∧ (h * g⁻¹) • y = z) := by
  refine ⟨⟨?_, fun H => ?_, fun H => ?_, fun H => ?_⟩, ?_⟩
  · rintro G X _ _ g h x _ _ rfl rfl
    simp [mul_smul]
  · exact absurd (H (Equiv.Perm (Fin 3)) (Fin 3) (finRotate 3) (Equiv.swap 0 2) 0 1 2
      (by decide) (by decide)) (by decide)
  · exact absurd (H (Equiv.Perm (Fin 3)) (Fin 3) (finRotate 3) (Equiv.swap 0 2) 0 1 2
      (by decide) (by decide)) (by decide)
  · exact absurd (H (Equiv.Perm (Fin 3)) (Fin 3) (Equiv.swap 0 1) (Equiv.swap 0 2) 0 1 2
      (by decide) (by decide)) (by decide)
  · rintro G X _ _ g h x _ _ rfl rfl
    simp [mul_smul]

/-! ### From one number to the others -/

/-- What carries `x` to `h • x` is the left coset `hG_x`. -/
theorem carry {G X : Type*} [Group G] [MulAction G X] {x y : X} {h : G} (hy : h • x = y) :
    {g : G | g • x = y} = (fun s => h * s) '' {s : G | s • x = x} := by
  subst hy
  ext g
  constructor
  · intro hg
    exact ⟨h⁻¹ * g, by change (h⁻¹ * g) • x = x; rw [mul_smul, show g • x = h • x from hg, inv_smul_smul],
      by simp⟩
  · rintro ⟨s, hs, rfl⟩
    change (h * s) • x = h • x
    rw [mul_smul, show s • x = x from hs]

/-- If `x` can be carried to `y`, as many elements do it as leave `x` alone. -/
theorem ncard_carry {G X : Type*} [Group G] [MulAction G X] {x y : X} {h : G} (hy : h • x = y) :
    {g : G | g • x = y}.ncard = {s : G | s • x = x}.ncard := by
  rw [carry hy, Set.ncard_image_of_injective _ (mul_right_injective h)]

/-- What carries `y` to `x` are the inverses of what carries `x` to `y`. -/
theorem back {G X : Type*} [Group G] [MulAction G X] (x y : X) :
    {g : G | g • y = x} = (fun g => g⁻¹) '' {g : G | g • x = y} := by
  ext g
  constructor
  · intro hg
    exact ⟨g⁻¹, inv_smul_eq_iff.2 (show g • y = x from hg).symm, inv_inv g⟩
  · rintro ⟨k, hk, rfl⟩
    exact inv_smul_eq_iff.2 (show k • x = y from hk).symm

/-- `dev.grp.actions.orbit-map.fibres-are-cosets/five-moves`. If exactly `5` elements of a group carry
`x` to `y`, then `5` leave `x` alone, `5` carry `y` to `x`, and `5` leave `y` alone. The group need not be
finite. What carries `x` to `y` is a coset `hG_x`; what carries `y` to `x` are exactly the inverses, and it
is a coset of `G_y`. The last part is an action of a finite group with such points, and `x ≠ y`. -/
theorem five_moves :
    (∀ (G X : Type*) [Group G] [MulAction G X] (x y : X), {g : G | g • x = y}.ncard = 5 →
      ({g : G | g • x = x}.ncard = 5 ∧ {g : G | g • y = x}.ncard = 5 ∧
        {g : G | g • y = y}.ncard = 5) ∧
      (∃ h : G, h • x = y ∧ {g : G | g • x = y} = (fun s => h * s) '' {s : G | s • x = x}) ∧
      {g : G | g • y = x} = (fun g => g⁻¹) '' {g : G | g • x = y} ∧
      (∃ k : G, k • y = x ∧ {g : G | g • y = x} = (fun s => k * s) '' {s : G | s • y = y})) ∧
    (∃ (G X : Type) (_ : Group G) (_ : MulAction G X) (x y : X), Finite G ∧ x ≠ y ∧
      {g : G | g • x = y}.ncard = 5) := by
  constructor
  · intro G X _ _ x y h5
    obtain ⟨h, hh⟩ : {g : G | g • x = y}.Nonempty := Set.nonempty_of_ncard_ne_zero (by omega)
    have hh' : h • x = y := hh
    have hb : h⁻¹ • y = x := inv_smul_eq_iff.2 hh'.symm
    have b5 : {g : G | g • y = x}.ncard = 5 := by
      rw [back, Set.ncard_image_of_injective _ inv_injective, h5]
    exact ⟨⟨(ncard_carry hh').symm.trans h5, b5, (ncard_carry hb).symm.trans b5⟩,
      ⟨h, hh', carry hh'⟩, back x y, ⟨h⁻¹, hb, carry hb⟩⟩
  · let G := Equiv.Perm (Fin 2) × Multiplicative (ZMod 5)
    refine ⟨G, Fin 2, inferInstance, MulAction.compHom _ (MonoidHom.fst _ _), 0, 1,
      inferInstance, by decide, ?_⟩
    have : ({g : G | g.1 0 = 1} : Set G) = ({Equiv.swap 0 1} : Set _) ×ˢ Set.univ := by
      ext ⟨σ, a⟩
      have h : ∀ σ : Equiv.Perm (Fin 2), σ 0 = 1 ↔ σ = Equiv.swap 0 1 := by decide
      exact (h σ).trans ⟨fun e => ⟨e, trivial⟩, fun e => e.1⟩
    change ({g : G | g.1 0 = 1} : Set G).ncard = 5
    rw [this, Set.ncard_prod, Set.ncard_singleton, Set.ncard_univ]
    simp

/-! ### Points that are elements -/

/-- `g ↦ gag⁻¹` is a homomorphism exactly when `a = e`. -/
theorem hom_iff {G : Type*} [Group G] (a : G) :
    (∃ f : G →* G, ∀ g, f g = g * a * g⁻¹) ↔ a = 1 := by
  constructor
  · rintro ⟨f, hf⟩
    simpa using (hf 1).symm
  · rintro rfl
    exact ⟨1, fun g => by simp⟩

/-- `dev.grp.actions.orbit-map.fibres-are-cosets/conjugates-of-a`. For every group `G` and every `a`, the
map `ω(g) = gag⁻¹` is a homomorphism exactly when `a = e`. The other conditions are wrong: in a group with
two elements let `a ≠ e`; then `a` commutes with everything and `a² = e`, but `ω` is not a homomorphism.
`ω(e) = a`; if `a = e`, then `ω` sends everything to `e`; if `a` commutes with every element, then `ω` has the
single value `a`; and for fixed `g` the map `a ↦ gag⁻¹` is always a homomorphism. -/
theorem conjugates_of_a :
    ((∀ (G : Type*) [Group G] (a : G), (∃ f : G →* G, ∀ g, f g = g * a * g⁻¹) ↔ a = 1) ∧
      (¬ ∀ (G : Type) [Group G] (a : G),
        (∃ f : G →* G, ∀ g, f g = g * a * g⁻¹) ↔ ∀ g, a * g = g * a) ∧
      (¬ ∀ (G : Type) [Group G] (a : G), (∃ f : G →* G, ∀ g, f g = g * a * g⁻¹) ↔ a ^ 2 = 1) ∧
      (¬ ∀ (G : Type) [Group G] (a : G), ∃ f : G →* G, ∀ g, f g = g * a * g⁻¹)) ∧
    (∀ (G : Type*) [Group G] (a : G), 1 * a * 1⁻¹ = a ∧ (a = 1 → ∀ g, g * a * g⁻¹ = 1) ∧
      ((∀ g, a * g = g * a) → ∀ g, g * a * g⁻¹ = a) ∧
      ∀ g : G, ∃ f : G →* G, ∀ b, f b = g * b * g⁻¹) := by
  have bad : ¬ ∃ f : Multiplicative (ZMod 2) →* Multiplicative (ZMod 2),
      ∀ g, f g = g * Multiplicative.ofAdd 1 * g⁻¹ := fun ⟨f, hf⟩ => by
    have h := hf 1
    rw [map_one] at h
    revert h
    decide
  refine ⟨⟨fun G _ a => hom_iff a, fun H => bad ((H _ _).2 (by decide)), fun H => bad ((H _ _).2 (by decide)),
    fun H => bad (H _ _)⟩, fun G _ a => ⟨by simp, ?_, fun h g => ?_, fun g => ?_⟩⟩
  · rintro rfl g
    simp
  · rw [← h g, mul_inv_cancel_right]
  · exact ⟨(MulAut.conj g).toMonoidHom, fun b => rfl⟩

/-! ### Count one orbit -/

/-- `|X| · |G_x| = |G|` if every point can be carried to every other. -/
theorem count {G X : Type*} [Group G] [MulAction G X] [IsPretransitive G X] (x : X) :
    Nat.card X * Nat.card (stabilizer G x) = Nat.card G := by
  rw [← index_stabilizer_of_transitive G x, mul_comm, Subgroup.card_mul_index]

/-- `dev.grp.actions.orbit-map.fibres-are-cosets/dodecahedron`. A group `G` moves `12` faces, `30` edges
and `20` corners, and can carry any face to any other, any edge to any other and any corner to any other.
If exactly `5` elements carry one given face to itself, then `G` has `60` elements, and `2` of them carry a
given edge to itself, and `3` leave a given corner where it is. That `G` is finite is not assumed. The last
part says that the numbers do not contradict each other: there is a group with three such actions. That
the rotations of a regular dodecahedron act in this way is given in the question and not proved here. -/
theorem dodecahedron :
    (∀ (G F E V : Type*) [Group G] [MulAction G F] [MulAction G E] [MulAction G V]
      [IsPretransitive G F] [IsPretransitive G E] [IsPretransitive G V],
      Nat.card F = 12 → Nat.card E = 30 → Nat.card V = 20 →
      ∀ f : F, Nat.card (stabilizer G f) = 5 →
        Nat.card G = 60 ∧ (∀ e : E, Nat.card (stabilizer G e) = 2) ∧
        ∀ v : V, Nat.card (stabilizer G v) = 3) ∧
    (∃ (G F E V : Type) (_ : Group G) (_ : MulAction G F) (_ : MulAction G E) (_ : MulAction G V),
      IsPretransitive G F ∧ IsPretransitive G E ∧ IsPretransitive G V ∧
      Nat.card F = 12 ∧ Nat.card E = 30 ∧ Nat.card V = 20 ∧
      ∃ f : F, Nat.card (stabilizer G f) = 5) := by
  constructor
  · intro G F E V _ _ _ _ _ _ _ hF hE hV f hf
    have h : Nat.card G = 60 := by rw [← count f, hF, hf]
    refine ⟨h, fun e => ?_, fun v => ?_⟩
    · have := count (G := G) e
      rw [hE, h] at this
      omega
    · have := count (G := G) v
      rw [hV, h] at this
      omega
  · let G := Multiplicative (ZMod 60)
    let H : ℕ → Subgroup G := fun d => Subgroup.zpowers (Multiplicative.ofAdd ((d : ℕ) : ZMod 60))
    have hH : ∀ d, Nat.card (H d) = 60 / Nat.gcd 60 d := fun d => by
      rw [Nat.card_zpowers, orderOf_ofAdd_eq_addOrderOf, ZMod.addOrderOf_coe _ (by decide)]
    have hG : Nat.card G = 60 := by simp [G]
    have q : ∀ d, Nat.card (G ⧸ H d) * (60 / Nat.gcd 60 d) = 60 := fun d => by
      rw [← hH, ← Subgroup.card_eq_card_quotient_mul_card_subgroup, hG]
    refine ⟨G, G ⧸ H 12, G ⧸ H 30, G ⧸ H 20, inferInstance, inferInstance, inferInstance,
      inferInstance, inferInstance, inferInstance, inferInstance, ?_, ?_, ?_, ((1 : G) : G ⧸ H 12), ?_⟩
    · have := q 12; rw [show 60 / Nat.gcd 60 12 = 5 by norm_num] at this; omega
    · have := q 30; rw [show 60 / Nat.gcd 60 30 = 2 by norm_num] at this; omega
    · have := q 20; rw [show 60 / Nat.gcd 60 20 = 3 by norm_num] at this; omega
    · rw [MulAction.stabilizer_quotient, hH]
      norm_num

end Arche.Drills.Items.OrbitMapFibres
