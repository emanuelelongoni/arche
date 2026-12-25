import Mathlib.Algebra.Group.Subgroup.Pointwise
import Mathlib.Basic.Real.Basic
import Mathlib.GroupTheory.GroupAction.Quotient
import Mathlib.GroupTheory.Perm.Cycle.Concrete
import Mathlib.LinearAlgebra.Determinant
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Card
import Mathlib.LinearAlgebra.Projectivization.Cardinality
import Mathlib.Algebra.Field.ZMod
import Mathlib.Tactic

/-! Certificates for the fixed drills of `dev.grp.actions.coset-action.every-transitive-action`.
The points `1, 2, 3` are `0, 1, 2` here, permutations are composed from right to left, and `x • H` is
the left coset `xH`, as a set. -/

set_option autoImplicit false

open Pointwise

namespace Arche.Drills.Items.EveryTransitive

/-- The permutations of three points. -/
abbrev S3 := Equiv.Perm (Fin 3)

/-- The transposition `(1 2)`. -/
abbrev s12 : S3 := Equiv.swap 0 1

/-- The transposition `(1 3)`. -/
abbrev s13 : S3 := Equiv.swap 0 2

/-- The transposition `(2 3)`. -/
abbrev s23 : S3 := Equiv.swap 1 2

/-! ### What carries a coset where? -/

/-- The set of all `g` that carry the left coset `xH` to the left coset `yH`. -/
def carriers {G : Type*} [Group G] (H : Subgroup G) (x y : G) : Set G :=
  {g | g • (x • (H : Set G)) = y • (H : Set G)}

/-- `g` carries `xH` to `yH` exactly when `x⁻¹g⁻¹y` lies in `H`. -/
theorem mem_carriers {G : Type*} [Group G] (H : Subgroup G) (x y g : G) :
    g ∈ carriers H x y ↔ (g * x)⁻¹ * y ∈ H := by
  rw [carriers, Set.mem_ofPred_eq, smul_smul, leftCoset_eq_iff]

/-- The elements that carry `xH` to `yH` are the `yhx⁻¹` with `h` in `H`. -/
theorem carriers_eq {G : Type*} [Group G] (H : Subgroup G) (x y : G) :
    carriers H x y = {g | ∃ h ∈ H, g = y * h * x⁻¹} := by
  ext g
  rw [mem_carriers]
  constructor
  · exact fun h => ⟨_, H.inv_mem h, by group⟩
  · rintro ⟨h, hh, rfl⟩
    simpa [mul_assoc] using hh

/-- Drill `dev.grp.actions.coset-action.every-transitive-action/coset-to-coset`. In every group the
elements that carry `xH` to `yH` form `yHx⁻¹` (option 1), and `g` is one of them exactly when `gx = yh`
for some `h` in `H`. In `S₃` there are `H`, `x` and `y` for which each of the sets `{yx⁻¹}`, `xHy⁻¹` and
`yx⁻¹H` is wrong. The element `yx⁻¹` always carries `xH` to `yH`, and it is the only one exactly when `H`
is trivial; `xHy⁻¹` consists of the elements that carry `yH` to `xH`; and the stabiliser of `xH` is
`xHx⁻¹`. -/
theorem coset_to_coset :
    (∀ (G : Type*) [Group G] (H : Subgroup G) (x y : G),
      carriers H x y = {g | ∃ h ∈ H, g = y * h * x⁻¹}) ∧
    (∃ (H : Subgroup S3) (x y : S3), carriers H x y ≠ {y * x⁻¹} ∧
      carriers H x y ≠ {g | ∃ h ∈ H, g = x * h * y⁻¹} ∧
      carriers H x y ≠ {g | ∃ h ∈ H, g = y * x⁻¹ * h}) ∧
    (∀ (G : Type*) [Group G] (H : Subgroup G) (x y : G),
      (∀ g, g ∈ carriers H x y ↔ ∃ h ∈ H, g * x = y * h) ∧
      y * x⁻¹ ∈ carriers H x y ∧
      (carriers H x y = {y * x⁻¹} ↔ H = ⊥) ∧
      carriers H y x = {g | ∃ h ∈ H, g = x * h * y⁻¹} ∧
      carriers H x x = {g | ∃ h ∈ H, g = x * h * x⁻¹}) := by
  refine ⟨fun G _ H x y => carriers_eq H x y,
    ⟨MulAction.stabilizer S3 (2 : Fin 3), s13, s23, ?_, ?_, ?_⟩, fun G _ H x y =>
    ⟨fun g => ?_, ?_, ⟨fun e => ?_, ?_⟩, carriers_eq H y x, carriers_eq H x x⟩⟩
  · intro e
    have := e.subset ((mem_carriers _ _ _ (s23 * s12 * s13⁻¹)).2 (by
      rw [MulAction.mem_stabilizer_iff]; decide))
    revert this; rw [Set.mem_singleton_iff]; decide
  · intro e
    have := e.subset ((mem_carriers _ _ _ (s23 * s13⁻¹)).2 (by
      rw [MulAction.mem_stabilizer_iff]; decide))
    obtain ⟨h, hh, e⟩ := this
    rw [MulAction.mem_stabilizer_iff] at hh
    revert h; decide
  · intro e
    have := e.superset ⟨s12, by rw [MulAction.mem_stabilizer_iff]; decide, rfl⟩
    rw [mem_carriers, MulAction.mem_stabilizer_iff] at this
    revert this; decide
  · rw [carriers_eq]
    exact ⟨fun ⟨h, hh, e⟩ => ⟨h, hh, by rw [e]; group⟩,
      fun ⟨h, hh, e⟩ => ⟨h, hh, by rw [← e]; group⟩⟩
  · rw [mem_carriers]; simp
  · refine (Subgroup.eq_bot_iff_forall H).2 fun h hh => ?_
    have := e.subset ((carriers_eq H x y).superset ⟨h, hh, rfl⟩)
    simpa [mul_assoc] using this
  · rintro rfl
    rw [carriers_eq]; ext g; simp

/-- Drill `dev.grp.actions.coset-action.every-transitive-action/two-cosets-one-stabiliser`. It is not
true that different left cosets always have different stabilisers. The even and the odd numbers are two
different cosets in the integers; an even number leaves both in their places, an odd number exchanges
them, and each has the even numbers as its stabiliser. In every group the stabiliser of `xH` is `xHx⁻¹`,
and this may be `H` although `x` does not lie in `H`. -/
theorem two_cosets_one_stabiliser :
    (¬ ∀ (G : Type) [Group G] (H : Subgroup G) (x y : G), x • (H : Set G) ≠ y • (H : Set G) →
      carriers H x x ≠ carriers H y y) ∧
    (let E : Set ℤ := {n | Even n}
      let O : Set ℤ := {n | Odd n}
      E = (AddSubgroup.zmultiples (2 : ℤ) : Set ℤ) ∧ O = (1 : ℤ) +ᵥ E ∧ E ≠ O ∧
      (∀ n : ℤ, Even n → n +ᵥ E = E ∧ n +ᵥ O = O) ∧
      (∀ n : ℤ, Odd n → n +ᵥ E = O ∧ n +ᵥ O = E) ∧
      {n : ℤ | n +ᵥ E = E} = E ∧ {n : ℤ | n +ᵥ O = O} = E) ∧
    (∀ (G : Type*) [Group G] (H : Subgroup G) (x : G),
      carriers H x x = {g | ∃ h ∈ H, g = x * h * x⁻¹}) ∧
    (∃ (G : Type) (_ : Group G) (H : Subgroup G) (x : G), x ∉ H ∧
      {g | ∃ h ∈ H, g = x * h * x⁻¹} = (H : Set G)) := by
  have ab : ∀ (G : Type) [CommGroup G] (H : Subgroup G) (x : G),
      {g | ∃ h ∈ H, g = x * h * x⁻¹} = (H : Set G) := by
    intro G _ H x; ext g; simp [mul_comm x]
  have h1 : Multiplicative.ofAdd (1 : ℤ) ∉ (AddSubgroup.zmultiples (2 : ℤ)).toSubgroup := by
    change (1 : ℤ) ∉ AddSubgroup.zmultiples (2 : ℤ)
    rw [Int.mem_zmultiples_iff]; decide
  refine ⟨fun h => ?_, ?_, fun G _ H x => carriers_eq H x x, ⟨_, _, _, _, h1, ab _ _ _⟩⟩
  · refine h (Multiplicative ℤ) (AddSubgroup.zmultiples (2 : ℤ)).toSubgroup 1
      (Multiplicative.ofAdd 1) ?_ ?_
    · rw [Ne, leftCoset_eq_iff]; simpa using h1
    · rw [carriers_eq, carriers_eq, ab, ab]
  · intro E O
    have ev : ∀ n : ℤ, Even n → n +ᵥ E = E ∧ n +ᵥ O = O := by
      intro n hn
      constructor <;> ext m <;>
        simp only [E, O, Set.mem_vadd_set_iff_neg_vadd_mem, vadd_eq_add, Set.mem_ofPred_eq]
      · rw [Int.even_add]; simp [hn]
      · rw [Int.odd_add]; simp [hn, ← Int.not_even_iff_odd]
    have od : ∀ n : ℤ, Odd n → n +ᵥ E = O ∧ n +ᵥ O = E := by
      intro n hn
      have hn' : ¬ Even n := Int.not_even_iff_odd.2 hn
      constructor <;> ext m <;>
        simp only [E, O, Set.mem_vadd_set_iff_neg_vadd_mem, vadd_eq_add, Set.mem_ofPred_eq]
      · rw [Int.even_add]; simp [hn']
      · rw [Int.odd_add]; simp [hn]
    have ne : E ≠ O := fun h => by
      have : (0 : ℤ) ∈ O := h ▸ (Even.zero : Even (0 : ℤ))
      exact absurd this (by simp [O])
    refine ⟨?_, (od 1 odd_one).1.symm, ne, ev, od, ?_, ?_⟩
    · ext n; simp [E, Int.mem_zmultiples_iff, even_iff_two_dvd]
    · ext n
      refine ⟨fun h => ?_, fun h => (ev n h).1⟩
      by_contra h'
      exact ne ((show n +ᵥ E = E from h).symm.trans (od n (Int.not_even_iff_odd.1 h')).1)
    · ext n
      refine ⟨fun h => ?_, fun h => (ev n h).2⟩
      by_contra h'
      exact ne ((od n (Int.not_even_iff_odd.1 h')).2.symm.trans h)

/-! ### Does the map respect the movement? -/

/-- A map between two sets on which `G` acts is equivariant if `f(g • x) = g • f(x)`. -/
def Equivariant (G : Type*) {X Y : Type*} [SMul G X] [SMul G Y] (f : X → Y) : Prop :=
  ∀ (g : G) (x : X), f (g • x) = g • f x

/-- The constant map with the value `y` is equivariant exactly when all of `G` leaves `y` in place. -/
theorem constant_iff (G X Y : Type*) [Group G] [MulAction G X] [MulAction G Y] [Nonempty X] (y : Y) :
    Equivariant G (fun _ : X => y) ↔ ∀ g : G, g • y = y := by
  obtain ⟨x⟩ := ‹Nonempty X›
  exact ⟨fun h g => (h g x).symm, fun h g _ => (h g).symm⟩

/-- Drill `dev.grp.actions.coset-action.every-transitive-action/constant-map`. For a non-empty `X` the
constant map with the value `y` is equivariant exactly when every element of `G` leaves `y` in its place
(option 2). There is a constant map that is not equivariant (option 0). That `G` leaves every point of
`X` in its place is neither sufficient nor necessary (option 1), and neither is it that some element
other than `e` leaves `y` in its place (option 3). -/
theorem constant_map :
    (∀ (G X Y : Type*) [Group G] [MulAction G X] [MulAction G Y] [Nonempty X] (y : Y),
      Equivariant G (fun _ : X => y) ↔ ∀ g : G, g • y = y) ∧
    (¬ ∀ (G X Y : Type) [Group G] [MulAction G X] [MulAction G Y] [Nonempty X] (y : Y),
      Equivariant G (fun _ : X => y)) ∧
    ((¬ ∀ (G X Y : Type) [Group G] [MulAction G X] [MulAction G Y] [Nonempty X] (y : Y),
        (∀ (g : G) (x : X), g • x = x) → Equivariant G (fun _ : X => y)) ∧
      ¬ ∀ (G X Y : Type) [Group G] [MulAction G X] [MulAction G Y] [Nonempty X] (y : Y),
        Equivariant G (fun _ : X => y) → ∀ (g : G) (x : X), g • x = x) ∧
    ((¬ ∀ (G X Y : Type) [Group G] [MulAction G X] [MulAction G Y] [Nonempty X] (y : Y),
        (∃ g : G, g ≠ 1 ∧ g • y = y) → Equivariant G (fun _ : X => y)) ∧
      ¬ ∀ (G X Y : Type) [Group G] [MulAction G X] [MulAction G Y] [Nonempty X] (y : Y),
        Equivariant G (fun _ : X => y) → ∃ g : G, g ≠ 1 ∧ g • y = y) := by
  have no : ¬ ∀ g : S3, g • (0 : Fin 3) = 0 := by decide
  refine ⟨constant_iff, fun h => no ((constant_iff _ _ _ _).1 (h S3 (Fin 3) (Fin 3) 0)),
    ⟨fun h => no ((constant_iff _ _ _ _).1 (h S3 PUnit (Fin 3) 0 fun _ _ => rfl)), fun h => ?_⟩,
    ⟨fun h => no ((constant_iff _ _ _ _).1 (h S3 (Fin 3) (Fin 3) 0 ⟨s23, by decide, by decide⟩)),
      fun h => ?_⟩⟩
  · exact no fun g => h S3 (Fin 3) PUnit PUnit.unit (fun _ _ => rfl) g 0
  · obtain ⟨g, hg, -⟩ := h Unit PUnit PUnit PUnit.unit fun _ _ => rfl
    exact hg rfl

/-- In every action of `G` (on a set of the universe of `G`) the map `x ↦ c • x` is equivariant. -/
def MovesEquivariantly.{u} {G : Type u} [Group G] (c : G) : Prop :=
  ∀ (X : Type u) [MulAction G X], Equivariant G fun x : X => c • x

/-- If `c` commutes with every element, then `x ↦ c • x` is equivariant in every action. -/
theorem move_of_comm (G X : Type*) [Group G] [MulAction G X] (c : G) (h : ∀ g, c * g = g * c) :
    Equivariant G fun x : X => c • x := by
  intro g x
  simp only [smul_smul, h g]

/-- If `x ↦ c • x` is equivariant for `G` acting on itself, then `c` commutes with every element. -/
theorem comm_of_move (G : Type*) [Group G] (c : G) (h : Equivariant G fun x : G => c • x) :
    ∀ g, c * g = g * c := by
  intro g
  simpa using h g 1

/-- `x ↦ c • x` is equivariant in every action exactly when `c` commutes with every element. -/
theorem moves_iff (G : Type*) [Group G] (c : G) :
    MovesEquivariantly c ↔ ∀ g, c * g = g * c :=
  ⟨fun h => comm_of_move G c (h G), fun h X _ => move_of_comm G X c h⟩

/-- Drill `dev.grp.actions.coset-action.every-transitive-action/a-move-as-a-map`. The map `x ↦ c • x` is
equivariant in every action of `G` exactly when `c` commutes with every element of `G` (option 1); the
action of `G` on itself by multiplication on the left is enough to see that this is necessary. There
have to be conditions on `c` (option 0): `(1 2)` in `S₃` fails when `S₃` permutes the three points. The
condition `c = e` is sufficient and not necessary (option 2), and `c² = e` is neither (option 3). -/
theorem a_move_as_a_map :
    (∀ (G : Type*) [Group G] (c : G), MovesEquivariantly c ↔ ∀ g, c * g = g * c) ∧
    (∀ (G X : Type*) [Group G] [MulAction G X] (c : G), (∀ g, c * g = g * c) →
      Equivariant G fun x : X => c • x) ∧
    (∀ (G : Type*) [Group G] (c : G), (Equivariant G fun x : G => c • x) → ∀ g, c * g = g * c) ∧
    (¬ ∀ (G : Type) [Group G] (c : G), MovesEquivariantly c) ∧
    (s12 ^ 2 = 1 ∧ ¬ Equivariant S3 fun x : Fin 3 => s12 • x) ∧
    ((∀ (G : Type*) [Group G], MovesEquivariantly (1 : G)) ∧
      ¬ ∀ (G : Type) [Group G] (c : G), MovesEquivariantly c → c = 1) ∧
    ((¬ ∀ (G : Type) [Group G] (c : G), c ^ 2 = 1 → MovesEquivariantly c) ∧
      ¬ ∀ (G : Type) [Group G] (c : G), MovesEquivariantly c → c ^ 2 = 1) := by
  have bad : ¬ Equivariant S3 fun x : Fin 3 => s12 • x := by unfold Equivariant; decide
  have comm : MovesEquivariantly (Multiplicative.ofAdd (1 : ZMod 3)) :=
    (moves_iff _ _).2 fun g => mul_comm _ _
  refine ⟨moves_iff, move_of_comm, comm_of_move, fun h => bad (h S3 s12 (Fin 3)), ⟨by decide, bad⟩,
    ⟨fun G _ => (moves_iff _ _).2 (by simp), fun h => absurd (h _ _ comm) (by decide)⟩,
    ⟨fun h => bad (h S3 s12 (by decide) (Fin 3)), fun h => absurd (h _ _ comm) (by decide)⟩⟩

section Cube

open Matrix

/-- Space, with the centre of the cube at `0`. -/
abbrev Space := Fin 3 → ℝ

/-- The cube of all points whose three coordinates lie between `-1` and `1`. -/
def cube : Set Space := {v | ∀ i, |v i| ≤ 1}

/-- The rotations of the cube: the linear maps of space that keep inner products (and so lengths and
angles), have the determinant `1`, and carry the cube to itself. -/
def Rot : Subgroup (Space ≃ₗ[ℝ] Space) where
  carrier := {g | (∀ v w, g v ⬝ᵥ g w = v ⬝ᵥ w) ∧ LinearMap.det (g : Space →ₗ[ℝ] Space) = 1 ∧
    ∀ v, g v ∈ cube ↔ v ∈ cube}
  one_mem' := ⟨fun _ _ => rfl, LinearMap.det_id, fun _ => Iff.rfl⟩
  mul_mem' := by
    rintro a b ⟨a1, a2, a3⟩ ⟨b1, b2, b3⟩
    refine ⟨fun v w => (a1 _ _).trans (b1 _ _), ?_, fun v => (a3 _).trans (b3 _)⟩
    change LinearMap.det ((a : Space →ₗ[ℝ] Space) ∘ₗ (b : Space →ₗ[ℝ] Space)) = 1
    rw [LinearMap.det_comp, a2, b2, one_mul]
  inv_mem' := by
    rintro a ⟨a1, a2, a3⟩
    have h : ∀ v, a (a⁻¹ v) = v := a.apply_symm_apply
    refine ⟨fun v w => ?_, ?_, fun v => ?_⟩
    · rw [← a1, h, h]
    · have := LinearEquiv.det_mul_det_symm a
      rw [a2, one_mul] at this
      exact this
    · rw [← a3, h]

/-- A corner of the cube. -/
def IsCorner (v : Space) : Prop := ∀ i, v i = 1 ∨ v i = -1

/-- An edge, given by its two ends: two corners that differ in exactly one coordinate. -/
def IsEdge (e : Set Space) : Prop :=
  ∃ v w, IsCorner v ∧ IsCorner w ∧ (∃! i, v i ≠ w i) ∧ e = {v, w}

/-- A long diagonal, given by its two ends: a corner and the opposite corner. -/
def IsDiagonal (d : Set Space) : Prop := ∃ v, IsCorner v ∧ d = {v, -v}

/-- The centre of a face: one coordinate is `1` or `-1`, the others are `0`. -/
def IsCentre (c : Space) : Prop := ∃ i, c = Pi.single i 1 ∨ c = Pi.single i (-1)

/-- The face with the centre `c`: all points of the cube in the plane through `c` that is
perpendicular to the line from `0` to `c`. -/
def face (c : Space) : Set Space := {v | v ∈ cube ∧ c ⬝ᵥ v = 1}

/-- The line through the points `v` and `w`. -/
def lineThrough (v w : Space) : Set Space := {u | ∃ t : ℝ, u = v + t • (w - v)}

theorem smul_apply' (g : Rot) (v : Space) : g • v = g.1 v := rfl

theorem dot_smul (g : Rot) (v w : Space) : (g • v) ⬝ᵥ (g • w) = v ⬝ᵥ w := g.2.1 v w

theorem cube_smul (g : Rot) (v : Space) : g • v ∈ cube ↔ v ∈ cube := g.2.2.2 v

theorem smul_neg' (g : Rot) (v : Space) : g • (-v) = -(g • v) := map_neg g.1 v

theorem corner_iff (v : Space) : IsCorner v ↔ v ∈ cube ∧ v ⬝ᵥ v = 3 := by
  simp only [IsCorner, cube, Set.mem_ofPred_eq, dotProduct, Fin.sum_univ_three, Fin.forall_fin_succ,
    abs_le, Fin.isValue, IsEmpty.forall_iff, and_true, Fin.succ_zero_eq_one, Fin.succ_one_eq_two]
  constructor
  · rintro ⟨h0 | h0, h1 | h1, h2 | h2⟩ <;> rw [h0, h1, h2] <;> norm_num
  · rintro ⟨⟨⟨a, b⟩, ⟨c, d⟩, ⟨e, f⟩⟩, h⟩
    have h0 : v 0 * v 0 = 1 := by nlinarith
    have h1 : v 1 * v 1 = 1 := by nlinarith
    have h2 : v 2 * v 2 = 1 := by nlinarith
    exact ⟨mul_self_eq_one_iff.1 h0, mul_self_eq_one_iff.1 h1, mul_self_eq_one_iff.1 h2⟩

theorem corner_smul (g : Rot) {v : Space} (h : IsCorner v) : IsCorner (g • v) := by
  rw [corner_iff] at h ⊢
  rwa [cube_smul, dot_smul]

/-- Two corners are the ends of an edge exactly when their distance is `2`. -/
theorem edge_iff {v w : Space} (hv : IsCorner v) (hw : IsCorner w) :
    (∃! i, v i ≠ w i) ↔ (v - w) ⬝ᵥ (v - w) = 4 := by
  simp only [ExistsUnique, dotProduct, Fin.sum_univ_three, Pi.sub_apply, Fin.exists_fin_succ,
    Fin.forall_fin_succ, Fin.isValue, IsEmpty.forall_iff, and_true, Fin.succ_zero_eq_one,
    Fin.succ_one_eq_two, IsEmpty.exists_iff, or_false]
  rcases hv 0 with a | a <;> rcases hv 1 with b | b <;> rcases hv 2 with c | c <;>
    rcases hw 0 with d | d <;> rcases hw 1 with e | e <;> rcases hw 2 with f | f <;>
    rw [a, b, c, d, e, f] <;> norm_num

/-- The centres of the faces are the vectors `c` of length `1` with `c · v ≤ 1` on the whole cube. -/
theorem centre_iff (c : Space) : IsCentre c ↔ c ⬝ᵥ c = 1 ∧ ∀ v ∈ cube, c ⬝ᵥ v ≤ 1 := by
  constructor
  · rintro ⟨i, rfl | rfl⟩
    · refine ⟨by simp, fun v hv => ?_⟩
      simpa using (abs_le.1 (hv i)).2
    · refine ⟨by simp, fun v hv => ?_⟩
      have := (abs_le.1 (hv i)).1
      simp only [single_dotProduct]; linarith
  · rintro ⟨h1, h2⟩
    have h := h2 (fun i => if 0 ≤ c i then 1 else -1) (fun i => by
      dsimp only; split_ifs <;> simp)
    have ha : ∀ i, c i * (if 0 ≤ c i then 1 else -1) = |c i| := by
      intro i
      split_ifs with h
      · rw [abs_of_nonneg h, mul_one]
      · rw [abs_of_neg (not_le.1 h), mul_neg_one]
    simp only [dotProduct, Fin.sum_univ_three, ha] at h h1
    have s : ∀ i, |c i| * |c i| = c i * c i := fun i => abs_mul_abs_self _
    have p : ∀ i, 0 ≤ |c i| := fun i => abs_nonneg _
    have b : ∀ i, |c i| ≤ 1 := by
      intro i
      have := p 0; have := p 1; have := p 2
      fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] <;> linarith
    have z : ∀ i, |c i| = 0 ∨ |c i| = 1 := by
      have q : ∀ i, 0 ≤ |c i| * (1 - |c i|) := fun i => mul_nonneg (p i) (by linarith [b i])
      have : ∀ i, |c i| * (1 - |c i|) = 0 := by
        have q0 := q 0; have q1 := q 1; have q2 := q 2
        have := s 0; have := s 1; have := s 2
        intro i
        fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] <;> nlinarith
      intro i
      rcases mul_eq_zero.1 (this i) with h | h
      · exact Or.inl h
      · exact Or.inr (by linarith)
    have fin : ∀ i, |c i| = 1 → (∀ j, j ≠ i → c j = 0) → IsCentre c := by
      intro i hi hj
      refine ⟨i, ?_⟩
      rcases (abs_eq zero_le_one).1 hi with e | e
      · left; ext j
        by_cases hji : j = i
        · subst hji; simp [e]
        · simp [hji, hj j hji]
      · right; ext j
        by_cases hji : j = i
        · subst hji; simp [e]
        · simp [hji, hj j hji]
    rw [← s, ← s, ← s] at h1
    rcases z 0 with a0 | a0 <;> rcases z 1 with a1 | a1 <;> rcases z 2 with a2 | a2 <;>
      rw [a0, a1, a2] at h1 <;> norm_num at h1
    · exact fin 2 a2 (by simp [Fin.forall_fin_succ, abs_eq_zero.1 a0, abs_eq_zero.1 a1])
    · exact fin 1 a1 (by simp [Fin.forall_fin_succ, abs_eq_zero.1 a0, abs_eq_zero.1 a2])
    · exact fin 0 a0 (by simp [Fin.forall_fin_succ, abs_eq_zero.1 a1, abs_eq_zero.1 a2])

theorem centre_smul (g : Rot) {c : Space} (h : IsCentre c) : IsCentre (g • c) := by
  rw [centre_iff] at h ⊢
  refine ⟨by rw [dot_smul]; exact h.1, fun v hv => ?_⟩
  have := h.2 (g⁻¹ • v) ((cube_smul _ _).2 hv)
  rwa [← dot_smul g, smul_inv_smul] at this

theorem face_smul (g : Rot) (c : Space) : g • face c = face (g • c) := by
  ext v
  rw [Set.mem_smul_set_iff_inv_smul_mem]
  change (_ ∧ _) ↔ (_ ∧ _)
  rw [cube_smul, ← dot_smul g, smul_inv_smul]

theorem centre_mem_face {c : Space} (h : IsCentre c) : c ∈ face c := by
  refine ⟨?_, ((centre_iff c).1 h).1⟩
  obtain ⟨i, rfl | rfl⟩ := h <;> intro j <;> by_cases e : j = i <;> simp [e]

/-- A face has only one centre. -/
theorem face_inj {c d : Space} (hc : IsCentre c) (hd : IsCentre d) (h : face c = face d) :
    c = d := by
  have h1 : d ⬝ᵥ c = 1 := (h ▸ centre_mem_face hc : c ∈ face d).2
  have h2 := ((centre_iff c).1 hc).1
  have h3 := ((centre_iff d).1 hd).1
  have : (c - d) ⬝ᵥ (c - d) = 0 := by
    rw [sub_dotProduct, dotProduct_sub, dotProduct_sub, h2, h3, h1, dotProduct_comm c d, h1]; ring
  exact sub_eq_zero.1 (dotProduct_self_eq_zero.1 this)

/-- The rotations move the edges. -/
def Edges : SubMulAction Rot (Set Space) where
  carrier := {e | IsEdge e}
  smul_mem' := by
    rintro g _ ⟨v, w, hv, hw, h, rfl⟩
    refine ⟨g • v, g • w, corner_smul g hv, corner_smul g hw, ?_, ?_⟩
    · rw [edge_iff hv hw] at h
      rw [edge_iff (corner_smul g hv) (corner_smul g hw), ← smul_sub, dot_smul, h]
    · rw [← Set.image_smul, Set.image_pair]

/-- The rotations move the long diagonals. -/
def Diagonals : SubMulAction Rot (Set Space) where
  carrier := {d | IsDiagonal d}
  smul_mem' := by
    rintro g _ ⟨v, hv, rfl⟩
    exact ⟨g • v, corner_smul g hv, by rw [← Set.image_smul, Set.image_pair, smul_neg']⟩

/-- The rotations move the faces. -/
def Faces : SubMulAction Rot (Set Space) where
  carrier := {F | ∃ c, IsCentre c ∧ F = face c}
  smul_mem' := by
    rintro g _ ⟨c, hc, rfl⟩
    exact ⟨g • c, centre_smul g hc, face_smul g c⟩

/-- A matrix that keeps inner products, has the determinant `1`, and has rows and columns whose absolute
values add up to at most `1`, gives a rotation of the cube. -/
noncomputable def ofMatrix (M : Matrix (Fin 3) (Fin 3) ℝ) (h : Mᵀ * M = 1) (hd : M.det = 1)
    (hr : ∀ i, ∑ j, |M i j| ≤ 1) (hc : ∀ j, ∑ i, |M i j| ≤ 1) : Rot :=
  have hb : ∀ N : Matrix (Fin 3) (Fin 3) ℝ, (∀ i, ∑ j, |N i j| ≤ 1) → ∀ v ∈ cube, N *ᵥ v ∈ cube := by
    intro N hN v hv i
    refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun j _ => ?_).trans (hN i))
    rw [abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg _) (hv j)
  have h' : M * Mᵀ = 1 := mul_eq_one_comm.1 h
  have hl : ∀ v, Mᵀ *ᵥ (M *ᵥ v) = v := fun v => by rw [mulVec_mulVec, h, one_mulVec]
  ⟨LinearEquiv.ofLinearMap M.mulVecLin Mᵀ.mulVecLin
      (LinearMap.ext fun v => by
        change M *ᵥ (Mᵀ *ᵥ v) = v
        rw [mulVec_mulVec, h', one_mulVec])
      (LinearMap.ext hl), by
    refine ⟨fun v w => ?_, ?_, fun v => ⟨fun hv => ?_, hb M hr v⟩⟩
    · change (M *ᵥ v) ⬝ᵥ (M *ᵥ w) = v ⬝ᵥ w
      rw [dotProduct_mulVec, vecMul_mulVec, h, vecMul_one]
    · change LinearMap.det M.mulVecLin = 1
      rw [Matrix.det_mulVecLin, hd]
    · rw [← hl v]
      exact hb Mᵀ hc _ hv⟩

theorem ofMatrix_smul (M : Matrix (Fin 3) (Fin 3) ℝ) (h hd hr hc) (v : Space) :
    ofMatrix M h hd hr hc • v = M *ᵥ v := rfl

/-- A code for a list of three centres: for each, its axis and its sign. -/
abbrev Code := Fin 3 → Fin 3 × Bool

/-- The matrix whose columns are the three centres of the code. -/
def codeMatrix (c : Code) : Matrix (Fin 3) (Fin 3) ℤ :=
  fun i j => if i = (c j).1 then (if (c j).2 then 1 else -1) else 0

/-- The code belongs to a rotation: the columns are perpendicular, and the determinant is `1`. -/
def Good (c : Code) : Prop := (codeMatrix c)ᵀ * codeMatrix c = 1 ∧ (codeMatrix c).det = 1

instance (c : Code) : Decidable (Good c) := by unfold Good; infer_instance

/-- The rotation with a given good code. -/
noncomputable def ofCode (c : {c : Code // Good c}) : Rot :=
  have key : ∀ c : Code, Good c → (∀ i, ∑ j, |codeMatrix c i j| ≤ 1) ∧
      ∀ j, ∑ i, |codeMatrix c i j| ≤ 1 := by decide +kernel
  ofMatrix ((codeMatrix c.1).map (Int.castRingHom ℝ))
    (by rw [← Matrix.transpose_map, ← Matrix.map_mul, c.2.1]; simp)
    (by rw [← RingHom.mapMatrix_apply, ← RingHom.map_det, c.2.2, map_one])
    (fun i => by
      have := (key c.1 c.2).1 i
      simp only [map_apply, eq_intCast]; exact_mod_cast this)
    (fun j => by
      have := (key c.1 c.2).2 j
      simp only [map_apply, eq_intCast]; exact_mod_cast this)

theorem ofCode_single (c : {c : Code // Good c}) (j : Fin 3) (i : Fin 3) :
    (ofCode c • (Pi.single j 1 : Space)) i = (codeMatrix c.1 i j : ℝ) := by
  change ((codeMatrix c.1).map (Int.castRingHom ℝ) *ᵥ Pi.single j 1) i = _
  simp

/-- The cube has `24` rotations. -/
theorem card_rot : Nat.card Rot = 24 := by
  have inj : Function.Injective ofCode := by
    intro c d h
    have hM : ∀ j i, codeMatrix c.1 i j = codeMatrix d.1 i j := by
      intro j i
      have := ofCode_single c j i
      rw [h, ofCode_single d j i] at this
      exact_mod_cast this.symm
    have col : ∀ p q : Fin 3 × Bool, (∀ i : Fin 3, (if i = p.1 then (if p.2 then 1 else -1) else 0 : ℤ) =
        if i = q.1 then (if q.2 then 1 else -1) else 0) → p = q := by decide
    exact Subtype.ext (funext fun j => col _ _ (hM j))
  have surj : Function.Surjective ofCode := by
    intro g
    have ex : ∀ j : Fin 3, ∃ p : Fin 3 × Bool, ∀ i, (g • (Pi.single j 1 : Space)) i =
        ((if i = p.1 then (if p.2 then 1 else -1) else 0 : ℤ) : ℝ) := by
      intro j
      obtain ⟨k, e | e⟩ := centre_smul g ⟨j, Or.inl rfl⟩
      · exact ⟨(k, true), fun i => by rw [e]; simp [Pi.single_apply]⟩
      · exact ⟨(k, false), fun i => by rw [e]; simp [Pi.single_apply]⟩
    choose c hc using ex
    have hc' : ∀ j i, (g • (Pi.single j 1 : Space)) i = (codeMatrix c i j : ℝ) := hc
    have hm : (codeMatrix c).map (Int.castRingHom ℝ) =
        LinearMap.toMatrix' (g.1 : Space →ₗ[ℝ] Space) := by
      ext i j
      rw [LinearMap.toMatrix'_apply]
      exact (hc' j i).symm
    have good : Good c := by
      constructor
      · ext j k
        have h := dot_smul g (Pi.single j 1) (Pi.single k 1)
        simp only [dotProduct, hc'] at h
        rw [Matrix.mul_apply]
        simp only [transpose_apply]
        have h2 : ∑ i, (Pi.single j 1 : Space) i * (Pi.single k 1 : Space) i =
            (((1 : Matrix (Fin 3) (Fin 3) ℤ) j k : ℤ) : ℝ) := by
          rw [Matrix.one_apply]; simp [Pi.single_apply, eq_comm]
        rw [h2] at h
        exact_mod_cast h
      · have h : ((codeMatrix c).map (Int.castRingHom ℝ)).det = 1 := by
          rw [hm, LinearMap.det_toMatrix', g.2.2.1]
        rw [← RingHom.mapMatrix_apply, ← RingHom.map_det] at h
        simpa using h
    refine ⟨⟨c, good⟩, ?_⟩
    apply Subtype.ext
    apply LinearEquiv.toLinearMap_injective
    refine LinearMap.pi_ext' fun j => LinearMap.ext_ring ?_
    ext i
    exact (ofCode_single ⟨c, good⟩ j i).trans (hc' j i).symm
  rw [← Nat.card_congr (Equiv.ofBijective _ ⟨inj, surj⟩), Nat.card_eq_fintype_card,
    Fintype.card_subtype]
  decide +kernel

/-- For `t = 1` or `t = -1` each of these three matrices gives a rotation of the cube. -/
theorem turns {t : ℝ} (ht : t = 1 ∨ t = -1) :
    (∃ g : Rot, ∀ v : Space, g • v = ![-v 0, t * v 2, t * v 1]) ∧
    (∃ g : Rot, ∀ v : Space, g • v = ![t * v 2, -v 1, t * v 0]) ∧
    (∃ g : Rot, ∀ v : Space, g • v = ![t * v 1, t * v 0, -v 2]) := by
  have make : ∀ M : Matrix (Fin 3) (Fin 3) ℝ, Mᵀ * M = 1 → M.det = 1 →
      (∀ i, ∑ j, |M i j| ≤ 1) → (∀ j, ∑ i, |M i j| ≤ 1) → ∃ g : Rot, ∀ v : Space, g • v = M *ᵥ v :=
    fun M h hd hr hc => ⟨ofMatrix M h hd hr hc, fun _ => rfl⟩
  have a : |t| = 1 := by rcases ht with rfl | rfl <;> simp
  have s : t * t = 1 := by rcases ht with rfl | rfl <;> norm_num
  refine ⟨?_, ?_, ?_⟩
  · obtain ⟨g, hg⟩ := make !![-1, 0, 0; 0, 0, t; 0, t, 0]
      (by ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_three, s])
      (by simp [det_fin_three, s])
      (by intro i; fin_cases i <;> simp [Fin.sum_univ_three, a])
      (by intro i; fin_cases i <;> simp [Fin.sum_univ_three, a])
    refine ⟨g, fun v => ?_⟩
    rw [hg]; ext i; fin_cases i <;> simp [mulVec, dotProduct, Fin.sum_univ_three]
  · obtain ⟨g, hg⟩ := make !![0, 0, t; 0, -1, 0; t, 0, 0]
      (by ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_three, s])
      (by simp [det_fin_three, s])
      (by intro i; fin_cases i <;> simp [Fin.sum_univ_three, a])
      (by intro i; fin_cases i <;> simp [Fin.sum_univ_three, a])
    refine ⟨g, fun v => ?_⟩
    rw [hg]; ext i; fin_cases i <;> simp [mulVec, dotProduct, Fin.sum_univ_three]
  · obtain ⟨g, hg⟩ := make !![0, t, 0; t, 0, 0; 0, 0, -1]
      (by ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_three, s])
      (by simp [det_fin_three, s])
      (by intro i; fin_cases i <;> simp [Fin.sum_univ_three, a])
      (by intro i; fin_cases i <;> simp [Fin.sum_univ_three, a])
    refine ⟨g, fun v => ?_⟩
    rw [hg]; ext i; fin_cases i <;> simp [mulVec, dotProduct, Fin.sum_univ_three]

/-- A rotation that exchanges two different points `v` and `w` and undoes itself on every point is a
half turn, and it leaves the midpoint of `v` and `w` in its place. -/
theorem half_turn {g : Rot} {v w : Space} (h : g • v = w) (ne : v ≠ w)
    (hg : ∀ u : Space, g • g • u = u) :
    g ≠ 1 ∧ g * g = 1 ∧ g • midpoint ℝ v w = midpoint ℝ v w ∧ g • v = w ∧ g • w = v := by
  have h' : g • w = v := by rw [← h, hg]
  refine ⟨?_, ?_, ?_, h, h'⟩
  · rintro rfl; exact ne (by rwa [one_smul] at h)
  · apply Subtype.ext; apply LinearEquiv.ext; exact hg
  · have := g.1.toLinearMap.toAffineMap.map_midpoint v w
    change g • midpoint ℝ v w = midpoint ℝ (g • v) (g • w) at this
    rw [this, h, h', midpoint_comm]

/-- For every edge, a half turn that leaves its midpoint (and the centre `0`) in place exchanges its
two ends. -/
theorem edge_turn {v w : Space} (hv : IsCorner v) (hw : IsCorner w) (h : ∃! i, v i ≠ w i) :
    ∃ g : Rot, g ≠ 1 ∧ g * g = 1 ∧ g • midpoint ℝ v w = midpoint ℝ v w ∧ g • v = w ∧ g • w = v := by
  obtain ⟨i, hi, hj⟩ := h
  have e : ∀ j, j ≠ i → w j = v j := fun j hji => by
    by_contra c; exact hji (hj j fun h => c h.symm)
  have o : w i = -v i := by
    rcases hv i with a | a <;> rcases hw i with b | b <;> simp_all
  have ne : v ≠ w := fun h => hi (congrFun h i)
  have sq : ∀ j, v j * v j = 1 := fun j => by rcases hv j with a | a <;> rw [a] <;> norm_num
  have pm : ∀ j k, v j * v k = 1 ∨ v j * v k = -1 := fun j k => by
    rcases hv j with a | a <;> rcases hv k with b | b <;> rw [a, b] <;> norm_num
  have q : ∀ j k (x : ℝ), v j * v k * (v j * v k * x) = x := fun j k x => by
    linear_combination x * v k * v k * sq j + x * sq k
  fin_cases i
  · obtain ⟨g, hg⟩ := (turns (pm 1 2)).1
    refine ⟨g, half_turn ?_ ne fun u => ?_⟩
    · rw [hg]; ext j; fin_cases j
      · simpa using o.symm
      · simp only [Fin.mk_one, cons_val_one, cons_val_zero]
        rw [e 1 (by decide)]; linear_combination v 1 * sq 2
      · simp only [Fin.reduceFinMk, cons_val]
        rw [e 2 (by decide)]; linear_combination v 2 * sq 1
    · rw [hg, hg]; ext j; fin_cases j <;> simp [q]
  · obtain ⟨g, hg⟩ := (turns (pm 0 2)).2.1
    refine ⟨g, half_turn ?_ ne fun u => ?_⟩
    · rw [hg]; ext j; fin_cases j
      · simp only [Fin.zero_eta, cons_val_zero]
        rw [e 0 (by decide)]; linear_combination v 0 * sq 2
      · simpa using o.symm
      · simp only [Fin.reduceFinMk, cons_val]
        rw [e 2 (by decide)]; linear_combination v 2 * sq 0
    · rw [hg, hg]; ext j; fin_cases j <;> simp [q]
  · obtain ⟨g, hg⟩ := (turns (pm 0 1)).2.2
    refine ⟨g, half_turn ?_ ne fun u => ?_⟩
    · rw [hg]; ext j; fin_cases j
      · simp only [Fin.zero_eta, cons_val_zero]
        rw [e 0 (by decide)]; linear_combination v 0 * sq 1
      · simp only [Fin.mk_one, cons_val_one, cons_val_zero]
        rw [e 1 (by decide)]; linear_combination v 1 * sq 0
      · simpa using o.symm
    · rw [hg, hg]; ext j; fin_cases j <;> simp [q]

/-- For every long diagonal there is a half turn that exchanges its two ends. -/
theorem diagonal_turn {v : Space} (hv : IsCorner v) :
    ∃ g : Rot, g ≠ 1 ∧ g * g = 1 ∧ g • v = -v ∧ g • (-v) = v := by
  have sq : ∀ j, v j * v j = 1 := fun j => by rcases hv j with a | a <;> rw [a] <;> norm_num
  have pm : -(v 0 * v 1) = 1 ∨ -(v 0 * v 1) = -1 := by
    rcases hv 0 with a | a <;> rcases hv 1 with b | b <;> rw [a, b] <;> norm_num
  have ne : v ≠ -v := fun h => by
    have := congrFun h 0
    have := sq 0
    simp only [Pi.neg_apply] at *
    nlinarith
  obtain ⟨g, hg⟩ := (turns pm).2.2
  have := half_turn (g := g) (v := v) (w := -v) (by
    rw [hg]; ext j; fin_cases j
    · simp only [Fin.zero_eta, cons_val_zero, Pi.neg_apply]; linear_combination -v 0 * sq 1
    · simp only [Fin.mk_one, cons_val_one, cons_val_zero, Pi.neg_apply]
      linear_combination -v 1 * sq 0
    · simp) ne (fun u => by
    rw [hg, hg]; ext j; fin_cases j
    · simp only [Fin.zero_eta, cons_val_zero, cons_val_one]
      linear_combination u 0 * v 1 * v 1 * sq 0 + u 0 * sq 1
    · simp only [Fin.mk_one, cons_val_one, cons_val_zero]
      linear_combination u 1 * v 1 * v 1 * sq 0 + u 1 * sq 1
    · simp)
  exact ⟨g, this.1, this.2.1, this.2.2.2⟩

/-- Drill `dev.grp.actions.coset-action.every-transitive-action/rules-for-edges`. The cube has `24`
rotations. The following respect all of them: to send each edge to the opposite edge, which is its image
under `v ↦ -v` and another edge (option 0); to send each face to the line that joins its centre to the
centre of the opposite face (option 3); and to send each face to the centre of the cube (option 4), which
no rotation moves. No choice of one of the two ends of each edge (option 1) or of each long diagonal
(option 2) does. For every edge there is a half turn that leaves its midpoint in its place and exchanges
its two ends, and for every long diagonal a half turn that exchanges its two ends. -/
theorem rules_for_edges :
    Nat.card Rot = 24 ∧
    ((∃ f : Edges → Edges, (∀ e, (f e : Set Space) = -(e : Set Space) ∧ f e ≠ e) ∧
        Equivariant Rot f) ∧
      (¬ ∃ f : Edges → Space, (∀ e : Edges, f e ∈ (e : Set Space)) ∧ Equivariant Rot f) ∧
      (¬ ∃ f : Diagonals → Space, (∀ d : Diagonals, f d ∈ (d : Set Space)) ∧ Equivariant Rot f) ∧
      (∃ f : Faces → Set Space, (∀ F : Faces, ∀ c, IsCentre c → (F : Set Space) = face c →
        f F = lineThrough c (-c)) ∧ Equivariant Rot f) ∧
      Equivariant Rot (fun _ : Faces => (0 : Space))) ∧
    (∀ g : Rot, g • (0 : Space) = 0) ∧
    (∀ v w, IsCorner v → IsCorner w → (∃! i, v i ≠ w i) →
      ∃ g : Rot, g ≠ 1 ∧ g * g = 1 ∧ g • midpoint ℝ v w = midpoint ℝ v w ∧ g • v = w ∧ g • w = v) ∧
    (∀ v, IsCorner v → ∃ g : Rot, g ≠ 1 ∧ g * g = 1 ∧ g • v = -v ∧ g • (-v) = v) := by
  have negCorner : ∀ {v : Space}, IsCorner v → IsCorner (-v) := fun {v} h i => by
    rcases h i with a | a <;> simp [a]
  have pair_neg : ∀ v w : Space, -({v, w} : Set Space) = {-v, -w} := fun v w => by
    rw [← Set.image_neg_eq_neg, Set.image_pair]
  -- nothing can be chosen from a pair whose two members some rotation exchanges
  have none : ∀ (S : SubMulAction Rot (Set Space)) (v w : Space) (h : ({v, w} : Set Space) ∈ S)
      (g : Rot), v ≠ w → g • v = w → g • w = v →
      ¬ ∃ f : S → Space, (∀ e : S, f e ∈ (e : Set Space)) ∧ Equivariant Rot f := by
    rintro S v w h g ne h1 h2 ⟨f, hf, eq⟩
    have fix : g • (⟨{v, w}, h⟩ : S) = ⟨{v, w}, h⟩ := by
      apply Subtype.ext
      change g • ({v, w} : Set Space) = {v, w}
      rw [← Set.image_smul, Set.image_pair, h1, h2, Set.pair_comm]
    have k := eq g ⟨{v, w}, h⟩
    rw [fix] at k
    have m : f ⟨{v, w}, h⟩ = v ∨ f ⟨{v, w}, h⟩ = w := hf ⟨{v, w}, h⟩
    rcases m with m | m <;> rw [m] at k
    · exact ne (k.trans h1)
    · exact ne (k.trans h2).symm
  have c1 : IsCorner ![1, 1, 1] := by intro i; fin_cases i <;> simp
  have c2 : IsCorner ![-1, 1, 1] := by intro i; fin_cases i <;> simp
  have c12 : ∃! i, (![1, 1, 1] : Space) i ≠ (![-1, 1, 1] : Space) i := by
    refine ⟨0, by norm_num, fun j hj => ?_⟩
    fin_cases j <;> simp at hj ⊢
  refine ⟨card_rot, ⟨⟨fun e => ⟨-(e : Set Space), ?_⟩, fun e => ⟨rfl, fun h => ?_⟩, fun g e => ?_⟩,
    ?_, ?_, ?_, fun g _ => (smul_zero g).symm⟩, fun g => smul_zero g,
    fun v w hv hw h => edge_turn hv hw h, fun v hv => diagonal_turn hv⟩
  · obtain ⟨v, w, hv, hw, h, e⟩ := e.2
    refine ⟨-v, -w, negCorner hv, negCorner hw, ?_, by rw [e, pair_neg]⟩
    simpa [neg_inj] using h
  · obtain ⟨v, w, hv, hw, ⟨i, hi, hj⟩, e'⟩ := e.2
    have h := congrArg Subtype.val h
    simp only at h
    rw [e', pair_neg] at h
    have mem : -v ∈ ({v, w} : Set Space) := h ▸ Set.mem_insert _ _
    have nz : ∀ j, v j ≠ -v j := fun j => by rcases hv j with a | a <;> rw [a] <;> norm_num
    rcases mem with m | m
    · exact nz 0 (congrFun m 0).symm
    · have all : ∀ j, j = i := fun j => hj j (by
        change v j ≠ w j
        rw [← show -v = w from m]; exact nz j)
      exact absurd ((all 0).trans (all 1).symm) (by decide)
  · exact Subtype.ext (Set.smul_set_neg g (e : Set Space)).symm
  · obtain ⟨g, -, -, -, h1, h2⟩ := edge_turn c1 c2 c12
    exact none Edges _ _ ⟨_, _, c1, c2, c12, rfl⟩ g
      (fun h => by have := congrFun h 0; norm_num at this) h1 h2
  · obtain ⟨g, -, -, h1, h2⟩ := diagonal_turn c1
    exact none Diagonals _ _ ⟨_, c1, rfl⟩ g
      (fun h => by have := congrFun h 0; norm_num at this) h1 h2
  · choose c hc hF using fun F : Faces => F.2
    refine ⟨fun F => lineThrough (c F) (-c F), fun F d hd h => ?_, fun g F => ?_⟩
    · change lineThrough (c F) (-c F) = _
      rw [face_inj (hc F) hd ((hF F).symm.trans h)]
    · have : c (g • F) = g • c F := by
        refine face_inj (hc _) (centre_smul g (hc F)) ?_
        rw [← hF, ← face_smul, ← hF]; rfl
      simp only [this]
      ext u
      rw [Set.mem_smul_set_iff_inv_smul_mem]
      refine exists_congr fun t => ?_
      rw [inv_smul_eq_iff, smul_add, smul_comm g t (-c F - c F), smul_sub g, smul_neg']

end Cube

/-! ### Points and cosets -/

/-- Drill `dev.grp.actions.coset-action.every-transitive-action/same-point`. Let `S₃` act on any set `X`,
and let `e` and `(1 3)` be all the elements that leave `x` in its place. Then `(1 3 2)` carries `x` to
the same point as `(1 2)` (option 3), and `(1 3)`, `(2 3)`, `(1 2 3)` do not. The elements that carry `x`
there are `(1 2)` and `(1 2)(1 3) = (1 3 2)`, whatever `X` is, so option 4 is wrong. Transitivity is not
needed; a transitive action with such a point is that on `1, 2, 3`, with `x = 2`. The products in the
notes are `(1 2)(2 3) = (1 2 3)`, which does not leave `x` in its place, and `(1 3)(1 2) = (1 2 3)`. -/
theorem same_point :
    (∀ (X : Type*) [MulAction S3 X] (x : X), (∀ g : S3, g • x = x ↔ g = 1 ∨ g = s13) →
      (c[0, 2, 1] : S3) • x = s12 • x ∧
      (s13 • x ≠ s12 • x ∧ s23 • x ≠ s12 • x ∧ (c[0, 1, 2] : S3) • x ≠ s12 • x) ∧
      (∀ g : S3, g • x = s12 • x ↔ g = s12 ∨ g = c[0, 2, 1]) ∧
      s13 • x = x ∧ (s12 * s23) • x ≠ x) ∧
    (s12 * s13 = c[0, 2, 1] ∧ s12 * s23 = c[0, 1, 2] ∧ s13 * s12 = c[0, 1, 2]) ∧
    (MulAction.IsPretransitive S3 (Fin 3) ∧
      ∀ g : S3, g • (1 : Fin 3) = 1 ↔ g = 1 ∨ g = s13) := by
  refine ⟨fun X _ x h => ?_, by decide, inferInstance, by decide⟩
  have key : ∀ g : S3, g • x = s12 • x ↔ g = s12 ∨ g = c[0, 2, 1] := by
    intro g
    rw [← inv_smul_eq_iff, smul_smul, h]
    revert g; decide
  refine ⟨(key _).2 (by decide), ⟨?_, ?_, ?_⟩, key, (h _).2 (by decide), ?_⟩
  · rw [Ne, key]; decide
  · rw [Ne, key]; decide
  · rw [Ne, key]; decide
  · rw [Ne, h]; decide

/-! ### Count a stabiliser -/

section Columns

open Matrix

variable {F : Type*} [Field F]

/-- The invertible `2 × 2` matrices that leave the column `v` as it is. -/
abbrev KeepColumn (v : Fin 2 → F) := {A : GL (Fin 2) F // A.1 *ᵥ v = v}

/-- The invertible `2 × 2` matrices that carry the line of the multiples of `v` to itself. -/
abbrev KeepLine (v : Fin 2 → F) :=
  {A : GL (Fin 2) F // (Submodule.span F {v}).map A.1.mulVecLin = Submodule.span F {v}}

/-- Any column other than `0` can be carried to any other. -/
theorem carry_column {v w : Fin 2 → F} (hv : v ≠ 0) (hw : w ≠ 0) :
    ∃ A : GL (Fin 2) F, A.1 *ᵥ v = w := by
  have first : ∀ u : Fin 2 → F, u ≠ 0 → ∃ A : GL (Fin 2) F, A.1 *ᵥ ![1, 0] = u := by
    intro u hu
    by_cases h : u 0 = 0
    · have h1 : u 1 ≠ 0 := fun h1 => hu (by ext i; fin_cases i <;> simp [h, h1])
      refine ⟨GeneralLinearGroup.mkOfDetNeZero !![u 0, 1; u 1, 0] (by simp [det_fin_two, h1]), ?_⟩
      ext i; fin_cases i <;> simp [GeneralLinearGroup.mkOfDetNeZero, mulVec, dotProduct]
    · refine ⟨GeneralLinearGroup.mkOfDetNeZero !![u 0, 0; u 1, 1] (by simp [det_fin_two, h]), ?_⟩
      ext i; fin_cases i <;> simp [GeneralLinearGroup.mkOfDetNeZero, mulVec, dotProduct]
  obtain ⟨A, hA⟩ := first v hv
  obtain ⟨B, hB⟩ := first w hw
  refine ⟨B * A⁻¹, ?_⟩
  rw [← hA, mulVec_mulVec, ← Units.val_mul, inv_mul_cancel_right, hB]

/-- The invertible matrices are shared out equally among the columns to which `v` can go. -/
theorem column_count [Fintype F] {v : Fin 2 → F} (hv : v ≠ 0) :
    Nat.card (GL (Fin 2) F) = (Fintype.card F ^ 2 - 1) * Nat.card (KeepColumn v) := by
  classical
  have hne : ∀ A : GL (Fin 2) F, A.1 *ᵥ v ≠ 0 := by
    intro A h
    apply hv
    have : (A⁻¹).1 *ᵥ (A.1 *ᵥ v) = 0 := by rw [h, mulVec_zero]
    rwa [mulVec_mulVec, ← Units.val_mul, inv_mul_cancel, Units.val_one, one_mulVec] at this
  choose T hT using fun w : {w : Fin 2 → F // w ≠ 0} => carry_column hv w.2
  let e : GL (Fin 2) F ≃ {w : Fin 2 → F // w ≠ 0} × KeepColumn v :=
    { toFun := fun A => (⟨A.1 *ᵥ v, hne A⟩, ⟨(T ⟨A.1 *ᵥ v, hne A⟩)⁻¹ * A, by
        have h := congrArg (fun w => (T ⟨A.1 *ᵥ v, hne A⟩)⁻¹.1 *ᵥ w) (hT ⟨A.1 *ᵥ v, hne A⟩)
        simp only [mulVec_mulVec, ← Units.val_mul, inv_mul_cancel, Units.val_one,
          one_mulVec] at h
        exact h.symm⟩)
      invFun := fun p => T p.1 * p.2.1
      left_inv := fun A => by simp
      right_inv := by
        rintro ⟨w, B, hB⟩
        have h : (T w * B).1 *ᵥ v = w.1 := by rw [Units.val_mul, ← mulVec_mulVec, hB, hT]
        have h' : (⟨(T w * B).1 *ᵥ v, hne _⟩ : {w : Fin 2 → F // w ≠ 0}) = w := Subtype.ext h
        ext1
        · exact h'
        · apply Subtype.ext
          change (T ⟨(T w * B).1 *ᵥ v, hne _⟩)⁻¹ * (T w * B) = B
          rw [h', inv_mul_cancel_left] }
  rw [Nat.card_congr e, Nat.card_prod, Nat.card_eq_fintype_card (α := {w : Fin 2 → F // w ≠ 0}),
    Fintype.card_subtype_compl, Fintype.card_subtype_eq, Fintype.card_fun, Fintype.card_fin]

/-- `A` carries the line of `v` to itself exactly when it multiplies `v` by a number other than `0`. -/
theorem keepLine_iff {v : Fin 2 → F} (hv : v ≠ 0) (A : GL (Fin 2) F) :
    (Submodule.span F {v}).map A.1.mulVecLin = Submodule.span F {v} ↔
      ∃ c : Fˣ, A.1 *ᵥ v = c.1 • v := by
  rw [Submodule.map_span, Set.image_singleton, mulVecLin_apply]
  constructor
  · intro h
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.1
      (h ▸ Submodule.mem_span_singleton_self (A.1 *ᵥ v))
    have hc0 : c ≠ 0 := by
      rintro rfl
      rw [← hc, zero_smul, Submodule.span_zero_singleton] at h
      exact hv (Submodule.span_singleton_eq_bot.1 h.symm)
    exact ⟨Units.mk0 c hc0, hc.symm⟩
  · rintro ⟨c, hc⟩
    rw [hc]
    exact Submodule.span_singleton_smul_eq c.isUnit v

/-- Each of the numbers other than `0` is the multiplier of `v` for equally many matrices. -/
theorem multiplier_count {v : Fin 2 → F} (c : Fˣ) :
    Nat.card {A : GL (Fin 2) F // A.1 *ᵥ v = c.1 • v} = Nat.card (KeepColumn v) := by
  let z : Fˣ → GL (Fin 2) F := Units.map (scalar (Fin 2)).toMonoidHom
  have hz : ∀ (c : Fˣ) (w : Fin 2 → F), (z c).1 *ᵥ w = c.1 • w := by
    intro c w; ext i; simp [z, mulVec_diagonal]
  refine Nat.card_congr ((Equiv.mulLeft (z c)⁻¹).subtypeEquiv fun A => ?_)
  simp only [Equiv.coe_mulLeft, Units.val_mul, ← mulVec_mulVec]
  rw [← map_inv, hz]
  constructor
  · intro h; rw [h, smul_smul]; simp
  · intro h; nth_rw 2 [← h]; rw [smul_smul]; simp

/-- The matrices that keep the line of `v` are `q - 1` times as many as those that keep `v`. -/
theorem line_count [Fintype F] {v : Fin 2 → F} (hv : v ≠ 0) :
    Nat.card (KeepLine v) = (Fintype.card F - 1) * Nat.card (KeepColumn v) := by
  classical
  let e : KeepLine v ≃ Σ c : Fˣ, {A : GL (Fin 2) F // A.1 *ᵥ v = c.1 • v} :=
    { toFun := fun A => ⟨((keepLine_iff hv A.1).1 A.2).choose, A.1,
        ((keepLine_iff hv A.1).1 A.2).choose_spec⟩
      invFun := fun p => ⟨p.2.1, (keepLine_iff hv _).2 ⟨p.1, p.2.2⟩⟩
      left_inv := fun A => rfl
      right_inv := by
        rintro ⟨c, A, hA⟩
        have h := (keepLine_iff hv A).2 ⟨c, hA⟩
        have hc : ((keepLine_iff hv A).1 h).choose = c := by
          apply Units.ext
          have := ((keepLine_iff hv A).1 h).choose_spec.symm.trans hA
          exact smul_left_injective F hv this
        exact Sigma.subtype_ext hc rfl }
  rw [Nat.card_congr e, Nat.card_sigma, Finset.sum_congr rfl fun c _ => multiplier_count c]
  simp [Fintype.card_units]

/-- The general count, for the field with `q` elements. -/
theorem counts [Fintype F] {v : Fin 2 → F} (hv : v ≠ 0) :
    let q := Fintype.card F
    Nat.card (GL (Fin 2) F) = (q ^ 2 - 1) * (q ^ 2 - q) ∧
    Nat.card {w : Fin 2 → F // w ≠ 0} = q ^ 2 - 1 ∧
    Nat.card (Projectivization F (Fin 2 → F)) = q + 1 ∧
    Nat.card (KeepColumn v) = q ^ 2 - q ∧
    Nat.card (KeepLine v) = (q - 1) * Nat.card (KeepColumn v) := by
  classical
  intro q
  have hq : 1 < q := Fintype.one_lt_card
  have hG : Nat.card (GL (Fin 2) F) = (q ^ 2 - 1) * (q ^ 2 - q) := by
    rw [Matrix.card_GL_field, Fin.prod_univ_two]; simp [q]
  refine ⟨hG, ?_, Projectivization.card_of_finrank_two F _ (by simp) |>.trans (by simp [q]), ?_,
    line_count hv⟩
  · rw [Nat.card_eq_fintype_card, Fintype.card_subtype_compl, Fintype.card_subtype_eq,
      Fintype.card_fun, Fintype.card_fin]
  · have h := column_count hv
    rw [hG] at h
    have : 0 < q ^ 2 - 1 := by have : 1 < q ^ 2 := by nlinarith
                               omega
    exact (Nat.eq_of_mul_eq_mul_left this h).symm

end Columns

local instance : Fact (Nat.Prime 5) := ⟨by decide⟩

open Matrix in
/-- Drill `dev.grp.actions.coset-action.every-transitive-action/columns-and-lines`. For every column
`v ≠ 0` over the field with `p` elements the numbers of invertible matrices that leave `v` as it is, and
that carry the line of `v` to itself, are `6` and `12` for `p = 3`, and `20` and `80` for `p = 5`. The
numbers in the text are right: `48` and `480` matrices, `8` and `24` columns, `4` and `6` lines, and
`48/8`, `48/4`, `480/24`, `480/6`. Over every field any column other than `0` can be carried to any other,
a matrix carries the line of `v` to itself exactly when it multiplies `v` by a number other than `0`, and
each of these numbers occurs for equally many matrices. So for a field with `q` elements the second
count is `q - 1` times the first. -/
theorem columns_and_lines :
    ((∀ v : Fin 2 → ZMod 3, v ≠ 0 → Nat.card (KeepColumn v) = 6 ∧ Nat.card (KeepLine v) = 12) ∧
      ∀ v : Fin 2 → ZMod 5, v ≠ 0 →
        Nat.card (KeepColumn v) = 20 ∧ Nat.card (KeepLine v) = 80) ∧
    (Nat.card (GL (Fin 2) (ZMod 3)) = 48 ∧ Nat.card (GL (Fin 2) (ZMod 5)) = 480 ∧
      Nat.card {w : Fin 2 → ZMod 3 // w ≠ 0} = 8 ∧ Nat.card {w : Fin 2 → ZMod 5 // w ≠ 0} = 24 ∧
      Nat.card (Projectivization (ZMod 3) (Fin 2 → ZMod 3)) = 4 ∧
      Nat.card (Projectivization (ZMod 5) (Fin 2 → ZMod 5)) = 6 ∧
      48 / 8 = 6 ∧ 48 / 4 = 12 ∧ 480 / 24 = 20 ∧ 480 / 6 = 80) ∧
    (∀ (F : Type*) [Field F] (v : Fin 2 → F), v ≠ 0 →
      (∀ w, w ≠ 0 → ∃ A : GL (Fin 2) F, A.1 *ᵥ v = w) ∧
      (∀ A : GL (Fin 2) F, (Submodule.span F {v}).map A.1.mulVecLin = Submodule.span F {v} ↔
        ∃ c : Fˣ, A.1 *ᵥ v = c.1 • v) ∧
      (∀ c : Fˣ, Nat.card {A : GL (Fin 2) F // A.1 *ᵥ v = c.1 • v} = Nat.card (KeepColumn v)) ∧
      ∀ [Fintype F], Nat.card (KeepLine v) = (Fintype.card F - 1) * Nat.card (KeepColumn v)) := by
  have three := fun (v : Fin 2 → ZMod 3) hv => counts (v := v) hv
  have five := fun (v : Fin 2 → ZMod 5) hv => counts (v := v) hv
  simp only [ZMod.card] at three five
  have n3 : (![1, 0] : Fin 2 → ZMod 3) ≠ 0 := by decide
  have n5 : (![1, 0] : Fin 2 → ZMod 5) ≠ 0 := by decide
  refine ⟨⟨fun v hv => ?_, fun v hv => ?_⟩,
    ⟨(three _ n3).1, (five _ n5).1, (three _ n3).2.1, (five _ n5).2.1, (three _ n3).2.2.1,
      (five _ n5).2.2.1, by decide⟩, fun F _ v hv => ⟨fun w hw => carry_column hv hw,
      keepLine_iff hv, multiplier_count, line_count hv⟩⟩
  · obtain ⟨-, -, -, h, h'⟩ := three v hv
    rw [h', h]; decide
  · obtain ⟨-, -, -, h, h'⟩ := five v hv
    rw [h', h]; decide

end Arche.Drills.Items.EveryTransitive
