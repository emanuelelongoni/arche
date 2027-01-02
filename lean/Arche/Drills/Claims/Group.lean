import Mathlib

/-! Certificates for the claims on the page of `grp.foundations.group`. -/

set_option autoImplicit false

namespace Arche.Drills.Claims.Group

/-! ### The three laws -/

/-- The three laws of the page, for a product `op` on `G` with the identity `e` and the inverse
`inv a` of each `a`: brackets do not matter, `ea = a = ae`, and `aa⁻¹ = e = a⁻¹a`. -/
def Laws {G : Type*} (op : G → G → G) (e : G) (inv : G → G) : Prop :=
  (∀ a b c, op (op a b) c = op a (op b c)) ∧ (∀ a, op e a = a ∧ op a e = a) ∧
    ∀ a, op a (inv a) = e ∧ op (inv a) a = e

/-! ### Rectangles and squares -/

/-- The four corners of a rectangle. The first entry says right (`true`) or left, the second says
head (`true`) or foot. -/
abbrev Corner := Bool × Bool

/-- The corner `c` of the rectangle with sides `2p` and `2q` and centre `0`, as a point of the
plane: `(±p, ±q)`. -/
def pt (p q : ℝ) (c : Corner) : ℝ × ℝ := (if c.1 then p else -p, if c.2 then q else -q)

/-- The square of the distance of two points of the plane. -/
def distSq (u v : ℝ × ℝ) : ℝ := (u.1 - v.1) ^ 2 + (u.2 - v.2) ^ 2

/-- The symmetries of the rectangle with sides `2p` and `2q`: the permutations of its corners that
keep all distances. The product `ab` means: first `b`, then `a`. -/
def sym (p q : ℝ) : Subgroup (Equiv.Perm Corner) where
  carrier := {σ | ∀ c d, distSq (pt p q (σ c)) (pt p q (σ d)) = distSq (pt p q c) (pt p q d)}
  one_mem' := fun _ _ => rfl
  mul_mem' := fun {a b} ha hb c d => (ha (b c) (b d)).trans (hb c d)
  inv_mem' := fun {a} ha c d => by simpa using (ha (a⁻¹ c) (a⁻¹ d)).symm

/-- Half a turn about the centre ("spin"). -/
def s : Equiv.Perm Corner := ⟨fun c => (!c.1, !c.2), fun c => (!c.1, !c.2), by decide, by decide⟩

/-- The flip that exchanges left and right and keeps the head at the head ("roll"). -/
def r : Equiv.Perm Corner := ⟨fun c => (!c.1, c.2), fun c => (!c.1, c.2), by decide, by decide⟩

/-- The flip that exchanges head and foot ("tip"). -/
def t : Equiv.Perm Corner := ⟨fun c => (c.1, !c.2), fun c => (c.1, !c.2), by decide, by decide⟩

/-- The flip of a square about a diagonal. -/
def y : Equiv.Perm Corner := ⟨fun c => (c.2, c.1), fun c => (c.2, c.1), by decide, by decide⟩

/-- The distance of two corners depends only on the coordinates in which they differ. -/
theorem distSq_pt (p q : ℝ) (c d : Corner) : distSq (pt p q c) (pt p q d) =
    (if c.1 = d.1 then 0 else 4 * p ^ 2) + (if c.2 = d.2 then 0 else 4 * q ^ 2) := by
  obtain ⟨a, b⟩ := c
  obtain ⟨a', b'⟩ := d
  cases a <;> cases b <;> cases a' <;> cases b' <;> simp [distSq, pt] <;> ring

/-- The symmetries of a rectangle that is not a square are `e, s, r, t`. -/
theorem mem_rect {p q : ℝ} (hp : 0 < p) (hq : 0 < q) (hpq : p ≠ q) (σ : Equiv.Perm Corner) :
    σ ∈ sym p q ↔ σ = 1 ∨ σ = s ∨ σ = r ∨ σ = t := by
  have h1 : 0 < p ^ 2 := by positivity
  have h2 : 0 < q ^ 2 := by positivity
  have h3 : p ^ 2 ≠ q ^ 2 := fun h => hpq ((sq_eq_sq₀ hp.le hq.le).mp h)
  have key : σ ∈ sym p q ↔
      ∀ c d, ((σ c).1 = (σ d).1 ↔ c.1 = d.1) ∧ ((σ c).2 = (σ d).2 ↔ c.2 = d.2) := by
    refine forall₂_congr fun c d => ?_
    rw [distSq_pt, distSq_pt]
    by_cases a1 : (σ c).1 = (σ d).1 <;> by_cases a2 : (σ c).2 = (σ d).2 <;>
      by_cases a3 : c.1 = d.1 <;> by_cases a4 : c.2 = d.2 <;>
      simp only [a1, a2, a3, a4, ite_true, ite_false, iff_true, iff_false, and_true, and_false,
        not_true] <;>
      (intro h; exact h3 (by linarith))
  rw [key]
  clear key
  revert σ
  decide

/-- The symmetries of a square, with `x = r` and `y`, are `e, x, yx, xyx, …, xyxyxyx`. -/
theorem mem_square {p : ℝ} (hp : 0 < p) (σ : Equiv.Perm Corner) :
    σ ∈ sym p p ↔ σ = 1 ∨ σ = r ∨ σ = y * r ∨ σ = r * y * r ∨ σ = y * r * y * r ∨
      σ = r * y * r * y * r ∨ σ = y * r * y * r * y * r ∨ σ = r * y * r * y * r * y * r := by
  have h1 : 0 < p ^ 2 := by positivity
  have key : σ ∈ sym p p ↔ ∀ c d,
      (if (σ c).1 = (σ d).1 then 0 else 1) + (if (σ c).2 = (σ d).2 then 0 else 1) =
        (if c.1 = d.1 then 0 else 1) + (if c.2 = d.2 then 0 else 1) := by
    refine forall₂_congr fun c d => ?_
    rw [distSq_pt, distSq_pt]
    by_cases a1 : (σ c).1 = (σ d).1 <;> by_cases a2 : (σ c).2 = (σ d).2 <;>
      by_cases a3 : c.1 = d.1 <;> by_cases a4 : c.2 = d.2 <;>
      simp only [a1, a2, a3, a4, ite_true, ite_false] <;> norm_num <;>
      first | done | exact hp.ne' | (intro h; linarith)
  rw [key]
  clear key
  revert σ
  decide

/-- `grp.foundations.group#mattress`: take a rectangle with the corners `(±p, ±q)`, not a square.
The half turn `s` and the flips `r` and `t` carry `(X, Y)` to `(-X, -Y)`, `(-X, Y)` and `(X, -Y)`.
The symmetries are `e, s, r, t`, and these are four. `ss = rr = tt = e` and `rs = t`. The powers of
a symmetry `x` are `e` and `x`, so they are at most two. For two different ones `x` and `y` among
`s, r, t` the moves `e, x, yx, xyx` are all four, and `yxyx = e`. -/
theorem mattress {p q : ℝ} (hp : 0 < p) (hq : 0 < q) (hpq : p ≠ q) :
    (∀ c, pt p q (s c) = (-(pt p q c).1, -(pt p q c).2) ∧
      pt p q (r c) = (-(pt p q c).1, (pt p q c).2) ∧
      pt p q (t c) = ((pt p q c).1, -(pt p q c).2)) ∧
    (sym p q : Set (Equiv.Perm Corner)) = {1, s, r, t} ∧ Nat.card (sym p q) = 4 ∧
    (s * s = 1 ∧ r * r = 1 ∧ t * t = 1 ∧ r * s = t) ∧
    (∀ x ∈ sym p q, (Set.range fun k : ℤ => x ^ k) = {1, x} ∧
      (Set.range fun k : ℤ => x ^ k).ncard ≤ 2) ∧
    (∀ x ∈ ({s, r, t} : Set (Equiv.Perm Corner)), ∀ y ∈ ({s, r, t} : Set (Equiv.Perm Corner)),
      x ≠ y → ({1, x, y * x, x * y * x} : Set (Equiv.Perm Corner)) = sym p q ∧
        y * x * y * x = 1) := by
  have S : (sym p q : Set (Equiv.Perm Corner)) = {1, s, r, t} := by
    ext σ
    simpa using mem_rect hp hq hpq σ
  refine ⟨?_, S, ?_, by decide, ?_, ?_⟩
  · rintro ⟨a, b⟩
    cases a <;> cases b <;> simp [pt, s, r, t]
  · have : ((({1, s, r, t} : Finset (Equiv.Perm Corner)) : Set (Equiv.Perm Corner))).ncard = 4 := by
      rw [Set.ncard_coe_finset]; decide
    rw [← SetLike.coe_sort_coe, Nat.card_coe_set_eq, S]
    simpa using this
  · intro x hx
    have h2 : x * x = 1 := by
      rcases (mem_rect hp hq hpq x).mp hx with rfl | rfl | rfl | rfl <;> decide
    have h : (Set.range fun k : ℤ => x ^ k) = {1, x} := by
      ext z
      constructor
      · rintro ⟨k, rfl⟩
        have h2' : x ^ (2 : ℤ) = 1 := by rw [zpow_two, h2]
        rcases Int.even_or_odd' k with ⟨m, rfl | rfl⟩
        · left; simp [zpow_mul, h2']
        · right; simp [zpow_add, zpow_mul, h2']
      · rintro (rfl | rfl)
        · exact ⟨0, by simp⟩
        · exact ⟨1, by simp⟩
    exact ⟨h, h ▸ (Set.ncard_insert_le 1 {x}).trans (by simp)⟩
  · rw [S]
    have fin : ∀ x ∈ ({s, r, t} : Finset (Equiv.Perm Corner)),
        ∀ y ∈ ({s, r, t} : Finset (Equiv.Perm Corner)), x ≠ y →
          ({1, x, y * x, x * y * x} : Finset (Equiv.Perm Corner)) = {1, s, r, t} ∧
            y * x * y * x = 1 := by decide
    intro x hx y hy hxy
    obtain ⟨h, h'⟩ := fin x (by simpa using hx) y (by simpa using hy) hxy
    exact ⟨by simpa using congrArg (fun F : Finset (Equiv.Perm Corner) =>
      (F : Set (Equiv.Perm Corner))) h, h'⟩

/-! ### The first table -/

/-- `grp.foundations.group#table`: the lines of the first table satisfy the three laws, with the
identity and the inverses that the table names. Modulo 12 one adds the remainders and drops twelves,
and the inverse of `a ≠ 0` is the remainder `12 - a`. All permutations of a set commute exactly when
it has no three different elements. For `n ≥ 2` there are two invertible matrices over the field `K`
that do not commute. -/
theorem table :
    Laws (fun a b : ℤ => a + b) 0 (fun a => -a) ∧
    Laws (fun a b : {x : ℝ // x ≠ 0} => ⟨a.1 * b.1, mul_ne_zero a.2 b.2⟩) ⟨1, one_ne_zero⟩
      (fun a => ⟨1 / a.1, one_div_ne_zero a.2⟩) ∧
    (Laws (fun a b : ZMod 12 => a + b) 0 (fun a => -a) ∧
      (∀ a b : ZMod 12, (a + b).val =
        if a.val + b.val < 12 then a.val + b.val else a.val + b.val - 12) ∧
      ∀ a : ZMod 12, a ≠ 0 → (-a).val = 12 - a.val) ∧
    (∀ X : Type*, Laws (fun a b : Equiv.Perm X => a * b) 1 (fun a => a⁻¹) ∧
      (∀ (a b : Equiv.Perm X) (x : X), (a * b) x = a (b x)) ∧
      ((∀ a b : Equiv.Perm X, a * b = b * a) ↔ ¬ ∃ x y z : X, x ≠ y ∧ y ≠ z ∧ x ≠ z)) ∧
    (∀ (K : Type*) [Field K] (n : ℕ),
      Laws (fun a b : {M : Matrix (Fin n) (Fin n) K // IsUnit M} => ⟨a.1 * b.1, a.2.mul b.2⟩)
        ⟨1, isUnit_one⟩ (fun a => ⟨a.1⁻¹, Matrix.isUnit_nonsing_inv_iff.mpr a.2⟩) ∧
      (2 ≤ n → ∃ M N : Matrix (Fin n) (Fin n) K, IsUnit M ∧ IsUnit N ∧ M * N ≠ N * M)) := by
  refine ⟨⟨add_assoc, by simp, by simp⟩, ⟨?_, ?_, ?_⟩, ⟨⟨add_assoc, by simp, by simp⟩,
    by decide, by decide⟩, fun X => ⟨⟨mul_assoc, by simp, by simp⟩, fun _ _ _ => rfl, ?_, ?_⟩,
    fun K _ n => ⟨⟨?_, ?_, ?_⟩, ?_⟩⟩
  · exact fun a b c => Subtype.ext (mul_assoc _ _ _)
  · exact fun a => ⟨Subtype.ext (one_mul _), Subtype.ext (mul_one _)⟩
  · exact fun a => ⟨Subtype.ext (mul_one_div_cancel a.2), Subtype.ext (one_div_mul_cancel a.2)⟩
  · classical
    rintro h ⟨x, y, z, hxy, hyz, hxz⟩
    have := congrArg (fun σ : Equiv.Perm X => σ z) (h (Equiv.swap x y) (Equiv.swap y z))
    simp only [Equiv.Perm.mul_apply, Equiv.swap_apply_right,
      Equiv.swap_apply_of_ne_of_ne hxz.symm hyz.symm] at this
    exact hxy this
  · intro h a b
    ext x
    have h3 : ∀ x y z : X, x = y ∨ y = z ∨ x = z := by
      intro x y z
      by_contra hc
      push Not at hc
      exact h ⟨x, y, z, hc⟩
    have ia := a.injective
    have ib := b.injective
    simp only [Equiv.Perm.mul_apply]
    have e1 := h3 x (a x) (b x)
    have e2 := h3 x (b x) (a (b x))
    have e3 := h3 x (a x) (b (a x))
    have := @ia x (b x)
    have := @ib x (a x)
    have := @ia x (a x)
    have := @ib x (b x)
    grind
  · exact fun a b c => Subtype.ext (mul_assoc _ _ _)
  · exact fun a => ⟨Subtype.ext (one_mul _), Subtype.ext (mul_one _)⟩
  · intro a
    have := (Matrix.isUnit_iff_isUnit_det _).mp a.2
    exact ⟨Subtype.ext (Matrix.mul_nonsing_inv _ this), Subtype.ext (Matrix.nonsing_inv_mul _ this)⟩
  · intro hn
    let i : Fin n := ⟨0, by omega⟩
    let j : Fin n := ⟨1, by omega⟩
    have hij : i ≠ j := by simp [i, j]
    refine ⟨Matrix.transvection i j 1, Matrix.transvection j i 1, ?_, ?_, fun h => ?_⟩
    · rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_transvection_of_ne _ _ hij]
      exact isUnit_one
    · rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_transvection_of_ne _ _ hij.symm]
      exact isUnit_one
    · have := congrFun (congrFun h i) i
      simp [Matrix.transvection, add_mul, mul_add, hij.symm] at this

/-! ### Calculating -/

/-- `grp.foundations.group#solve`: in a group exactly one `x` has `ax = b`, namely `a⁻¹b`, and
exactly one `y` has `ya = b`, namely `ba⁻¹`. -/
theorem solve {G : Type*} [Group G] (a b : G) :
    (∃! x : G, a * x = b) ∧ (∀ x : G, a * x = b ↔ x = a⁻¹ * b) ∧
    (∃! y : G, y * a = b) ∧ (∀ y : G, y * a = b ↔ y = b * a⁻¹) := by
  have h1 : ∀ x : G, a * x = b ↔ x = a⁻¹ * b := fun x => eq_inv_mul_iff_mul_eq.symm
  have h2 : ∀ y : G, y * a = b ↔ y = b * a⁻¹ := fun y => eq_mul_inv_iff_mul_eq.symm
  exact ⟨⟨a⁻¹ * b, (h1 _).mpr rfl, fun x => (h1 x).mp⟩, h1,
    ⟨b * a⁻¹, (h2 _).mpr rfl, fun y => (h2 y).mp⟩, h2⟩

/-- `grp.foundations.group#consequences`: one can cancel on the left; `xx = x` only for `x = e`;
`ab = e` gives `b = a⁻¹` and `ba = e`; and `(ab)⁻¹ = b⁻¹a⁻¹`. -/
theorem consequences {G : Type*} [Group G] :
    (∀ a x y : G, a * x = a * y → x = y) ∧ (∀ x : G, x * x = x → x = 1) ∧
    (∀ a b : G, a * b = 1 → b = a⁻¹ ∧ b * a = 1) ∧ ∀ a b : G, (a * b)⁻¹ = b⁻¹ * a⁻¹ :=
  ⟨fun _ _ _ => mul_left_cancel, fun _ => mul_eq_left.mp,
    fun _ _ h => ⟨(inv_eq_of_mul_eq_one_right h).symm, mul_eq_one_comm.mp h⟩, mul_inv_rev⟩

/-! ### Leaving out laws -/

/-- The set `{e, a, b}` of the second table. -/
inductive Three | e | a | b
  deriving DecidableEq

/-- The product on `{e, a, b}` in which `e` does nothing and all other products are `e`. -/
def Three.op : Three → Three → Three
  | .e, z => z
  | z, .e => z
  | _, _ => .e

/-- `grp.foundations.group#missing`: the product on `{e, a, b}` with `e` as identity and
`aa = ab = ba = bb = e` has `(aa)b = b` and `a(ab) = a`, which are different. In the integers
`2x = 3` has no solution and `0x = 0y` always. On a set with two elements the product `xy = y` is
associative, each element is a left identity, each `x` has for each left identity `u` a `y` with
`xy = u`, and `xz = yz` always, also for different `x` and `y`. -/
theorem missing :
    ((∀ z, Three.op .e z = z ∧ Three.op z .e = z) ∧
      Three.op .a .a = .e ∧ Three.op .a .b = .e ∧ Three.op .b .a = .e ∧ Three.op .b .b = .e ∧
      Three.op (Three.op .a .a) .b = .b ∧ Three.op .a (Three.op .a .b) = .a ∧
      Three.a ≠ Three.b) ∧
    ((¬ ∃ x : ℤ, 2 * x = 3) ∧ ∀ x y : ℤ, 0 * x = 0 * y) ∧
    (∀ (X : Type*) (op : X → X → X), Nat.card X = 2 → (∀ x y, op x y = y) →
      (∀ x y z, op (op x y) z = op x (op y z)) ∧ (∀ u x, op u x = x) ∧
      (∀ u, (∀ x, op u x = x) → ∀ x, ∃ y, op x y = u) ∧ (∀ x y z, op x z = op y z) ∧
      ∃ x y, x ≠ y ∧ ∀ z, op x z = op y z) := by
  refine ⟨⟨fun z => by cases z <;> exact ⟨rfl, rfl⟩, rfl, rfl, rfl, rfl, rfl, rfl, by decide⟩,
    ⟨by rintro ⟨x, hx⟩; omega, by simp⟩, fun X op h2 h => ?_⟩
  obtain ⟨x, y, hxy, -⟩ := Nat.card_eq_two_iff.mp h2
  exact ⟨by simp [h], h, fun u _ x => ⟨u, h x u⟩, by simp [h], x, y, hxy, by simp [h]⟩

/-! ### Symmetries -/

/-- `grp.foundations.group#symmetries`: a non-empty set `S` of permutations of `X` that contains
with any two their composite and with each its inverse contains the identity, and with composition
as product, the identity as `e` and the inverse permutations it satisfies the three laws. For every
group `G` the map that sends `a` to `x ↦ ax` is an injective homomorphism to the permutations of
`G`. -/
theorem symmetries :
    (∀ (X : Type*) (S : Set (Equiv.Perm X)), S.Nonempty →
      ∀ (hmul : ∀ a ∈ S, ∀ b ∈ S, b.trans a ∈ S) (hinv : ∀ a ∈ S, a.symm ∈ S),
      ∃ h1 : Equiv.refl X ∈ S,
        Laws (fun a b : S => (⟨b.1.trans a.1, hmul a.1 a.2 b.1 b.2⟩ : S)) ⟨Equiv.refl X, h1⟩
          (fun a => ⟨a.1.symm, hinv a.1 a.2⟩)) ∧
    (∀ (G : Type*) [Group G], ∃ φ : G →* Equiv.Perm G,
      (∀ a x : G, φ a x = a * x) ∧ Function.Injective φ) := by
  constructor
  · rintro X S ⟨a, ha⟩ hmul hinv
    refine ⟨by simpa using hmul a ha _ (hinv a ha), fun _ _ _ => rfl, fun _ => ⟨rfl, rfl⟩,
      fun a => ⟨Subtype.ext ?_, Subtype.ext ?_⟩⟩ <;> simp
  · intro G _
    refine ⟨MulAction.toPermHom G G, fun _ _ => rfl, fun a b h => ?_⟩
    simpa using congrArg (fun σ : Equiv.Perm G => σ 1) h

/-- `grp.foundations.group#square-bed`: take the square with the corners `(±p, ±p)`. It has eight
symmetries, and none has more than four different powers. Let `x = r` be the flip
`(X, Y) ↦ (-X, Y)` about a line through the midpoints of opposite sides, and `y` the flip
`(X, Y) ↦ (Y, X)` about a diagonal. Then `yx` is the quarter turn `(X, Y) ↦ (Y, -X)`, and
`e, x, yx, xyx, yxyx, xyxyx, yxyxyx, xyxyxyx` are all eight. -/
theorem square_bed {p : ℝ} (hp : 0 < p) :
    Nat.card (sym p p) = 8 ∧
    (∀ g ∈ sym p p, (Set.range fun k : ℤ => g ^ k).ncard ≤ 4) ∧
    (∀ c, pt p p (r c) = (-(pt p p c).1, (pt p p c).2) ∧
      pt p p (y c) = ((pt p p c).2, (pt p p c).1) ∧
      pt p p ((y * r) c) = ((pt p p c).2, -(pt p p c).1)) ∧
    (sym p p : Set (Equiv.Perm Corner)) = {1, r, y * r, r * y * r, y * r * y * r,
      r * y * r * y * r, y * r * y * r * y * r, r * y * r * y * r * y * r} := by
  have S : (sym p p : Set (Equiv.Perm Corner)) = {1, r, y * r, r * y * r, y * r * y * r,
      r * y * r * y * r, y * r * y * r * y * r, r * y * r * y * r * y * r} := by
    ext σ
    simpa using mem_square hp σ
  refine ⟨?_, ?_, ?_, S⟩
  · have : ((({1, r, y * r, r * y * r, y * r * y * r, r * y * r * y * r, y * r * y * r * y * r,
        r * y * r * y * r * y * r} : Finset (Equiv.Perm Corner)) :
          Set (Equiv.Perm Corner))).ncard = 8 := by
      rw [Set.ncard_coe_finset]; decide
    rw [← SetLike.coe_sort_coe, Nat.card_coe_set_eq, S]
    simpa using this
  · intro g hg
    have h4 : g ^ 4 = 1 := by
      rcases (mem_square hp g).mp hg with h | h | h | h | h | h | h | h <;> subst h <;> decide
    have : (Set.range fun k : ℤ => g ^ k) = (Subgroup.zpowers g : Set (Equiv.Perm Corner)) := rfl
    rw [this, ← Nat.card_coe_set_eq, SetLike.coe_sort_coe, Nat.card_zpowers]
    exact Nat.le_of_dvd (by norm_num) (orderOf_dvd_of_pow_eq_one h4)
  · rintro ⟨a, b⟩
    cases a <;> cases b <;> simp [pt, r, y]

/-- `grp.foundations.group#divide`: a non-empty set with an associative product in which all
equations `ax = b` and `ya = b` have solutions is a group: there are an identity and inverses with
which the three laws hold. -/
theorem divide {G : Type*} [Nonempty G] (op : G → G → G)
    (assoc : ∀ a b c, op (op a b) c = op a (op b c))
    (right : ∀ a b, ∃ x, op a x = b) (left : ∀ a b, ∃ y, op y a = b) :
    ∃ (e : G) (inv : G → G), Laws op e inv := by
  obtain ⟨a⟩ := ‹Nonempty G›
  obtain ⟨e, he⟩ := left a a
  have el : ∀ b, op e b = b := by
    intro b
    obtain ⟨x, rfl⟩ := right a b
    rw [← assoc, he]
  choose inv hinv using fun b => left b e
  have hr : ∀ b, op b (inv b) = e := by
    intro b
    calc op b (inv b) = op (op (inv (inv b)) (inv b)) (op b (inv b)) := by rw [hinv, el]
      _ = op (inv (inv b)) (op (op (inv b) b) (inv b)) := by simp only [assoc]
      _ = e := by rw [hinv, el, hinv]
  exact ⟨e, inv, assoc, fun b => ⟨el b, by rw [← hinv b, ← assoc, hr, el]⟩,
    fun b => ⟨hr b, hinv b⟩⟩

/-- `grp.foundations.group#neighbours`: the positive integers contain the sum of any two of them
and not `0`. The symmetries of a rectangle that is not a square and the residues modulo 4 under
addition are groups with four elements, and there is no isomorphism between them. -/
theorem neighbours :
    ((∀ a b : ℤ, 0 < a → 0 < b → 0 < a + b) ∧ ¬ (0 : ℤ) < 0) ∧
    ∀ p q : ℝ, 0 < p → 0 < q → p ≠ q →
      Nat.card (sym p q) = 4 ∧ Nat.card (Multiplicative (ZMod 4)) = 4 ∧
      IsEmpty (sym p q ≃* Multiplicative (ZMod 4)) := by
  refine ⟨⟨fun a b => add_pos, lt_irrefl 0⟩, fun p q hp hq hpq =>
    ⟨(mattress hp hq hpq).2.2.1, by simp, ⟨fun f => ?_⟩⟩⟩
  have h2 : ∀ x : sym p q, x * x = 1 := by
    rintro ⟨x, hx⟩
    apply Subtype.ext
    change x * x = 1
    rcases (mem_rect hp hq hpq x).mp hx with rfl | rfl | rfl | rfl <;> decide
  have h : ∀ z : Multiplicative (ZMod 4), z * z = 1 := by
    intro z
    obtain ⟨x, rfl⟩ := f.surjective z
    rw [← map_mul, h2, map_one]
  exact absurd (h (Multiplicative.ofAdd 1)) (by decide)

end Arche.Drills.Claims.Group
