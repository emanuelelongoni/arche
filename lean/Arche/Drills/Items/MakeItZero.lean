import Mathlib.Algebra.Polynomial.Eval.SMul
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Projection
import Mathlib.LinearAlgebra.Projectivization.Cardinality
import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.Tactic

set_option autoImplicit false

namespace Arche.Drills.Items.MakeItZero

/-!
Certificates for the drills of `library/drills/dev.lin.spaces.quotient.make-it-zero.yaml`.

Space is `ℝ × ℝ × ℝ`, with the point `(x, y, z)`. The quotient `V/W` is Mathlib's `V ⧸ W`, and a space
is "a copy" of another if there is a bijective linear map between them (`≃ₗ`).
-/

open Module Polynomial

/-! ### The same, or not? -/

/-- The line of all multiples of `(1, 1, 1)` in space. -/
def diagonal : Submodule ℝ (ℝ × ℝ × ℝ) := Submodule.span ℝ {(1, 1, 1)}

/-- A vector lies on the diagonal exactly when it is a multiple of `(1, 1, 1)`, and exactly when its
three coordinates are equal. -/
theorem mem_diagonal (x y z : ℝ) :
    ((x, y, z) ∈ diagonal ↔ ∃ r : ℝ, (x, y, z) = r • ((1, 1, 1) : ℝ × ℝ × ℝ)) ∧
    ((x, y, z) ∈ diagonal ↔ x = y ∧ y = z) := by
  have h : (x, y, z) ∈ diagonal ↔ ∃ r : ℝ, (x, y, z) = r • ((1, 1, 1) : ℝ × ℝ × ℝ) := by
    simp only [diagonal, Submodule.mem_span_singleton, eq_comm]
  refine ⟨h, h.trans ⟨?_, ?_⟩⟩
  · rintro ⟨r, hr⟩
    simp only [Prod.smul_mk, smul_eq_mul, mul_one, Prod.mk.injEq] at hr
    exact ⟨hr.1.trans hr.2.1.symm, hr.2.1.trans hr.2.2.symm⟩
  · rintro ⟨rfl, rfl⟩
    exact ⟨x, by simp⟩

/-- Two points of space count as one if their difference is a multiple of `(1, 1, 1)`. -/
def SamePoint (p q : ℝ × ℝ × ℝ) : Prop := ∃ r : ℝ, p - q = r • ((1, 1, 1) : ℝ × ℝ × ℝ)

/-- Two points count as one exactly when their cosets are equal. -/
theorem samePoint_iff (p q : ℝ × ℝ × ℝ) :
    SamePoint p q ↔ diagonal.mkQ p = diagonal.mkQ q := by
  rw [Submodule.mkQ_apply, Submodule.mkQ_apply, Submodule.Quotient.eq]
  exact (mem_diagonal _ _ _).1.symm

/-- Drill `dev.lin.spaces.quotient.make-it-zero/along-the-diagonal`. Of the five points the first, the
second and the fourth count as one with `(1, 2, 4)`, and the third and the fifth do not. The second part
gives the five differences, and the third part says that the third point is a multiple of `(1, 2, 4)`.
The last part says that to count as one is to have the same coset. -/
theorem along_the_diagonal :
    (SamePoint (0, 1, 3) (1, 2, 4) ∧ SamePoint (3, 4, 6) (1, 2, 4) ∧
      ¬ SamePoint (2, 4, 8) (1, 2, 4) ∧ SamePoint (-3, -2, 0) (1, 2, 4) ∧
      ¬ SamePoint (4, 2, 1) (1, 2, 4)) ∧
    (((0, 1, 3) - (1, 2, 4) : ℝ × ℝ × ℝ) = (-1, -1, -1) ∧
      ((3, 4, 6) - (1, 2, 4) : ℝ × ℝ × ℝ) = (2, 2, 2) ∧
      ((2, 4, 8) - (1, 2, 4) : ℝ × ℝ × ℝ) = (1, 2, 4) ∧
      ((-3, -2, 0) - (1, 2, 4) : ℝ × ℝ × ℝ) = (-4, -4, -4) ∧
      ((4, 2, 1) - (1, 2, 4) : ℝ × ℝ × ℝ) = (3, 0, -3)) ∧
    ((2, 4, 8) : ℝ × ℝ × ℝ) = (2 : ℝ) • ((1, 2, 4) : ℝ × ℝ × ℝ) ∧
    (∀ p q : ℝ × ℝ × ℝ, SamePoint p q ↔ diagonal.mkQ p = diagonal.mkQ q) := by
  have h : ∀ x y z x' y' z' : ℝ,
      SamePoint (x, y, z) (x', y', z') ↔ x - x' = y - y' ∧ y - y' = z - z' := fun x y z x' y' z' =>
    (mem_diagonal (x - x') (y - y') (z - z')).1.symm.trans (mem_diagonal _ _ _).2
  refine ⟨?_, ?_, ?_, samePoint_iff⟩
  · simp only [h]; norm_num
  · norm_num
  · norm_num

/-- Two real numbers count as one if their difference is a whole number. -/
def SameNumber (x y : ℝ) : Prop := ∃ n : ℤ, y - x = n

/-- A rule respects this if its results count as one whenever the two numbers do. -/
def Respects (f : ℝ → ℝ) : Prop := ∀ x y, SameNumber x y → SameNumber (f x) (f y)

/-- Drill `dev.lin.spaces.quotient.make-it-zero/up-to-whole-numbers`. To double, to change the sign and
to add `1/3` respect the classes; to halve and to square do not. The other parts are the explanation: the
differences of the results for `x` and `x + n`, and the two examples, `0` and `1` for the halves, and
`1/4` and `5/4` for the squares, whose squares differ by `3/2`. -/
theorem up_to_whole_numbers :
    (Respects (fun x => 2 * x) ∧ Respects (fun x => -x) ∧ ¬ Respects (fun x => 1 / 2 * x) ∧
      ¬ Respects (fun x => x ^ 2) ∧ Respects (fun x => x + 1 / 3)) ∧
    (∀ x n : ℝ, 2 * (x + n) = 2 * x + 2 * n ∧ -(x + n) = -x - n ∧
      (x + n + 1 / 3) - (x + 1 / 3) = (x + n) - x ∧ 1 / 2 * (x + n) = 1 / 2 * x + 1 / 2 * n) ∧
    (SameNumber 0 1 ∧ ¬ SameNumber (1 / 2 * 0) (1 / 2 * 1)) ∧
    (SameNumber (1 / 4) (5 / 4) ∧ ¬ SameNumber ((1 / 4) ^ 2) ((5 / 4) ^ 2) ∧
      (1 / 4 : ℝ) ^ 2 = 1 / 16 ∧ (5 / 4 : ℝ) ^ 2 = 25 / 16 ∧ (25 / 16 - 1 / 16 : ℝ) = 3 / 2) := by
  have h1 : SameNumber 0 1 := ⟨1, by norm_num⟩
  have h2 : ¬ SameNumber (1 / 2 * 0) (1 / 2 * 1) := by
    rintro ⟨n, hn⟩
    have : (2 * n : ℝ) = 1 := by linarith
    have : 2 * n = 1 := by exact_mod_cast this
    omega
  have h3 : SameNumber (1 / 4) (5 / 4) := ⟨1, by norm_num⟩
  have h4 : ¬ SameNumber ((1 / 4) ^ 2) ((5 / 4) ^ 2) := by
    rintro ⟨n, hn⟩
    have : (2 * n : ℝ) = 3 := by linarith
    have : 2 * n = 3 := by exact_mod_cast this
    omega
  refine ⟨⟨?_, ?_, fun h => h2 (h _ _ h1), fun h => h4 (h _ _ h3), ?_⟩,
    fun x n => ⟨by ring, by ring, by ring, by ring⟩, ⟨h1, h2⟩, h3, h4, by norm_num⟩
  · rintro x y ⟨n, hn⟩; exact ⟨2 * n, by push_cast; linarith⟩
  · rintro x y ⟨n, hn⟩; exact ⟨-n, by push_cast; linarith⟩
  · rintro x y ⟨n, hn⟩; exact ⟨n, by linarith⟩

/-! ### Does it notice? -/

/-- The heights were read as `x`, `y`, `z`, and the true heights are `x + t`, `y + t`, `z + t` with a
number `t` that nobody knows. A number `f` that belongs to the true heights *can be calculated* if some
rule `g` finds it from the three readings, whatever `t` is. -/
def Calculable (f : ℝ → ℝ → ℝ → ℝ) : Prop :=
  ∃ g : ℝ → ℝ → ℝ → ℝ, ∀ x y z t, g x y z = f (x + t) (y + t) (z + t)

/-- A number can be calculated exactly when it does not change if all three heights grow by the same
number. -/
theorem calculable_iff (f : ℝ → ℝ → ℝ → ℝ) :
    Calculable f ↔ ∀ x y z t, f (x + t) (y + t) (z + t) = f x y z := by
  constructor
  · rintro ⟨g, hg⟩ x y z t
    rw [← hg, hg x y z 0]
    simp
  · intro h
    exact ⟨f, fun x y z t => (h x y z t).symm⟩

/-- Drill `dev.lin.spaces.quotient.make-it-zero/unknown-level`. `x - y`, `x + y - 2z` and `½(x + y) - z`
can be calculated, and `x + y + z` and the mean `⅓(x + y + z)` cannot. The second part says by how much
each of the five changes if `t` is added to all three heights, and the third what this is for `t = 1` in
the two wrong options. The last part: `ax + by + cz` can be calculated exactly when `a + b + c = 0`. -/
theorem unknown_level :
    (Calculable (fun x y _ => x - y) ∧ ¬ Calculable (fun x y z => x + y + z) ∧
      Calculable (fun x y z => x + y - 2 * z) ∧ ¬ Calculable (fun x y z => 1 / 3 * (x + y + z)) ∧
      Calculable (fun x y z => 1 / 2 * (x + y) - z)) ∧
    (∀ x y z t : ℝ, (x + t) - (y + t) = x - y ∧
      (x + t) + (y + t) + (z + t) = x + y + z + 3 * t ∧
      (x + t) + (y + t) - 2 * (z + t) = x + y - 2 * z + (t + t - 2 * t) ∧ t + t - 2 * t = 0 ∧
      1 / 3 * ((x + t) + (y + t) + (z + t)) = 1 / 3 * (x + y + z) + t ∧
      1 / 2 * ((x + t) + (y + t)) - (z + t) = 1 / 2 * (x + y) - z + (t - t)) ∧
    (∀ x y z : ℝ, (x + 1) + (y + 1) + (z + 1) = x + y + z + 3 ∧
      1 / 3 * ((x + 1) + (y + 1) + (z + 1)) = 1 / 3 * (x + y + z) + 1) ∧
    (∀ a b c : ℝ, Calculable (fun x y z => a * x + b * y + c * z) ↔ a + b + c = 0) := by
  refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩,
    fun x y z t => ⟨by ring, by ring, by ring, by ring, by ring, by ring⟩,
    fun x y z => ⟨by ring, by ring⟩, fun a b c => ?_⟩
  · rw [calculable_iff]; intro x y z t; ring
  · rw [calculable_iff]; intro h; have := h 0 0 0 1; norm_num at this
  · rw [calculable_iff]; intro x y z t; ring
  · rw [calculable_iff]; intro h; have := h 0 0 0 1; norm_num at this
  · rw [calculable_iff]; intro x y z t; ring
  · rw [calculable_iff]
    constructor
    · intro h; have := h 0 0 0 1; linarith
    · intro h x y z t; linear_combination t * h

/-- Drill `dev.lin.spaces.quotient.make-it-zero/zero-on-the-diagonal`. A linear map `T` from space to the
numbers with the three given values has `T(0, 0, 1) = -5` and `T(4, 5, 7) = -12`. Between them stand the
steps of the explanation. The last part says that there is exactly one such map. -/
theorem zero_on_the_diagonal :
    (∀ T : (ℝ × ℝ × ℝ) →ₗ[ℝ] ℝ, T (1, 1, 1) = 0 → T (1, 0, 0) = 2 → T (0, 1, 0) = 3 →
      (T (0, 0, 1) = -5 ∧ T (4, 5, 7) = -12) ∧
      0 = 2 + 3 + T (0, 0, 1) ∧ T (4, 5, 7) = T (0, 1, 3) ∧ T (0, 1, 3) = 3 - 15) ∧
    ((1, 1, 1) = ((1, 0, 0) + (0, 1, 0) + (0, 0, 1) : ℝ × ℝ × ℝ) ∧
      (4, 5, 7) - (4 : ℝ) • ((1, 1, 1) : ℝ × ℝ × ℝ) = (0, 1, 3)) ∧
    (∃! T : (ℝ × ℝ × ℝ) →ₗ[ℝ] ℝ, T (1, 1, 1) = 0 ∧ T (1, 0, 0) = 2 ∧ T (0, 1, 0) = 3) := by
  have key : ∀ T : (ℝ × ℝ × ℝ) →ₗ[ℝ] ℝ, T (1, 1, 1) = 0 → T (1, 0, 0) = 2 → T (0, 1, 0) = 3 →
      ∀ x y z : ℝ, T (x, y, z) = 2 * x + 3 * y - 5 * z := by
    intro T h1 h2 h3 x y z
    have e : ((x, y, z) : ℝ × ℝ × ℝ) =
        z • (1, 1, 1) + (x - z) • (1, 0, 0) + (y - z) • (0, 1, 0) := by
      simp
    rw [e, map_add, map_add, map_smul, map_smul, map_smul, h1, h2, h3]
    simp only [smul_eq_mul]
    ring
  refine ⟨fun T h1 h2 h3 => ?_, by norm_num, ?_⟩
  · simp only [key T h1 h2 h3]; norm_num
  · refine ⟨(2 : ℝ) • LinearMap.fst ℝ ℝ (ℝ × ℝ) +
      (3 : ℝ) • (LinearMap.fst ℝ ℝ ℝ ∘ₗ LinearMap.snd ℝ ℝ (ℝ × ℝ)) -
      (5 : ℝ) • (LinearMap.snd ℝ ℝ ℝ ∘ₗ LinearMap.snd ℝ ℝ (ℝ × ℝ)), by norm_num, ?_⟩
    rintro T ⟨h1, h2, h3⟩
    refine LinearMap.ext fun ⟨x, y, z⟩ => ?_
    rw [key T h1 h2 h3]
    simp

/-! ### What is it a copy of? -/

/-- The linear map that sends a polynomial `p` to the pair `(p(0), p(1))`. -/
noncomputable def twoValues : ℝ[X] →ₗ[ℝ] ℝ × ℝ :=
  (Polynomial.leval (0 : ℝ)).prod (Polynomial.leval (1 : ℝ))

/-- The subspace of the polynomials `p` with `p(0) = p(1) = 0`. -/
def zeroAtBoth : Submodule ℝ ℝ[X] where
  carrier := {p | p.eval 0 = 0 ∧ p.eval 1 = 0}
  zero_mem' := by simp
  add_mem' := by
    rintro p q ⟨h0, h1⟩ ⟨k0, k1⟩
    simp [h0, h1, k0, k1]
  smul_mem' := by
    rintro r p ⟨h0, h1⟩
    simp [h0, h1]

/-- If the quotient by a subspace `W` is a copy of `{0}`, then every vector lies in `W`. -/
theorem all_mem_of_quotient_zero {V : Type*} [AddCommGroup V] [Module ℝ V] (W : Submodule ℝ V)
    (h : Nonempty ((V ⧸ W) ≃ₗ[ℝ] PUnit.{1})) (v : V) : v ∈ W := by
  obtain ⟨f⟩ := h
  rw [← Submodule.Quotient.mk_eq_zero]
  exact f.injective (Subsingleton.elim _ _)

/-- Drill `dev.lin.spaces.quotient.make-it-zero/zero-at-two-places`. `P/W` is a copy of `ℝ²`, and not of
`{0}`, of `ℝ` or of `W`. The second part is the explanation: `p ↦ (p(0), p(1))` has the kernel `W`, sends
`a + (b - a)x` to `(a, b)`, so it is surjective, and two polynomials are in the same coset exactly when
they have the same values at `0` and `1`. The last part is the first note: for a subspace of any real
vector space, the quotient is a copy of `{0}` only if every vector lies in the subspace; and here `1`
does not lie in `W`. -/
theorem zero_at_two_places :
    (¬ Nonempty ((ℝ[X] ⧸ zeroAtBoth) ≃ₗ[ℝ] PUnit.{1}) ∧
      ¬ Nonempty ((ℝ[X] ⧸ zeroAtBoth) ≃ₗ[ℝ] ℝ) ∧
      Nonempty ((ℝ[X] ⧸ zeroAtBoth) ≃ₗ[ℝ] ℝ × ℝ) ∧
      ¬ Nonempty ((ℝ[X] ⧸ zeroAtBoth) ≃ₗ[ℝ] zeroAtBoth)) ∧
    ((∀ p : ℝ[X], twoValues p = (p.eval 0, p.eval 1)) ∧ LinearMap.ker twoValues = zeroAtBoth ∧
      (∀ a b : ℝ, twoValues (C a + C (b - a) * X) = (a, b)) ∧ Function.Surjective twoValues ∧
      (∀ p q : ℝ[X], zeroAtBoth.mkQ p = zeroAtBoth.mkQ q ↔
        p.eval 0 = q.eval 0 ∧ p.eval 1 = q.eval 1)) ∧
    ((∀ (V : Type*) [AddCommGroup V] [Module ℝ V] (W : Submodule ℝ V),
        Nonempty ((V ⧸ W) ≃ₗ[ℝ] PUnit.{1}) → ∀ v, v ∈ W) ∧
      (1 : ℝ[X]) ∉ zeroAtBoth) := by
  have hv : ∀ p : ℝ[X], twoValues p = (p.eval 0, p.eval 1) := fun p => rfl
  have hk : LinearMap.ker twoValues = zeroAtBoth := by
    ext p
    rw [LinearMap.mem_ker, hv, Prod.mk_eq_zero]
    rfl
  have hab : ∀ a b : ℝ, twoValues (C a + C (b - a) * X) = (a, b) := by
    intro a b; rw [hv]; simp
  have hs : Function.Surjective twoValues := fun ⟨a, b⟩ => ⟨_, hab a b⟩
  let e : (ℝ[X] ⧸ zeroAtBoth) ≃ₗ[ℝ] ℝ × ℝ :=
    (Submodule.quotEquivOfEq _ _ hk.symm).trans (twoValues.quotKerEquivOfSurjective hs)
  have h1 : (1 : ℝ[X]) ∉ zeroAtBoth := fun h => by
    have h0 : (1 : ℝ[X]).eval 0 = 0 := h.1
    simp at h0
  refine ⟨⟨?_, ?_, ⟨e⟩, ?_⟩, ⟨hv, hk, hab, hs, ?_⟩,
    fun V _ _ W h => all_mem_of_quotient_zero W h, h1⟩
  · exact fun h => h1 (all_mem_of_quotient_zero _ h 1)
  · rintro ⟨f⟩
    have := (e.symm.trans f).finrank_eq
    simp at this
  · rintro ⟨f⟩
    have : Module.Finite ℝ (ℝ[X] ⧸ zeroAtBoth) := Module.Finite.equiv e.symm
    have : Module.Finite ℝ zeroAtBoth := Module.Finite.equiv f
    exact Polynomial.not_finite (R := ℝ) (Module.Finite.of_submodule_quotient zeroAtBoth)
  · intro p q
    rw [Submodule.mkQ_apply, Submodule.mkQ_apply, Submodule.Quotient.eq, ← hk, LinearMap.sub_mem_ker_iff,
      hv, hv, Prod.mk.injEq]

/-- Drill `dev.lin.spaces.quotient.make-it-zero/count-classes`. For every linear map `T : V → Y` over a
field with three elements, with `9` vectors in the kernel, `243` in `V` and `81` in `Y`, the image has
`27` vectors, and for `54` vectors `b` of `Y` the equation `T(v) = b` has no solution. Each coset of the
kernel has `9` vectors, there are `27` cosets, and the image is a copy of the quotient. The last part
says that there is such a map. -/
theorem count_classes :
    (∀ (K V Y : Type*) [Field K] [AddCommGroup V] [Module K V] [AddCommGroup Y] [Module K Y]
      (T : V →ₗ[K] Y), Nat.card K = 3 → Nat.card (LinearMap.ker T) = 9 → Nat.card V = 243 →
        Nat.card Y = 81 →
      (Nat.card (LinearMap.range T) = 27 ∧ Nat.card {b : Y // ¬ ∃ v, T v = b} = 54) ∧
      (∀ v : V, Nat.card {u : V // (LinearMap.ker T).mkQ u = (LinearMap.ker T).mkQ v} = 9) ∧
      Nat.card (V ⧸ LinearMap.ker T) = 27 ∧
      Nonempty ((V ⧸ LinearMap.ker T) ≃ₗ[K] LinearMap.range T)) ∧
    (243 = 27 * 9 ∧ 81 - 27 = 54) ∧
    (∃ T : ((Fin 3 → ZMod 3) × (Fin 2 → ZMod 3)) →ₗ[ZMod 3] ((Fin 3 → ZMod 3) × ZMod 3),
      Nat.card (ZMod 3) = 3 ∧ Nat.card (LinearMap.ker T) = 9 ∧
      Nat.card ((Fin 3 → ZMod 3) × (Fin 2 → ZMod 3)) = 243 ∧
      Nat.card ((Fin 3 → ZMod 3) × ZMod 3) = 81) := by
  refine ⟨?_, by norm_num, ?_⟩
  · intro K V Y _ _ _ _ _ T _ hker hV hY
    have hQ : Nat.card (V ⧸ LinearMap.ker T) = 27 := by
      have := Submodule.card_eq_card_quotient_mul_card (LinearMap.ker T)
      rw [hker, hV] at this
      omega
    have hR : Nat.card (LinearMap.range T) = 27 := by
      rw [← hQ]; exact (Nat.card_congr T.quotKerEquivRange.toEquiv).symm
    have : Finite Y := Nat.finite_of_card_ne_zero (by omega)
    refine ⟨⟨hR, ?_⟩, fun v => ?_, hQ, ⟨T.quotKerEquivRange⟩⟩
    · have h := Set.ncard_add_ncard_compl (LinearMap.range T : Set Y)
      have h' : Nat.card {b : Y // ¬ ∃ v, T v = b} = ((LinearMap.range T : Set Y)ᶜ).ncard := rfl
      have h'' : Nat.card (LinearMap.range T) = (LinearMap.range T : Set Y).ncard := rfl
      omega
    · rw [← hker]
      refine Nat.card_congr ((Equiv.subRight v).subtypeEquiv fun u => ?_)
      rw [Submodule.mkQ_apply, Submodule.mkQ_apply, Submodule.Quotient.eq]
      rfl
  · refine ⟨LinearMap.inl _ _ _ ∘ₗ LinearMap.fst _ _ _, by simp, ?_, ?_, ?_⟩
    · rw [LinearMap.ker_comp_of_ker_eq_bot _ (LinearMap.ker_eq_bot.2 LinearMap.inl_injective),
        LinearMap.ker_fst,
        ← Nat.card_congr (LinearEquiv.ofInjective _ LinearMap.inr_injective).toEquiv]
      simp
    · simp
    · simp

/-! ### An equation for a line -/

/-- Drill `dev.lin.spaces.quotient.make-it-zero/line-in-space`. The line through `(1, 0, 2)` in the
direction `(1, 1, 1)` is the set of all solutions of `x - y = a` and `y - z = b` for `a = 1` and `b = -2`,
and for no other numbers. Everywhere on it `x - z = -1`. The last part says that `x - y` and `y - z` are
`0` for `(1, 1, 1)`, do not change along the direction, and add up to `x - z`. -/
theorem line_in_space :
    let line : Set (ℝ × ℝ × ℝ) := {p | ∃ t : ℝ, p = (1, 0, 2) + t • ((1, 1, 1) : ℝ × ℝ × ℝ)}
    (∀ a b : ℝ, line = {p | p.1 - p.2.1 = a ∧ p.2.1 - p.2.2 = b} ↔ a = 1 ∧ b = -2) ∧
    (∀ p ∈ line, p.1 - p.2.2 = -1) ∧
    ((1 - 1 : ℝ) = 0 ∧ (1 - 0 : ℝ) = 1 ∧ (0 - 2 : ℝ) = -2 ∧
      (∀ x y z t : ℝ, (x + t) - (y + t) = x - y ∧ (y + t) - (z + t) = y - z) ∧
      ∀ x y z : ℝ, x - z = (x - y) + (y - z)) := by
  intro line
  refine ⟨fun a b => ⟨fun h => ?_, ?_⟩, ?_, by norm_num, by norm_num, by norm_num,
    fun x y z t => ⟨by ring, by ring⟩, fun x y z => by ring⟩
  · have h0 : ((1, 0, 2) : ℝ × ℝ × ℝ) ∈ line := ⟨0, by simp⟩
    rw [h] at h0
    obtain ⟨h1, h2⟩ := h0
    norm_num at h1 h2
    exact ⟨h1.symm, h2.symm⟩
  · rintro ⟨rfl, rfl⟩
    ext ⟨x, y, z⟩
    constructor
    · rintro ⟨t, ht⟩
      simp only [Prod.smul_mk, smul_eq_mul, mul_one, Prod.mk_add_mk, Prod.mk.injEq] at ht
      obtain ⟨rfl, rfl, rfl⟩ := ht
      constructor <;> ring
    · rintro ⟨h1, h2⟩
      simp only at h1 h2
      refine ⟨y, ?_⟩
      simp only [Prod.smul_mk, smul_eq_mul, mul_one, Prod.mk_add_mk, Prod.mk.injEq]
      refine ⟨?_, ?_, ?_⟩ <;> linarith
  · rintro p ⟨t, rfl⟩
    simp only [Prod.smul_mk, smul_eq_mul, mul_one, Prod.mk_add_mk]
    ring

/-! ### How many copies inside? -/

/-- Drill `dev.lin.spaces.quotient.make-it-zero/nine-points`. Let `V` be any plane over any field with
three elements, and `W` a line through `0` in it. Then `V/W` has `3` vectors, and `W` has `3`
complements. The second part is the explanation: `V` has `9` vectors, `W` and each of its cosets `3`,
there are `4` lines through `0`, each with `2` vectors other than `0`, the complements are the lines other
than `W`, and each complement is a copy of `V/W`. The last part says that `W` itself is a copy of `V/W`
too, though it is not a complement. -/
theorem nine_points (K V : Type*) [Field K] [AddCommGroup V] [Module K V] (hK : Nat.card K = 3)
    (hV : finrank K V = 2) (W : Submodule K V) (hW : finrank K W = 1) :
    (Nat.card (V ⧸ W) = 3 ∧ Nat.card {C : Submodule K V // IsCompl W C} = 3) ∧
    (Nat.card V = 9 ∧ (∀ v : V, Nat.card {u : V // W.mkQ u = W.mkQ v} = 3) ∧
      Nat.card {L : Submodule K V // finrank K L = 1} = 4 ∧
      (∀ L : Submodule K V, finrank K L = 1 → Nat.card {v : L // v ≠ 0} = 2) ∧
      (∀ C : Submodule K V, IsCompl W C ↔ finrank K C = 1 ∧ C ≠ W) ∧
      (∀ C : Submodule K V, IsCompl W C → Nonempty ((V ⧸ W) ≃ₗ[K] C))) ∧
    (Nonempty ((V ⧸ W) ≃ₗ[K] W) ∧ ¬ IsCompl W W) := by
  have : Finite K := Nat.finite_of_card_ne_zero (by omega)
  have : Module.Finite K V := Module.finite_of_finrank_pos (by omega)
  have : Finite V := Module.finite_of_finite K
  have hcV : Nat.card V = 9 := by rw [Module.natCard_eq_pow_finrank (K := K), hK, hV]; norm_num
  have hcL : ∀ L : Submodule K V, finrank K L = 1 → Nat.card L = 3 := fun L hL => by
    rw [Module.natCard_eq_pow_finrank (K := K), hK, hL]; norm_num
  have hcQ : Nat.card (V ⧸ W) = 3 := by
    have := Submodule.card_eq_card_quotient_mul_card W
    rw [hcL W hW, hcV] at this
    omega
  have hQ : finrank K (V ⧸ W) = 1 := by
    have := W.finrank_quotient_add_finrank
    omega
  have hiff : ∀ C : Submodule K V, IsCompl W C ↔ finrank K C = 1 ∧ C ≠ W := by
    intro C
    constructor
    · intro h
      have h1 := Submodule.finrank_add_eq_of_isCompl h
      refine ⟨by omega, ?_⟩
      rintro rfl
      have : C = ⊥ := disjoint_self.1 h.disjoint
      rw [this, finrank_bot] at hW
      omega
    · rintro ⟨h1, h2⟩
      refine (Submodule.isCompl_iff_disjoint _ _ (by omega)).2 ?_
      exact (Submodule.isAtom_iff_finrank_eq_one.2 hW).disjoint_of_ne
        (Submodule.isAtom_iff_finrank_eq_one.2 h1) h2.symm
  have h4 : Nat.card {L : Submodule K V // finrank K L = 1} = 4 := by
    rw [← Nat.card_congr (Projectivization.equivSubmodule K V),
      Projectivization.card_of_finrank_two K V hV, hK]
  have hnot : ¬ IsCompl W W := fun h => ((hiff W).1 h).2 rfl
  refine ⟨⟨hcQ, ?_⟩, ⟨hcV, fun v => ?_, h4, fun L hL => ?_, hiff,
    fun C hC => ⟨W.quotientEquivOfIsCompl C hC⟩⟩, ⟨LinearEquiv.ofFinrankEq _ _ (by omega)⟩, hnot⟩
  · have e : {C : Submodule K V | IsCompl W C} =
        {L : Submodule K V | finrank K L = 1} \ {W} := by
      ext C; exact hiff C
    have h4' : {L : Submodule K V | finrank K L = 1}.ncard = 4 := h4
    change {C : Submodule K V | IsCompl W C}.ncard = 3
    rw [e, Set.ncard_sdiff_singleton_of_mem (show W ∈ {L : Submodule K V | finrank K L = 1} from hW),
      h4']
  · rw [← hcL W hW]
    refine Nat.card_congr ((Equiv.subRight v).subtypeEquiv fun u => ?_)
    rw [Submodule.mkQ_apply, Submodule.mkQ_apply, Submodule.Quotient.eq]
    rfl
  · have h := Set.ncard_add_ncard_compl ({0} : Set L)
    rw [Set.ncard_singleton, hcL L hL] at h
    have h' : Nat.card {v : L // v ≠ 0} = (({0} : Set L)ᶜ).ncard := rfl
    omega

end Arche.Drills.Items.MakeItZero
