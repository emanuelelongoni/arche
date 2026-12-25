import Mathlib.GroupTheory.Perm.Sign
import Mathlib.LinearAlgebra.Multilinear.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Tactic

/-! Exchanging arguments of multilinear maps, and three computations with areas and signs. -/

namespace Arche.Lessons.First.L2Volume.Basics
open Function Equiv

section Exchange
variable {R V N : Type*} [CommRing R] [AddCommGroup V] [Module R V] [AddCommGroup N] [Module R N]
  {k : ℕ}

/-- `f` vanishes whenever two neighbouring arguments are equal. -/
def ZeroAtNeighbours (f : MultilinearMap (RingHom.id R) (fun _ : Fin k => V) N) : Prop :=
  ∀ (v : Fin k → V) (i j : Fin k), j.val = i.val + 1 → v i = v j → f v = 0

/-- `f` vanishes whenever any two arguments are equal. -/
def Alternating (f : MultilinearMap (RingHom.id R) (fun _ : Fin k => V) N) : Prop :=
  ∀ (v : Fin k → V) (i j : Fin k), i ≠ j → v i = v j → f v = 0

/-- The expansion of steps 1 and 3, at two places where equal arguments give zero. -/
lemma expand (f : MultilinearMap (RingHom.id R) (fun _ : Fin k => V) N) {i j : Fin k} (hij : i ≠ j)
    (hz : ∀ v : Fin k → V, v i = v j → f v = 0) (v : Fin k → V) :
    f (v ∘ swap i j) = -f v := by
  let g (a b : V) : N := f (update (update v i a) j b)
  have equal (a : V) : g a a = 0 := hz _ (by simp [hij])
  have right (a b c : V) : g a (b + c) = g a b + g a c := f.map_update_add _ _ _ _
  have left (a b c : V) : g (a + b) c = g a c + g b c := by
    simp only [g, update_comm hij]
    exact f.map_update_add _ _ _ _
  have four : 0 = g (v i) (v j) + g (v j) (v i) := by
    calc 0 = g (v i + v j) (v i + v j) := (equal _).symm
      _ = (g (v i) (v i) + g (v j) (v i)) + (g (v i) (v j) + g (v j) (v j)) := by
        rw [right, left, left]
      _ = _ := by rw [equal, equal]; abel
  have same : g (v i) (v j) = f v := by simp [g]
  have exchanged : g (v j) (v i) = f (v ∘ swap i j) := by
    refine congrArg f (funext fun x => ?_)
    by_cases hj : x = j
    · subst hj; simp
    · by_cases hi : x = i
      · subst hi; simp [hij]
      · simp [hi, hj, swap_apply_of_ne_of_ne]
  rw [same, exchanged] at four
  exact (neg_eq_of_add_eq_zero_right four.symm).symm

/-- Step 1. -/
lemma neighbours (f : MultilinearMap (RingHom.id R) (fun _ : Fin k => V) N) (h : ZeroAtNeighbours f)
    (v : Fin k → V) (i j : Fin k) (hij : j.val = i.val + 1) : f (v ∘ swap i j) = -f v :=
  expand f (by rintro rfl; omega) (fun w => h w i j hij) v

/-- Step 2: move the right one of two equal arguments to the left, `d` times. -/
lemma together (f : MultilinearMap (RingHom.id R) (fun _ : Fin k => V) N) (h : ZeroAtNeighbours f) (d : ℕ) :
    ∀ (v : Fin k → V) (i j : Fin k), j.val = i.val + 1 + d → v i = v j → f v = 0 := by
  induction d with
  | zero => exact fun v i j hij => h v i j hij
  | succ d ih =>
    intro v i j hij he
    let l : Fin k := ⟨i.val + 1 + d, by omega⟩
    have hil : i ≠ l := by intro e; have := congrArg Fin.val e; simp only [l] at this; omega
    have hne : i ≠ j := by rintro rfl; omega
    have moved : f (v ∘ swap l j) = 0 := by
      apply ih _ i l rfl
      simp [swap_apply_of_ne_of_ne hil hne, he]
    rw [neighbours f h v l j (by simp only [l]; omega)] at moved
    exact neg_eq_zero.mp moved

/-- Step 4: one more exchange on the right multiplies the value by `-1`. -/
lemma count (f : MultilinearMap (RingHom.id R) (fun _ : Fin k => V) N)
    (h : ∀ (v : Fin k → V) (i j : Fin k), i ≠ j → f (v ∘ swap i j) = -f v)
    (σ : Perm (Fin k)) (v : Fin k → V) :
    f (fun i => v (σ i)) = ((Perm.sign σ : ℤˣ) : ℤ) • f v := by
  induction σ using Perm.swap_induction_on' with
  | one => simp
  | mul_swap τ x y hxy ih =>
    have next : f (fun i => v ((τ * swap x y) i)) = -f (fun i => v (τ i)) :=
      h (fun i => v (τ i)) x y hxy
    rw [next, ih, Perm.sign_mul, Perm.sign_swap hxy]
    simp

/-- lin.volume.exchange.proof: parts (a), (b) and (c), for values in any module. -/
theorem exchange (f : MultilinearMap (RingHom.id R) (fun _ : Fin k => V) N) :
    (ZeroAtNeighbours f → Alternating f) ∧
    (Alternating f → ∀ (σ : Perm (Fin k)) (v : Fin k → V),
      f (fun i => v (σ i)) = ((Perm.sign σ : ℤˣ) : ℤ) • f v) ∧
    ((∀ (v : Fin k → V) (i j : Fin k), i ≠ j → f (v ∘ swap i j) = -f v) →
      (∀ x : N, x + x = 0 → x = 0) → Alternating f) := by
  refine ⟨fun h v i j hij he => ?_, fun h => ?_, fun h two v i j hij he => ?_⟩
  · rcases lt_or_gt_of_ne hij with hlt | hlt
    · exact together f h (j.val - i.val - 1) v i j (by have : i.val < j.val := hlt; omega) he
    · exact together f h (i.val - j.val - 1) v j i (by have : j.val < i.val := hlt; omega) he.symm
  · -- Step 3, and then the count.
    have any (v : Fin k → V) (i j : Fin k) (hij : i ≠ j) : f (v ∘ swap i j) = -f v :=
      expand f hij (fun w => h w i j hij) v
    exact count f any
  · -- Step 5.
    have unchanged : v ∘ swap i j = v := by
      funext x
      by_cases hi : x = i
      · subst hi; simp [he]
      · by_cases hj : x = j
        · subst hj; simp [he]
        · simp [swap_apply_of_ne_of_ne hi hj]
    have hx := h v i j hij
    rw [unchanged] at hx
    exact two _ (eq_neg_iff_add_eq_zero.mp hx)

end Exchange

/-- lin.volume.false-exchange.witness: multiplication in the field with two elements, the place
where the argument breaks, the refutation of the claim, and the two statements that are true. -/
theorem false_exchange.{u, v} :
    (∃ f : ZMod 2 →ₗ[ZMod 2] ZMod 2 →ₗ[ZMod 2] ZMod 2,
      (∀ x y, f x y = x * y) ∧ (∀ x y, f x y = -f y x) ∧ f 1 1 = 1 ∧ f 1 1 ≠ 0) ∧
    ((-1 : ZMod 2) = 1 ∧ (2 : ZMod 2) = 0) ∧
    (¬ ∀ (K V : Type) [Field K] [AddCommGroup V] [Module K V] (f : V →ₗ[K] V →ₗ[K] K),
      (∀ v w, f v w = -f w v) → ∀ v, f v v = 0) ∧
    (∀ (K : Type u) (V : Type v) [Field K] [AddCommGroup V] [Module K V] (f : V →ₗ[K] V →ₗ[K] K),
      ((∀ v w, f v w = -f w v) → ∀ v, 2 * f v v = 0) ∧
      ((2 : K) ≠ 0 → (∀ v w, f v w = -f w v) → ∀ v, f v v = 0) ∧
      ((∀ v, f v v = 0) → ∀ v w, f v w = -f w v)) := by
  have sign : ∀ x y : ZMod 2, x * y = -(y * x) := by decide
  have twice (K : Type u) (V : Type v) [Field K] [AddCommGroup V] [Module K V] (f : V →ₗ[K] V →ₗ[K] K)
      (h : ∀ v w, f v w = -f w v) (v : V) : 2 * f v v = 0 := by
    linear_combination h v v
  refine ⟨⟨LinearMap.mul (ZMod 2) (ZMod 2), fun _ _ => rfl, sign, by decide, by decide⟩,
    by decide, fun claim => ?_, fun K V _ _ _ f => ⟨twice K V f, fun two h v => ?_, fun h v w => ?_⟩⟩
  · exact absurd (claim (ZMod 2) (ZMod 2) (LinearMap.mul (ZMod 2) (ZMod 2)) sign 1) (by decide)
  · exact (mul_eq_zero.mp (twice K V f h v)).resolve_left two
  · have := h (v + w)
    simp only [map_add, LinearMap.add_apply, h] at this
    linear_combination this

section Areas
open MeasureTheory

/-- The number `v₁w₂ - v₂w₁`. -/
def signed (v w : Fin 2 → ℝ) : ℝ := v 0 * w 1 - v 1 * w 0

/-- The number `A(v,w)` of the atom. -/
def A (v w : Fin 2 → ℝ) : ℝ := |signed v w|

/-- `A(v,w)` is the Lebesgue measure of the parallelogram with the sides `v` and `w`. -/
lemma area (v w : Fin 2 → ℝ) :
    volume (parallelepiped ℝ ![v, w]) = ENNReal.ofReal (A v w) := by
  have h := Measure.addHaar_parallelepiped (Pi.basisFun ℝ (Fin 2)) ![v, w]
  rw [Module.Basis.addHaar_def, Module.Basis.parallelepiped_basisFun,
    addHaarMeasure_eq_volume_pi] at h
  rw [h, Pi.basisFun_det_apply, Matrix.det_fin_two]
  simp [A, signed]

/-- `v₁w₂ - v₂w₁` is linear in `w` and in `v`. -/
lemma signed_linear :
    (∀ v, IsLinearMap ℝ (signed v)) ∧ ∀ w, IsLinearMap ℝ (fun v => signed v w) := by
  refine ⟨fun v => ⟨fun x y => ?_, fun c x => ?_⟩, fun w => ⟨fun x y => ?_, fun c x => ?_⟩⟩ <;>
    simp [signed] <;> ring

/-- The number at `av + tu`: its sign is that of `t`, up to the sign for `u`. -/
lemma signed_side (v u : Fin 2 → ℝ) (a t : ℝ) : signed v (a • v + t • u) = t * signed v u := by
  simp [signed]; ring

/-- lin.volume.false-unsigned.witness: the three vectors, the refutation, and what is true.
A point `av + tu` lies on the side of `u` of the line `ℝv` if `t > 0`, and on the other if `t < 0`. -/
theorem false_unsigned :
    (∀ v w : Fin 2 → ℝ, volume (parallelepiped ℝ ![v, w]) = ENNReal.ofReal (A v w)) ∧
    (A ![1, 0] ![0, 1] = 1 ∧ A ![1, 0] ![0, -1] = 1 ∧
      (![0, 1] + ![0, -1] : Fin 2 → ℝ) = 0 ∧ A ![1, 0] (![0, 1] + ![0, -1]) = 0) ∧
    (¬ ∀ v w w' : Fin 2 → ℝ, A v (w + w') = A v w + A v w') ∧
    (∀ (v u : Fin 2 → ℝ) (a a' t t' : ℝ), 0 ≤ t → 0 ≤ t' →
      A v ((a • v + t • u) + (a' • v + t' • u)) = A v (a • v + t • u) + A v (a' • v + t' • u)) ∧
    (∀ (v u : Fin 2 → ℝ) (a a' t t' : ℝ), 0 ≤ t → t' ≤ 0 →
      A v ((a • v + t • u) + (a' • v + t' • u)) =
        |A v (a • v + t • u) - A v (a' • v + t' • u)|) ∧
    (∀ v w : Fin 2 → ℝ, v ≠ 0 → (signed v w = 0 ↔ ∃ a : ℝ, w = a • v)) ∧
    (∀ (v u : Fin 2 → ℝ) (a t : ℝ), signed v (a • v + t • u) = t * signed v u) ∧
    (∀ v, IsLinearMap ℝ (signed v)) ∧ ∀ w, IsLinearMap ℝ (fun v => signed v w) := by
  have one : A ![1, 0] ![0, 1] = 1 := by simp [A, signed]
  have one' : A ![1, 0] ![0, -1] = 1 := by simp [A, signed]
  have cancel : (![0, 1] + ![0, -1] : Fin 2 → ℝ) = 0 := by ext i; fin_cases i <;> simp
  have zero : A ![1, 0] (![0, 1] + ![0, -1]) = 0 := by rw [cancel]; simp [A, signed]
  refine ⟨area, ⟨one, one', cancel, zero⟩, fun claim => ?_, ?_, ?_, ?_, signed_side,
    signed_linear⟩
  · have := claim ![1, 0] ![0, 1] ![0, -1]
    rw [zero, one, one'] at this
    norm_num at this
  · intro v u a a' t t' ht ht'
    unfold A
    rw [(signed_linear.1 v).map_add]
    simp only [signed_side]
    rw [← add_mul, abs_mul, abs_mul, abs_mul, abs_of_nonneg ht, abs_of_nonneg ht',
      abs_of_nonneg (add_nonneg ht ht'), add_mul]
  · intro v u a a' t t' ht ht'
    unfold A
    rw [(signed_linear.1 v).map_add]
    simp only [signed_side]
    rw [← add_mul, abs_mul, abs_mul, abs_mul, abs_of_nonneg ht, abs_of_nonpos ht', ← sub_mul,
      abs_mul, abs_abs, sub_neg_eq_add]
  · intro v w hv
    constructor
    · intro h
      have h' : v 0 * w 1 - v 1 * w 0 = 0 := h
      by_cases h0 : v 0 = 0
      · have h1 : v 1 ≠ 0 := fun h1 => hv (by ext i; fin_cases i <;> simp [h0, h1])
        refine ⟨w 1 / v 1, ?_⟩
        have hw : w 0 = 0 := by simpa [h0, h1] using h'
        ext i; fin_cases i <;> simp [h0, h1, hw]
      · refine ⟨w 0 / v 0, ?_⟩
        ext i; fin_cases i
        · simp [h0]
        · simp only [Fin.mk_one, Pi.smul_apply, smul_eq_mul]
          field_simp
          linear_combination h'
    · rintro ⟨a, rfl⟩
      simp [signed]; ring

/-- The parallelogram with the sides `(3,0)` and `(0,5/3)` is a rectangle. -/
lemma rectangle : parallelepiped ℝ ![![3, 0], ![0, 5 / 3]] =
    (Set.Icc ![0, 0] ![3, 5 / 3] : Set (Fin 2 → ℝ)) := by
  ext x
  simp only [mem_parallelepiped_iff, Set.mem_Icc, Pi.le_def, Fin.forall_fin_two, Fin.sum_univ_two]
  constructor
  · rintro ⟨t, ⟨⟨h0, h1⟩, h2, h3⟩, rfl⟩
    simp at h0 h1 h2 h3 ⊢
    refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith
  · rintro ⟨⟨h0, h1⟩, h2, h3⟩
    simp at h0 h1 h2 h3
    refine ⟨![x 0 / 3, x 1 * (3 / 5)], ⟨⟨?_, ?_⟩, ?_, ?_⟩, ?_⟩
    · simp; linarith
    · simp; linarith
    · simp; linarith
    · simp; linarith
    · ext i; fin_cases i
      · simp
      · simp; ring

/-- lin.volume.eg-parallelogram: both slides, the rectangle, its area, and the other order. -/
theorem parallelogram (v w w' v' : Fin 2 → ℝ) (hv : v = ![3, 1]) (hw : w = ![1, 2])
    (hw' : w' = w - (1 / 3 : ℝ) • v) (hv' : v' = v - (3 / 5 : ℝ) • w') :
    w' = ![0, 5 / 3] ∧ v' = ![3, 0] ∧
    volume (parallelepiped ℝ ![v, w]) = volume (parallelepiped ℝ ![v, w']) ∧
    volume (parallelepiped ℝ ![v, w']) = volume (parallelepiped ℝ ![v', w']) ∧
    parallelepiped ℝ ![v', w'] = Set.Icc ![0, 0] ![3, 5 / 3] ∧
    volume (Set.Icc ![0, 0] ![3, 5 / 3] : Set (Fin 2 → ℝ)) = ENNReal.ofReal (3 * (5 / 3)) ∧
    volume (parallelepiped ℝ ![v, w]) = ENNReal.ofReal 5 ∧
    signed v w = 3 * 2 - 1 * 1 ∧ signed v w = 5 ∧
    signed w v = 1 * 1 - 2 * 3 ∧ signed w v = -5 ∧
    parallelepiped ℝ ![w, v] = parallelepiped ℝ ![v, w] := by
  have first : w' = ![0, 5 / 3] := by
    rw [hw', hv, hw]; ext i; fin_cases i <;> norm_num
  have second : v' = ![3, 0] := by
    rw [hv', first, hv]; ext i; fin_cases i <;> norm_num
  -- A slide of either side does not change the number, hence not the area.
  have slide₁ : volume (parallelepiped ℝ ![v, w]) = volume (parallelepiped ℝ ![v, w']) := by
    have : signed v w' = signed v w := by rw [hw']; simp [signed]; ring
    rw [area, area, A, A, this]
  have slide₂ : volume (parallelepiped ℝ ![v, w']) = volume (parallelepiped ℝ ![v', w']) := by
    have : signed v' w' = signed v w' := by rw [hv']; simp [signed]; ring
    rw [area, area, A, A, this]
  have rect : parallelepiped ℝ ![v', w'] = Set.Icc ![0, 0] ![3, 5 / 3] := by
    rw [first, second, rectangle]
  have product : volume (Set.Icc ![0, 0] ![3, 5 / 3] : Set (Fin 2 → ℝ)) =
      ENNReal.ofReal (3 * (5 / 3)) := by
    rw [Real.volume_Icc_pi, Fin.prod_univ_two, ← ENNReal.ofReal_mul (by simp)]
    simp
  refine ⟨first, second, slide₁, slide₂, rect, product, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [slide₁, slide₂, rect, product]; norm_num
  · simp [signed, hv, hw]
  · norm_num [signed, hv, hw]
  · simp [signed, hv, hw]
  · norm_num [signed, hv, hw]
  · have := parallelepiped_comp_equiv (K := ℝ) ![v, w] (swap (0 : Fin 2) 1)
    rw [← this]
    congr 1
    ext i; fin_cases i <;> simp

end Areas
end Arche.Lessons.First.L2Volume.Basics
