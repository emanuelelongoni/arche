import Mathlib

/-!
Certificates for worked solutions: the exercises on factor sets (9 to 15) and the first exercise of
the mixed sheet on extensions.
-/

namespace Arche.Lessons.Sol.L5.B13

/-! ### Factor sets, exercise 9 -/

/-- x.grp.extensions.factor-sets.09.solution -/
theorem split_of_coboundary {G Q A : Type*} [Group G] [Group Q] [CommGroup A]
    [MulDistribMulAction Q A] (ι : A →* G) (π : G →* Q) (hinj : Function.Injective ι)
    (hex : ι.range = π.ker) (s : Q → G) (hs : ∀ x, π (s x) = x) (hs1 : s 1 = 1)
    (hact : ∀ x a, s x * ι a * (s x)⁻¹ = ι (x • a)) (f : Q → Q → A)
    (hf : ∀ x y, s x * s y = ι (f x y) * s (x * y)) (c : Q → A)
    (hc : ∀ x y, f x y = c x * x • c y * (c (x * y))⁻¹) :
    ∃ s' : Q → G, (∀ x, s' x = ι (c x)⁻¹ * s x) ∧ c 1 = 1 ∧ s' 1 = 1 ∧ (∀ x, π (s' x) = x) ∧
      (∀ x y, f x y * ((c x)⁻¹ * x • (c y)⁻¹ * ((c (x * y))⁻¹)⁻¹) = 1) ∧
      (∀ x y, s' x * s' y = s' (x * y)) ∧ (∃ σ : Q →* G, ∀ x, π (σ x) = x) ∧
      (∀ x a, s' x * ι a * (s' x)⁻¹ = ι (x • a)) ∧
      ((∀ x a, s' x * ι a * (s' x)⁻¹ = ι a) ↔ ∀ (x : Q) (a : A), x • a = a) := by
  have hc1 : c 1 = 1 := by
    have h1 := hf 1 1
    rw [hc 1 1] at h1
    simp [hs1] at h1
    exact hinj (by rw [h1.symm, map_one])
  have hπι : ∀ a, π (ι a) = 1 := fun a => by
    have : ι a ∈ π.ker := hex ▸ ⟨a, rfl⟩
    exact this
  have hd : ∀ x y, f x y * ((c x)⁻¹ * x • (c y)⁻¹ * ((c (x * y))⁻¹)⁻¹) = 1 := by
    intro x y
    rw [hc x y, smul_inv', inv_inv]
    calc c x * x • c y * (c (x * y))⁻¹ * ((c x)⁻¹ * (x • c y)⁻¹ * c (x * y))
        = (c x * x • c y * (c (x * y))⁻¹) * (c x * x • c y * (c (x * y))⁻¹)⁻¹ := by
          congr 1; simp [mul_inv_rev, mul_comm]
      _ = 1 := mul_inv_cancel _
  have hmul : ∀ x y, (ι (c x)⁻¹ * s x) * (ι (c y)⁻¹ * s y) = ι (c (x * y))⁻¹ * s (x * y) := by
    intro x y
    have h1 : s x * ι (c y)⁻¹ = ι (x • (c y)⁻¹) * s x := by
      rw [← hact x]; group
    have h2 : (c x)⁻¹ * x • (c y)⁻¹ * f x y = (c (x * y))⁻¹ := by
      have := hd x y
      rw [inv_inv, mul_comm] at this
      have h3 := eq_inv_of_mul_eq_one_left (show ((c x)⁻¹ * x • (c y)⁻¹ * f x y) * c (x * y) = 1 by
        rw [← this]; simp only [mul_comm, mul_left_comm])
      exact h3
    calc (ι (c x)⁻¹ * s x) * (ι (c y)⁻¹ * s y)
        = ι (c x)⁻¹ * (s x * ι (c y)⁻¹) * s y := by group
      _ = ι (c x)⁻¹ * ι (x • (c y)⁻¹) * (s x * s y) := by rw [h1]; group
      _ = ι ((c x)⁻¹ * x • (c y)⁻¹ * f x y) * s (x * y) := by
          rw [hf, map_mul, map_mul]; group
      _ = _ := by rw [h2]
  have hπ : ∀ x, π (ι (c x)⁻¹ * s x) = x := fun x => by rw [map_mul, hπι, hs, one_mul]
  have h1' : ι (c 1)⁻¹ * s 1 = 1 := by simp [hc1, hs1]
  have hconj : ∀ x a, (ι (c x)⁻¹ * s x) * ι a * (ι (c x)⁻¹ * s x)⁻¹ = ι (x • a) := by
    intro x a
    calc (ι (c x)⁻¹ * s x) * ι a * (ι (c x)⁻¹ * s x)⁻¹
        = ι (c x)⁻¹ * (s x * ι a * (s x)⁻¹) * (ι (c x)⁻¹)⁻¹ := by group
      _ = ι ((c x)⁻¹ * x • a * ((c x)⁻¹)⁻¹) := by
          rw [hact, map_mul, map_mul, map_inv ι (c x)⁻¹]
      _ = ι (x • a) := by rw [mul_comm (c x)⁻¹, mul_inv_cancel_right]
  refine ⟨fun x => ι (c x)⁻¹ * s x, fun _ => rfl, hc1, h1', hπ, hd, hmul, ?_, hconj, ?_⟩
  · exact ⟨{ toFun := fun x => ι (c x)⁻¹ * s x, map_one' := h1',
             map_mul' := fun x y => (hmul x y).symm }, hπ⟩
  · constructor
    · intro h x a
      exact hinj ((hconj x a).symm.trans (h x a))
    · intro h x a
      rw [hconj, h]

/-- x.grp.extensions.factor-sets.09.solution (line B is false: in the dihedral group of order 6 no
element outside the rotations commutes with the rotation) -/
theorem line_B_false : ∀ i : ZMod 3,
    (DihedralGroup.sr i) * DihedralGroup.r 1 ≠ DihedralGroup.r 1 * DihedralGroup.sr i := by
  decide

/-- x.grp.extensions.factor-sets.09.solution (line G is false: a coboundary for the action of `C₃` on
`ℤ/7` by doubling that is not symmetric) -/
theorem line_G_false :
    let act : ZMod 3 → ZMod 7 → ZMod 7 := fun x a => 2 ^ x.val * a
    let c : ZMod 3 → ZMod 7 := fun x => if x = 1 then 1 else 0
    let dc : ZMod 3 → ZMod 3 → ZMod 7 := fun x y => c x + act x (c y) - c (x + y)
    (∀ x y a, act (x + y) a = act x (act y a)) ∧ (∀ x a b, act x (a + b) = act x a + act x b) ∧
      dc 1 2 ≠ dc 2 1 := by
  decide

/-- x.grp.extensions.factor-sets.09.solution (line G also fails for the trivial action when `Q` is
not abelian: for every such `Q` and every non-trivial abelian `A` there is a normalised cochain `c`
whose coboundary `c x * c y * (c (x * y))⁻¹` is not symmetric) -/
theorem line_G_false_nonabelian {Q A : Type*} [Group Q] [CommGroup A] [Nontrivial A]
    (hQ : ¬ ∀ x y : Q, x * y = y * x) :
    ∃ c : Q → A, c 1 = 1 ∧ ∃ x y : Q,
      c x * c y * (c (x * y))⁻¹ ≠ c y * c x * (c (y * x))⁻¹ := by
  classical
  push Not at hQ
  obtain ⟨x, y, h⟩ := hQ
  obtain ⟨a, ha⟩ := exists_ne (1 : A)
  have h1 : (1 : Q) ≠ x * y := fun e =>
    h (e.symm.trans (mul_eq_one_comm.mp e.symm).symm)
  have hx : x ≠ x * y := fun e => h (by
    have : y = 1 := mul_eq_left.mp e.symm
    simp [this])
  have hy : y ≠ x * y := fun e => h (by
    have : x = 1 := mul_eq_right.mp e.symm
    simp [this])
  refine ⟨fun g => if g = x * y then a else 1, ite_eq_right h1, x, y, ?_⟩
  simp only [ite_eq_right hx, ite_eq_right hy, ite_true, ite_eq_right (Ne.symm h)]
  simpa using ha

/-- x.grp.extensions.factor-sets.09.solution: the whole answer, the four statements above. -/
theorem factor_sets_09 : type_of% @split_of_coboundary ∧ type_of% line_B_false ∧
    type_of% line_G_false ∧ type_of% @line_G_false_nonabelian :=
  ⟨@split_of_coboundary, line_B_false, line_G_false, @line_G_false_nonabelian⟩

/-! ### Exercise 10 -/

/-- x.grp.extensions.factor-sets.10.solution -/
theorem q8_class_has_no_symmetric :
    ∃ (ι : Multiplicative (ZMod 2) →* QuaternionGroup 2)
      (π : QuaternionGroup 2 →* Multiplicative (ZMod 2 × ZMod 2))
      (s : Multiplicative (ZMod 2 × ZMod 2) → QuaternionGroup 2)
      (f : Multiplicative (ZMod 2 × ZMod 2) → Multiplicative (ZMod 2 × ZMod 2) → ZMod 2),
      Function.Injective ι ∧ Function.Surjective π ∧ ι.range = π.ker ∧
      (∀ a g, ι a * g = g * ι a) ∧ (∀ x, π (s x) = x) ∧ s 1 = 1 ∧
      (∀ x y, s x * s y = ι (Multiplicative.ofAdd (f x y)) * s (x * y)) ∧
      (∀ x, f x 1 = 0 ∧ f 1 x = 0) ∧
      (∀ x y z, f y z + f x (y * z) = f (x * y) z + f x y) ∧
      f (.ofAdd (1, 0)) (.ofAdd (0, 1)) = 0 ∧ f (.ofAdd (0, 1)) (.ofAdd (1, 0)) = 1 ∧
      (∀ c : Multiplicative (ZMod 2 × ZMod 2) → ZMod 2,
        ¬ ∀ x y, f x y + (c x + c y - c (x * y)) = f y x + (c y + c x - c (y * x))) := by
  let ι : Multiplicative (ZMod 2) →* QuaternionGroup 2 :=
    { toFun := fun a => if a = 1 then 1 else QuaternionGroup.a 2
      map_one' := by decide
      map_mul' := by decide }
  let π : QuaternionGroup 2 →* Multiplicative (ZMod 2 × ZMod 2) :=
    { toFun := fun g => match g with
        | .a i => .ofAdd (((i : ZMod 4).val : ZMod 2), 0)
        | .xa i => .ofAdd (((i : ZMod 4).val : ZMod 2), 1)
      map_one' := by decide
      map_mul' := by decide }
  let s : Multiplicative (ZMod 2 × ZMod 2) → QuaternionGroup 2 := fun x =>
    if x.toAdd.2 = 0 then .a (x.toAdd.1.val : ZMod 4)
    else .xa (if x.toAdd.1 = 0 then 0 else 3)
  let f : Multiplicative (ZMod 2 × ZMod 2) → Multiplicative (ZMod 2 × ZMod 2) → ZMod 2 :=
    fun x y => if s x * s y * (s (x * y))⁻¹ = 1 then 0 else 1
  refine ⟨ι, π, s, f, by decide, by decide, ?_, by decide, by decide, by decide, by decide,
    by decide, by decide, by decide, by decide, ?_⟩
  · ext g
    rw [MonoidHom.mem_range, MonoidHom.mem_ker]
    revert g
    decide
  · intro c h
    have h1 := h (.ofAdd (1, 0)) (.ofAdd (0, 1))
    have e1 : f (.ofAdd (1, 0)) (.ofAdd (0, 1)) = 0 := by decide
    have e2 : f (.ofAdd (0, 1)) (.ofAdd (1, 0)) = 1 := by decide
    rw [e1, e2, mul_comm (Multiplicative.ofAdd ((0, 1) : ZMod 2 × ZMod 2)),
      add_comm (c (.ofAdd (0, 1)))] at h1
    exact zero_ne_one (add_right_cancel h1)

/-- x.grp.extensions.factor-sets.10.solution (second reason: a symmetric cocycle over an abelian
quotient gives a commutative multiplication, and `Q₈` is not commutative) -/
theorem symmetric_gives_abelian :
    (∀ (A Q : Type) [AddCommGroup A] [CommGroup Q] (g : Q → Q → A), (∀ x y, g x y = g y x) →
      ∀ p q : A × Q, ((p.1 + q.1 + g p.2 q.2, p.2 * q.2) : A × Q) =
        (q.1 + p.1 + g q.2 p.2, q.2 * p.2)) ∧
    ¬ ∀ a b : QuaternionGroup 2, a * b = b * a := by
  refine ⟨fun A Q _ _ g hg p q => ?_, by decide⟩
  rw [add_comm p.1, mul_comm, hg]

/-- x.grp.extensions.factor-sets.10.solution: both reasons. -/
theorem factor_sets_10 : type_of% q8_class_has_no_symmetric ∧ type_of% symmetric_gives_abelian :=
  ⟨q8_class_has_no_symmetric, symmetric_gives_abelian⟩

/-! ### Exercise 11 -/

def u11 : (ZMod 7)ˣ := ⟨2, 4, by decide, by decide⟩

/-- `C₃` acting on `ℤ/7` by doubling. -/
def φ11 : Multiplicative (ZMod 3) →* (ZMod 7)ˣ where
  toFun x := u11 ^ x.toAdd.val
  map_one' := by simp
  map_mul' x y := by
    have hu : u11 ^ 3 = 1 := by decide
    rw [← pow_add, toAdd_mul, ZMod.val_add, ← pow_eq_pow_mod _ hu]

local instance act11 : DistribMulAction (Multiplicative (ZMod 3)) (ZMod 7) :=
  DistribMulAction.compHom (ZMod 7) φ11

def c11 : Multiplicative (ZMod 3) → ZMod 7 := fun x => if x = .ofAdd 1 then 1 else 0

/-- x.grp.extensions.factor-sets.11.solution -/
theorem cocycle_at_inverses :
    (∀ (Q A : Type) [Group Q] [AddCommGroup A] [DistribMulAction Q A] (f : Q → Q → A),
      (∀ x, f x 1 = 0) → (∀ x, f 1 x = 0) →
      (∀ x y z, x • f y z + f x (y * z) = f (x * y) z + f x y) →
      ∀ x, f x x⁻¹ = x • f x⁻¹ x ∧
        ((∀ (y : Q) (a : A), y • a = a) ∨ x * x = 1 → f x x⁻¹ = f x⁻¹ x)) ∧
    ¬ ∀ (Q A : Type) [Group Q] [AddCommGroup A] [DistribMulAction Q A] (f : Q → Q → A),
      (∀ x, f x 1 = 0) → (∀ x, f 1 x = 0) →
      (∀ x y z, x • f y z + f x (y * z) = f (x * y) z + f x y) → ∀ x, f x x⁻¹ = f x⁻¹ x := by
  constructor
  · intro Q A _ _ _ f h1 h2 hc x
    have h := hc x x⁻¹ x
    rw [inv_mul_cancel, mul_inv_cancel, h1, h2, add_zero, zero_add] at h
    refine ⟨h.symm, ?_⟩
    rintro (ht | hx)
    · rw [← h, ht]
    · rw [inv_eq_of_mul_eq_one_right hx]
  · intro H
    have := H (Multiplicative (ZMod 3)) (ZMod 7)
      (fun x y => c11 x + x • c11 y - c11 (x * y)) (by decide) (by decide)
      (fun x y z => by
        simp only [smul_add, smul_sub, ← mul_smul, mul_assoc]; abel) (.ofAdd 1)
    revert this
    decide

/-- x.grp.extensions.factor-sets.11.solution: the true identity, the refutation, and the values of
the witness. -/
theorem factor_sets_11 : type_of% cocycle_at_inverses ∧
    (let f : Multiplicative (ZMod 3) → Multiplicative (ZMod 3) → ZMod 7 :=
      fun x y => c11 x + x • c11 y - c11 (x * y)
     (∀ x, f x 1 = 0) ∧ (∀ x, f 1 x = 0) ∧
      (∀ x y z, x • f y z + f x (y * z) = f (x * y) z + f x y) ∧
      f (.ofAdd 1) (.ofAdd 2) = 1 ∧ f (.ofAdd 2) (.ofAdd 1) = 4) := by
  refine ⟨cocycle_at_inverses, by decide, by decide, fun x y z => ?_, by decide, by decide⟩
  simp only [smul_add, smul_sub, ← mul_smul, mul_assoc]; abel

/-! ### Exercise 12 -/

abbrev C6 : Type := Multiplicative (ZMod 6)

/-- The generator of `C₆`. -/
def t : C6 := .ofAdd 1

/-- Normalised 2-cocycles of `C₆` in `ℤ` with the trivial action. -/
def Z2 : AddSubgroup (C6 → C6 → ℤ) where
  carrier := {f | (∀ x, f x 1 = 0) ∧ (∀ x, f 1 x = 0) ∧
    ∀ x y z, f y z + f x (y * z) = f (x * y) z + f x y}
  zero_mem' := by simp
  add_mem' := by
    rintro f g ⟨a, b, c⟩ ⟨a', b', c'⟩
    refine ⟨fun x => by simp [a, a'], fun x => by simp [b, b'], fun x y z => ?_⟩
    simp only [Pi.add_apply]
    linarith [c x y z, c' x y z]
  neg_mem' := by
    rintro f ⟨a, b, c⟩
    refine ⟨fun x => by simp [a], fun x => by simp [b], fun x y z => ?_⟩
    simp only [Pi.neg_apply]
    linarith [c x y z]

def cob (c : C6 → ℤ) : C6 → C6 → ℤ := fun x y => c x + c y - c (x * y)

/-- Normalised coboundaries. -/
def B2 : AddSubgroup Z2 where
  carrier := {f | ∃ c : C6 → ℤ, c 1 = 0 ∧ (f : C6 → C6 → ℤ) = cob c}
  zero_mem' := ⟨0, rfl, by ext; simp [cob]⟩
  add_mem' := by
    rintro f g ⟨c, h, e⟩ ⟨c', h', e'⟩
    refine ⟨c + c', by simp [h, h'], ?_⟩
    ext x y
    simp [e, e', cob]; ring
  neg_mem' := by
    rintro f ⟨c, h, e⟩
    refine ⟨-c, by simp [h], ?_⟩
    ext x y
    simp [e, cob]; ring

def total (f : C6 → C6 → ℤ) : ℤ := ∑ i ∈ Finset.range 6, f (t ^ i) t

lemma t6 : t ^ 6 = 1 := by decide

lemma eq_pow_t (x : C6) : ∃ n < 6, x = t ^ n := by revert x; decide

lemma total_cob (c : C6 → ℤ) : total (cob c) = 6 * c t := by
  have h : ∀ i, cob c (t ^ i) t = c t + (c (t ^ i) - c (t ^ (i + 1))) := fun i => by
    simp only [cob, pow_succ]; ring
  simp only [total, h, Finset.sum_add_distrib,
    Finset.sum_range_sub' (fun i => c (t ^ i)), t6]
  simp

def carry (k : ℤ) : C6 → C6 → ℤ := fun x y => if 6 ≤ x.toAdd.val + y.toAdd.val then k else 0

lemma carry_mem (k : ℤ) : carry k ∈ Z2 := by
  refine ⟨fun x => ?_, fun x => ?_, fun x y z => ?_⟩
  · have : ¬ 6 ≤ x.toAdd.val + (1 : C6).toAdd.val := by revert x; decide
    simp only [carry]; rw [ite_eq_right this]
  · have : ¬ 6 ≤ (1 : C6).toAdd.val + x.toAdd.val := by revert x; decide
    simp only [carry]; rw [ite_eq_right this]
  · have key : ∀ x y z : C6,
        ((if 6 ≤ y.toAdd.val + z.toAdd.val then 1 else 0) +
          (if 6 ≤ x.toAdd.val + (y * z).toAdd.val then 1 else 0) : ℕ) =
        (if 6 ≤ (x * y).toAdd.val + z.toAdd.val then 1 else 0) +
          (if 6 ≤ x.toAdd.val + y.toAdd.val then 1 else 0) := by decide
    have h := congrArg (fun n : ℕ => (n : ℤ) * k) (key x y z)
    simpa [carry, add_mul, Nat.cast_add, ite_mul] using h

lemma total_carry (k : ℤ) : total (carry k) = k := by
  have : ∀ i ∈ Finset.range 6, carry k (t ^ i) t = if i = 5 then k else 0 := by
    intro i hi
    have : ∀ i ∈ Finset.range 6, (6 ≤ (t ^ i).toAdd.val + t.toAdd.val ↔ i = 5) := by decide
    simp only [carry, this i hi]
  rw [total, Finset.sum_congr rfl this]
  simp

def classMap : Z2 →+ ZMod 6 where
  toFun f := (total f.1 : ZMod 6)
  map_zero' := by simp [total]
  map_add' f g := by simp [total, Finset.sum_add_distrib]

lemma ker_classMap : classMap.ker = B2 := by
  ext f
  constructor
  · intro hf
    have h6 : (6 : ℤ) ∣ total f.1 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 6).1 hf
    obtain ⟨m, hm⟩ := h6
    let c : C6 → ℤ := fun x => (x.toAdd.val : ℤ) * m - ∑ j ∈ Finset.range x.toAdd.val, f.1 (t ^ j) t
    have hc1 : c 1 = 0 := by simp [c]
    have hval : ∀ n < 6, (t ^ n).toAdd.val = n := by decide
    have hct : c t = m := by
      have h1 : t.toAdd.val = 1 := by decide
      change ((t.toAdd.val : ℕ) : ℤ) * m - ∑ j ∈ Finset.range t.toAdd.val, f.1 (t ^ j) t = m
      rw [h1]; simp [f.2.2.1]
    have hc : ∀ n ≤ 6, c (t ^ n) = n * m - ∑ j ∈ Finset.range n, f.1 (t ^ j) t := by
      intro n hn
      rcases hn.lt_or_eq with h | rfl
      · simp only [c, hval n h]
      · rw [t6, hc1]
        change 0 = 6 * m - total f.1
        omega
    have hstep : ∀ x, f.1 x t = cob c x t := by
      intro x
      obtain ⟨n, hn, rfl⟩ := eq_pow_t x
      simp only [cob, ← pow_succ, hc n hn.le, hc (n + 1) hn, hct, Finset.sum_range_succ]
      push_cast; ring
    have hcobmem : ∀ x y z, cob c y z + cob c x (y * z) = cob c (x * y) z + cob c x y := by
      intro x y z
      simp only [cob, mul_assoc]; ring
    let g : C6 → C6 → ℤ := fun x y => f.1 x y - cob c x y
    have g1 : ∀ x, g x 1 = 0 := fun x => by simp [g, cob, f.2.1, hc1]
    have gc : ∀ x y z, g y z + g x (y * z) = g (x * y) z + g x y := fun x y z => by
      have a := f.2.2.2 x y z
      have b := hcobmem x y z
      simp only [g]; linarith
    have gt : ∀ x, g x t = 0 := fun x => by simp [g, hstep x]
    have gn : ∀ n x, g x (t ^ n) = 0 := by
      intro n
      induction n with
      | zero => simpa using g1
      | succ n ih =>
        intro x
        have := gc x (t ^ n) t
        rw [gt, gt, ← pow_succ, ih x] at this
        simpa using this
    refine ⟨c, hc1, ?_⟩
    ext x y
    obtain ⟨n, -, rfl⟩ := eq_pow_t y
    exact sub_eq_zero.1 (gn n x)
  · rintro ⟨c, hc, e⟩
    change (total f.1 : ZMod 6) = 0
    rw [e, total_cob]
    push_cast
    have : (6 : ZMod 6) = 0 := by decide
    rw [this, zero_mul]

noncomputable def H2equiv : (Z2 ⧸ B2) ≃+ ZMod 6 :=
  (QuotientAddGroup.quotientAddEquivOfEq ker_classMap.symm).trans
    (QuotientAddGroup.quotientKerEquivOfSurjective classMap (fun k => by
      refine ⟨⟨carry k.val, carry_mem _⟩, ?_⟩
      change ((total (carry k.val) : ℤ) : ZMod 6) = k
      rw [total_carry]
      simp))

/-- The middle group built from a normalised cocycle. -/
structure Ext (f : Z2) where
  a : ℤ
  q : C6

namespace Ext
variable {f : Z2}

@[ext] lemma ext' {x y : Ext f} (h1 : x.a = y.a) (h2 : x.q = y.q) : x = y := by
  cases x; cases y; simp_all

instance : Mul (Ext f) := ⟨fun x y => ⟨x.a + y.a + f.1 x.q y.q, x.q * y.q⟩⟩
instance : One (Ext f) := ⟨⟨0, 1⟩⟩
instance : Inv (Ext f) := ⟨fun x => ⟨-x.a - f.1 x.q⁻¹ x.q, x.q⁻¹⟩⟩

@[simp] lemma mul_a (x y : Ext f) : (x * y).a = x.a + y.a + f.1 x.q y.q := rfl
@[simp] lemma mul_q (x y : Ext f) : (x * y).q = x.q * y.q := rfl
@[simp] lemma one_a : (1 : Ext f).a = 0 := rfl
@[simp] lemma one_q : (1 : Ext f).q = 1 := rfl

instance : Group (Ext f) :=
  Group.ofLeftAxioms
    (fun x y z => by
      refine ext' ?_ (mul_assoc _ _ _)
      have := f.2.2.2 x.q y.q z.q
      simp only [mul_a, mul_q]; linarith)
    (fun x => by
      refine ext' ?_ (one_mul _)
      simp [f.2.2.1])
    (fun x => by
      refine ext' ?_ (inv_mul_cancel x.q)
      change -x.a - f.1 x.q⁻¹ x.q + x.a + f.1 x.q⁻¹ x.q = 0
      ring)

/-- The inclusion of the kernel. -/
def inl (f : Z2) : Multiplicative ℤ →* Ext f where
  toFun p := ⟨p.toAdd, 1⟩
  map_one' := rfl
  map_mul' p q := by
    refine ext' ?_ (one_mul _).symm
    simp [f.2.2.1]

lemma inl_comm (p : Multiplicative ℤ) (x : Ext f) : Commute (inl f p) x := by
  refine ext' ?_ (by simp [inl])
  simp [inl, f.2.1, f.2.2.1, add_comm]

end Ext

lemma middle (f : Z2) : Nonempty (Ext f ≃*
    Multiplicative ℤ × Multiplicative (ZMod (Int.gcd (total f.1) 6))) := by
  set k : ℤ := total f.1 with hk
  set g : ℕ := Int.gcd k 6 with hg
  let u : Ext f := ⟨0, t⟩
  have hupow : ∀ n : ℕ, u ^ n = ⟨∑ i ∈ Finset.range n, f.1 (t ^ i) t, t ^ n⟩ := by
    intro n
    induction n with
    | zero => refine Ext.ext' ?_ ?_ <;> simp
    | succ n ih =>
      rw [pow_succ, ih]
      refine Ext.ext' ?_ (by simp [u, pow_succ])
      simp [u, Finset.sum_range_succ]
  have hu6 : u ^ (6 : ℤ) = Ext.inl f (.ofAdd k) := by
    rw [show (6 : ℤ) = ((6 : ℕ) : ℤ) from rfl, zpow_natCast, hupow, t6]
    rfl
  let ψ : Multiplicative ℤ × Multiplicative ℤ →* Ext f :=
    MonoidHom.noncommCoprod (Ext.inl f) (zpowersHom (Ext f) u) (fun p _ => Ext.inl_comm p _)
  have hψ : ∀ p q : ℤ, ψ (.ofAdd p, .ofAdd q) = Ext.inl f (.ofAdd p) * u ^ q := fun p q => rfl
  have hψs : Function.Surjective ψ := by
    intro x
    obtain ⟨n, -, hn⟩ := eq_pow_t x.q
    refine ⟨(.ofAdd (x.a - (u ^ n).a), .ofAdd n), ?_⟩
    rw [hψ, zpow_natCast]
    have hq : (u ^ n).q = x.q := by rw [hupow, hn]
    refine Ext.ext' ?_ (by simp [Ext.inl, hq])
    simp [Ext.inl, f.2.2.1]
  have hg0 : (g : ℤ) ≠ 0 := by
    have : g ≠ 0 := by
      rw [hg, Ne, Int.gcd_eq_zero_iff]
      omega
    exact_mod_cast this
  obtain ⟨k', hk'⟩ : (g : ℤ) ∣ k := Int.gcd_dvd_left _ _
  obtain ⟨n', hn'⟩ : (g : ℤ) ∣ 6 := Int.gcd_dvd_right _ _
  obtain ⟨α, β, hαβ⟩ : ∃ α β : ℤ, α * k' + β * n' = 1 := by
    refine ⟨Int.gcdA k 6, Int.gcdB k 6, mul_left_cancel₀ hg0 ?_⟩
    have h := Int.gcd_eq_gcd_ab k 6
    rw [← hg] at h
    linear_combination -h - Int.gcdA k 6 * hk' - Int.gcdB k 6 * hn'
  have hψker : ∀ p q : ℤ, ψ (.ofAdd p, .ofAdd q) = 1 ↔ ∃ r : ℤ, q = -(6 * r) ∧ p = r * k := by
    intro p q
    rw [hψ]
    constructor
    · intro h
      have hq : t ^ q = 1 := by
        have := congrArg Ext.q h
        have hq' : (u ^ q).q = t ^ q := by
          let πq : Ext f →* C6 := { toFun := Ext.q, map_one' := rfl, map_mul' := fun _ _ => rfl }
          exact map_zpow πq u q
        simpa [Ext.inl, hq'] using this
      have h6 : (6 : ℤ) ∣ q := by
        have ho : orderOf t = 6 := by
          rw [t, orderOf_ofAdd_eq_addOrderOf, ZMod.addOrderOf_one]
        have := orderOf_dvd_iff_zpow_eq_one.2 hq
        rwa [ho] at this
      obtain ⟨m, rfl⟩ := h6
      refine ⟨-m, by ring, ?_⟩
      rw [zpow_mul, hu6, ← map_zpow, ← map_mul] at h
      have := congrArg Ext.a h
      change p + m * k = 0 at this
      linear_combination this
    · rintro ⟨r, rfl, rfl⟩
      rw [zpow_neg, zpow_mul, hu6, ← map_zpow, mul_inv_eq_one]
      rfl
  let χ : Multiplicative ℤ × Multiplicative ℤ →* Multiplicative ℤ × Multiplicative (ZMod g) :=
    { toFun := fun x => (.ofAdd (n' * x.1.toAdd + k' * x.2.toAdd),
        .ofAdd ((α * x.1.toAdd - β * x.2.toAdd : ℤ) : ZMod g))
      map_one' := by simp
      map_mul' := fun x y => by
        refine Prod.ext ?_ ?_
        · apply Multiplicative.toAdd.injective
          simp; ring
        · apply Multiplicative.toAdd.injective
          simp; ring }
  have hχs : Function.Surjective χ := by
    rintro ⟨n, m⟩
    obtain ⟨m0, hm0⟩ := ZMod.intCast_surjective m.toAdd
    refine ⟨(.ofAdd (m0 * k' + n.toAdd * β), .ofAdd (m0 * -n' + n.toAdd * α)), Prod.ext ?_ ?_⟩
    · apply Multiplicative.toAdd.injective
      simp [χ]
      linear_combination n.toAdd * hαβ
    · apply Multiplicative.toAdd.injective
      change ((α * (m0 * k' + n.toAdd * β) - β * (m0 * -n' + n.toAdd * α) : ℤ) : ZMod g) = m.toAdd
      rw [← hm0]
      congr 1
      linear_combination m0 * hαβ
  have hker : χ.ker = ψ.ker := by
    ext ⟨p, q⟩
    obtain ⟨p, rfl⟩ := Multiplicative.ofAdd.surjective p
    obtain ⟨q, rfl⟩ := Multiplicative.ofAdd.surjective q
    rw [MonoidHom.mem_ker, MonoidHom.mem_ker, hψker]
    simp only [χ, MonoidHom.coe_mk, OneHom.coe_mk, toAdd_ofAdd, Prod.mk_eq_one, ofAdd_eq_one,
      ZMod.intCast_zmod_eq_zero_iff_dvd]
    constructor
    · rintro ⟨hb, m, hm⟩
      refine ⟨m, ?_, ?_⟩
      · linear_combination (-q) * hαβ - n' * hm + α * hb + m * hn'
      · linear_combination (-p) * hαβ + k' * hm + β * hb - m * hk'
    · rintro ⟨r, rfl, rfl⟩
      refine ⟨by linear_combination r * n' * hk' - r * k' * hn', r, ?_⟩
      linear_combination r * g * hαβ + r * α * hk' + r * β * hn'
  exact ⟨(QuotientGroup.quotientKerEquivOfSurjective ψ hψs).symm.trans
    ((QuotientGroup.quotientMulEquivOfEq hker.symm).trans
      (QuotientGroup.quotientKerEquivOfSurjective χ hχs))⟩

/-- x.grp.extensions.factor-sets.12.solution -/
theorem h2_c6_int :
    (∃ e : (Z2 ⧸ B2) ≃+ ZMod 6, ∀ f : Z2,
      e (QuotientAddGroup.mk f) = (total f.1 : ZMod 6)) ∧
    (∀ k : ℕ, k < 6 → ∃ f : Z2, (total f.1 : ZMod 6) = k ∧
      Nonempty (Ext f ≃* Multiplicative ℤ × Multiplicative (ZMod (Nat.gcd k 6)))) ∧
    (∀ f : Z2, Nonempty (Ext f ≃*
      Multiplicative ℤ × Multiplicative (ZMod (Int.gcd (total f.1) 6)))) ∧
    (∀ f : Z2, ∃ (ι : Multiplicative ℤ →* Ext f) (π : Ext f →* C6),
      Function.Injective ι ∧ Function.Surjective π ∧ ι.range = π.ker ∧
      (∀ p g, ι p * g = g * ι p) ∧
      ∃ s : C6 → Ext f, (∀ x, π (s x) = x) ∧
        ∀ x y, s x * s y = ι (.ofAdd (f.1 x y)) * s (x * y)) ∧
    (List.range 6).map (fun k => Nat.gcd k 6) = [6, 1, 2, 3, 2, 1] := by
  refine ⟨⟨H2equiv, fun f => rfl⟩, fun k _ => ?_, middle, fun f => ?_, by decide⟩
  · refine ⟨⟨carry k, carry_mem _⟩, by simp [total_carry], ?_⟩
    have := middle ⟨carry k, carry_mem _⟩
    rw [total_carry] at this
    exact this
  · let π : Ext f →* C6 := { toFun := Ext.q, map_one' := rfl, map_mul' := fun _ _ => rfl }
    refine ⟨Ext.inl f, π, fun a b h => congrArg Ext.a h, fun x => ⟨⟨0, x⟩, rfl⟩, ?_,
      fun p g => Ext.inl_comm p g, fun x => ⟨0, x⟩, fun _ => rfl, fun x y => ?_⟩
    · ext g
      constructor
      · rintro ⟨p, rfl⟩
        rfl
      · intro h
        exact ⟨.ofAdd g.a, Ext.ext' rfl (MonoidHom.mem_ker.1 h).symm⟩
    · refine Ext.ext' ?_ (one_mul _).symm
      simp [Ext.inl, f.2.2.1]

/-! ### Exercise 15 -/

/-- x.grp.extensions.factor-sets.15.solution -/
theorem has_c4 {G : Type*} [Group G] (N : Subgroup G) [N.Normal]
    (_e1 : N ≃* Multiplicative (ZMod 3)) (e2 : G ⧸ N ≃* Multiplicative (ZMod 4)) :
    ∃ H : Subgroup G, Nonempty (H ≃* Multiplicative (ZMod 4)) := by
  obtain ⟨g, hg⟩ := QuotientGroup.mk'_surjective N (e2.symm (.ofAdd 1))
  have hq : orderOf (QuotientGroup.mk' N g) = 4 := by
    rw [hg, MulEquiv.orderOf_eq, orderOf_ofAdd_eq_addOrderOf, ZMod.addOrderOf_one]
  have hN : Finite N := Finite.of_equiv _ _e1.symm.toEquiv
  have hQ : Finite (G ⧸ N) := Finite.of_equiv _ e2.symm.toEquiv
  have : Finite G :=
    Finite.of_equiv _ (Subgroup.groupEquivQuotientProdSubgroup (s := N)).symm
  have h4 : 4 ∣ orderOf g := hq ▸ orderOf_map_dvd _ g
  have hpos : 0 < orderOf g := orderOf_pos g
  have ho : orderOf (g ^ (orderOf g / 4)) = 4 :=
    orderOf_pow_orderOf_div hpos.ne' h4
  refine ⟨Subgroup.zpowers (g ^ (orderOf g / 4)), ⟨?_⟩⟩
  refine mulEquivOfCyclicCardEq ?_
  rw [Nat.card_zpowers, ho]
  simp

/-! ### Exercise 13 -/

section Ex13
open CategoryTheory Rep.FiniteCyclicGroup

theorem card_H2_cyclic (Q A : Type) [CommGroup Q] [Fintype Q] [AddCommGroup A]
    [DistribMulAction Q A] [Finite A] (t : Q) (ht : ∀ x, x ∈ Subgroup.zpowers t)
    (δ N : A →+ A) (hδ : ∀ a, δ a = t • a - a) (hN : ∀ a, N a = ∑ g : Q, g • a) :
    δ.range ≤ N.ker ∧
      Nat.card (groupCohomology (Rep.ofDistribMulAction ℤ Q A) 2) * Nat.card δ.range =
        Nat.card N.ker ∧
      Nat.card (groupCohomology (Rep.ofDistribMulAction ℤ Q A) 2) * Nat.card N.range =
        Nat.card δ.ker := by
  set R := Rep.ofDistribMulAction ℤ Q A with hR
  have hle : δ.range ≤ N.ker := by
    rintro _ ⟨a, rfl⟩
    rw [AddMonoidHom.mem_ker, hN, hδ]
    simp only [smul_sub, Finset.sum_sub_distrib, ← mul_smul]
    rw [sub_eq_zero]
    exact Equiv.sum_comp (Equiv.mulRight t) (fun g => g • a)
  have h2 : Nat.card (groupCohomology R 2) * Nat.card N.range = Nat.card δ.ker := by
    let π := (groupCohomologyπEven R t ht 2 even_two).hom.toAddMonoidHom
    have hsurj : Function.Surjective π := by
      have : Epi (groupCohomologyπEven R t ht 2 even_two) := by
        unfold groupCohomologyπEven
        infer_instance
      exact (ModuleCat.epi_iff_surjective _).1 this
    have hmem : ∀ a : A, a ∈ LinearMap.ker (Rep.applyAsHom R t - 𝟙 R).hom.toLinearMap ↔
        a ∈ δ.ker := by
      intro a
      rw [AddMonoidHom.mem_ker, hδ]
      exact Iff.rfl
    have hnorm : ∀ a : A, a ∈ LinearMap.range R.norm.asHom.hom.toLinearMap ↔ a ∈ N.range := by
      intro a
      have : ∀ b : A, R.norm.asHom.hom.toLinearMap b = N b := by
        intro b
        rw [hN]
        have key : ∀ s : Finset Q, (∑ g ∈ s, R.ρ g) b = ∑ g ∈ s, g • (b : A) := by
          classical
          intro s
          induction s using Finset.induction with
          | empty => rfl
          | insert x s h ih =>
            rw [Finset.sum_insert h, Finset.sum_insert h, ← ih]
            rfl
        exact key Finset.univ
      constructor
      · rintro ⟨b, hb⟩
        exact ⟨b, (this b).symm.trans hb⟩
      · rintro ⟨b, hb⟩
        exact ⟨b, (this b).trans hb⟩
    have hNδ : N.range ≤ δ.ker := by
      rintro _ ⟨a, rfl⟩
      rw [AddMonoidHom.mem_ker, hδ, hN, Finset.smul_sum, sub_eq_zero]
      simp only [← mul_smul]
      exact Equiv.sum_comp (Equiv.mulLeft t) (fun g => g • a)
    have hker : Nat.card π.ker = Nat.card N.range := by
      refine Nat.card_congr
        { toFun := fun x => ⟨x.1.1, (hnorm _).1
            ((groupCohomologyπEven_eq_zero_iff R t ht 2 even_two x.1).1 x.2)⟩
          invFun := fun a => ⟨⟨a.1, (hmem _).2 (hNδ a.2)⟩,
            (groupCohomologyπEven_eq_zero_iff R t ht 2 even_two _).2 ((hnorm _).2 a.2)⟩
          left_inv := fun x => rfl
          right_inv := fun a => rfl }
    have hdom : Nat.card (LinearMap.ker (Rep.applyAsHom R t - 𝟙 R).hom.toLinearMap) =
        Nat.card δ.ker := Nat.card_congr (Equiv.subtypeEquivRight hmem)
    rw [← hdom, ← hker, mul_comm, AddSubgroup.card_eq_card_quotient_mul_card_addSubgroup π.ker,
      mul_comm,
      Nat.card_congr (QuotientAddGroup.quotientKerEquivOfSurjective π hsurj).toEquiv]
  refine ⟨hle, ?_, h2⟩
  have c1 : ∀ φ : A →+ A, Nat.card A = Nat.card φ.range * Nat.card φ.ker := by
    intro φ
    rw [AddSubgroup.card_eq_card_quotient_mul_card_addSubgroup φ.ker,
      Nat.card_congr (QuotientAddGroup.quotientKerEquivRange φ).toEquiv]
  have hpos : 0 < Nat.card N.range := Nat.card_pos
  refine Nat.eq_of_mul_eq_mul_right hpos ?_
  rw [mul_right_comm, h2, mul_comm, ← c1 δ, mul_comm, ← c1 N]

/-- x.grp.extensions.factor-sets.13.solution -/
theorem count_H2 :
    (∀ (Q A : Type) [CommGroup Q] [Fintype Q] [AddCommGroup A] [DistribMulAction Q A] [Finite A]
      (t : Q), (∀ x, x ∈ Subgroup.zpowers t) → ∀ (δ N : A →+ A), (∀ a, δ a = t • a - a) →
      (∀ a, N a = ∑ i ∈ Finset.range (orderOf t), t ^ i • a) →
      δ.range ≤ N.ker ∧
      Nat.card (groupCohomology (Rep.ofDistribMulAction ℤ Q A) 2) * Nat.card δ.range =
        Nat.card N.ker) ∧
    (∀ m : ℕ, m ≠ 0 → ∀ [DistribMulAction (Multiplicative (ZMod 2)) (ZMod m)],
      (∀ a : ZMod m, (Multiplicative.ofAdd (1 : ZMod 2)) • a = -a) →
      Nat.card (groupCohomology (Rep.ofDistribMulAction ℤ (Multiplicative (ZMod 2)) (ZMod m)) 2) =
        if Even m then 2 else 1) ∧
    (∀ m : ℕ, ∃ _ : DistribMulAction (Multiplicative (ZMod 2)) (ZMod m),
      ∀ a : ZMod m, (Multiplicative.ofAdd (1 : ZMod 2)) • a = -a) := by
  refine ⟨?_, ?_, ?_⟩
  · intro Q A _ _ _ _ _ t ht δ N hδ hN
    have hsum : ∀ a, N a = ∑ g : Q, g • a := by
      intro a
      classical
      rw [hN, ← IsCyclic.image_range_orderOf ht, Finset.sum_image]
      intro i hi j hj h
      exact pow_injOn_Iio_orderOf (by simpa using hi) (by simpa using hj) h
    have := card_H2_cyclic Q A t ht δ N hδ hsum
    exact ⟨this.1, this.2.1⟩
  · intro m hm _ hact
    have : NeZero m := ⟨hm⟩
    have ht : ∀ x : Multiplicative (ZMod 2),
        x ∈ Subgroup.zpowers (Multiplicative.ofAdd (1 : ZMod 2)) := by
      intro x
      have : ∀ x : Multiplicative (ZMod 2), x = 1 ∨ x = .ofAdd 1 := by decide
      rcases this x with h | h <;> rw [h]
      · exact one_mem _
      · exact Subgroup.mem_zpowers _
    let δ : ZMod m →+ ZMod m := -(nsmulAddMonoidHom 2)
    let N : ZMod m →+ ZMod m := 0
    have hδ : ∀ a, δ a = (Multiplicative.ofAdd (1 : ZMod 2)) • a - a := by
      intro a
      rw [hact]
      simp [δ]; ring
    have hN : ∀ a : ZMod m, N a = ∑ g : Multiplicative (ZMod 2), g • a := by
      intro a
      have hu : (Finset.univ : Finset (Multiplicative (ZMod 2))) = {1, .ofAdd 1} := by decide
      have h1 : (1 : Multiplicative (ZMod 2)) ≠ .ofAdd 1 := by decide
      rw [hu, Finset.sum_pair h1, one_smul, hact]
      simp [N]
    have h := (card_H2_cyclic _ (ZMod m) _ ht δ N hδ hN).2.2
    have hr : Nat.card N.range = 1 := by
      have : N.range = ⊥ := AddMonoidHom.range_eq_bot_iff.2 rfl
      rw [this]; simp
    have hk : δ.ker = (nsmulAddMonoidHom 2 : ZMod m →+ ZMod m).ker := by
      ext a
      simp [δ]
    rw [hr, mul_one, hk, IsAddCyclic.card_nsmulAddMonoidHom_ker, Nat.card_zmod] at h
    rw [h]
    split
    · next he => exact Nat.gcd_eq_right he.two_dvd
    · next he => exact Nat.coprime_two_right.2 (Nat.not_even_iff_odd.1 he)
  · intro m
    let φ : Multiplicative (ZMod 2) →* (ZMod m)ˣ :=
      { toFun := fun x => (-1) ^ x.toAdd.val
        map_one' := by simp
        map_mul' := fun x y => by
          rw [← pow_add, toAdd_mul, ZMod.val_add, ← pow_eq_pow_mod _ (neg_one_sq)] }
    refine ⟨DistribMulAction.compHom (ZMod m) φ, fun a => ?_⟩
    change ((φ (.ofAdd 1) : (ZMod m)ˣ) : ZMod m) * a = -a
    have : φ (.ofAdd 1) = -1 := by
      change (-1 : (ZMod m)ˣ) ^ (1 : ZMod 2).val = -1
      rw [ZMod.val_one, pow_one]
    rw [this]
    simp

end Ex13

/-! ### Exercise 14 -/

abbrev P14 : Type := {p : ZMod 8 × ZMod 8 // p.1 * p.1 = 1 ∧ p.1 * p.2 = p.2}

/-- The middle group of `ℤ/8` by `C₂` with `u b u⁻¹ = l b` and `u² = a`. -/
structure M (p : P14) where
  b : ZMod 8
  e : Bool
deriving DecidableEq

namespace M
variable {p : P14}

def equivProd : M p ≃ ZMod 8 × Bool :=
  ⟨fun x => (x.b, x.e), fun y => ⟨y.1, y.2⟩, fun _ => rfl, fun _ => rfl⟩

instance : Fintype (M p) := Fintype.ofEquiv _ equivProd.symm

instance : Mul (M p) := ⟨fun x y =>
  ⟨x.b + (if x.e then p.1.1 * y.b else y.b) + (if x.e && y.e then p.1.2 else 0), xor x.e y.e⟩⟩
instance : One (M p) := ⟨⟨0, false⟩⟩
instance : Inv (M p) := ⟨fun x =>
  if x.e then ⟨-(p.1.1 * (x.b + p.1.2)), true⟩ else ⟨-x.b, false⟩⟩

lemma mul_def (x y : M p) : x * y =
    ⟨x.b + (if x.e then p.1.1 * y.b else y.b) + (if x.e && y.e then p.1.2 else 0),
      xor x.e y.e⟩ := rfl
lemma one_def : (1 : M p) = ⟨0, false⟩ := rfl

instance : Group (M p) :=
  Group.ofLeftAxioms
    (fun x y z => by
      obtain ⟨h1, h2⟩ := p.2
      obtain ⟨b, e⟩ := x; obtain ⟨c, f⟩ := y; obtain ⟨d, g⟩ := z
      cases e <;> cases f <;> cases g <;> simp [mul_def] <;>
        first
          | linear_combination (-d) * h1
          | linear_combination (-d) * h1 - h2
          | ring)
    (fun x => by
      obtain ⟨b, e⟩ := x
      simp [mul_def, one_def])
    (fun x => by
      obtain ⟨h1, h2⟩ := p.2
      obtain ⟨b, e⟩ := x
      cases e
      · simp [Inv.inv, mul_def, one_def]
      · simp [Inv.inv, mul_def, one_def]
        linear_combination (-1 : ZMod 8) * h2)

end M

/-- Recognition of the models. -/
lemma model_equiv (p : P14) {G : Type*} [Group G] (hG : Nat.card G = 16) (x u : G)
    (hx : orderOf x = 8) (hu : u ∉ Subgroup.zpowers x)
    (hc : u * x * u⁻¹ = x ^ p.1.1.val) (hs : u * u = x ^ p.1.2.val) :
    Nonempty (M p ≃* G) := by
  have : Finite G := Nat.finite_of_card_ne_zero (by omega)
  have hmod : ∀ n : ℕ, x ^ n = x ^ ((n : ZMod 8).val) := by
    intro n
    rw [ZMod.val_natCast, ← hx, pow_mod_orderOf]
  have hadd : ∀ b c : ZMod 8, x ^ (b + c).val = x ^ b.val * x ^ c.val := by
    intro b c
    rw [← pow_add, hmod (b.val + c.val), Nat.cast_add, ZMod.natCast_zmod_val,
      ZMod.natCast_zmod_val]
  have hcomm : ∀ b : ZMod 8, u * x ^ b.val = x ^ (p.1.1 * b).val * u := by
    intro b
    have h1 : u * x ^ b.val * u⁻¹ = x ^ (p.1.1 * b).val := by
      rw [← conj_pow, hc, ← pow_mul, hmod (p.1.1.val * b.val), Nat.cast_mul,
        ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]
    rw [← h1]; group
  let φ : M p →* G := MonoidHom.mk' (fun m => x ^ m.b.val * (if m.e then u else 1)) (by
    rintro ⟨b, e⟩ ⟨c, f⟩
    cases e <;> cases f <;> simp [M.mul_def, hadd, mul_assoc]
    · exact (hcomm c).symm
    · rw [← mul_assoc u, hcomm, mul_assoc, hs])
  have hinj : Function.Injective φ := by
    rw [injective_iff_map_eq_one]
    rintro ⟨b, e⟩ h
    cases e
    · have h' : x ^ b.val = 1 := by simpa [φ] using h
      have h8 : orderOf x ∣ b.val := orderOf_dvd_of_pow_eq_one h'
      rw [hx] at h8
      have hb : b = 0 := by
        have := b.val_lt
        exact (ZMod.val_eq_zero b).1 (by omega)
      rw [hb]; rfl
    · have h' : x ^ b.val * u = 1 := by simpa [φ] using h
      exfalso
      apply hu
      rw [eq_inv_of_mul_eq_one_right h']
      exact inv_mem (pow_mem (Subgroup.mem_zpowers x) _)
  have hcard : Nat.card (M p) = Nat.card G := by
    rw [hG, Nat.card_congr M.equivProd, Nat.card_prod, Nat.card_zmod]
    simp
  exact ⟨MulEquiv.ofBijective φ ((Nat.bijective_iff_injective_and_card φ).2 ⟨hinj, hcard⟩)⟩

/-- `C₈ × C₂`, `C₁₆`, `D₈`, `Q₁₆`, semidihedral, modular. -/
def P : Fin 6 → P14 :=
  ![⟨(1, 0), by decide⟩, ⟨(1, 1), by decide⟩, ⟨(7, 0), by decide⟩, ⟨(7, 4), by decide⟩,
    ⟨(3, 0), by decide⟩, ⟨(5, 0), by decide⟩]

lemma classify {G : Type*} [Group G] (hG : Nat.card G = 16) (x : G) (hx : orderOf x = 8) :
    ∃ i, Nonempty (M (P i) ≃* G) := by
  have : Finite G := Nat.finite_of_card_ne_zero (by omega)
  have hA : Nat.card (Subgroup.zpowers x) = 8 := by rw [Nat.card_zpowers, hx]
  have hidx : (Subgroup.zpowers x).index = 2 := by
    have := (Subgroup.zpowers x).card_mul_index
    rw [hA, hG] at this
    omega
  obtain ⟨u, hu⟩ : ∃ u, u ∉ Subgroup.zpowers x := by
    by_contra h
    push Not at h
    have : Subgroup.zpowers x = ⊤ := (Subgroup.eq_top_iff' _).2 h
    rw [this, Subgroup.index_top] at hidx
    omega
  have hN : (Subgroup.zpowers x).Normal := Subgroup.normal_of_index_eq_two hidx
  have mem_pow : ∀ y ∈ Subgroup.zpowers x, ∃ n : ℕ, x ^ n = y := fun y hy =>
    (Submonoid.mem_powers_iff _ _).1 (mem_powers_iff_mem_zpowers.2 hy)
  obtain ⟨n, hn⟩ := mem_pow _ (hN.conj_mem x (Subgroup.mem_zpowers x) u)
  obtain ⟨m, hm⟩ := mem_pow _ (Subgroup.mul_self_mem_of_index_two hidx u)
  have hcast : ∀ i j : ℕ, x ^ i = x ^ j → (i : ZMod 8) = (j : ZMod 8) := by
    intro i j h
    have h' := pow_eq_pow_iff_modEq.1 h
    rw [hx] at h'
    exact (ZMod.natCast_eq_natCast_iff _ _ _).2 h'
  have hl : (n : ZMod 8) * n = 1 := by
    have h1 : (u * u) * x * (u * u)⁻¹ = x ^ (n * n) := by
      calc (u * u) * x * (u * u)⁻¹ = u * (u * x * u⁻¹) * u⁻¹ := by group
        _ = x ^ (n * n) := by rw [← hn, ← conj_pow, ← hn, pow_mul]
    have h2 : (u * u) * x * (u * u)⁻¹ = x := by
      rw [← hm, (Commute.self_pow x m).symm.eq, mul_inv_cancel_right]
    have := hcast (n * n) 1 (by rw [← h1, h2, pow_one])
    simpa using this
  have ha : (n : ZMod 8) * m = m := by
    have h1 : u * (u * u) * u⁻¹ = u * u := by group
    rw [← hm, ← conj_pow, ← hn, ← pow_mul] at h1
    simpa using hcast _ _ h1
  have key : ∀ l a : ZMod 8, l * l = 1 → l * a = a →
      ∃ i, ∃ b : ZMod 8, (P i).1.1 = l ∧ b + l * b + a = (P i).1.2 := by decide
  obtain ⟨i, b, h1, h2⟩ := key n m hl ha
  have hmod : ∀ k : ℕ, x ^ k = x ^ ((k : ZMod 8).val) := by
    intro k
    rw [ZMod.val_natCast, ← hx, pow_mod_orderOf]
  have hbm : x ^ b.val ∈ Subgroup.zpowers x := pow_mem (Subgroup.mem_zpowers x) _
  refine ⟨i, model_equiv (P i) hG x (x ^ b.val * u) hx ?_ ?_ ?_⟩
  · intro h
    exact hu ((Subgroup.mul_mem_cancel_left _ hbm).1 h)
  · have : x ^ b.val * u * x * (x ^ b.val * u)⁻¹ = x ^ b.val * (u * x * u⁻¹) * (x ^ b.val)⁻¹ := by
      group
    rw [this, ← hn, (Commute.pow_pow_self x b.val n).eq, mul_inv_cancel_right, hmod n, h1]
  · have : x ^ b.val * u * (x ^ b.val * u) =
        x ^ b.val * (u * x ^ b.val * u⁻¹) * (u * u) := by group
    rw [this, ← conj_pow, ← hn, ← hm, ← pow_mul, ← pow_add, ← pow_add,
      hmod (b.val + n * b.val + m), ← h2]
    push_cast
    rw [ZMod.natCast_zmod_val]

/-- x.grp.extensions.factor-sets.14.solution -/
theorem order16_with_c8 :
    (∀ (G : Type*) [Group G], Nat.card G = 16 → (∃ x : G, orderOf x = 8) →
      ∃ i, Nonempty (G ≃* M (P i))) ∧
    (∀ i, Nat.card (M (P i)) = 16 ∧ ∃ x : M (P i), orderOf x = 8) ∧
    (∀ i j, Nonempty (M (P i) ≃* M (P j)) → i = j) ∧
    Nonempty (M (P 0) ≃* Multiplicative (ZMod 8) × Multiplicative (ZMod 2)) ∧
    Nonempty (M (P 1) ≃* Multiplicative (ZMod 16)) ∧
    Nonempty (M (P 2) ≃* DihedralGroup 8) ∧
    Nonempty (M (P 3) ≃* QuaternionGroup 4) ∧
    (∀ i, (Finset.univ.filter fun a : M (P i) => a * a = 1 ∧ a ≠ 1).card = ![3, 1, 9, 1, 5, 3] i) ∧
    (∀ i, (∀ a b : M (P i), a * b = b * a) ↔ i = 0 ∨ i = 1) := by
  have hcard : ∀ i, Nat.card (M (P i)) = 16 := by
    intro i
    rw [Nat.card_congr M.equivProd, Nat.card_prod, Nat.card_zmod]
    simp
  refine ⟨?_, fun i => ⟨hcard i, ⟨1, false⟩, ?_⟩, ?_, ?_, ?_, ?_, ?_, by decide, by decide⟩
  · rintro G _ hG ⟨x, hx⟩
    obtain ⟨i, ⟨e⟩⟩ := classify hG x hx
    exact ⟨i, ⟨e.symm⟩⟩
  · have h : ∀ i, (⟨1, false⟩ : M (P i)) ^ (2 ^ 3) = 1 ∧ ¬ (⟨1, false⟩ : M (P i)) ^ (2 ^ 2) = 1 := by
      decide
    exact orderOf_eq_prime_pow (p := 2) (n := 2) (h i).2 (h i).1
  · rintro i j ⟨e⟩
    let inv : Fin 6 → Bool × ℕ := fun k =>
      (decide (∀ a b : M (P k), a * b = b * a),
        (Finset.univ.filter fun a : M (P k) => a * a = 1 ∧ a ≠ 1).card)
    have hinv : Function.Injective inv := by decide
    apply hinv
    refine Prod.ext ?_ ?_
    · refine decide_eq_decide.2 ⟨fun h a b => ?_, fun h a b => ?_⟩
      · apply e.symm.injective
        simpa using h (e.symm a) (e.symm b)
      · apply e.injective
        simpa using h (e a) (e b)
    · change (Finset.univ.filter fun a : M (P i) => a * a = 1 ∧ a ≠ 1).card =
        (Finset.univ.filter fun a : M (P j) => a * a = 1 ∧ a ≠ 1).card
      refine Finset.card_equiv e.toEquiv (fun a => ?_)
      simp [← map_mul]
  · have key : Nonempty (M (P 0) ≃* Multiplicative (ZMod 8) × Multiplicative (ZMod 2)) := by
      have hG : Nat.card (Multiplicative (ZMod 8) × Multiplicative (ZMod 2)) = 16 := by
        rw [Nat.card_eq_fintype_card]; rfl
      refine model_equiv (P 0) hG (.ofAdd 1, 1) (1, .ofAdd 1) ?_ ?_ ?_ ?_
      · exact orderOf_eq_prime_pow (p := 2) (n := 2) (by decide) (by decide)
      · rintro ⟨k, hk⟩
        have := congrArg Prod.snd hk
        simp at this
        exact absurd this (by decide)
      · decide
      · decide
    exact key
  · refine model_equiv (P 1) (by simp) (.ofAdd 2) (.ofAdd 1) ?_ ?_ ?_ ?_
    · exact orderOf_eq_prime_pow (p := 2) (n := 2) (by decide) (by decide)
    · intro h
      obtain ⟨k, hk⟩ := h
      have h2 : ∀ y : Multiplicative (ZMod 16), y ^ 8 = 1 → y ≠ .ofAdd 1 := by decide
      refine h2 _ ?_ hk
      change ((Multiplicative.ofAdd (2 : ZMod 16)) ^ k) ^ (8 : ℕ) = 1
      rw [← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast]
      have : (Multiplicative.ofAdd (2 : ZMod 16)) ^ (8 : ℕ) = 1 := by decide
      rw [this, one_zpow]
    · decide
    · decide
  · refine model_equiv (P 2) (by rw [DihedralGroup.nat_card]) (.r 1) (.sr 0)
      (DihedralGroup.orderOf_r_one) ?_ (by decide) (by decide)
    rintro ⟨k, hk⟩
    simp at hk
  · refine model_equiv (P 3) (by rw [Nat.card_eq_fintype_card, QuaternionGroup.card])
      (.a 1) (.xa 0) (QuaternionGroup.orderOf_a_one) ?_ (by decide) (by decide)
    rintro ⟨k, hk⟩
    have h2 : ∀ k : ℕ, (QuaternionGroup.a 1 : QuaternionGroup 4) ^ k ≠ .xa 0 := by
      intro k h
      rw [QuaternionGroup.a_one_pow] at h
      cases h
    have : QuaternionGroup.xa 0 ∈ Subgroup.zpowers (QuaternionGroup.a 1 : QuaternionGroup 4) :=
      ⟨k, hk⟩
    rw [← mem_powers_iff_mem_zpowers, Submonoid.mem_powers_iff] at this
    obtain ⟨j, hj⟩ := this
    exact h2 j hj

/-! ### Mixed sheet, exercise 1 -/

/-- The non-abelian group of order 21: `a` in `ℤ/7`, `i` in `ℤ/3`. -/
structure G21 where
  a : ZMod 7
  i : ZMod 3
deriving DecidableEq

namespace G21

def c (i : ZMod 3) : ZMod 7 := 2 ^ i.val

lemma c_add : ∀ i j, c (i + j) = c i * c j := by decide
lemma c_zero : c 0 = 1 := by decide

instance : Mul G21 := ⟨fun x y => ⟨x.a + c x.i * y.a, x.i + y.i⟩⟩
instance : One G21 := ⟨⟨0, 0⟩⟩
instance : Inv G21 := ⟨fun x => ⟨-(c (-x.i) * x.a), -x.i⟩⟩

lemma mul_def (x y : G21) : x * y = ⟨x.a + c x.i * y.a, x.i + y.i⟩ := rfl
lemma one_def : (1 : G21) = ⟨0, 0⟩ := rfl

instance : Group G21 :=
  Group.ofLeftAxioms
    (fun x y z => by
      simp only [mul_def, c_add, G21.mk.injEq]
      exact ⟨by ring, add_assoc _ _ _⟩)
    (fun x => by simp [mul_def, one_def, c_zero])
    (fun x => by simp [Inv.inv, mul_def, one_def])

end G21

/-- x.grp.extensions.mixed-sheet.01.solution (a) -/
theorem sheet_a (G : Type*) [Group G] (N : Subgroup G) [N.Normal]
    (e1 : N ≃* Multiplicative (ZMod 7)) (e2 : G ⧸ N ≃* Multiplicative (ZMod 5)) :
    Nonempty (G ≃* Multiplicative (ZMod 35)) := by
  have : Finite N := Finite.of_equiv _ e1.symm.toEquiv
  have : Finite (G ⧸ N) := Finite.of_equiv _ e2.symm.toEquiv
  have : Finite G := Finite.of_equiv _ (Subgroup.groupEquivQuotientProdSubgroup (s := N)).symm
  have hN : Nat.card N = 7 := by rw [Nat.card_congr e1.toEquiv]; simp
  have hQ : Nat.card (G ⧸ N) = 5 := by rw [Nat.card_congr e2.toEquiv]; simp
  have hG : Nat.card G = 35 := by
    rw [Subgroup.card_eq_card_quotient_mul_card_subgroup N, hN, hQ]
  have : IsCyclic N := isCyclic_of_prime_card (p := 7) (hp := ⟨by norm_num⟩) hN
  have haut : Nat.card (MulAut N) = 6 := by
    rw [IsCyclic.card_mulAut, hN]; decide
  let φ : G →* MulAut N := MulAut.conjNormal
  have hr : Nat.card φ.range = 1 := by
    have h1 : Nat.card φ.range ∣ 35 := hG ▸ Subgroup.card_range_dvd φ
    have h2 : Nat.card φ.range ∣ 6 := haut ▸ Subgroup.card_subgroup_dvd_card _
    have := Nat.dvd_gcd h1 h2
    exact Nat.dvd_one.1 this
  have hcent : N ≤ Subgroup.center G := by
    intro n hn
    rw [Subgroup.mem_center_iff]
    intro g
    have h1 : φ g = 1 := by
      have := (Subgroup.card_eq_one.1 hr)
      exact (Subgroup.eq_bot_iff_forall _).1 this _ ⟨g, rfl⟩
    have := congrArg (fun f : MulAut N => (f ⟨n, hn⟩ : G)) h1
    simp [φ, MulAut.conjNormal_apply] at this
    exact mul_inv_eq_iff_eq_mul.1 this
  have : IsCyclic (G ⧸ N) := isCyclic_of_prime_card (p := 5) (hp := ⟨by norm_num⟩) hQ
  have hcomm : ∀ a b : G, a * b = b * a :=
    fun a b => (commGroupOfCyclicCenterQuotient (QuotientGroup.mk' N)
      (by rw [QuotientGroup.ker_mk']; exact hcent)).mul_comm a b
  have : Fact (Nat.Prime 7) := ⟨by norm_num⟩
  have : Fact (Nat.Prime 5) := ⟨by norm_num⟩
  obtain ⟨x, hx⟩ := exists_prime_orderOf_dvd_card' (G := G) 7 (by rw [hG]; norm_num)
  obtain ⟨y, hy⟩ := exists_prime_orderOf_dvd_card' (G := G) 5 (by rw [hG]; norm_num)
  have hxy : orderOf (x * y) = 35 := by
    rw [Commute.orderOf_mul_eq_mul_orderOf_of_coprime (hcomm x y) (by rw [hx, hy]; norm_num),
      hx, hy]
  have : IsCyclic G := isCyclic_of_orderOf_eq_card (x * y) (by rw [hxy, hG])
  exact ⟨mulEquivOfCyclicCardEq (by rw [hG]; simp)⟩

/-- x.grp.extensions.mixed-sheet.01.solution (b) -/
theorem sheet_b :
    ∃ (ι : Multiplicative (ZMod 7) →* G21) (π : G21 →* Multiplicative (ZMod 3)),
      Function.Injective ι ∧ Function.Surjective π ∧ ι.range = π.ker ∧
      ¬ ∀ x y : G21, x * y = y * x := by
  let ι : Multiplicative (ZMod 7) →* G21 := MonoidHom.mk' (fun a => ⟨a.toAdd, 0⟩) (fun a b => by
    simp [G21.mul_def, G21.c_zero])
  let π : G21 →* Multiplicative (ZMod 3) := MonoidHom.mk' (fun x => .ofAdd x.i) (fun _ _ => rfl)
  refine ⟨ι, π, fun a b h => congrArg G21.a h, fun q => ⟨⟨0, q.toAdd⟩, rfl⟩, ?_, ?_⟩
  · ext x
    constructor
    · rintro ⟨a, rfl⟩
      rfl
    · intro h
      have h' : x.i = 0 := Multiplicative.ofAdd.injective (MonoidHom.mem_ker.1 h)
      refine ⟨.ofAdd x.a, ?_⟩
      cases x
      simp_all [ι]
  · intro h
    exact absurd (h ⟨1, 0⟩ ⟨0, 1⟩) (by decide)

/-- x.grp.extensions.mixed-sheet.01.solution (c): `S₃`, `A₃` and a transposition -/
theorem sheet_c :
    ∃ K : Subgroup (Equiv.Perm (Fin 3)), Subgroup.IsComplement' (alternatingGroup (Fin 3)) K ∧
      ¬ ∃ ρ : Equiv.Perm (Fin 3) →* alternatingGroup (Fin 3), ∀ n : alternatingGroup (Fin 3),
        ρ n = n := by
  refine ⟨Subgroup.zpowers (Equiv.swap 0 1), ?_, ?_⟩
  · have h2 : Nat.card (Subgroup.zpowers (Equiv.swap (0 : Fin 3) 1)) = 2 := by
      rw [Nat.card_zpowers]
      exact orderOf_eq_prime (by decide) (by decide)
    have h3 : Nat.card (alternatingGroup (Fin 3)) = 3 := by
      rw [nat_card_alternatingGroup, Nat.card_eq_fintype_card, Fintype.card_fin]; decide
    refine Subgroup.isComplement'_of_coprime ?_ ?_
    · rw [h2, h3, Nat.card_eq_fintype_card, Fintype.card_perm, Fintype.card_fin]; decide
    · rw [h2, h3]; decide
  · rintro ⟨ρ, hρ⟩
    have h3 : ∀ x : alternatingGroup (Fin 3), x ^ 3 = 1 := by decide
    have hsw : ∀ s : Equiv.Perm (Fin 3), s ^ 2 = 1 → ρ s = 1 := by
      intro s hs
      have h2 : ρ s ^ 2 = 1 := by rw [← map_pow, hs, map_one]
      have := h3 (ρ s)
      rw [pow_succ, h2, one_mul] at this
      exact this
    let c : Equiv.Perm (Fin 3) := Equiv.swap 0 1 * Equiv.swap 1 2
    have hc : c ∈ alternatingGroup (Fin 3) := by
      rw [Equiv.Perm.mem_alternatingGroup]; decide
    have h1 : ρ c = 1 := by
      rw [map_mul, hsw _ (by decide), hsw _ (by decide), mul_one]
    have := hρ ⟨c, hc⟩
    rw [h1] at this
    have h4 : (1 : Equiv.Perm (Fin 3)) = c := congrArg Subtype.val this
    exact absurd h4 (by decide)

/-- x.grp.extensions.mixed-sheet.01.solution (d) -/
theorem sheet_d {G G' Q A : Type*} [Group G] [Group G'] [Group Q] [CommGroup A]
    [MulDistribMulAction Q A]
    (ι : A →* G) (π : G →* Q) (hi : Function.Injective ι) (hex : ι.range = π.ker)
    (σ : Q →* G) (hσ : ∀ x, π (σ x) = x) (hact : ∀ x a, σ x * ι a * (σ x)⁻¹ = ι (x • a))
    (ι' : A →* G') (π' : G' →* Q) (hi' : Function.Injective ι') (hex' : ι'.range = π'.ker)
    (σ' : Q →* G') (hσ' : ∀ x, π' (σ' x) = x)
    (hact' : ∀ x a, σ' x * ι' a * (σ' x)⁻¹ = ι' (x • a)) :
    ∃ e : G ≃* G', (∀ a, e (ι a) = ι' a) ∧ ∀ g, π' (e g) = π g := by
  have hπι : ∀ a, π (ι a) = 1 := fun a => by
    have : ι a ∈ π.ker := hex ▸ ⟨a, rfl⟩
    exact this
  have hπι' : ∀ a, π' (ι' a) = 1 := fun a => by
    have : ι' a ∈ π'.ker := hex' ▸ ⟨a, rfl⟩
    exact this
  have dec : ∀ g : G, ∃ a, g = ι a * σ (π g) := by
    intro g
    have : g * (σ (π g))⁻¹ ∈ π.ker := by
      rw [MonoidHom.mem_ker, map_mul, map_inv, hσ, mul_inv_cancel]
    rw [← hex] at this
    obtain ⟨a, ha⟩ := this
    exact ⟨a, by rw [ha]; group⟩
  choose α hα using dec
  have αspec : ∀ a x, α (ι a * σ x) = a := by
    intro a x
    have h := hα (ι a * σ x)
    rw [map_mul π, hπι, hσ, one_mul] at h
    exact hi (mul_right_cancel h).symm
  let F : G → G' := fun g => ι' (α g) * σ' (π g)
  have Fspec : ∀ a x, F (ι a * σ x) = ι' a * σ' x := by
    intro a x
    simp only [F, αspec, map_mul π, hπι, hσ, one_mul]
  have mulform : ∀ (a b : A) (x y : Q), (ι a * σ x) * (ι b * σ y) = ι (a * x • b) * σ (x * y) := by
    intro a b x y
    rw [map_mul ι, ← hact x, map_mul σ]; group
  have mulform' : ∀ (a b : A) (x y : Q),
      (ι' a * σ' x) * (ι' b * σ' y) = ι' (a * x • b) * σ' (x * y) := by
    intro a b x y
    rw [map_mul ι', ← hact' x, map_mul σ']; group
  have Fmul : ∀ g h, F (g * h) = F g * F h := by
    intro g h
    rw [hα g, hα h, mulform, Fspec, Fspec, Fspec, mulform']
  have hFπ : ∀ g, π' (F g) = π g := fun g => by
    simp only [F, map_mul π', hπι', hσ', one_mul]
  have bij : Function.Bijective F := by
    constructor
    · intro g h e
      have hq : π g = π h := by rw [← hFπ g, ← hFπ h, e]
      have ha : α g = α h := by
        simp only [F, hq] at e
        exact hi' (mul_right_cancel e)
      rw [hα g, hα h, ha, hq]
    · intro g'
      have : g' * (σ' (π' g'))⁻¹ ∈ π'.ker := by
        rw [MonoidHom.mem_ker, map_mul, map_inv, hσ', mul_inv_cancel]
      rw [← hex'] at this
      obtain ⟨a, ha⟩ := this
      refine ⟨ι a * σ (π' g'), ?_⟩
      rw [Fspec, ha]; group
  refine ⟨MulEquiv.ofBijective (MonoidHom.mk' F Fmul) bij, fun a => ?_, hFπ⟩
  change F (ι a) = ι' a
  simpa using Fspec a 1

/-- x.grp.extensions.mixed-sheet.01.solution (e) -/
theorem sheet_e :
    ∃ (ι : Multiplicative (ZMod 3) →* Multiplicative (ZMod 9))
      (π π' : Multiplicative (ZMod 9) →* Multiplicative (ZMod 3)),
      Function.Injective ι ∧ Function.Surjective π ∧ Function.Surjective π' ∧
      ι.range = π.ker ∧ ι.range = π'.ker ∧
      (¬ ∃ σ : Multiplicative (ZMod 3) →* Multiplicative (ZMod 9), ∀ x, π (σ x) = x) ∧
      (¬ ∃ σ : Multiplicative (ZMod 3) →* Multiplicative (ZMod 9), ∀ x, π' (σ x) = x) ∧
      ¬ ∃ e : Multiplicative (ZMod 9) ≃* Multiplicative (ZMod 9),
        (∀ n, e (ι n) = ι n) ∧ ∀ g, π' (e g) = π g := by
  let ι : Multiplicative (ZMod 3) →* Multiplicative (ZMod 9) :=
    MonoidHom.mk' (fun n => .ofAdd (3 * (n.toAdd.val : ZMod 9))) (by decide)
  let π : Multiplicative (ZMod 9) →* Multiplicative (ZMod 3) :=
    (ZMod.castHom (show 3 ∣ 9 by norm_num) (ZMod 3)).toAddMonoidHom.toMultiplicative
  let π' : Multiplicative (ZMod 9) →* Multiplicative (ZMod 3) := invMonoidHom.comp π
  have ex : ∀ g : Multiplicative (ZMod 9), (∃ n, ι n = g) ↔ π g = 1 := by decide
  have ex' : ∀ g : Multiplicative (ZMod 9), (∃ n, ι n = g) ↔ π' g = 1 := by decide
  have gen : ∀ y : Multiplicative (ZMod 9), y ^ 3 = 1 → π y = 1 := by decide
  have ns : ∀ σ : Multiplicative (ZMod 3) →* Multiplicative (ZMod 9), π (σ (.ofAdd 1)) = 1 := by
    intro σ
    apply gen
    have : (Multiplicative.ofAdd (1 : ZMod 3)) ^ 3 = 1 := by decide
    rw [← map_pow, this, map_one]
  refine ⟨ι, π, π', by decide, by decide, by decide, ?_, ?_, ?_, ?_, ?_⟩
  · ext g; exact ex g
  · ext g; exact ex' g
  · rintro ⟨σ, hσ⟩
    have := hσ (.ofAdd 1)
    rw [ns σ] at this
    exact absurd this (by decide)
  · rintro ⟨σ, hσ⟩
    have := hσ (.ofAdd 1)
    change (π (σ (.ofAdd 1)))⁻¹ = _ at this
    rw [ns σ] at this
    exact absurd this (by decide)
  · rintro ⟨e, h1, h2⟩
    have key : ∀ m : Multiplicative (ZMod 9), m ^ 3 = ι (.ofAdd 1) → π' m ≠ π (.ofAdd 1) := by
      decide
    refine key (e (.ofAdd 1)) ?_ (h2 _)
    have : (Multiplicative.ofAdd (1 : ZMod 9)) ^ 3 = ι (.ofAdd 1) := by decide
    rw [← map_pow, this, h1]

/-- x.grp.extensions.mixed-sheet.01.solution (f) -/
theorem sheet_f :
    Nat.card (GL (Fin 2) (ZMod 3)) = 48 ∧
    (∀ z : GL (Fin 2) (ZMod 3), z ∈ Subgroup.center (GL (Fin 2) (ZMod 3)) ↔ z = 1 ∨ z = -1) ∧
    ¬ ∃ K : Subgroup (GL (Fin 2) (ZMod 3)),
      Subgroup.IsComplement' (Subgroup.center (GL (Fin 2) (ZMod 3))) K := by
  have hcard : Nat.card (GL (Fin 2) (ZMod 3)) = 48 := by
    have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
    rw [Matrix.card_GL_field]
    simp [Fin.prod_univ_two]
  let x : GL (Fin 2) (ZMod 3) := ⟨!![1, 1; 0, 1], !![1, -1; 0, 1], by decide, by decide⟩
  let g : GL (Fin 2) (ZMod 3) := ⟨!![0, -1; 1, 0], !![0, 1; -1, 0], by decide, by decide⟩
  have key : ∀ a b c d : ZMod 3, !![a, b; c, d] * !![1, 1; 0, 1] = !![1, 1; 0, 1] * !![a, b; c, d] →
      !![a, b; c, d] * !![0, -1; 1, 0] = !![0, -1; 1, 0] * !![a, b; c, d] →
      a * d - b * c ≠ 0 → !![a, b; c, d] = 1 ∨ !![a, b; c, d] = -1 := by decide
  have hcenter : ∀ z : GL (Fin 2) (ZMod 3),
      z ∈ Subgroup.center (GL (Fin 2) (ZMod 3)) ↔ z = 1 ∨ z = -1 := by
    intro z
    constructor
    · intro h
      rw [Subgroup.mem_center_iff] at h
      have h1 := congrArg Units.val (h x)
      have h2 := congrArg Units.val (h g)
      rw [Units.val_mul, Units.val_mul] at h1 h2
      have hd : (z.1).det ≠ 0 := ((Matrix.isUnit_iff_isUnit_det _).1 z.isUnit).ne_zero
      rw [Matrix.det_fin_two] at hd
      have := key (z.1 0 0) (z.1 0 1) (z.1 1 0) (z.1 1 1)
      rw [← Matrix.eta_fin_two] at this
      rcases this h1.symm h2.symm hd with h | h
      · exact Or.inl (Units.ext h)
      · exact Or.inr (Units.ext (by rw [h, Units.val_neg, Units.val_one]))
    · rintro (rfl | rfl)
      · exact one_mem _
      · rw [Subgroup.mem_center_iff]
        intro y
        rw [mul_neg_one, neg_one_mul]
  refine ⟨hcard, hcenter, ?_⟩
  rintro ⟨K, hK⟩
  have h2 : Nat.card (Subgroup.center (GL (Fin 2) (ZMod 3))) = 2 := by
    have : (Subgroup.center (GL (Fin 2) (ZMod 3)) : Set (GL (Fin 2) (ZMod 3))) = {1, -1} := by
      ext z; exact hcenter z
    have h1 : (1 : GL (Fin 2) (ZMod 3)) ≠ -1 := by
      intro h
      exact absurd (congrArg Units.val h) (by decide)
    rw [← SetLike.coe_sort_coe, this, Nat.card_coe_set_eq, Set.ncard_pair h1]
  have hidx : K.index = 2 := by rw [hK.index_eq_card, h2]
  have hg : g * g = -1 := Units.ext (by
    rw [Units.val_mul, Units.val_neg, Units.val_one]; decide)
  have hmem : (-1 : GL (Fin 2) (ZMod 3)) ∈ K := hg ▸ Subgroup.mul_self_mem_of_index_two hidx g
  have := Subgroup.disjoint_def.1 hK.disjoint ((hcenter _).2 (Or.inr rfl)) hmem
  exact absurd (congrArg Units.val this) (by decide)

/-- x.grp.extensions.mixed-sheet.01.solution: all six parts. -/
theorem mixed_sheet_01 : type_of% @sheet_a ∧ type_of% sheet_b ∧ type_of% sheet_c ∧
    type_of% @sheet_d ∧ type_of% sheet_e ∧ type_of% sheet_f :=
  ⟨@sheet_a, sheet_b, sheet_c, @sheet_d, sheet_e, sheet_f⟩

end Arche.Lessons.Sol.L5.B13
