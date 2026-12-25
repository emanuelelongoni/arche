import Mathlib.Analysis.Complex.Isometry
import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
import Mathlib.RingTheory.RootsOfUnity.Complex
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic

/-!
# The automorphisms of the group of the pentagon

The plane is `ℂ`, and the regular `n`-gon has the `n`-th roots of unity as corners.
-/

namespace Arche.Lessons.Next.N2Self.Pentagon

open Equiv ComplexConjugate

/-! ## Step 1: the decagon -/

/-- The corners of the regular `n`-gon: the `n`-th roots of unity. -/
def Corners (n : ℕ) : Set ℂ := {ζ | ζ ^ n = 1}

/-- The group `D_n` of the regular `n`-gon: the linear isometries of the plane that carry the set
of corners onto itself. -/
def Poly (n : ℕ) : Subgroup (ℂ ≃ₗᵢ[ℝ] ℂ) where
  carrier := {f | ∀ ζ, f ζ ∈ Corners n ↔ ζ ∈ Corners n}
  one_mem' _ := Iff.rfl
  mul_mem' hf hg ζ := (hf _).trans (hg ζ)
  inv_mem' {f} hf ζ := by
    have h := hf (f⁻¹ ζ)
    rw [show f (f⁻¹ ζ) = ζ from f.apply_symm_apply ζ] at h
    exact h.symm

/-- The map `x ↦ a x` (a turn), or `x ↦ a x̄` (a reflection in a line through the centre). -/
noncomputable def motion (a : Circle) : Bool → (ℂ ≃ₗᵢ[ℝ] ℂ)
  | false => rotation a
  | true => Complex.conjLIE.trans (rotation a)

theorem motion_false (a : Circle) (x : ℂ) : motion a false x = a * x := rfl
theorem motion_true (a : Circle) (x : ℂ) : motion a true x = a * conj x := rfl

/-- Every linear isometry of the plane is a turn or a reflection. -/
theorem motion_surj (f : ℂ ≃ₗᵢ[ℝ] ℂ) : ∃ a b, f = motion a b := by
  obtain ⟨a, h | h⟩ := linear_isometry_complex f
  · exact ⟨a, false, h⟩
  · exact ⟨a, true, h⟩

theorem motion_one (a : Circle) (b : Bool) : motion a b 1 = a := by
  cases b
  · rw [motion_false, mul_one]
  · rw [motion_true, map_one, mul_one]

theorem motion_inj {a a' : Circle} {b b' : Bool} (h : motion a b = motion a' b') :
    a = a' ∧ b = b' := by
  have ha : a = a' := by
    apply Circle.ext
    rw [← motion_one a b, h, motion_one]
  subst ha
  refine ⟨rfl, ?_⟩
  have hI := congrArg (fun f : ℂ ≃ₗᵢ[ℝ] ℂ => f Complex.I) h
  have ne : Complex.I ≠ -Complex.I := by
    intro h
    have := congrArg Complex.im h
    norm_num at this
  cases b <;> cases b' <;>
    simp only [motion_false, motion_true, Complex.conj_I, mul_right_inj' a.coe_ne_zero] at hI
  · rfl
  · exact absurd hI ne
  · exact absurd hI.symm ne
  · rfl

/-- A turn or reflection belongs to `D_n` exactly when it carries the corner `1` to a corner. -/
theorem motion_mem {n : ℕ} (a : Circle) (b : Bool) : motion a b ∈ Poly n ↔ (a : ℂ) ^ n = 1 := by
  constructor
  · intro h
    have := (h 1).mpr (one_pow n)
    rwa [motion_one] at this
  · intro h ζ
    change (motion a b ζ) ^ n = 1 ↔ ζ ^ n = 1
    cases b
    · rw [motion_false, mul_pow, h, one_mul]
    · rw [motion_true, mul_pow, h, one_mul, ← map_pow]
      exact map_eq_one_iff _ (RingHom.injective _)

/-- The corner of the regular `n`-gon with number `k`, the number `exp(2πik/n)`. -/
noncomputable def corner (n : ℕ) [NeZero n] (k : ZMod n) : ℂ := ZMod.stdAddChar k

theorem corner_add {n : ℕ} [NeZero n] (j k : ZMod n) :
    corner n (j + k) = corner n j * corner n k := AddChar.map_add_eq_mul _ _ _

theorem corner_zero {n : ℕ} [NeZero n] : corner n 0 = 1 := AddChar.map_zero_eq_one _

theorem corner_nat {n : ℕ} [NeZero n] (k : ℕ) :
    corner n k = Complex.exp (2 * Real.pi * Complex.I * k / n) := by
  have := ZMod.stdAddChar_coe (N := n) (k : ℤ)
  simpa [corner] using this

theorem corner_neg {n : ℕ} [NeZero n] (k : ZMod n) : corner n (-k) = conj (corner n k) := by
  obtain ⟨k, rfl⟩ := ZMod.natCast_zmod_surjective k
  have h : corner n (-(k : ZMod n)) * corner n k = 1 := by
    rw [← corner_add, neg_add_cancel, corner_zero]
  rw [eq_inv_of_mul_eq_one_left h, Complex.inv_eq_conj]
  exact AddChar.norm_apply _ _

/-- The corners of the pentagon are every second corner of the decagon. -/
theorem second (k : ℕ) : corner 5 k = corner 10 (2 * k : ℕ) := by
  rw [corner_nat, corner_nat]
  congr 1
  push_cast
  ring

theorem corner_pow {n : ℕ} [NeZero n] (k : ZMod n) : corner n k ^ n = 1 := by
  rw [corner, ← AddChar.map_nsmul_eq_pow, nsmul_eq_mul, CharP.cast_eq_zero, zero_mul,
    AddChar.map_zero_eq_one]

/-- The numbers name each corner exactly once. -/
theorem corner_bij (n : ℕ) [NeZero n] : Set.BijOn (corner n) Set.univ (Corners n) := by
  refine ⟨fun k _ => corner_pow k, ZMod.injective_stdAddChar.injOn, fun ζ hζ => ?_⟩
  have prim := Complex.isPrimitiveRoot_exp n (NeZero.ne n)
  obtain ⟨k, _, hk⟩ := prim.eq_pow_of_pow_eq_one hζ
  refine ⟨(k : ZMod n), trivial, ?_⟩
  rw [corner_nat, ← hk, ← Complex.exp_natCast_mul]
  congr 1
  ring

/-- `D_n` has `2n` elements. -/
theorem card_poly (n : ℕ) [NeZero n] : Nat.card (Poly n) = 2 * n := by
  have coe (k : ZMod n) : (ZMod.toCircle k : ℂ) = corner n k := (ZMod.stdAddChar_apply k).symm
  let F : ZMod n × Bool → Poly n := fun p =>
    ⟨motion (ZMod.toCircle p.1) p.2, (motion_mem _ _).mpr (coe p.1 ▸ corner_pow p.1)⟩
  have hF : Function.Bijective F := by
    constructor
    · rintro ⟨k, b⟩ ⟨k', b'⟩ h
      obtain ⟨h1, h2⟩ := motion_inj (congrArg Subtype.val h)
      exact Prod.ext (ZMod.injective_toCircle h1) h2
    · rintro ⟨f, hf⟩
      obtain ⟨a, b, rfl⟩ := motion_surj f
      obtain ⟨k, -, hk⟩ := (corner_bij n).2.2 ((motion_mem a b).mp hf)
      obtain rfl : ZMod.toCircle k = a := Circle.ext ((coe k).trans hk)
      exact ⟨(k, b), rfl⟩
  rw [← Nat.card_congr (Equiv.ofBijective F hF), Nat.card_prod, Nat.card_zmod,
    Nat.card_eq_fintype_card, Fintype.card_bool, mul_comm]

/-- The half turn `z` of the plane. -/
noncomputable def z : ℂ ≃ₗᵢ[ℝ] ℂ := motion (-1) false

theorem z_apply (x : ℂ) : z x = -x := by
  rw [z, motion_false, Circle.coe_neg, Circle.coe_one, neg_one_mul]

theorem z_mem : z ∈ Poly 10 := (motion_mem _ _).mpr (by
  rw [Circle.coe_neg, Circle.coe_one]; norm_num)

/-- `z` does not belong to `D_5`, because `5` is odd. -/
theorem z_not_mem : z ∉ Poly 5 := fun h => by
  have := (motion_mem _ _).mp h
  rw [Circle.coe_neg, Circle.coe_one] at this
  norm_num at this

/-- `z` commutes with all turns and reflections. -/
theorem z_comm (f : ℂ ≃ₗᵢ[ℝ] ℂ) : z * f = f * z := by
  ext x
  change z (f x) = f (z x)
  rw [z_apply, z_apply, map_neg]

/-- The pentagon's group lies in that of the decagon. -/
theorem five_le_ten : Poly 5 ≤ Poly 10 := by
  intro f hf
  obtain ⟨a, b, rfl⟩ := motion_surj f
  rw [motion_mem] at hf ⊢
  rw [show 10 = 5 * 2 from rfl, pow_mul, hf, one_pow]

/-- Every element of `D_10` is `d` or `d z` with `d` in `D_5`, because `20 = 2 · 10`. -/
theorem decagon_cases {g : ℂ ≃ₗᵢ[ℝ] ℂ} (hg : g ∈ Poly 10) :
    ∃ d ∈ Poly 5, g = d ∨ g = d * z := by
  have : Finite (Poly 5) := Nat.finite_of_card_ne_zero (by rw [card_poly]; norm_num)
  have : Finite (Poly 10) := Nat.finite_of_card_ne_zero (by rw [card_poly]; norm_num)
  let F : Poly 5 × Bool → Poly 10 := fun p =>
    ⟨p.1 * bif p.2 then z else 1, mul_mem (five_le_ten p.1.2) (by
      cases p.2
      · exact one_mem _
      · exact z_mem)⟩
  have inj : Function.Injective F := by
    rintro ⟨d, b⟩ ⟨d', b'⟩ h
    have h' : (d : ℂ ≃ₗᵢ[ℝ] ℂ) * (bif b then z else 1) = d' * bif b' then z else 1 :=
      congrArg Subtype.val h
    cases b <;> cases b' <;> simp only [Bool.cond_true, Bool.cond_false, mul_one] at h'
    · exact Prod.ext (Subtype.ext h') rfl
    · exact absurd ((mul_mem_cancel_left d'.2).mp (h' ▸ d.2)) z_not_mem
    · exact absurd ((mul_mem_cancel_left d.2).mp (h' ▸ d'.2)) z_not_mem
    · exact Prod.ext (Subtype.ext (mul_right_cancel h')) rfl
  have bij := (Nat.bijective_iff_injective_and_card F).mpr ⟨inj, by
    rw [Nat.card_prod, card_poly, card_poly, Nat.card_eq_fintype_card, Fintype.card_bool]⟩
  obtain ⟨⟨d, b⟩, h⟩ := bij.2 ⟨g, hg⟩
  have h' : (d : ℂ ≃ₗᵢ[ℝ] ℂ) * (bif b then z else 1) = g := congrArg Subtype.val h
  refine ⟨d, d.2, ?_⟩
  cases b
  · left; rw [← h']; exact (mul_one _).symm
  · right; exact h'.symm

/-- Part (a): on `D_5` conjugation by an element of `D_10` is conjugation by an element of `D_5`. -/
theorem partA {g : ℂ ≃ₗᵢ[ℝ] ℂ} (hg : g ∈ Poly 10) :
    ∃ d ∈ Poly 5, ∀ x ∈ Poly 5, g * x * g⁻¹ = d * x * d⁻¹ := by
  obtain ⟨d, hd, rfl | rfl⟩ := decagon_cases hg
  · exact ⟨g, hd, fun _ _ => rfl⟩
  · refine ⟨d, hd, fun x _ => ?_⟩
    calc d * z * x * (d * z)⁻¹ = d * (z * x) * z⁻¹ * d⁻¹ := by group
      _ = d * (x * z) * z⁻¹ * d⁻¹ := by rw [z_comm]
      _ = d * x * d⁻¹ := by group

/-! ## The numbers modulo 5 -/

/-- The permutation `x ↦ a x + b` of the numbers modulo `5`. -/
def aff (a : (ZMod 5)ˣ) (b : ZMod 5) : Perm (ZMod 5) where
  toFun x := a * x + b
  invFun x := ↑a⁻¹ * (x - b)
  left_inv x := by simp
  right_inv x := by simp

theorem aff_apply (a : (ZMod 5)ˣ) (b x : ZMod 5) : aff a b x = a * x + b := rfl

theorem aff_mul (a a' : (ZMod 5)ˣ) (b b' : ZMod 5) :
    aff a b * aff a' b' = aff (a * a') (a * b' + b) := by
  ext1 x
  simp only [Perm.mul_apply, aff_apply, Units.val_mul]
  ring

theorem aff_one : aff 1 0 = 1 := by
  ext1 x
  simp [aff_apply]

theorem aff_inj {a a' : (ZMod 5)ˣ} {b b' : ZMod 5} (h : aff a b = aff a' b') :
    a = a' ∧ b = b' := by
  have h0 := congrArg (fun f : Perm (ZMod 5) => f 0) h
  have h1 := congrArg (fun f : Perm (ZMod 5) => f 1) h
  simp only [aff_apply, mul_zero, zero_add, mul_one] at h0 h1
  subst h0
  exact ⟨Units.ext (add_right_cancel h1), rfl⟩

/-- The turn `r(x) = x + 1`. -/
def r : Perm (ZMod 5) := aff 1 1

/-- The reflection `s(x) = -x`. -/
def s : Perm (ZMod 5) := aff (-1) 0

theorem r_apply (x : ZMod 5) : r x = x + 1 := by simp [r, aff_apply]
theorem s_apply (x : ZMod 5) : s x = -x := by simp [s, aff_apply]

/-- `D_5` as the group of permutations generated by `r` and `s`. -/
def D : Subgroup (Perm (ZMod 5)) := Subgroup.closure {r, s}

theorem r_mem : r ∈ D := Subgroup.subset_closure (Or.inl rfl)
theorem s_mem : s ∈ D := Subgroup.subset_closure (Or.inr rfl)

theorem r_pow (k : ℕ) : r ^ k = aff 1 k := by
  induction k with
  | zero => rw [pow_zero, Nat.cast_zero, aff_one]
  | succ k ih => rw [pow_succ', ih, r, aff_mul]; simp

theorem turn_mem (c : ZMod 5) : aff 1 c ∈ D := by
  have := pow_mem r_mem c.val
  rwa [r_pow, ZMod.natCast_zmod_val] at this

theorem refl_mem (c : ZMod 5) : aff (-1) c ∈ D := by
  have := mul_mem (turn_mem c) s_mem
  rwa [s, aff_mul, one_mul, mul_zero, zero_add] at this

/-- The elements of `D_5` are the turns `x ↦ x + c` and the reflections `x ↦ -x + c`. -/
theorem mem_D {g : Perm (ZMod 5)} : g ∈ D ↔ ∃ c, g = aff 1 c ∨ g = aff (-1) c := by
  constructor
  · intro hg
    have step (a : (ZMod 5)ˣ) (b : ZMod 5) (h : ∃ c, aff a b = aff 1 c ∨ aff a b = aff (-1) c) :
        a = 1 ∨ a = -1 := by
      obtain ⟨c, h | h⟩ := h
      · exact Or.inl (aff_inj h).1
      · exact Or.inr (aff_inj h).1
    induction hg using Subgroup.closure_induction with
    | mem x hx =>
      rcases hx with rfl | rfl
      · exact ⟨1, Or.inl rfl⟩
      · exact ⟨0, Or.inr rfl⟩
    | one => exact ⟨0, Or.inl aff_one.symm⟩
    | mul x y _ _ hx hy =>
      obtain ⟨c, rfl | rfl⟩ := hx <;> obtain ⟨c', rfl | rfl⟩ := hy <;> rw [aff_mul]
      · exact ⟨_, Or.inl (by rw [one_mul])⟩
      · exact ⟨_, Or.inr (by rw [one_mul])⟩
      · exact ⟨_, Or.inr (by rw [mul_one])⟩
      · exact ⟨_, Or.inl (by rw [neg_one_mul, neg_neg])⟩
    | inv x _ hx =>
      obtain ⟨c, rfl | rfl⟩ := hx
      · refine ⟨-c, Or.inl (inv_eq_of_mul_eq_one_right ?_)⟩
        rw [aff_mul, ← aff_one]; simp
      · refine ⟨c, Or.inr (inv_eq_of_mul_eq_one_right ?_)⟩
        rw [aff_mul, ← aff_one]; simp
  · rintro ⟨c, rfl | rfl⟩
    · exact turn_mem c
    · exact refl_mem c

/-! ### The two descriptions of `D_5` agree -/

/-- `d` moves the corners of the pentagon as `g` moves their numbers. -/
def Moves (d : ℂ ≃ₗᵢ[ℝ] ℂ) (g : Perm (ZMod 5)) : Prop := ∀ k, corner 5 (g k) = d (corner 5 k)

theorem moves_left {d : ℂ ≃ₗᵢ[ℝ] ℂ} {g g' : Perm (ZMod 5)} (h : Moves d g) (h' : Moves d g') :
    g = g' :=
  Equiv.ext fun k => ZMod.injective_stdAddChar ((h k).trans (h' k).symm)

theorem moves_motion (a : Circle) (c : ZMod 5) (h : (a : ℂ) = corner 5 c) :
    Moves (motion a false) (aff 1 c) ∧ Moves (motion a true) (aff (-1) c) := by
  constructor <;> intro k
  · rw [motion_false, h, ← corner_add, aff_apply, Units.val_one, one_mul, add_comm]
  · rw [motion_true, h, ← corner_neg, ← corner_add, aff_apply, Units.val_neg, Units.val_one,
      neg_one_mul, add_comm]

/-- Each motion of the pentagon moves the numbers by exactly one element of `⟨r, s⟩`. -/
theorem moves_of_motion {d : ℂ ≃ₗᵢ[ℝ] ℂ} (hd : d ∈ Poly 5) : ∃! g, g ∈ D ∧ Moves d g := by
  obtain ⟨a, b, rfl⟩ := motion_surj d
  obtain ⟨c, -, hc⟩ := (corner_bij 5).2.2 ((motion_mem a b).mp hd)
  obtain ⟨h1, h2⟩ := moves_motion a c hc.symm
  cases b
  · exact ⟨_, ⟨turn_mem c, h1⟩, fun g hg => moves_left hg.2 h1⟩
  · exact ⟨_, ⟨refl_mem c, h2⟩, fun g hg => moves_left hg.2 h2⟩

/-- Each element of `⟨r, s⟩` comes from exactly one motion of the pentagon. -/
theorem motion_of_moves {g : Perm (ZMod 5)} (hg : g ∈ D) : ∃! d, d ∈ Poly 5 ∧ Moves d g := by
  have main (c : ZMod 5) : ∃ a : Circle, (a : ℂ) = corner 5 c :=
    ⟨ZMod.toCircle c, (ZMod.stdAddChar_apply c).symm⟩
  have uniq {d d' : ℂ ≃ₗᵢ[ℝ] ℂ} (h : Moves d g) (h' : Moves d' g) : d = d' := by
    obtain ⟨a, b, rfl⟩ := motion_surj d
    obtain ⟨a', b', rfl⟩ := motion_surj d'
    have e (k : ZMod 5) := (h k).symm.trans (h' k)
    have ha : a = a' := by
      apply Circle.ext
      have := e 0
      rwa [corner_zero, motion_one, motion_one] at this
    subst ha
    have ne : corner 5 1 ≠ conj (corner 5 1) := by
      rw [← corner_neg]
      exact fun h => absurd (ZMod.injective_stdAddChar h) (by decide)
    have e1 := e 1
    cases b <;> cases b' <;>
      simp only [motion_false, motion_true, mul_right_inj' a.coe_ne_zero] at e1
    · rfl
    · exact absurd e1 ne
    · exact absurd e1.symm ne
    · rfl
  obtain ⟨c, h⟩ := mem_D.mp hg
  obtain ⟨a, ha⟩ := main c
  obtain ⟨h1, h2⟩ := moves_motion a c ha
  have mem (b : Bool) : motion a b ∈ Poly 5 := (motion_mem a b).mpr (ha ▸ corner_pow c)
  rcases h with rfl | rfl
  · exact ⟨_, ⟨mem _, h1⟩, fun d hd => uniq hd.2 h1⟩
  · exact ⟨_, ⟨mem _, h2⟩, fun d hd => uniq hd.2 h2⟩

/-! ## Step 2: doubling -/

/-- `v r v⁻¹ (x) = x + a` for `v(x) = a x + b`. -/
theorem conj_r (a : (ZMod 5)ˣ) (b : ZMod 5) : aff a b * r * (aff a b)⁻¹ = aff 1 a := by
  rw [mul_inv_eq_iff_eq_mul, r, aff_mul, aff_mul, mul_one, one_mul, mul_one, Units.val_one,
    one_mul, add_comm]

/-- `v s v⁻¹ (x) = -x + 2 b` for `v(x) = a x + b`. -/
theorem conj_s (a : (ZMod 5)ˣ) (b : ZMod 5) : aff a b * s * (aff a b)⁻¹ = aff (-1) (2 * b) := by
  rw [mul_inv_eq_iff_eq_mul, s, aff_mul, aff_mul, mul_comm a (-1)]
  congr 1
  simp only [Units.val_neg, Units.val_one]
  ring

/-- Conjugation by `v` sends the generators into `D_5`, so it sends `D_5` into itself. -/
theorem stable (a : (ZMod 5)ˣ) (b : ZMod 5) {g : Perm (ZMod 5)} (hg : g ∈ D) :
    aff a b * g * (aff a b)⁻¹ ∈ D := by
  have h : D ≤ D.comap (MulAut.conj (aff a b)).toMonoidHom := by
    refine (Subgroup.closure_le _).mpr ?_
    rintro x (rfl | rfl)
    · change aff a b * r * (aff a b)⁻¹ ∈ D
      rw [conj_r]; exact turn_mem _
    · change aff a b * s * (aff a b)⁻¹ ∈ D
      rw [conj_s]; exact refl_mem _
  exact h hg

/-- Conjugation by `v` as an automorphism of `D_5`: it is onto because `D_5` is finite. -/
noncomputable def conjAut (a : (ZMod 5)ˣ) (b : ZMod 5) : MulAut D :=
  MulEquiv.ofBijective
    (MonoidHom.mk' (fun g : D => (⟨aff a b * g * (aff a b)⁻¹, stable a b g.2⟩ : D))
      fun g h => Subtype.ext (by
        change aff a b * (g * h : Perm (ZMod 5)) * (aff a b)⁻¹ =
          (aff a b * g * (aff a b)⁻¹) * (aff a b * h * (aff a b)⁻¹)
        group))
    (Finite.injective_iff_bijective.mp fun g h hgh => Subtype.ext (by
      have e : aff a b * (g : Perm (ZMod 5)) * (aff a b)⁻¹ = aff a b * h * (aff a b)⁻¹ :=
        congrArg Subtype.val hgh
      exact mul_left_cancel (mul_right_cancel e)))

theorem conjAut_coe (a : (ZMod 5)ˣ) (b : ZMod 5) (g : D) :
    (conjAut a b g : Perm (ZMod 5)) = aff a b * g * (aff a b)⁻¹ := rfl

/-- The unit `2` modulo `5`, with inverse `3`. -/
def two : (ZMod 5)ˣ := ⟨2, 3, by decide, by decide⟩

/-- The doubling `u(x) = 2x`. -/
def u : Perm (ZMod 5) := aff two 0

theorem u_apply (x : ZMod 5) : u x = 2 * x := by
  rw [u, aff_apply, add_zero]; rfl

theorem u_r : u * r * u⁻¹ = r ^ 2 := by
  rw [u, conj_r, r_pow]; rfl

theorem u_s : u * s * u⁻¹ = s := by
  rw [u, conj_s, mul_zero]; rfl

/-- In `D_5` a conjugation sends `r` to `r` or to `r⁻¹`. -/
theorem conj_r_in {d : Perm (ZMod 5)} (hd : d ∈ D) : d * r * d⁻¹ = r ∨ d * r * d⁻¹ = r⁻¹ := by
  obtain ⟨c, rfl | rfl⟩ := mem_D.mp hd
  · left; rw [conj_r]; rfl
  · right
    rw [conj_r, eq_inv_iff_mul_eq_one, r, aff_mul, ← aff_one]
    simp

/-- Conjugation by `u` is no conjugation by an element of `D_5`. -/
theorem u_outer (d : D) : conjAut two 0 ≠ MulAut.conj d := by
  intro h
  have e : u * r * u⁻¹ = (d : Perm (ZMod 5)) * r * (d : Perm (ZMod 5))⁻¹ :=
    congrArg (fun f : MulAut D => (f ⟨r, r_mem⟩ : Perm (ZMod 5))) h
  rw [u_r, r_pow] at e
  rcases conj_r_in d.2 with h' | h' <;> rw [h'] at e
  · exact absurd (aff_inj e).2 (by decide)
  · rw [eq_inv_iff_mul_eq_one, r, aff_mul, ← aff_one] at e
    exact absurd (aff_inj e).2 (by decide)

/-! ## Step 3: all twenty -/

/-- An automorphism sends `r` to one of the turns `r, r², r³, r⁴`. -/
theorem image_r (f : MulAut D) : ∃ a : (ZMod 5)ˣ, (f ⟨r, r_mem⟩ : Perm (ZMod 5)) = aff 1 a := by
  obtain ⟨c, h | h⟩ := mem_D.mp (f ⟨r, r_mem⟩).2
  · have hc : c ≠ 0 := by
      rintro rfl
      have h1 : f ⟨r, r_mem⟩ = 1 := Subtype.ext (h.trans aff_one)
      have h2 : r = 1 := congrArg Subtype.val ((map_eq_one_iff f f.injective).mp h1)
      rw [r, ← aff_one] at h2
      exact absurd (aff_inj h2).2 (by decide)
    have : Fact (Nat.Prime 5) := ⟨by norm_num⟩
    exact ⟨Units.mk0 c hc, h⟩
  · -- a reflection has order 2, and `r` has not
    exfalso
    have h1 : f (⟨r, r_mem⟩ * ⟨r, r_mem⟩) = 1 := by
      rw [map_mul]
      apply Subtype.ext
      change (f ⟨r, r_mem⟩ : Perm (ZMod 5)) * f ⟨r, r_mem⟩ = 1
      rw [h, aff_mul, ← aff_one]
      simp
    have h2 : r * r = 1 := congrArg Subtype.val ((map_eq_one_iff f f.injective).mp h1)
    rw [r, aff_mul, ← aff_one] at h2
    exact absurd (aff_inj h2).2 (by decide)

/-- An automorphism sends `s` to one of the five reflections. -/
theorem image_s (f : MulAut D) : ∃ c, (f ⟨s, s_mem⟩ : Perm (ZMod 5)) = aff (-1) c := by
  obtain ⟨c, h | h⟩ := mem_D.mp (f ⟨s, s_mem⟩).2
  · -- a turn whose square is the identity is the identity
    exfalso
    have hs : (⟨s, s_mem⟩ * ⟨s, s_mem⟩ : D) = 1 := by
      apply Subtype.ext
      change s * s = 1
      rw [s, aff_mul, ← aff_one]
      simp
    have h1 := congrArg (fun g : D => (g : Perm (ZMod 5))) (congrArg f hs)
    rw [map_mul, map_one] at h1
    change (f ⟨s, s_mem⟩ : Perm (ZMod 5)) * f ⟨s, s_mem⟩ = 1 at h1
    rw [h, aff_mul, ← aff_one] at h1
    have odd : ∀ c : ZMod 5, ((1 : (ZMod 5)ˣ) : ZMod 5) * c + c = 0 → c = 0 := by decide
    have hc : c = 0 := odd c (aff_inj h1).2
    subst hc
    have h2 : f ⟨s, s_mem⟩ = 1 := Subtype.ext (h.trans aff_one)
    have h3 : s = 1 := congrArg Subtype.val ((map_eq_one_iff f f.injective).mp h2)
    rw [s, ← aff_one] at h3
    exact absurd (aff_inj h3).1 (by decide)
  · exact ⟨c, h⟩

/-- An automorphism is known from its values at `r` and `s`. -/
theorem agree {f g : MulAut D} (hr : f ⟨r, r_mem⟩ = g ⟨r, r_mem⟩)
    (hs : f ⟨s, s_mem⟩ = g ⟨s, s_mem⟩) : f = g := by
  ext1 ⟨x, hx⟩
  induction hx using Subgroup.closure_induction with
  | mem x hx =>
    rcases hx with rfl | rfl
    · exact hr
    · exact hs
  | one => exact (map_one f).trans (map_one g).symm
  | mul x y hx hy h1 h2 =>
    have e : (⟨x * y, mul_mem hx hy⟩ : D) = ⟨x, hx⟩ * ⟨y, hy⟩ := rfl
    rw [e, map_mul, map_mul, h1, h2]
  | inv x hx h1 =>
    have e : (⟨x⁻¹, inv_mem hx⟩ : D) = ⟨x, hx⟩⁻¹ := rfl
    rw [e, map_inv, map_inv, h1]

/-- The pairs `(a, b)` give each automorphism exactly once: `(a, 2b)` runs through all pairs. -/
theorem conjAut_bijective :
    Function.Bijective fun p : (ZMod 5)ˣ × ZMod 5 => conjAut p.1 p.2 := by
  constructor
  · rintro ⟨a, b⟩ ⟨a', b'⟩ h
    have hr := congrArg (fun f : MulAut D => (f ⟨r, r_mem⟩ : Perm (ZMod 5))) h
    have hs := congrArg (fun f : MulAut D => (f ⟨s, s_mem⟩ : Perm (ZMod 5))) h
    simp only [conjAut_coe, conj_r, conj_s] at hr hs
    refine Prod.ext (Units.ext (aff_inj hr).2) ?_
    exact two.isUnit.mul_left_cancel (aff_inj hs).2
  · intro f
    obtain ⟨a, ha⟩ := image_r f
    obtain ⟨c, hc⟩ := image_s f
    refine ⟨(a, 3 * c), agree (Subtype.ext ?_) (Subtype.ext ?_)⟩
    · rw [ha, conjAut_coe]; exact conj_r _ _
    · rw [hc, conjAut_coe]
      refine (conj_s _ _).trans ?_
      rw [← mul_assoc, show (2 * 3 : ZMod 5) = 1 by decide, one_mul]

/-- There are `4 · 5 = 20` automorphisms. -/
theorem card_aut : Nat.card (MulAut D) = 20 := by
  have : Fact (Nat.Prime 5) := ⟨by norm_num⟩
  rw [← Nat.card_congr (Equiv.ofBijective _ conjAut_bijective), Nat.card_prod,
    Nat.card_eq_fintype_card, ZMod.card_units, Nat.card_zmod]

/-- `v` is a permutation `x ↦ a x + b` with `a ≠ 0` modulo `5`. -/
def IsAffine (v : Perm (ZMod 5)) : Prop := ∃ a b : ZMod 5, a ≠ 0 ∧ ∀ x, v x = a * x + b

theorem isAffine_iff (v : Perm (ZMod 5)) : IsAffine v ↔ ∃ a b, v = aff a b := by
  constructor
  · rintro ⟨a, b, ha, h⟩
    have : Fact (Nat.Prime 5) := ⟨by norm_num⟩
    exact ⟨Units.mk0 a ha, b, Equiv.ext h⟩
  · rintro ⟨a, b, rfl⟩
    have : Fact (Nat.Prime 5) := ⟨by norm_num⟩
    exact ⟨a, b, a.ne_zero, fun _ => rfl⟩

theorem partC (f : MulAut D) :
    ∃! v : Perm (ZMod 5), IsAffine v ∧ ∀ g : D, (f g : Perm (ZMod 5)) = v * g * v⁻¹ := by
  obtain ⟨⟨a, b⟩, rfl⟩ := conjAut_bijective.2 f
  refine ⟨aff a b, ⟨(isAffine_iff _).mpr ⟨a, b, rfl⟩, conjAut_coe a b⟩, ?_⟩
  rintro v ⟨hv, h⟩
  obtain ⟨a', b', rfl⟩ := (isAffine_iff v).mp hv
  have e : conjAut a' b' = conjAut a b :=
    MulEquiv.ext fun g => Subtype.ext ((conjAut_coe a' b' g).trans (h g).symm)
  have := conjAut_bijective.1 (a₁ := (a', b')) (a₂ := (a, b)) e
  rw [Prod.mk.injEq] at this
  rw [this.1, this.2]

/-- Certifies `x.grp.self.pentagon.solution`. First the setting: `r`, `s` and the numbering, the
pentagon inside the decagon, and the agreement of the motions of the pentagon with the group `D`
generated by `r` and `s`. Then the parts (a), (b) and (c). -/
theorem solution :
    -- the setting
    ((∀ x, r x = x + 1) ∧ (∀ x, s x = -x) ∧ D = Subgroup.closure {r, s} ∧
      (∀ k : ℕ, corner 5 k = corner 10 (2 * k : ℕ)) ∧
      Set.BijOn (corner 5) Set.univ (Corners 5) ∧ Set.BijOn (corner 10) Set.univ (Corners 10) ∧
      (∀ d ∈ Poly 5, ∃! g, g ∈ D ∧ Moves d g) ∧ (∀ g ∈ D, ∃! d, d ∈ Poly 5 ∧ Moves d g)) ∧
    -- (a)
    (Poly 5 ≤ Poly 10 ∧ (∀ g ∈ Poly 10, ∀ x ∈ Poly 5, g * x * g⁻¹ ∈ Poly 5) ∧
      ∀ g ∈ Poly 10, ∃ d ∈ Poly 5, ∀ x ∈ Poly 5, g * x * g⁻¹ = d * x * d⁻¹) ∧
    -- (b)
    (∃ u : Perm (ZMod 5), (∀ x, u x = 2 * x) ∧ u * r * u⁻¹ = r ^ 2 ∧ u * s * u⁻¹ = s ∧
      ∃ f : MulAut D, (∀ g : D, (f g : Perm (ZMod 5)) = u * g * u⁻¹) ∧
        ∀ d : D, f ≠ MulAut.conj d) ∧
    -- (c)
    (Nat.card (MulAut D) = 20 ∧
      ∀ f : MulAut D, ∃! v : Perm (ZMod 5),
        IsAffine v ∧ ∀ g : D, (f g : Perm (ZMod 5)) = v * g * v⁻¹) := by
  refine ⟨⟨r_apply, s_apply, rfl, second, corner_bij 5, corner_bij 10,
      fun _ => moves_of_motion, fun _ => motion_of_moves⟩,
    ⟨five_le_ten, fun g hg x hx => ?_, fun _ => partA⟩,
    ⟨u, u_apply, u_r, u_s, conjAut two 0, conjAut_coe two 0, u_outer⟩, card_aut, partC⟩
  obtain ⟨d, hd, h⟩ := partA hg
  rw [h x hx]
  exact mul_mem (mul_mem hd hx) (inv_mem hd)

end Arche.Lessons.Next.N2Self.Pentagon
