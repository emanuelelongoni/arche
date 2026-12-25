import Mathlib.Algebra.Module.ZMod
import Mathlib.Analysis.Real.Pi.Irrational
import Mathlib.GroupTheory.FreeAbelianGroup
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.TensorProduct.Basic
import Mathlib.NumberTheory.Niven
import Mathlib.Tactic

set_option autoImplicit false

namespace Arche.Drills.Items.CubeAndTetrahedron

/-!
Certificates for the drills of
`library/drills/dev.lin.tensors.rings.cube-and-tetrahedron.yaml`.

An abelian group is a module over `ℤ`, and `A ⊗[ℤ] B` is the tensor product of abelian groups. For a
ring that need not be commutative the tensor product is built here, as the quotient of the free
abelian group on the pairs by the three kinds of relations (`Tens`).
-/

open TensorProduct MulOpposite

/-! ### What is left? -/

/-- Every product in `ℤ/m ⊗ ℤ/n` is `ab(1 ⊗ 1)`. -/
theorem tmul_eq (m n : ℕ) (a b : ℤ) :
    (a : ZMod m) ⊗ₜ[ℤ] (b : ZMod n) = (a * b) • ((1 : ZMod m) ⊗ₜ[ℤ] (1 : ZMod n)) := by
  rw [mul_smul, ← TensorProduct.tmul_smul, TensorProduct.smul_tmul', zsmul_one, zsmul_one]

/-- Every element of `ℤ/m ⊗ ℤ/n` is a multiple of `1 ⊗ 1`. -/
theorem exists_zsmul (m n : ℕ) (t : ZMod m ⊗[ℤ] ZMod n) :
    ∃ k : ℤ, t = k • ((1 : ZMod m) ⊗ₜ[ℤ] (1 : ZMod n)) := by
  induction t with
  | tmul a b =>
    obtain ⟨a, rfl⟩ := ZMod.intCast_surjective a
    obtain ⟨b, rfl⟩ := ZMod.intCast_surjective b
    exact ⟨a * b, tmul_eq m n a b⟩
  | add x y hx hy =>
    obtain ⟨k, rfl⟩ := hx
    obtain ⟨l, rfl⟩ := hy
    exact ⟨k + l, (add_smul _ _ _).symm⟩

/-- `m` and `n` kill `1 ⊗ 1`. -/
theorem killed (m n : ℕ) :
    (m : ℤ) • ((1 : ZMod m) ⊗ₜ[ℤ] (1 : ZMod n)) = 0 ∧
      (n : ℤ) • ((1 : ZMod m) ⊗ₜ[ℤ] (1 : ZMod n)) = 0 := by
  constructor
  · rw [TensorProduct.smul_tmul', zsmul_one, Int.cast_natCast, ZMod.natCast_self,
      TensorProduct.zero_tmul]
  · rw [← TensorProduct.tmul_smul, zsmul_one, Int.cast_natCast, ZMod.natCast_self,
      TensorProduct.tmul_zero]

/-- For a common divisor `d` of `m` and `n`, the map `a ⊗ b ↦ ab` modulo `d`. -/
theorem exists_mul_mod {d m n : ℕ} (hm : d ∣ m) (hn : d ∣ n) :
    ∃ s : ZMod m ⊗[ℤ] ZMod n →+ ZMod d,
      ∀ a b : ℤ, s ((a : ZMod m) ⊗ₜ[ℤ] (b : ZMod n)) = (a * b : ℤ) := by
  let f : ZMod m →ₗ[ℤ] ZMod d := (ZMod.castHom hm (ZMod d)).toAddMonoidHom.toIntLinearMap
  let g : ZMod n →ₗ[ℤ] ZMod d := (ZMod.castHom hn (ZMod d)).toAddMonoidHom.toIntLinearMap
  refine ⟨(TensorProduct.lift ((LinearMap.mul ℤ (ZMod d)).compl₁₂ f g)).toAddMonoidHom,
    fun a b => ?_⟩
  have hf : f (a : ZMod m) = a := map_intCast (ZMod.castHom hm (ZMod d)) a
  have hg : g (b : ZMod n) = b := map_intCast (ZMod.castHom hn (ZMod d)) b
  change f (a : ZMod m) * g (b : ZMod n) = _
  rw [hf, hg, Int.cast_mul]

/-- `k(1 ⊗ 1)` is `0` in `ℤ/m ⊗ ℤ/n` exactly if the greatest common divisor of `m` and `n` divides
`k`. -/
theorem zsmul_eq_zero_iff (m n : ℕ) (k : ℤ) :
    k • ((1 : ZMod m) ⊗ₜ[ℤ] (1 : ZMod n)) = 0 ↔ ((m.gcd n : ℕ) : ℤ) ∣ k := by
  constructor
  · intro h
    obtain ⟨s, hs⟩ := exists_mul_mod (Nat.gcd_dvd_left m n) (Nat.gcd_dvd_right m n)
    have h1 := hs k 1
    rw [tmul_eq, mul_one, h, map_zero] at h1
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).1 h1.symm
  · rintro ⟨c, rfl⟩
    rw [Nat.gcd_eq_gcd_ab, mul_comm, mul_smul, add_smul, mul_comm (m : ℤ), mul_comm (n : ℤ),
      mul_smul, mul_smul, (killed m n).1, (killed m n).2, smul_zero, smul_zero, add_zero, smul_zero]

/-- `ℤ/m ⊗ ℤ/n` is a cyclic group with `gcd(m, n)` elements. (`ZMod 0` is `ℤ`, and `ℤ ⊗ ℤ` is
infinite, for which `Nat.card` is `0`.) -/
theorem card_tensor (m n : ℕ) : Nat.card (ZMod m ⊗[ℤ] ZMod n) = m.gcd n := by
  obtain ⟨s, hs⟩ := exists_mul_mod (Nat.gcd_dvd_left m n) (Nat.gcd_dvd_right m n)
  have key : ∀ k : ℤ, s (k • ((1 : ZMod m) ⊗ₜ[ℤ] (1 : ZMod n))) = k := by
    intro k
    have := hs k 1
    rwa [tmul_eq, mul_one] at this
  have hb : Function.Bijective s := by
    refine ⟨(injective_iff_map_eq_zero s).2 fun t ht => ?_, fun x => ?_⟩
    · obtain ⟨k, rfl⟩ := exists_zsmul m n t
      rw [key] at ht
      exact (zsmul_eq_zero_iff m n k).2 ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).1 ht)
    · obtain ⟨k, rfl⟩ := ZMod.intCast_surjective x
      exact ⟨_, key k⟩
  rw [Nat.card_congr (Equiv.ofBijective s hb), Nat.card_zmod]

/-- Drill `dev.lin.tensors.rings.cube-and-tetrahedron/how-many-elements`. The three tensor products
have `2`, `1` and `6` elements, and in general `ℤ/m ⊗ ℤ/n` has `gcd(m, n)` elements. Every product is
`ab(1 ⊗ 1)`. In the first group `4`, `6` and `2` kill `1 ⊗ 1`; there is a homomorphism with
`a ⊗ b ↦ ab` modulo `2`, and `1 ⊗ 1` is not `0`. -/
theorem how_many_elements :
    (Nat.card (ZMod 4 ⊗[ℤ] ZMod 6) = 2 ∧ Nat.card (ZMod 5 ⊗[ℤ] ZMod 7) = 1 ∧
      Nat.card (ZMod 12 ⊗[ℤ] ZMod 18) = 6) ∧
    (∀ m n : ℕ, 0 < m → 0 < n →
      Finite (ZMod m ⊗[ℤ] ZMod n) ∧ Nat.card (ZMod m ⊗[ℤ] ZMod n) = m.gcd n) ∧
    (∀ (m n : ℕ) (a b : ℤ),
      (a : ZMod m) ⊗ₜ[ℤ] (b : ZMod n) = (a * b) • ((1 : ZMod m) ⊗ₜ[ℤ] (1 : ZMod n))) ∧
    (let e := (1 : ZMod 4) ⊗ₜ[ℤ] (1 : ZMod 6);
      (4 : ℤ) • e = 0 ∧ (6 : ℤ) • e = 0 ∧ (2 : ℤ) • e = 0 ∧ e ≠ 0) ∧
    (∃ s : ZMod 4 ⊗[ℤ] ZMod 6 →+ ZMod 2,
      ∀ a b : ℤ, s ((a : ZMod 4) ⊗ₜ[ℤ] (b : ZMod 6)) = (a * b : ℤ)) := by
  refine ⟨⟨card_tensor 4 6, card_tensor 5 7, card_tensor 12 18⟩, fun m n hm hn => ⟨?_,
    card_tensor m n⟩, tmul_eq, ⟨(zsmul_eq_zero_iff 4 6 4).2 (by decide),
    (zsmul_eq_zero_iff 4 6 6).2 (by decide), (zsmul_eq_zero_iff 4 6 2).2 (by decide), fun h => ?_⟩,
    exists_mul_mod (by decide) (by decide)⟩
  · apply Nat.finite_of_card_ne_zero
    rw [card_tensor]
    exact (Nat.gcd_pos_of_pos_left n hm).ne'
  · rw [← one_zsmul ((1 : ZMod 4) ⊗ₜ[ℤ] (1 : ZMod 6)), zsmul_eq_zero_iff] at h
    revert h
    decide

/-- The group `ℚ/ℤ`: rational numbers, equal if their difference is an integer. -/
abbrev QmodZ : Type := ℚ ⧸ AddSubgroup.zmultiples (1 : ℚ)

/-- If every element of `A` can be divided by every `n ≥ 1`, and every element of `B` is killed by
some `n ≥ 1`, then `A ⊗ B = 0`. -/
theorem tensor_zero {A B : Type*} [AddCommGroup A] [AddCommGroup B]
    (hA : ∀ (a : A) (n : ℕ), 1 ≤ n → ∃ a' : A, n • a' = a)
    (hB : ∀ b : B, ∃ n : ℕ, 1 ≤ n ∧ n • b = 0) (t : A ⊗[ℤ] B) : t = 0 := by
  induction t with
  | tmul a b =>
    obtain ⟨n, hn, hb⟩ := hB b
    obtain ⟨a', rfl⟩ := hA a n hn
    rw [TensorProduct.smul_tmul, hb, TensorProduct.tmul_zero]
  | add x y hx hy => rw [hx, hy, add_zero]

/-- Drill `dev.lin.tensors.rings.cube-and-tetrahedron/which-are-zero`. `ℚ ⊗ ℤ/5`, `ℚ ⊗ ℚ/ℤ` and
`ℚ/ℤ ⊗ ℚ/ℤ` are `0`; `ℤ ⊗ ℤ/3` and `ℤ/2 ⊗ ℤ/4` are not. Two classes in `ℚ/ℤ` are equal exactly if
the difference is an integer. The reasons of the explanation: elements of `ℚ` and `ℚ/ℤ` can be divided
by every `n ≥ 1`, those of `ℤ/5` and `ℚ/ℤ` are killed by some `n ≥ 1`, and whenever this is so for two
groups, their tensor product is `0`. The third is `ℤ/3` by `k ⊗ b ↦ kb`, and in the fourth
`1 ⊗ 1 ≠ 0`, with the homomorphism `a ⊗ b ↦ ab` modulo `2`. -/
theorem which_are_zero :
    ((∀ t : ℚ ⊗[ℤ] ZMod 5, t = 0) ∧ (∀ t : ℚ ⊗[ℤ] QmodZ, t = 0) ∧
      (¬ ∀ t : ℤ ⊗[ℤ] ZMod 3, t = 0) ∧ (¬ ∀ t : ZMod 2 ⊗[ℤ] ZMod 4, t = 0) ∧
      (∀ t : QmodZ ⊗[ℤ] QmodZ, t = 0)) ∧
    (∀ x y : ℚ, (x : QmodZ) = y ↔ ∃ k : ℤ, y - x = k) ∧
    ((∀ (a : ℚ) (n : ℕ), 1 ≤ n → ∃ a' : ℚ, n • a' = a) ∧
      (∀ (a : QmodZ) (n : ℕ), 1 ≤ n → ∃ a' : QmodZ, n • a' = a) ∧
      (∀ b : ZMod 5, ∃ n : ℕ, 1 ≤ n ∧ n • b = 0) ∧
      (∀ b : QmodZ, ∃ n : ℕ, 1 ≤ n ∧ n • b = 0)) ∧
    (∀ (A B : Type*) [AddCommGroup A] [AddCommGroup B],
      (∀ (a : A) (n : ℕ), 1 ≤ n → ∃ a' : A, n • a' = a) →
      (∀ b : B, ∃ n : ℕ, 1 ≤ n ∧ n • b = 0) → ∀ t : A ⊗[ℤ] B, t = 0) ∧
    (∃ e : ℤ ⊗[ℤ] ZMod 3 ≃+ ZMod 3, ∀ (k : ℤ) (b : ZMod 3), e (k ⊗ₜ b) = k • b) ∧
    ((1 : ZMod 2) ⊗ₜ[ℤ] (1 : ZMod 4) ≠ 0 ∧
      ∃ s : ZMod 2 ⊗[ℤ] ZMod 4 →+ ZMod 2,
        ∀ a b : ℤ, s ((a : ZMod 2) ⊗ₜ[ℤ] (b : ZMod 4)) = (a * b : ℤ)) := by
  have dQ : ∀ (a : ℚ) (n : ℕ), 1 ≤ n → ∃ a' : ℚ, n • a' = a := by
    intro a n hn
    have : (n : ℚ) ≠ 0 := by positivity
    exact ⟨a / n, by rw [nsmul_eq_mul]; field_simp⟩
  have dC : ∀ (a : QmodZ) (n : ℕ), 1 ≤ n → ∃ a' : QmodZ, n • a' = a := by
    intro a n hn
    obtain ⟨a, rfl⟩ := QuotientAddGroup.mk_surjective a
    obtain ⟨a', rfl⟩ := dQ a n hn
    exact ⟨(a' : QmodZ), rfl⟩
  have k5 : ∀ b : ZMod 5, ∃ n : ℕ, 1 ≤ n ∧ n • b = 0 := fun b => ⟨5, by norm_num, by
    revert b; decide⟩
  have kC : ∀ b : QmodZ, ∃ n : ℕ, 1 ≤ n ∧ n • b = 0 := by
    intro b
    obtain ⟨b, rfl⟩ := QuotientAddGroup.mk_surjective b
    refine ⟨b.den, b.den_pos, (QuotientAddGroup.eq_zero_iff (b.den • b)).2
      (AddSubgroup.mem_zmultiples_iff.2 ⟨b.num, ?_⟩)⟩
    rw [zsmul_one, nsmul_eq_mul, mul_comm, Rat.mul_den_eq_num]
  have e3 : ∀ (k : ℤ) (b : ZMod 3),
      (TensorProduct.lid ℤ (ZMod 3)).toAddEquiv (k ⊗ₜ b) = k • b :=
    fun k b => TensorProduct.lid_tmul b k
  have h4 : (1 : ZMod 2) ⊗ₜ[ℤ] (1 : ZMod 4) ≠ 0 := by
    intro h
    rw [← one_zsmul ((1 : ZMod 2) ⊗ₜ[ℤ] (1 : ZMod 4)), zsmul_eq_zero_iff] at h
    revert h
    decide
  refine ⟨⟨tensor_zero dQ k5, tensor_zero dQ kC, fun h => ?_, fun h => h4 (h _),
    tensor_zero dC kC⟩, fun x y => ?_, ⟨dQ, dC, k5, kC⟩, fun A B _ _ => tensor_zero, ⟨_, e3⟩, h4,
    exists_mul_mod (by decide) (by decide)⟩
  · have := e3 1 1
    rw [h (1 ⊗ₜ 1), map_zero] at this
    revert this
    decide
  · rw [QuotientAddGroup.eq, AddSubgroup.mem_zmultiples_iff, neg_add_eq_sub]
    simp only [zsmul_one, eq_comm]

/-! ### Length and angle -/

/-- The group of angles: real numbers in which `π` counts as `0`. -/
abbrev Angle : Type := ℝ ⧸ AddSubgroup.zmultiples Real.pi

/-- The angle `θ`, as an element of the group of angles. -/
noncomputable def ang (θ : ℝ) : Angle := θ

/-- `l ⊗ θ` for a length `l` and a real number `θ` as an angle. -/
noncomputable def lt (l θ : ℝ) : ℝ ⊗[ℤ] Angle := l ⊗ₜ[ℤ] ang θ

/-- `β` is not a rational multiple of `π`. -/
def NotRational (β : ℝ) : Prop := ∀ q : ℚ, β ≠ q * Real.pi

theorem ang_add (x y : ℝ) : ang (x + y) = ang x + ang y := rfl

theorem ang_zsmul (k : ℤ) (x : ℝ) : ang (k * x) = k • ang x := by
  rw [← zsmul_eq_mul]; rfl

theorem ang_pi : ang Real.pi = 0 :=
  (QuotientAddGroup.eq_zero_iff _).2 (AddSubgroup.mem_zmultiples _)

/-- `l ⊗ kθ = kl ⊗ θ = k(l ⊗ θ)` for whole numbers `k`. -/
theorem lt_cross (k : ℤ) (l θ : ℝ) : lt l (k * θ) = lt (k * l) θ ∧ lt l (k * θ) = k • lt l θ := by
  unfold lt
  rw [ang_zsmul, ← zsmul_eq_mul]
  exact ⟨(TensorProduct.smul_tmul k l (ang θ)).symm, TensorProduct.tmul_smul k l (ang θ)⟩

/-- A length times a rational multiple of `π` is `0`. -/
theorem lt_rational (l : ℝ) (q : ℚ) : lt l (q * Real.pi) = 0 := by
  have hd : (q.den : ℝ) ≠ 0 := by exact_mod_cast q.den_nz
  have h1 : l = (q.den : ℤ) * (l / q.den) := by push_cast; field_simp
  have h2 : ((q.den : ℤ) : ℝ) * (q * Real.pi) = (q.num : ℝ) * Real.pi := by
    rw [← mul_assoc]
    congr 1
    have := Rat.den_mul_eq_num q
    exact_mod_cast this
  rw [h1, ← (lt_cross _ _ _).1, h2, (lt_cross _ _ _).2]
  unfold lt
  rw [ang_pi, TensorProduct.tmul_zero, smul_zero]

/-- For an angle `β` that is not a rational multiple of `π` there is an additive map from the angles
to `ℚ` that sends `β` to `1`. It sends `π` to `0`, because `π` is the angle `0`. -/
theorem exists_g {β : ℝ} (hβ : NotRational β) : ∃ g : Angle →+ ℚ, g (ang β) = 1 := by
  have hv : β ∉ Submodule.span ℚ {Real.pi} := by
    intro h
    obtain ⟨q, hq⟩ := Submodule.mem_span_singleton.1 h
    exact hβ q (by rw [← hq, Rat.smul_def])
  obtain ⟨f, hf, hf1⟩ := LinearMap.exists_extend_of_notMem
    (0 : Submodule.span ℚ {Real.pi} →ₗ[ℚ] ℚ) hv 1
  have hpi : f Real.pi = 0 := by
    have := LinearMap.congr_fun hf ⟨Real.pi, Submodule.mem_span_singleton_self _⟩
    simpa using this
  refine ⟨QuotientAddGroup.lift _ f.toAddMonoidHom ?_, hf1⟩
  rw [AddSubgroup.zmultiples_le]
  exact hpi

/-- For every additive map `g` from the angles to `ℚ` there is a homomorphism with
`l ⊗ θ ↦ l · g(θ)`. -/
theorem exists_sigma (g : Angle →+ ℚ) :
    ∃ s : ℝ ⊗[ℤ] Angle →+ ℝ, ∀ l θ : ℝ, s (lt l θ) = l * g (ang θ) :=
  ⟨(TensorProduct.lift ((LinearMap.mul ℤ ℝ).compl₂
    (((algebraMap ℚ ℝ).toAddMonoidHom.comp g).toIntLinearMap))).toAddMonoidHom, fun _ _ => rfl⟩

/-- If `β` is not a rational multiple of `π`, then `l ⊗ mβ` is `0` only for `l = 0` or `m = 0`. -/
theorem lt_eq_zero_iff {β : ℝ} (hβ : NotRational β) (l : ℝ) (m : ℤ) :
    lt l (m * β) = 0 ↔ l = 0 ∨ m = 0 := by
  constructor
  · intro h
    obtain ⟨g, hg⟩ := exists_g hβ
    obtain ⟨s, hs⟩ := exists_sigma g
    have := hs l (m * β)
    rw [h, map_zero, ang_zsmul, map_zsmul, hg, zsmul_one] at this
    simpa using this.symm
  · rintro (rfl | rfl)
    · exact TensorProduct.zero_tmul _ _
    · rw [(lt_cross _ _ _).2, zero_smul]

/-- `1` is not a rational multiple of `π`. -/
theorem notRational_one : NotRational 1 := by
  intro q hq
  have hq0 : (q : ℝ) ≠ 0 := by rintro h; rw [h, zero_mul] at hq; exact one_ne_zero hq
  refine irrational_pi ⟨q⁻¹, ?_⟩
  push_cast
  field_simp
  linarith

/-- Drill `dev.lin.tensors.rings.cube-and-tetrahedron/which-vanish`, for every `β` that is not a
rational multiple of `π` (`1` is such a number). `3 ⊗ π/2`, `√2 ⊗ π/7` and `1 ⊗ 2β - 2 ⊗ β` are `0`;
`1 ⊗ (β + π)` and `1 ⊗ β + 2 ⊗ β` are not. The steps of the explanation: every length times a rational
multiple of `π` is `0`; the calculation for `√2 ⊗ π/7`; `1 ⊗ 2β = 2 ⊗ β`; the other two are `1 ⊗ β`
and `3 ⊗ β`; and there are an additive `g` from the angles to `ℚ` with `g(π) = 0` and `g(β) = 1` and a
homomorphism with `l ⊗ θ ↦ l · g(θ)`, which is `1` and `3` there. -/
theorem which_vanish (β : ℝ) (hβ : NotRational β) :
    (lt 3 (Real.pi / 2) = 0 ∧ lt (√2) (Real.pi / 7) = 0 ∧ lt 1 (β + Real.pi) ≠ 0 ∧
      lt 1 (2 * β) - lt 2 β = 0 ∧ lt 1 β + lt 2 β ≠ 0) ∧
    (∀ (l : ℝ) (q : ℚ), lt l (q * Real.pi) = 0) ∧
    (lt (√2) (Real.pi / 7) = lt (7 * (√2 / 7)) (Real.pi / 7) ∧
      lt (7 * (√2 / 7)) (Real.pi / 7) = lt (√2 / 7) Real.pi ∧ lt (√2 / 7) Real.pi = 0) ∧
    lt 1 (2 * β) = lt 2 β ∧
    lt 1 (β + Real.pi) = lt 1 β ∧ lt 1 β + lt 2 β = lt 3 β ∧
    (∃ g : Angle →+ ℚ, g (ang Real.pi) = 0 ∧ g (ang β) = 1 ∧
      ∃ s : ℝ ⊗[ℤ] Angle →+ ℝ, (∀ l θ : ℝ, s (lt l θ) = l * g (ang θ)) ∧
        s (lt 1 (β + Real.pi)) = 1 ∧ s (lt 1 β + lt 2 β) = 3) ∧
    NotRational 1 := by
  have h2 : lt 1 (2 * β) = lt 2 β := by
    have := (lt_cross 2 1 β).1
    norm_num at this
    exact this
  have hp : lt 1 (β + Real.pi) = lt 1 β := by
    unfold lt
    rw [ang_add, ang_pi, add_zero]
  have h3 : lt 1 β + lt 2 β = lt 3 β := by
    unfold lt
    rw [← TensorProduct.add_tmul]
    norm_num
  have hz : ∀ l : ℝ, l ≠ 0 → lt l β ≠ 0 := by
    intro l hl h
    have := (lt_eq_zero_iff hβ l 1).1 (by rwa [Int.cast_one, one_mul])
    simp [hl] at this
  have r1 := lt_rational 3 (1 / 2)
  have r2 := lt_rational (√2) (1 / 7)
  have r3 := lt_rational (√2 / 7) 1
  have c7 := (lt_cross 7 (√2 / 7) (Real.pi / 7)).1
  have e1 : ((1 / 2 : ℚ) : ℝ) * Real.pi = Real.pi / 2 := by push_cast; ring
  have e2 : ((1 / 7 : ℚ) : ℝ) * Real.pi = Real.pi / 7 := by push_cast; ring
  have e7 : ((7 : ℤ) : ℝ) * (Real.pi / 7) = Real.pi := by push_cast; ring
  rw [e1] at r1
  rw [e2] at r2
  rw [Rat.cast_one, one_mul] at r3
  rw [e7] at c7
  refine ⟨⟨r1, r2, hp ▸ hz 1 one_ne_zero, sub_eq_zero.2 h2, h3 ▸ hz 3 three_ne_zero⟩,
    lt_rational, ⟨by congr 1; ring, by exact_mod_cast c7.symm, r3⟩, h2, hp, h3, ?_,
    notRational_one⟩
  obtain ⟨g, hg⟩ := exists_g hβ
  obtain ⟨s, hs⟩ := exists_sigma g
  refine ⟨g, by rw [ang_pi, map_zero], hg, s, hs, ?_, ?_⟩
  · rw [hp, hs, hg]; norm_num
  · rw [h3, hs, hg]; norm_num

/-- The angle between `0` and `π` with the cosine `1/3` is not a rational multiple of `π`. -/
theorem notRational_arccos : NotRational (Real.arccos (1 / 3)) := by
  intro q hq
  have hc : Real.cos (q * Real.pi) = 1 / 3 := by
    rw [← hq, Real.cos_arccos (by norm_num) (by norm_num)]
  have := niven ⟨q, rfl⟩ ⟨1 / 3, by rw [hc]; norm_num⟩
  rw [hc] at this
  norm_num at this

/-- Drill `dev.lin.tensors.rings.cube-and-tetrahedron/two-solids`, for every `α` that is not a rational
multiple of `π`. The sum of `1 ⊗ α` over `6` edges is `1 ⊗ kα` for `k = 6` and no other whole number, and
the sum of `1 ⊗ (π - α)` over `12` edges for `k = -12` and no other. The steps of the explanation follow.
The last part: the angle with the cosine `1/3`, which is that of the regular tetrahedron, is no
rational multiple of `π`. The numbers of edges and the angles of the solids are taken from the
drill. -/
theorem two_solids (α : ℝ) (hα : NotRational α) :
    ((∀ k : ℤ, ∑ _edge : Fin 6, lt 1 α = lt 1 (k * α) ↔ k = 6) ∧
      (∀ k : ℤ, ∑ _edge : Fin 12, lt 1 (Real.pi - α) = lt 1 (k * α) ↔ k = -12)) ∧
    ((6 : ℤ) • lt 1 α = lt 1 (6 * α) ∧
      (12 : ℤ) • lt 1 (Real.pi - α) = (12 : ℤ) • lt 1 Real.pi - (12 : ℤ) • lt 1 α ∧
      lt 1 Real.pi = 0 ∧ (12 : ℤ) • lt 1 (Real.pi - α) = lt 1 (-12 * α)) ∧
    (∀ m : ℤ, lt 1 (m * α) = 0 ↔ m = 0) ∧
    NotRational (Real.arccos (1 / 3)) := by
  have hz : ∀ m : ℤ, lt 1 (m * α) = 0 ↔ m = 0 := fun m => by
    rw [lt_eq_zero_iff hα]; simp
  have hinj : ∀ a k : ℤ, a • lt 1 α = lt 1 (k * α) ↔ k = a := by
    intro a k
    rw [(lt_cross k 1 α).2, ← sub_eq_zero, ← sub_smul, ← (lt_cross _ 1 α).2, hz, sub_eq_zero,
      eq_comm]
  have hpi : lt 1 Real.pi = 0 := by
    unfold lt
    rw [ang_pi, TensorProduct.tmul_zero]
  have hsub : lt 1 (Real.pi - α) = lt 1 Real.pi - lt 1 α :=
    TensorProduct.tmul_sub (R := ℤ) (1 : ℝ) (ang Real.pi) (ang α)
  have h12 : (12 : ℤ) • lt 1 (Real.pi - α) = (-12 : ℤ) • lt 1 α := by
    rw [hsub, hpi, zero_sub, smul_neg, neg_smul]
  refine ⟨⟨fun k => ?_, fun k => ?_⟩, ⟨?_, by rw [hsub, smul_sub], hpi, ?_⟩, hz,
    notRational_arccos⟩
  · rw [← hinj, Finset.sum_const, Finset.card_univ, Fintype.card_fin, ← natCast_zsmul]
    rfl
  · rw [← hinj, ← h12, Finset.sum_const, Finset.card_univ, Fintype.card_fin, ← natCast_zsmul]
    rfl
  · exact_mod_cast (lt_cross 6 1 α).2.symm
  · rw [h12]
    exact_mod_cast (lt_cross (-12) 1 α).2.symm

/-! ### Which side? -/

section Ring

variable (R : Type*) [Ring R] {M N G : Type*} [AddCommGroup M] [Module Rᵐᵒᵖ M] [AddCommGroup N]
  [Module R N] [AddCommGroup G]

variable (M N) in
/-- The subgroup of the free abelian group on the pairs that is generated by all
`(m + m', n) - (m, n) - (m', n)`, `(m, n + n') - (m, n) - (m, n')` and `(mr, n) - (m, rn)`. Mathlib
writes `op r • m` for `mr`. -/
def relations : AddSubgroup (FreeAddCommGroup (M × N)) :=
  AddSubgroup.closure
    ({z | ∃ m m' n, z = .of (m + m', n) - .of (m, n) - .of (m', n)} ∪
      {z | ∃ m n n', z = .of (m, n + n') - .of (m, n) - .of (m, n')} ∪
      {z | ∃ m n, ∃ r : R, z = .of (op r • m, n) - .of (m, r • n)})

variable (M N) in
/-- The tensor product `M ⊗_R N` of a right module and a left module over any ring `R`. -/
abbrev Tens : Type _ := FreeAddCommGroup (M × N) ⧸ relations R M N

/-- The element `m ⊗ n` of `M ⊗_R N`. -/
def tm (m : M) (n : N) : Tens R M N := QuotientAddGroup.mk (FreeAddCommGroup.of (m, n))

/-- The rule `mr ⊗ n = m ⊗ rn`. -/
theorem tm_cross (m : M) (r : R) (n : N) : tm R (op r • m) n = tm R m (r • n) := by
  have h : FreeAddCommGroup.of (op r • m, n) - FreeAddCommGroup.of (m, r • n) ∈ relations R M N :=
    AddSubgroup.subset_closure (Or.inr ⟨m, n, r, rfl⟩)
  exact sub_eq_zero.1 ((QuotientAddGroup.eq_zero_iff _).2 h)

/-- A map of pairs that is additive in each argument and respects the rule `mr ⊗ n = m ⊗ rn` comes
from a homomorphism on `M ⊗_R N`. -/
theorem exists_hom (f : M → N → G) (h1 : ∀ m m' n, f (m + m') n = f m n + f m' n)
    (h2 : ∀ m n n', f m (n + n') = f m n + f m n')
    (h3 : ∀ m (r : R) n, f (op r • m) n = f m (r • n)) :
    ∃ s : Tens R M N →+ G, ∀ m n, s (tm R m n) = f m n := by
  let l : FreeAddCommGroup (M × N) →+ G := FreeAddCommGroup.lift fun p => f p.1 p.2
  have hl : ∀ m n, l (.of (m, n)) = f m n := fun m n => FreeAddCommGroup.lift_apply_of _ _
  refine ⟨QuotientAddGroup.lift (relations R M N) l ?_, hl⟩
  unfold relations
  rw [AddSubgroup.closure_le]
  rintro _ ((⟨m, m', n, rfl⟩ | ⟨m, n, n', rfl⟩) | ⟨m, n, r, rfl⟩) <;>
    simp only [SetLike.mem_coe, AddMonoidHom.mem_ker, map_sub, hl]
  · rw [h1]; abel
  · rw [h2]; abel
  · rw [h3, sub_self]

/-- For `M = N = R` the product `m ⊗ n ↦ mn` is well defined. -/
theorem exists_mul : ∃ s : Tens R R R →+ R, ∀ m n, s (tm R m n) = m * n :=
  exists_hom R (fun m n => m * n) add_mul mul_add fun m r n => by simp [mul_assoc]

end Ring

/-- Two real matrices with two rows and two columns that do not commute. -/
theorem matrices_ne : (!![0, 1; 0, 0] : Matrix (Fin 2) (Fin 2) ℝ) * !![0, 0; 1, 0] ≠
    !![0, 0; 1, 0] * !![0, 1; 0, 0] := by
  intro h
  have := congrFun (congrFun h 0) 0
  simp at this

/-- For `M = N = R` and `m = n = 1` the homomorphism `m ⊗ n ↦ mn` takes the values `rs` and `sr` on the
two sides of `mrs ⊗ n = m ⊗ srn`, and also on those of `mr ⊗ sn = ms ⊗ rn`. -/
theorem two_values (R : Type*) [Ring R] :
    ∃ p : Tens R R R →+ R, (∀ m n, p (tm R m n) = m * n) ∧
      ∀ r s : R,
        (p (tm R (op s • op r • (1 : R)) (1 : R)) = r * s ∧
          p (tm R (1 : R) (s • r • (1 : R))) = s * r) ∧
        (p (tm R (op r • (1 : R)) (s • (1 : R))) = r * s ∧
          p (tm R (op s • (1 : R)) (r • (1 : R))) = s * r) := by
  obtain ⟨p, hp⟩ := exists_mul R
  exact ⟨p, hp, fun r s => by simp [hp]⟩

/-- Drill `dev.lin.tensors.rings.cube-and-tetrahedron/which-crossings`. Mathlib writes `op r • m` for
`mr`, so `mrs` is `op s • op r • m`; it is the same as `m(rs)`. For all rings, modules and elements
`mrs ⊗ n = m ⊗ rsn`, `mr ⊗ sn = m ⊗ rsn` and `mr ⊗ sn = mrs ⊗ n`. The other two equations,
`mrs ⊗ n = m ⊗ srn` and `mr ⊗ sn = ms ⊗ rn`, do not hold for all. They fail in every ring with
`rs ≠ sr`, for `M = N = R` and `m = n = 1`: the homomorphism `m ⊗ n ↦ mn` gives `rs` on the left and
`sr` on the right. There are such matrices. -/
theorem which_crossings :
    (∀ (R M N : Type*) [Ring R] [AddCommGroup M] [Module Rᵐᵒᵖ M] [AddCommGroup N] [Module R N]
        (m : M) (n : N) (r s : R),
      tm R (op s • op r • m) n = tm R m (r • s • n) ∧
      tm R (op r • m) (s • n) = tm R m (r • s • n) ∧
      tm R (op r • m) (s • n) = tm R (op s • op r • m) n ∧
      op s • op r • m = op (r * s) • m ∧ r • s • n = (r * s) • n) ∧
    (¬ ∀ (R M N : Type) [Ring R] [AddCommGroup M] [Module Rᵐᵒᵖ M] [AddCommGroup N] [Module R N]
        (m : M) (n : N) (r s : R), tm R (op s • op r • m) n = tm R m (s • r • n)) ∧
    (¬ ∀ (R M N : Type) [Ring R] [AddCommGroup M] [Module Rᵐᵒᵖ M] [AddCommGroup N] [Module R N]
        (m : M) (n : N) (r s : R), tm R (op r • m) (s • n) = tm R (op s • m) (r • n)) ∧
    (∀ (R : Type*) [Ring R], ∃ p : Tens R R R →+ R, (∀ m n, p (tm R m n) = m * n) ∧
      ∀ r s : R,
        (p (tm R (op s • op r • (1 : R)) (1 : R)) = r * s ∧
          p (tm R (1 : R) (s • r • (1 : R))) = s * r) ∧
        (p (tm R (op r • (1 : R)) (s • (1 : R))) = r * s ∧
          p (tm R (op s • (1 : R)) (r • (1 : R))) = s * r)) ∧
    (∃ r s : Matrix (Fin 2) (Fin 2) ℝ, r * s ≠ s * r) := by
  refine ⟨fun R M N _ _ _ _ _ m n r s => ⟨?_, ?_, ?_, ?_, ?_⟩, fun h => ?_, fun h => ?_, two_values,
    ⟨_, _, matrices_ne⟩⟩
  · rw [tm_cross, tm_cross]
  · rw [tm_cross]
  · rw [tm_cross R (op r • m)]
  · rw [smul_smul, op_mul]
  · rw [smul_smul]
  · obtain ⟨p, -, hp⟩ := two_values (Matrix (Fin 2) (Fin 2) ℝ)
    have hrs := (hp !![0, 1; 0, 0] !![0, 0; 1, 0]).1
    apply matrices_ne
    rw [← hrs.1, ← hrs.2, h]
  · obtain ⟨p, -, hp⟩ := two_values (Matrix (Fin 2) (Fin 2) ℝ)
    have hrs := (hp !![0, 1; 0, 0] !![0, 0; 1, 0]).2
    apply matrices_ne
    rw [← hrs.1, ← hrs.2, h]

/-- The ring of all real matrices with two rows and two columns. -/
abbrev Mat : Type := Matrix (Fin 2) (Fin 2) ℝ

/-- The rows `(a, b)` of real numbers. -/
def Row : Type := Fin 2 → ℝ

/-- The columns of two real numbers. -/
def Col : Type := Fin 2 → ℝ

noncomputable instance : AddCommGroup Row := inferInstanceAs (AddCommGroup (Fin 2 → ℝ))

noncomputable instance : AddCommGroup Col := inferInstanceAs (AddCommGroup (Fin 2 → ℝ))

/-- Matrices act on rows from the right: `xA` is the product of the row `x` and the matrix `A`. -/
noncomputable instance : Module Matᵐᵒᵖ Row where
  smul A x := Matrix.vecMul x A.unop
  one_smul x := Matrix.vecMul_one x
  mul_smul A B x := (Matrix.vecMul_vecMul x B.unop A.unop).symm
  smul_zero A := Matrix.zero_vecMul A.unop
  smul_add A x y := Matrix.add_vecMul A.unop x y
  add_smul A B x := Matrix.vecMul_add A.unop B.unop x
  zero_smul x := Matrix.vecMul_zero x

/-- Matrices act on columns from the left: `Ay` is the product of the matrix `A` and the column
`y`. -/
noncomputable instance : Module Mat Col where
  smul A y := Matrix.mulVec A y
  one_smul y := Matrix.one_mulVec y
  mul_smul A B y := (Matrix.mulVec_mulVec y A B).symm
  smul_zero A := Matrix.mulVec_zero A
  smul_add A x y := Matrix.mulVec_add A x y
  add_smul A B y := Matrix.add_mulVec A B y
  zero_smul y := Matrix.zero_mulVec y

/-- The row `(a, b)`. -/
def row (a b : ℝ) : Row := ![a, b]

/-- The column with the entries `a` and `b`. -/
def col (a b : ℝ) : Col := ![a, b]

/-- The product of a matrix with a row on the left, in entries. -/
theorem row_smul (a b p q r s : ℝ) :
    op (!![p, q; r, s] : Mat) • row a b = row (a * p + b * r) (a * q + b * s) := by
  change Matrix.vecMul ![a, b] !![p, q; r, s] = ![_, _]
  ext i
  fin_cases i <;> simp [Matrix.vecMul, dotProduct, Fin.sum_univ_two]

/-- The product of a matrix with a column on the right, in entries. -/
theorem col_smul (a b p q r s : ℝ) :
    (!![p, q; r, s] : Mat) • col a b = col (p * a + q * b) (r * a + s * b) := by
  change Matrix.mulVec !![p, q; r, s] ![a, b] = ![_, _]
  ext i
  fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]

/-- The map that sends `x ⊗ y` to the number `xy` is well defined. -/
theorem exists_dot : ∃ s : Tens Mat Row Col →+ ℝ,
    ∀ a b c d : ℝ, s (tm Mat (row a b) (col c d)) = a * c + b * d := by
  obtain ⟨s, hs⟩ := exists_hom Mat (M := Row) (N := Col) (G := ℝ)
    (fun x y => dotProduct (α := ℝ) (m := Fin 2) x y)
    (fun x x' y => add_dotProduct x x' y) (fun x y y' => dotProduct_add x y y')
    (fun x A y => (Matrix.dotProduct_mulVec x A y).symm)
  refine ⟨s, fun a b c d => ?_⟩
  rw [hs]
  change dotProduct ![a, b] ![c, d] = _
  simp [dotProduct, Fin.sum_univ_two]

/-- Drill `dev.lin.tensors.rings.cube-and-tetrahedron/row-and-column`. In the tensor product of rows and
columns over the ring of real matrices with two rows and two columns, `(1, 2) ⊗ (3, 4)` is
`(c, 0) ⊗ (1, 0)` for `c = 11` and for no other real number `c`. The second part is the map
`x ⊗ y ↦ xy` with its values on both sides. The third is the calculation of the explanation, with the
matrix `A` that has the rows `(1, 2)` and `(0, 0)`: `(1, 2) = (1, 0)A`, and `A` times the column `3, 4` is
the column `11, 0`, and `11` crosses back as a multiple of the identity matrix. -/
theorem row_and_column :
    (∀ c : ℝ, tm Mat (row 1 2) (col 3 4) = tm Mat (row c 0) (col 1 0) ↔ c = 11) ∧
    (∃ s : Tens Mat Row Col →+ ℝ,
      (∀ a b c d : ℝ, s (tm Mat (row a b) (col c d)) = a * c + b * d) ∧
      s (tm Mat (row 1 2) (col 3 4)) = 11 ∧ ∀ c : ℝ, s (tm Mat (row c 0) (col 1 0)) = c) ∧
    (let A : Mat := !![1, 2; 0, 0]
      let E : Mat := !![11, 0; 0, 11]
      op A • row 1 0 = row 1 2 ∧ A • col 3 4 = col 11 0 ∧
      tm Mat (row 1 2) (col 3 4) = tm Mat (row 1 0) (col 11 0) ∧
      E • col 1 0 = col 11 0 ∧ op E • row 1 0 = row 11 0 ∧
      tm Mat (row 1 0) (col 11 0) = tm Mat (row 11 0) (col 1 0)) := by
  have a1 : op (!![1, 2; 0, 0] : Mat) • row 1 0 = row 1 2 := by rw [row_smul]; norm_num
  have a2 : (!![1, 2; 0, 0] : Mat) • col 3 4 = col 11 0 := by rw [col_smul]; norm_num
  have e1 : (!![11, 0; 0, 11] : Mat) • col 1 0 = col 11 0 := by rw [col_smul]; norm_num
  have e2 : op (!![11, 0; 0, 11] : Mat) • row 1 0 = row 11 0 := by rw [row_smul]; norm_num
  have t1 : tm Mat (row 1 2) (col 3 4) = tm Mat (row 1 0) (col 11 0) := by
    rw [← a1, tm_cross, a2]
  have t2 : tm Mat (row 1 0) (col 11 0) = tm Mat (row 11 0) (col 1 0) := by
    rw [← e1, ← tm_cross, e2]
  obtain ⟨s, hs⟩ := exists_dot
  have s1 : s (tm Mat (row 1 2) (col 3 4)) = 11 := by rw [hs]; norm_num
  have s2 : ∀ c : ℝ, s (tm Mat (row c 0) (col 1 0)) = c := fun c => by rw [hs]; ring
  refine ⟨fun c => ⟨fun h => ?_, ?_⟩, ⟨s, hs, s1, s2⟩, a1, a2, t1, e1, e2, t2⟩
  · rw [← s2 c, ← h, s1]
  · rintro rfl
    exact t1.trans t2

end Arche.Drills.Items.CubeAndTetrahedron
