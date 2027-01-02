import Arche.Lessons.GroupProofs.FreePresentations1.Dicyclic
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.GroupTheory.Index
import Mathlib.GroupTheory.SpecificGroups.Quaternion
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
import Mathlib.RingTheory.RootsOfUnity.Complex

/-!
# The dicyclic presentation: a model in the unit quaternions
-/

set_option autoImplicit false

namespace Arche.Lessons.GroupProofs.FreePresentations1.DicyclicMatrices

open FreePresentations2.Shared Shared Dicyclic Matrix ComplexConjugate

/-! ### Dicyclic groups -/

/-- `G` is dicyclic of order `4n` with standard pair of generators `(a, b)`. -/
structure IsDicyclic (n : ℕ) {G : Type*} [Group G] (a b : G) : Prop where
  card : Nat.card G = 4 * n
  generate : Subgroup.closure {a, b} = ⊤
  order_a : orderOf a = 2 * n
  order_b : orderOf b = 4
  invert : b * a * b⁻¹ = a⁻¹

lemma range_two {G : Type*} (φ : Fin 2 → G) : Set.range φ = {φ 0, φ 1} := by
  ext g
  simp [Fin.exists_fin_two, eq_comm]

/-- In a dicyclic group `b² = aⁿ`: `⟨a⟩` has index `2`, so `b²` is a power of `a`, and it has
order `2`. -/
lemma IsDicyclic.square {n : ℕ} (hn : 1 ≤ n) {G : Type*} [Group G] {a b : G}
    (h : IsDicyclic n a b) : b ^ 2 = a ^ n := by
  have index : (Subgroup.zpowers a).index = 2 := by
    have := (Subgroup.zpowers a).card_mul_index
    rw [Nat.card_zpowers, h.order_a, h.card] at this
    have : 2 * n * (Subgroup.zpowers a).index = 2 * n * 2 := by rw [this]; ring
    exact Nat.eq_of_mul_eq_mul_left (by omega) this
  obtain ⟨k, hk⟩ := Subgroup.sq_mem_of_index_two index b
  have fin : a ^ (2 * n) = 1 := h.order_a ▸ pow_orderOf_eq_one a
  obtain ⟨i, hi, e⟩ := reduce_exponent (n := 2 * n) (by omega) fin k
  have e : b ^ 2 = a ^ i := hk.symm.trans e
  have four : a ^ (i * 2) = 1 := by
    rw [pow_mul, ← e, ← pow_mul]
    exact orderOf_dvd_iff_pow_eq_one.1 (by rw [h.order_b])
  have div := orderOf_dvd_of_pow_eq_one four
  rw [h.order_a, mul_comm i 2] at div
  obtain ⟨c, rfl⟩ := Nat.dvd_of_mul_dvd_mul_left two_pos div
  have hc : c < 2 := by
    by_contra hc
    have := Nat.mul_le_mul_left n (not_lt.1 hc)
    omega
  interval_cases c
  · have := orderOf_dvd_of_pow_eq_one (e.trans (by simp))
    rw [h.order_b] at this
    omega
  · simpa using e

/-- The presented group maps isomorphically to every dicyclic group of order `4n`. -/
lemma to_dicyclic {n : ℕ} (hn : 1 ≤ n) (o : OrderAndForms n) {H : Type*} [Group H] {a b : H}
    (h : IsDicyclic n a b) : ∃ e : Pres (dic n) ≃* H, e (gen _ 0) = a ∧ e (gen _ 1) = b := by
  let φ : Fin 2 → H := ![a, b]
  have rel : ∀ r ∈ dic n, val φ r = 1 :=
    (relators_dic φ).2 ⟨h.order_a ▸ pow_orderOf_eq_one a, h.square hn, h.invert⟩
  have onto : Function.Surjective (dyck φ rel) := by
    intro g
    obtain ⟨w, rfl⟩ := surjective_val (φ := φ) (by rw [range_two]; exact h.generate) g
    exact ⟨bar _ w, dyck_bar φ rel w⟩
  have : Finite (Pres (dic n)) := Finite.of_surjective _ (form_surjective hn)
  exact ⟨MulEquiv.ofBijective _ (onto.bijective_of_nat_card_le (by rw [o.card, h.card])),
    dyck_gen φ rel 0, dyck_gen φ rel 1⟩

/-- Mathlib's group `QuaternionGroup n` is dicyclic of order `4n`. -/
lemma quaternionGroup {n : ℕ} (hn : 1 ≤ n) :
    IsDicyclic n (QuaternionGroup.a 1 : QuaternionGroup n) (QuaternionGroup.xa 0) := by
  have : NeZero n := ⟨by omega⟩
  have : NeZero (2 * n) := ⟨by omega⟩
  refine ⟨by rw [Nat.card_eq_fintype_card, QuaternionGroup.card],
    (Subgroup.eq_top_iff' _).2 fun g => ?_, QuaternionGroup.orderOf_a_one,
    QuaternionGroup.orderOf_xa 0, ?_⟩
  · have ha (i : ZMod (2 * n)) : (QuaternionGroup.a i : QuaternionGroup n) ∈
        Subgroup.closure {QuaternionGroup.a 1, QuaternionGroup.xa 0} := by
      rw [← ZMod.natCast_zmod_val i, ← QuaternionGroup.a_one_pow]
      exact pow_mem (Subgroup.subset_closure (by simp)) _
    cases g with
    | a i => exact ha i
    | xa i =>
      have : (QuaternionGroup.xa i : QuaternionGroup n) =
          QuaternionGroup.xa 0 * QuaternionGroup.a i := by simp
      rw [this]
      exact mul_mem (Subgroup.subset_closure (by simp)) (ha i)
  · rw [mul_inv_eq_iff_eq_mul, eq_inv_mul_iff_mul_eq]
    simp

/-! ### The matrices -/

/-- `ζ = e^(πi/n)`. -/
noncomputable def ζ (n : ℕ) : ℂ := Complex.exp (Real.pi * Complex.I / n)

lemma ζ_ne (n : ℕ) : ζ n ≠ 0 := Complex.exp_ne_zero _

lemma ζ_pow {n : ℕ} (hn : 1 ≤ n) : ζ n ^ n = -1 := by
  have : (n : ℂ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
  rw [ζ, ← Complex.exp_natCast_mul, mul_div_cancel₀ _ this, Complex.exp_pi_mul_I]

/-- `ζ` has multiplicative order `2n`. -/
lemma ζ_primitive {n : ℕ} (hn : 1 ≤ n) : IsPrimitiveRoot (ζ n) (2 * n) := by
  have : (n : ℂ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
  have h := Complex.isPrimitiveRoot_exp (2 * n) (by omega)
  convert h using 1
  rw [ζ]
  congr 1
  push_cast
  field_simp

/-- `A = diag(ζ, ζ⁻¹)`. -/
noncomputable def A (n : ℕ) : GL (Fin 2) ℂ where
  val := !![ζ n, 0; 0, (ζ n)⁻¹]
  inv := !![(ζ n)⁻¹, 0; 0, ζ n]
  val_inv := by simp [Matrix.one_fin_two, ζ_ne]
  inv_val := by simp [Matrix.one_fin_two, ζ_ne]

/-- `B = (0, -1; 1, 0)`. -/
def B : GL (Fin 2) ℂ where
  val := !![0, -1; 1, 0]
  inv := !![0, 1; -1, 0]
  val_inv := by simp [Matrix.one_fin_two]
  inv_val := by simp [Matrix.one_fin_two]

lemma A_pow (n k : ℕ) : (↑(A n ^ k) : Matrix (Fin 2) (Fin 2) ℂ) =
    !![ζ n ^ k, 0; 0, (ζ n ^ k)⁻¹] := by
  induction k with
  | zero => simp [Matrix.one_fin_two]
  | succ k ih => rw [pow_succ, Units.val_mul, ih]; simp [A, pow_succ, mul_comm]

lemma B_sq : (↑(B ^ 2) : Matrix (Fin 2) (Fin 2) ℂ) = !![-1, 0; 0, -1] := by
  rw [pow_two, Units.val_mul]; simp [B]

/-- `A²ⁿ = I`, `B² = Aⁿ = -I` and `B A B⁻¹ = A⁻¹`. -/
lemma model {n : ℕ} (hn : 1 ≤ n) :
    A n ^ (2 * n) = 1 ∧ B ^ 2 = A n ^ n ∧ B * A n * B⁻¹ = (A n)⁻¹ := by
  refine ⟨Units.ext ?_, Units.ext ?_, Units.ext ?_⟩
  · rw [A_pow, mul_comm, pow_mul, ζ_pow hn]; simp [Matrix.one_fin_two]
  · rw [A_pow, B_sq, ζ_pow hn]; simp
  · change !![0, -1; 1, 0] * !![ζ n, 0; 0, (ζ n)⁻¹] * !![0, 1; -1, 0] = !![(ζ n)⁻¹, 0; 0, ζ n]
    simp

/-- The value `Aⁱ Bʲ` for `j = 0, 1`; the diagonal is zero exactly when `j = 1`. -/
lemma value (n i j : ℕ) (hj : j < 2) : (↑(A n ^ i * B ^ j) : Matrix (Fin 2) (Fin 2) ℂ) =
    if j = 0 then !![ζ n ^ i, 0; 0, (ζ n ^ i)⁻¹] else !![0, -ζ n ^ i; (ζ n ^ i)⁻¹, 0] := by
  rw [Units.val_mul, A_pow]
  interval_cases j
  · simp
  · simp [B]

/-- The `4n` matrices `Aⁱ Bʲ` are different. -/
lemma different {n : ℕ} (hn : 1 ≤ n) {i j i' j' : ℕ} (hi : i < 2 * n) (hi' : i' < 2 * n)
    (hj : j < 2) (hj' : j' < 2) (e : A n ^ i * B ^ j = A n ^ i' * B ^ j') : i = i' ∧ j = j' := by
  have e := congrArg (Units.val : GL (Fin 2) ℂ → Matrix (Fin 2) (Fin 2) ℂ) e
  rw [value n i j hj, value n i' j' hj'] at e
  have h₀ := congrFun (congrFun e 0) 0
  have h₁ := congrFun (congrFun e 0) 1
  have nz (k : ℕ) : ζ n ^ k ≠ 0 := pow_ne_zero _ (ζ_ne n)
  interval_cases j <;> interval_cases j' <;> simp [ζ_ne] at h₀ h₁
  · exact ⟨(ζ_primitive hn).pow_inj hi hi' h₀, rfl⟩
  · exact ⟨(ζ_primitive hn).pow_inj hi hi' h₁, rfl⟩

/-- The group `⟨A, B⟩` of matrices. -/
noncomputable def M (n : ℕ) : Subgroup (GL (Fin 2) ℂ) := Subgroup.closure {A n, B}

/-- `A` and `B` as elements of `⟨A, B⟩`. -/
noncomputable def pair (n : ℕ) : Fin 2 → M n :=
  ![⟨A n, Subgroup.subset_closure (by simp)⟩, ⟨B, Subgroup.subset_closure (by simp)⟩]

lemma pair_generates (n : ℕ) : Subgroup.closure (Set.range (pair n)) = ⊤ := by
  rw [range_two]
  refine Eq.trans ?_ (Subgroup.closure_closure_coe_preimage (k := {A n, B}))
  congr 1
  ext g
  simp only [pair, Subtype.ext_iff, Set.mem_insert_iff, Set.mem_singleton_iff]
  rfl

/-- Recognition: the normal forms `aⁱ bʲ` have the different values `Aⁱ Bʲ`. -/
lemma recognised {n : ℕ} (hn : 1 ≤ n) : OrderAndForms n ∧
    ∃ e : Pres (dic n) ≃* M n, (e (gen _ 0) : GL (Fin 2) ℂ) = A n ∧
      (e (gen _ 1) : GL (Fin 2) ℂ) = B := by
  obtain ⟨h₁, h₂, h₃⟩ := model hn
  obtain ⟨ha, hb, hab⟩ := relations n
  have pr (i j : ℕ) : ((pair n 0 ^ i * pair n 1 ^ j : M n) : GL (Fin 2) ℂ) = A n ^ i * B ^ j := rfl
  obtain ⟨e, he, -⟩ := recognise (R := dic n) (pair n)
    ((relators_dic _).2 ⟨Subtype.ext h₁, Subtype.ext h₂, Subtype.ext h₃⟩) (pair_generates n)
    {w | ∃ i < 2 * n, ∃ j < 2, w = pow 0 (i : ℕ) ++ pow 1 (j : ℕ)}
    (fun g => by
      obtain ⟨w, rfl⟩ := bar_surjective _ g
      obtain ⟨i, hi, j, hj, h⟩ := collect hn _ ha hb hab w
      exact ⟨_, ⟨i, hi, j, hj, rfl⟩, by
        rw [bar, bar, h, val_append, val_pow, val_pow, zpow_natCast, zpow_natCast]⟩)
    (by
      rintro _ ⟨i, hi, j, hj, rfl⟩ _ ⟨i', hi', j', hj', rfl⟩ h
      simp only [val_append, val_pow, zpow_natCast] at h
      have h := congrArg (Subtype.val : M n → GL (Fin 2) ℂ) h
      rw [pr, pr] at h
      obtain ⟨rfl, rfl⟩ := different hn hi hi' hj hj' h
      rfl)
  refine ⟨of_injective hn fun p q h => ?_, e, by rw [he]; rfl, by rw [he]; rfl⟩
  have h := congrArg (fun g => (e g : GL (Fin 2) ℂ)) h
  simp only [form, map_mul, map_pow, he] at h
  obtain ⟨h₁, h₂⟩ := different hn p.1.2 q.1.2 p.2.2 q.2.2 h
  exact Prod.ext (Fin.ext h₁) (Fin.ext h₂)

/-- grp.free.dicyclic-presentation.proof-model-in-the-unit-quaternions.
Let `n ≥ 1` and `G = ⟨a, b | a²ⁿ, aⁿ b⁻², b a b⁻¹ a⟩`.
(1) `|G| = 4n`, every element is `aⁱ bʲ` for exactly one pair with `0 ≤ i < 2n` and `j ∈ {0, 1}`, and
`a`, `b` have orders `2n` and `4`.
(2) `G` is dicyclic of order `4n` with standard pair `(a, b)`; every dicyclic group of order `4n` is
isomorphic to `G` by an isomorphism that matches the standard pairs, Mathlib's `QuaternionGroup n`
among them; and `a ↦ A`, `b ↦ B` extends to an isomorphism from `G` onto the group of complex matrices
generated by `A` and `B`.
(3) For `n = 1` the group is cyclic of order `4`, generated by `b`. For `n = 2` the relators are `a⁴`,
`a² b⁻²`, `b a b⁻¹ a`. For `n = 3` the order is `12`, and for `n = 2 ^ (k - 2)` with `k ≥ 3` it is
`2 ^ k`.
Last, `a²ⁿ` is a consequence of the other two relators. -/
theorem dicyclic_presentation {n : ℕ} (hn : 1 ≤ n) :
    OrderAndForms n ∧
    (IsDicyclic n (gen (dic n) 0) (gen (dic n) 1) ∧
      (∀ (H : Type*) [Group H] (a b : H), IsDicyclic n a b →
        ∃ e : Pres (dic n) ≃* H, e (gen _ 0) = a ∧ e (gen _ 1) = b) ∧
      (∃ e : Pres (dic n) ≃* QuaternionGroup n,
        e (gen _ 0) = QuaternionGroup.a 1 ∧ e (gen _ 1) = QuaternionGroup.xa 0) ∧
      ∃ e : Pres (dic n) ≃* M n, (e (gen _ 0) : GL (Fin 2) ℂ) = A n ∧
        (e (gen _ 1) : GL (Fin 2) ℂ) = B) ∧
    ((n = 1 → Nat.card (Pres (dic n)) = 4 ∧ ∀ g, g ∈ Subgroup.zpowers (gen (dic n) 1)) ∧
      (dic 2 = {[(0, true), (0, true), (0, true), (0, true)],
        [(0, true), (0, true), (1, false), (1, false)],
        [(1, true), (0, true), (1, false), (0, true)]}) ∧
      (n = 3 → Nat.card (Pres (dic n)) = 12) ∧
      ∀ k, 3 ≤ k → n = 2 ^ (k - 2) → Nat.card (Pres (dic n)) = 2 ^ k) ∧
    bar {pow 0 n ++ pow 1 (-2), [((1 : Fin 2), true), (0, true), (1, false), (0, true)]}
      (pow 0 (2 * n : ℕ)) = 1 := by
  obtain ⟨o, m⟩ := recognised hn
  obtain ⟨ha, hb, hab⟩ := relations n
  have d : IsDicyclic n (gen (dic n) 0) (gen (dic n) 1) :=
    ⟨o.card, by rw [← range_two]; exact PresentedGroup.closure_range_of _, o.order_a, o.order_b, hab⟩
  refine ⟨o, ⟨d, fun H _ a b h => to_dicyclic hn o h, to_dicyclic hn o (quaternionGroup hn), m⟩,
    ⟨?_, rfl, ?_, ?_⟩, ?_⟩
  · rintro rfl
    refine ⟨o.card, fun g => ?_⟩
    -- `a = b²`
    have h : Subgroup.closure {gen (dic 1) 0, gen (dic 1) 1} ≤ Subgroup.zpowers (gen (dic 1) 1) := by
      rw [Subgroup.closure_le]
      rintro _ (rfl | rfl)
      · exact ⟨2, by simpa using hb⟩
      · exact Subgroup.mem_zpowers _
    exact h (d.generate ▸ Subgroup.mem_top g)
  · rintro rfl
    exact o.card
  · rintro k hk rfl
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hk
    rw [o.card, show 3 + k - 2 = k + 1 by omega]
    ring
  · -- `b` commutes with `b² = aⁿ` and inverts it
    set S : Set (Word (Fin 2)) :=
      {pow 0 n ++ pow 1 (-2), [(1, true), (0, true), (1, false), (0, true)]}
    have h₁ : gen S 1 ^ 2 = gen S 0 ^ n := (val_square n _).1 (bar_relator (Or.inl rfl))
    have h₂ : gen S 1 * gen S 0 * (gen S 1)⁻¹ = (gen S 0)⁻¹ :=
      (val_twist _).1 (bar_relator (Or.inr rfl))
    have h₃ : gen S 1 * gen S 0 ^ n * (gen S 1)⁻¹ = (gen S 0 ^ n)⁻¹ := by
      rw [← conj_pow, h₂, inv_pow]
    rw [← h₁, ← pow_succ', pow_succ, mul_inv_cancel_right] at h₃
    rw [bar, val_pow, zpow_natCast, two_mul, pow_add, ← h₁]
    exact mul_eq_one_iff_eq_inv.2 h₃

/-! ### The unit quaternions -/

/-- The group of the complex matrices `(z, -w̄; w, z̄)` with `|z|² + |w|² = 1`. -/
def unitQuaternions : Subgroup (GL (Fin 2) ℂ) where
  carrier := {g | ∃ z w : ℂ, Complex.normSq z + Complex.normSq w = 1 ∧
    (g : Matrix (Fin 2) (Fin 2) ℂ) = !![z, -conj w; w, conj z]}
  one_mem' := ⟨1, 0, by simp, by simp [Matrix.one_fin_two]⟩
  mul_mem' := by
    rintro g h ⟨z, w, e, hg⟩ ⟨z', w', e', hh⟩
    refine ⟨z * z' - conj w * w', w * z' + conj z * w', ?_, ?_⟩
    · have : Complex.normSq (z * z' - conj w * w') + Complex.normSq (w * z' + conj z * w') =
          (Complex.normSq z + Complex.normSq w) * (Complex.normSq z' + Complex.normSq w') := by
        simp [Complex.normSq_apply]; ring
      rw [this, e, e', one_mul]
    · rw [Units.val_mul, hg, hh]
      ext i j
      fin_cases i <;> fin_cases j <;> simp <;> ring
  inv_mem' := by
    rintro g ⟨z, w, e, hg⟩
    refine ⟨conj z, -w, by simpa using e, ?_⟩
    have e' : z * conj z + w * conj w = 1 := by
      rw [Complex.mul_conj, Complex.mul_conj]; exact_mod_cast e
    refine (Units.eq_inv_of_mul_eq_one_left (u := g) ?_).symm
    rw [hg, Matrix.one_fin_two]
    ext i j
    fin_cases i <;> fin_cases j <;> simp <;> first | ring1 | linear_combination e'

/-- The last paragraph of the text: `A` is the member with `z = cos(π/n) + i sin(π/n)` and `w = 0`, `B`
the member with `z = 0` and `w = 1`, so `⟨A, B⟩` is a subgroup of the unit quaternions. -/
theorem in_unitQuaternions (n : ℕ) :
    ζ n = Real.cos (Real.pi / n) + Real.sin (Real.pi / n) * Complex.I ∧ M n ≤ unitQuaternions := by
  have h : ζ n = Complex.exp ((Real.pi / n : ℝ) * Complex.I) := by
    rw [ζ]; congr 1; push_cast; ring
  have c : ζ n * conj (ζ n) = 1 := by
    rw [h, ← Complex.exp_conj, ← Complex.exp_add]; simp
  refine ⟨by rw [h, Complex.exp_mul_I]; push_cast; rfl, (Subgroup.closure_le _).2 ?_⟩
  rintro _ (rfl | rfl)
  · refine ⟨ζ n, 0, ?_, ?_⟩
    · rw [Complex.mul_conj] at c
      simpa using (by exact_mod_cast c : Complex.normSq (ζ n) = 1)
    · simp [A, eq_inv_of_mul_eq_one_right c]
  · exact ⟨0, 1, by simp, by simp [B]⟩

end Arche.Lessons.GroupProofs.FreePresentations1.DicyclicMatrices
