import Mathlib.LinearAlgebra.Matrix.Basis
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Quotient.Pi
import Mathlib.LinearAlgebra.FreeModule.PID
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.Data.ZMod.QuotientGroup
import Mathlib.Data.Int.GCD
import Mathlib.Logic.Relation
import Mathlib.Tactic

/-!
# Boxes in the plane (mod.grid.eg-two-moves, x.mod.grid.boxes)

Points of the plane over `R` are functions `Fin 2 → R`, written `![p, q]`.
-/

open Module Submodule

namespace Arche.Lessons.Next.N9Grid.Boxes

section Plane
variable {R : Type*} [CommRing R]

omit [CommRing R] in
lemma vec_ext {u v : Fin 2 → R} (h0 : u 0 = v 0) (h1 : u 1 = v 1) : u = v := by
  funext i
  fin_cases i <;> assumption

/-- Two vectors of the plane whose determinant is a unit are a basis. -/
theorem basis_of_det (u v : Fin 2 → R) (h : IsUnit (u 0 * v 1 - u 1 * v 0)) :
    ∃ b : Basis (Fin 2) R (Fin 2 → R), ⇑b = ![u, v] := by
  obtain ⟨d, hd⟩ := h
  have inv : (↑d⁻¹ : R) * (u 0 * v 1 - u 1 * v 0) = 1 := by rw [← hd, Units.inv_mul]
  have li : LinearIndependent R ![u, v] := by
    rw [LinearIndependent.pair_iff]
    intro s t e
    have e0 := congrFun e 0
    have e1 := congrFun e 1
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at e0 e1
    exact ⟨by linear_combination (-s) * inv + ↑d⁻¹ * v 1 * e0 - ↑d⁻¹ * v 0 * e1,
      by linear_combination (-t) * inv - ↑d⁻¹ * u 1 * e0 + ↑d⁻¹ * u 0 * e1⟩
  refine ⟨Basis.mk li fun w _ => ?_, Basis.coe_mk _ _⟩
  rw [Matrix.range_cons, Matrix.range_cons, Matrix.range_empty, Set.union_empty,
    Set.singleton_union, mem_span_pair]
  refine ⟨↑d⁻¹ * (w 0 * v 1 - w 1 * v 0), ↑d⁻¹ * (u 0 * w 1 - u 1 * w 0), vec_ext ?_ ?_⟩ <;>
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  · linear_combination w 0 * inv
  · linear_combination w 1 * inv

/-- Nonzero multiples of the members of a basis are a basis of what they generate. -/
theorem box_basis [IsDomain R] {y₁ y₂ : Fin 2 → R} (hb : ∃ b : Basis (Fin 2) R (Fin 2 → R),
    ⇑b = ![y₁, y₂]) {a₁ a₂ : R} (h₁ : a₁ ≠ 0) (h₂ : a₂ ≠ 0) {N : Submodule R (Fin 2 → R)}
    (hN : N = span R {a₁ • y₁, a₂ • y₂}) :
    ∃ c : Basis (Fin 2) R N, (c 0 : Fin 2 → R) = a₁ • y₁ ∧ (c 1 : Fin 2 → R) = a₂ • y₂ := by
  obtain ⟨b, hb⟩ := hb
  have li : LinearIndependent R ![a₁ • y₁, a₂ • y₂] := by
    have hb' := b.linearIndependent
    rw [hb, LinearIndependent.pair_iff] at hb'
    rw [LinearIndependent.pair_iff]
    intro s t e
    rw [smul_smul, smul_smul] at e
    obtain ⟨x, y⟩ := hb' _ _ e
    exact ⟨(mul_eq_zero.mp x).resolve_right h₁, (mul_eq_zero.mp y).resolve_right h₂⟩
  have hs : span R (Set.range ![a₁ • y₁, a₂ • y₂]) = N := by
    rw [hN, Matrix.range_cons, Matrix.range_cons, Matrix.range_empty, Set.union_empty,
      Set.singleton_union]
  refine ⟨(Basis.span li).map (LinearEquiv.ofEq _ _ hs), ?_, ?_⟩ <;>
    simp [Basis.span_apply]

/-- In the box the quotient can be read off: it is `R/(a₁) × R/(a₂)`. -/
theorem box_quotient {y₁ y₂ : Fin 2 → R} (hb : ∃ b : Basis (Fin 2) R (Fin 2 → R),
    ⇑b = ![y₁, y₂]) {a₁ a₂ : R} {N : Submodule R (Fin 2 → R)}
    (hN : N = span R {a₁ • y₁, a₂ • y₂}) :
    Nonempty (((Fin 2 → R) ⧸ N) ≃ₗ[R] ((R ⧸ Ideal.span {a₁}) × (R ⧸ Ideal.span {a₂}))) := by
  obtain ⟨b, hb⟩ := hb
  have b0 : b 0 = y₁ := by rw [hb]; rfl
  have b1 : b 1 = y₂ := by rw [hb]; rfl
  subst b0 b1
  let f : (Fin 2 → R) →ₗ[R] ((R ⧸ Ideal.span {a₁}) × (R ⧸ Ideal.span {a₂})) :=
    ((Ideal.span {a₁}).mkQ ∘ₗ b.coord 0).prod ((Ideal.span {a₂}).mkQ ∘ₗ b.coord 1)
  have hf : Function.Surjective f := by
    rintro ⟨x, y⟩
    obtain ⟨x, rfl⟩ := Submodule.mkQ_surjective _ x
    obtain ⟨y, rfl⟩ := Submodule.mkQ_surjective _ y
    exact ⟨x • b 0 + y • b 1, by simp [f]⟩
  have ker : N = LinearMap.ker f := by
    ext w
    have hw : w = b.repr w 0 • b 0 + b.repr w 1 • b 1 := by
      conv_lhs => rw [← b.sum_repr w, Fin.sum_univ_two]
    have : w ∈ LinearMap.ker f ↔ a₁ ∣ b.repr w 0 ∧ a₂ ∣ b.repr w 1 := by
      rw [LinearMap.mem_ker, Prod.ext_iff, ← Ideal.mem_span_singleton, ← Ideal.mem_span_singleton]
      exact and_congr (Submodule.Quotient.mk_eq_zero _) (Submodule.Quotient.mk_eq_zero _)
    rw [this, hN, mem_span_pair]
    constructor
    · rintro ⟨s, t, rfl⟩
      simp
    · rintro ⟨⟨s, hs⟩, ⟨t, ht⟩⟩
      refine ⟨s, t, ?_⟩
      rw [hw, hs, ht, smul_smul, smul_smul, mul_comm s, mul_comm t]
  exact ⟨(Submodule.quotEquivOfEq _ _ ker).trans (f.quotKerEquivOfSurjective hf)⟩

/-- If the first side is `1`, only the second factor is left. -/
theorem box_quotient_one {y₁ y₂ : Fin 2 → R} (hb : ∃ b : Basis (Fin 2) R (Fin 2 → R),
    ⇑b = ![y₁, y₂]) {a : R} {N : Submodule R (Fin 2 → R)}
    (hN : N = span R {(1 : R) • y₁, a • y₂}) :
    Nonempty (((Fin 2 → R) ⧸ N) ≃ₗ[R] (R ⧸ Ideal.span {a})) := by
  obtain ⟨e⟩ := box_quotient hb hN
  have : Subsingleton (R ⧸ Ideal.span {(1 : R)}) :=
    Submodule.Quotient.subsingleton_iff.mpr Ideal.span_singleton_one
  have : Unique (R ⧸ Ideal.span {(1 : R)}) := Unique.mk' _
  exact ⟨e.trans LinearEquiv.uniqueProd⟩

end Plane

/-! ### A piece with two moves -/

/-- What the moves `(3, 1)` and `(1, 2)` reach. -/
def knight : Submodule ℤ (Fin 2 → ℤ) := span ℤ {![3, 1], ![1, 2]}

/-- What `(2, 0)` and `(0, 3)` generate. -/
def other : Submodule ℤ (Fin 2 → ℤ) := span ℤ {![2, 0], ![0, 3]}

lemma mem_other (w : Fin 2 → ℤ) : w ∈ other ↔ 2 ∣ w 0 ∧ 3 ∣ w 1 := by
  rw [other, mem_span_pair]
  constructor
  · rintro ⟨s, t, rfl⟩
    simp
  · rintro ⟨⟨s, hs⟩, ⟨t, ht⟩⟩
    exact ⟨s, t, vec_ext (by simp [hs, mul_comm]) (by simp [ht, mul_comm])⟩

lemma other_eq : other = span ℤ {(1 : ℤ) • ![2, 3], (6 : ℤ) • ![1, 1]} := by
  apply le_antisymm <;> refine span_le.mpr ?_ <;> rintro _ (rfl | rfl)
  · exact mem_span_pair.mpr ⟨-2, 1, by ext i; fin_cases i <;> simp⟩
  · exact mem_span_pair.mpr ⟨3, -1, by ext i; fin_cases i <;> simp⟩
  · exact (mem_other _).mpr (by simp)
  · exact (mem_other _).mpr (by simp)

lemma knight_eq : knight = span ℤ {(1 : ℤ) • ![1, 2], (5 : ℤ) • ![0, 1]} := by
  apply le_antisymm <;> refine span_le.mpr ?_ <;> rintro _ (rfl | rfl)
  · exact mem_span_pair.mpr ⟨3, -1, by ext i; fin_cases i <;> simp⟩
  · exact mem_span_pair.mpr ⟨1, 0, by ext i; fin_cases i <;> simp⟩
  · exact mem_span_pair.mpr ⟨0, 1, by ext i; fin_cases i <;> simp⟩
  · exact mem_span_pair.mpr ⟨-1, 3, by ext i; fin_cases i <;> simp⟩

/-- No basis of `ℤ²` contains two vectors that generate less than `ℤ²`. -/
lemma no_completion {u v : Fin 2 → ℤ} (huv : u ≠ v) (h : span ℤ {u, v} ≠ ⊤) :
    ¬ ∃ (ι : Type*) (b : Basis ι ℤ (Fin 2 → ℤ)), u ∈ Set.range b ∧ v ∈ Set.range b := by
  rintro ⟨ι, b, ⟨i, rfl⟩, ⟨j, rfl⟩⟩
  have : Fintype ι := @Fintype.ofFinite ι (Module.Finite.finite_basis b)
  have card : Fintype.card ι = 2 := by
    rw [← Module.finrank_eq_card_basis b]; simp
  have ij : i ≠ j := fun e => huv (e ▸ rfl)
  classical
  have all : ({i, j} : Finset ι) = Finset.univ :=
    Finset.eq_univ_of_card _ (by rw [Finset.card_pair ij, card])
  apply h
  rw [← b.span_eq]
  congr 1
  ext x
  constructor
  · rintro (rfl | rfl) <;> exact ⟨_, rfl⟩
  · rintro ⟨k, rfl⟩
    have hk : k ∈ ({i, j} : Finset ι) := all ▸ Finset.mem_univ k
    rcases Finset.mem_insert.mp hk with rfl | hk
    · exact Or.inl rfl
    · exact Or.inr (by rw [Finset.mem_singleton.mp hk]; rfl)

/-- mod.grid.eg-two-moves. The points that a piece with two moves reaches, as a box, and a
subgroup whose box does not show in the coordinates. -/
theorem eg_knight :
    -- `y₁, y₂` is a basis of `ℤ²`, and `N` is the box with the sides `1, 5`
    (∃ b : Basis (Fin 2) ℤ (Fin 2 → ℤ), ⇑b = ![![1, 2], ![0, 1]]) ∧
    (3 : ℤ) • ![1, 2] - ![3, 1] = (![0, 5] : Fin 2 → ℤ) ∧ ![0, 5] = (5 : ℤ) • (![0, 1] : Fin 2 → ℤ) ∧
    knight = span ℤ {![1, 2], (5 : ℤ) • ![0, 1]} ∧
    Nonempty (((Fin 2 → ℤ) ⧸ knight) ≃+ ZMod 5) ∧ knight.toAddSubgroup.index = 5 ∧
    -- the generators are independent, no basis, and in no basis
    LinearIndependent ℤ (![![3, 1], ![1, 2]] : Fin 2 → Fin 2 → ℤ) ∧ knight ≠ ⊤ ∧
    (¬ ∃ (ι : Type*) (b : Basis ι ℤ (Fin 2 → ℤ)), ![3, 1] ∈ Set.range b ∧ ![1, 2] ∈ Set.range b) ∧
    -- `N'`: the values of the coordinates, and of `q - p`
    other.map (LinearMap.proj 0) = Ideal.span {(2 : ℤ)} ∧
    other.map (LinearMap.proj 1) = Ideal.span {(3 : ℤ)} ∧
    ![2, 3] ∈ other ∧ (![2, 3] : Fin 2 → ℤ) 1 - (![2, 3] : Fin 2 → ℤ) 0 = 1 ∧
    (∃ b : Basis (Fin 2) ℤ (Fin 2 → ℤ), ⇑b = ![![2, 3], ![1, 1]]) ∧
    (6 : ℤ) • ![1, 1] = (3 : ℤ) • ![2, 0] + (2 : ℤ) • (![0, 3] : Fin 2 → ℤ) ∧
    (∃ c : Basis (Fin 2) ℤ other,
      (c 0 : Fin 2 → ℤ) = ![2, 3] ∧ (c 1 : Fin 2 → ℤ) = (6 : ℤ) • ![1, 1]) ∧
    other.toAddSubgroup.index = 6 := by
  have b := basis_of_det (![1, 2] : Fin 2 → ℤ) ![0, 1] (by simp)
  have b' := basis_of_det (![2, 3] : Fin 2 → ℤ) ![1, 1] (by simp)
  have k5 : Nonempty (((Fin 2 → ℤ) ⧸ knight) ≃+ ZMod 5) := by
    obtain ⟨e⟩ := box_quotient_one b knight_eq
    exact ⟨e.toAddEquiv.trans (Int.quotientSpanEquivZMod 5).toAddEquiv⟩
  have o6 : Nonempty (((Fin 2 → ℤ) ⧸ other) ≃+ ZMod 6) := by
    obtain ⟨e⟩ := box_quotient_one b' other_eq
    exact ⟨e.toAddEquiv.trans (Int.quotientSpanEquivZMod 6).toAddEquiv⟩
  have i5 : knight.toAddSubgroup.index = 5 := by
    obtain ⟨e⟩ := k5
    exact (Nat.card_congr e.toEquiv).trans (Nat.card_zmod 5)
  have i6 : other.toAddSubgroup.index = 6 := by
    obtain ⟨e⟩ := o6
    exact (Nat.card_congr e.toEquiv).trans (Nat.card_zmod 6)
  have ntop : knight ≠ ⊤ := by
    intro h
    rw [h] at i5
    simp at i5
  refine ⟨b, by ext i; fin_cases i <;> simp, by ext i; fin_cases i <;> simp,
    by simpa using knight_eq, k5, i5, ?_, ntop, no_completion ?_ ntop, ?_, ?_, ?_, by simp,
    b', by ext i; fin_cases i <;> simp, ?_, i6⟩
  · rw [LinearIndependent.pair_iff]
    intro s t e
    have e0 := congrFun e 0
    have e1 := congrFun e 1
    simp at e0 e1
    omega
  · intro h
    have := congrFun h 0
    simp at this
  · rw [other, Submodule.map_span, Set.image_pair]
    simp [Ideal.span]
  · rw [other, Submodule.map_span, Set.image_pair]
    simp [Ideal.span, span_insert_zero]
  · rw [mem_other]; simp
  · obtain ⟨c, c0, c1⟩ := box_basis b' one_ne_zero (by norm_num) other_eq
    exact ⟨c, c0.trans (one_smul _ _), c1⟩

/-! ### Find the box -/

/-- Step 1. The box in the integers. -/
theorem part_a :
    (∃ b : Basis (Fin 2) ℤ (Fin 2 → ℤ), ⇑b = ![![2, 1], ![1, 1]]) ∧ (2 : ℤ) ∣ 6 ∧
    ∃ c : Basis (Fin 2) ℤ (span ℤ {![4, 2], ![2, 4]} : Submodule ℤ (Fin 2 → ℤ)),
      (c 0 : Fin 2 → ℤ) = (2 : ℤ) • ![2, 1] ∧ (c 1 : Fin 2 → ℤ) = (6 : ℤ) • ![1, 1] := by
  have b := basis_of_det (![2, 1] : Fin 2 → ℤ) ![1, 1] (by simp)
  refine ⟨b, by norm_num, box_basis b (by norm_num) (by norm_num) ?_⟩
  apply le_antisymm <;> refine span_le.mpr ?_ <;> rintro _ (rfl | rfl)
  · exact mem_span_pair.mpr ⟨1, 0, by ext i; fin_cases i <;> simp⟩
  · exact mem_span_pair.mpr ⟨-1, 1, by ext i; fin_cases i <;> simp⟩
  · exact mem_span_pair.mpr ⟨1, 0, by ext i; fin_cases i <;> simp⟩
  · exact mem_span_pair.mpr ⟨1, 1, by ext i; fin_cases i <;> simp⟩

open Polynomial in
/-- Step 2. The box over the polynomials, and the two quotients. -/
theorem part_b (K : Type*) [Field K] :
    (∃ b : Basis (Fin 2) K[X] (Fin 2 → K[X]), ⇑b = ![![X, 1], ![1, 0]]) ∧ (1 : K[X]) ∣ X ^ 2 ∧
    (∃ c : Basis (Fin 2) K[X] (span K[X] {![X, 1], ![0, X]} : Submodule K[X] (Fin 2 → K[X])),
      (c 0 : Fin 2 → K[X]) = (1 : K[X]) • ![X, 1] ∧
      (c 1 : Fin 2 → K[X]) = (X ^ 2 : K[X]) • ![1, 0]) ∧
    Nonempty (((Fin 2 → K[X]) ⧸ span K[X] {![(X : K[X]), 1], ![0, X]}) ≃ₗ[K[X]]
      (K[X] ⧸ Ideal.span {(X : K[X]) ^ 2})) ∧
    Nonempty (((Fin 2 → K[X]) ⧸ span K[X] {![(X : K[X]), 0], ![0, X]}) ≃ₗ[K[X]]
      ((K[X] ⧸ Ideal.span {(X : K[X])}) × (K[X] ⧸ Ideal.span {(X : K[X])}))) ∧
    ¬ Nonempty (((Fin 2 → K[X]) ⧸ span K[X] {![(X : K[X]), 1], ![0, X]}) ≃ₗ[K[X]]
      ((Fin 2 → K[X]) ⧸ span K[X] {![(X : K[X]), 0], ![0, X]})) := by
  have b := basis_of_det (![X, 1] : Fin 2 → K[X]) ![1, 0] (by simp)
  have b' := basis_of_det (![1, 0] : Fin 2 → K[X]) ![0, 1] (by simp)
  have h : span K[X] {![(X : K[X]), 1], ![0, X]}
      = span K[X] {(1 : K[X]) • ![X, 1], (X ^ 2 : K[X]) • ![1, 0]} := by
    apply le_antisymm <;> refine span_le.mpr ?_ <;> rintro _ (rfl | rfl)
    · exact mem_span_pair.mpr ⟨1, 0, by ext1 i; fin_cases i <;> simp⟩
    · exact mem_span_pair.mpr ⟨X, -1, by ext1 i; fin_cases i <;> simp; ring⟩
    · exact mem_span_pair.mpr ⟨1, 0, by ext1 i; fin_cases i <;> simp⟩
    · exact mem_span_pair.mpr ⟨X, -1, by ext1 i; fin_cases i <;> simp; ring⟩
  have h' : span K[X] {![(X : K[X]), 0], ![0, X]}
      = span K[X] {(X : K[X]) • ![1, 0], (X : K[X]) • ![0, 1]} := by
    simp
  refine ⟨b, one_dvd _, box_basis b one_ne_zero (pow_ne_zero 2 X_ne_zero) h, box_quotient_one b h,
    box_quotient b' h', ?_⟩
  rintro ⟨e⟩
  -- `t` kills the second quotient
  have kill (m : (Fin 2 → K[X]) ⧸ span K[X] {![(X : K[X]), 0], ![0, X]}) :
      (X : K[X]) • m = 0 := by
    obtain ⟨w, rfl⟩ := Submodule.mkQ_surjective _ m
    rw [← map_smul, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero, mem_span_pair]
    exact ⟨w 0, w 1, vec_ext (by simp [mul_comm]) (by simp [mul_comm])⟩
  -- but not the first
  have z : (X : K[X]) • Submodule.mkQ (span K[X] {![(X : K[X]), 1], ![0, X]}) ![1, 0] = 0 :=
    e.injective (by rw [map_smul, kill, map_zero])
  rw [← map_smul, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero, mem_span_pair] at z
  obtain ⟨s, t, z⟩ := z
  have z0 := congrFun z 0
  have z1 := congrFun z 1
  simp at z0 z1
  have : s = 1 := z0
  rw [this] at z1
  have := congrArg (eval 0) z1
  simp at this

/-- The moves `(±a, ±b)` and `(±b, ±a)`, with all signs. -/
def IsMove (a b : ℕ) (d : ℤ × ℤ) : Prop :=
  (|d.1| = a ∧ |d.2| = b) ∨ (|d.1| = b ∧ |d.2| = a)

/-- A square that is reached from `(0, 0)` by finitely many moves. -/
def Reach (a b : ℕ) : ℤ × ℤ → Prop :=
  Relation.ReflTransGen (fun s t => IsMove a b (t - s)) 0

/-- Step 3. The squares that are reached form a subgroup. -/
def reached (a b : ℕ) : AddSubgroup (ℤ × ℤ) where
  carrier := {s | Reach a b s}
  zero_mem' := Relation.ReflTransGen.refl
  add_mem' := by
    intro s t hs ht
    have := Relation.ReflTransGen.lift (p := fun s t => IsMove a b (t - s)) (fun x => s + x)
      (fun x y h => by simpa [Function.onFun] using h) _ _ ht
    have this : Relation.ReflTransGen (fun s t => IsMove a b (t - s)) (s + 0) (s + t) := this
    rw [add_zero] at this
    exact hs.trans this
  neg_mem' := by
    intro s hs
    have := Relation.ReflTransGen.lift (p := fun s t => IsMove a b (t - s)) (fun x => -x)
      (fun x y h => by
        have e : -y - -x = -(y - x) := by abel
        simpa only [Function.onFun, e, IsMove, Prod.fst_neg, Prod.snd_neg, abs_neg] using h) _ _ hs
    have this : Relation.ReflTransGen (fun s t => IsMove a b (t - s)) (-0) (-s) := this
    rwa [neg_zero] at this

lemma move_mem {a b : ℕ} {d : ℤ × ℤ} (h : IsMove a b d) : d ∈ reached a b :=
  Relation.ReflTransGen.single (by simpa using h)

lemma mem_of_eq {N : AddSubgroup (ℤ × ℤ)} {u v w : ℤ × ℤ} (hu : u ∈ N) (hv : v ∈ N) (x y : ℤ)
    (h1 : w.1 = x * u.1 + y * v.1) (h2 : w.2 = x * u.2 + y * v.2) : w ∈ N := by
  have : w = x • u + y • v := Prod.ext (by simp [h1]) (by simp [h2])
  exact this ▸ N.add_mem (N.zsmul_mem hu x) (N.zsmul_mem hv y)

/-- `(2, 0)` and `(0, 2)` are reached. -/
lemma twos {a b : ℕ} (h : a.Coprime b) :
    ((2, 0) : ℤ × ℤ) ∈ reached a b ∧ ((0, 2) : ℤ × ℤ) ∈ reached a b := by
  obtain ⟨u, v, e⟩ := Nat.isCoprime_iff_coprime.mpr h
  have m1 : ((a, b) : ℤ × ℤ) ∈ reached a b := move_mem (Or.inl (by simp))
  have m2 : ((a, -b) : ℤ × ℤ) ∈ reached a b := move_mem (Or.inl (by simp))
  have m3 : ((b, a) : ℤ × ℤ) ∈ reached a b := move_mem (Or.inr (by simp))
  have m4 : ((b, -a) : ℤ × ℤ) ∈ reached a b := move_mem (Or.inr (by simp))
  have m5 : ((-a, b) : ℤ × ℤ) ∈ reached a b := move_mem (Or.inl (by simp))
  have m6 : ((-b, a) : ℤ × ℤ) ∈ reached a b := move_mem (Or.inr (by simp))
  have p1 : ((2 * a, 0) : ℤ × ℤ) ∈ reached a b :=
    mem_of_eq m1 m2 1 1 (by simp; ring) (by simp)
  have p2 : ((2 * b, 0) : ℤ × ℤ) ∈ reached a b :=
    mem_of_eq m3 m4 1 1 (by simp; ring) (by simp)
  have q1 : ((0, 2 * b) : ℤ × ℤ) ∈ reached a b :=
    mem_of_eq m1 m5 1 1 (by simp) (by simp; ring)
  have q2 : ((0, 2 * a) : ℤ × ℤ) ∈ reached a b :=
    mem_of_eq m3 m6 1 1 (by simp) (by simp; ring)
  exact ⟨mem_of_eq p1 p2 u v (by simp only; linear_combination (-2) * e) (by simp),
    mem_of_eq q2 q1 u v (by simp) (by simp only; linear_combination (-2) * e)⟩

/-- Only the coordinates modulo `2` count. -/
lemma modulo_two {a b : ℕ} (h : a.Coprime b) {s t : ℤ × ℤ} (hs : s ∈ reached a b)
    (h1 : 2 ∣ t.1 - s.1) (h2 : 2 ∣ t.2 - s.2) : t ∈ reached a b := by
  obtain ⟨x, hx⟩ := h1
  obtain ⟨y, hy⟩ := h2
  have := mem_of_eq (twos h).1 (twos h).2 (w := t - s) x y
    (by simp [hx, mul_comm]) (by simp [hy, mul_comm])
  simpa using (reached a b).add_mem this hs

theorem part_c {a b : ℕ} (h : a.Coprime b) :
    (Odd (a + b) → ∀ s, Reach a b s) ∧ (Even (a + b) → ∀ s, Reach a b s ↔ Even (s.1 + s.2)) := by
  have m1 : ((a, b) : ℤ × ℤ) ∈ reached a b := move_mem (Or.inl (by simp))
  have m3 : ((b, a) : ℤ × ℤ) ∈ reached a b := move_mem (Or.inr (by simp))
  constructor
  · intro odd s
    -- one is odd and the other even, so `(1, 0)` and `(0, 1)` are reached
    have units : ((1, 0) : ℤ × ℤ) ∈ reached a b ∧ ((0, 1) : ℤ × ℤ) ∈ reached a b := by
      rcases Nat.even_or_odd a with ha | ha
      · have hb : Odd b := by
          by_contra hb
          exact (Nat.not_odd_iff_even.mpr (ha.add (Nat.not_odd_iff_even.mp hb))) odd
        obtain ⟨x, rfl⟩ := ha
        obtain ⟨y, rfl⟩ := hb
        exact ⟨modulo_two h m3 ⟨-y, by push_cast; ring⟩ ⟨-x, by push_cast; ring⟩,
          modulo_two h m1 ⟨-x, by push_cast; ring⟩ ⟨-y, by push_cast; ring⟩⟩
      · have hb : Even b := by
          by_contra hb
          exact (Nat.not_odd_iff_even.mpr (ha.add_odd (Nat.not_even_iff_odd.mp hb))) odd
        obtain ⟨x, rfl⟩ := ha
        obtain ⟨y, rfl⟩ := hb
        exact ⟨modulo_two h m1 ⟨-x, by push_cast; ring⟩ ⟨-y, by push_cast; ring⟩,
          modulo_two h m3 ⟨-y, by push_cast; ring⟩ ⟨-x, by push_cast; ring⟩⟩
    exact mem_of_eq units.1 units.2 s.1 s.2 (by simp) (by simp)
  · intro even s
    constructor
    · intro hs
      induction hs with
      | refl => simp
      | tail _ step ih =>
        rename_i x y _
        have e : y.1 + y.2 = (x.1 + x.2) + ((y - x).1 + (y - x).2) := by simp; ring
        rw [e]
        refine ih.add ?_
        have ev : Even ((a : ℤ) + b) := by exact_mod_cast even
        have par (c d : ℤ) : Even (c + d) ↔ Even (|c| + |d|) := by
          simp only [Int.even_add, even_abs]
        rw [par]
        rcases step with ⟨p, q⟩ | ⟨p, q⟩ <;> rw [p, q]
        · exact ev
        · rwa [add_comm]
    · intro hs
      -- both even is excluded, so both are odd and `(1, 1)` is reached
      have odds : Odd a ∧ Odd b := by
        rcases Nat.even_or_odd a with ha | ha
        · have hb : Even b := (Nat.even_add.mp even).mp ha
          have := Nat.dvd_gcd ha.two_dvd hb.two_dvd
          rw [h] at this
          norm_num at this
        · exact ⟨ha, by
            by_contra hb
            exact (Nat.not_even_iff_odd.mpr ha)
              ((Nat.even_add.mp even).mpr (Nat.not_odd_iff_even.mp hb))⟩
      have one : ((1, 1) : ℤ × ℤ) ∈ reached a b := by
        obtain ⟨⟨x, hx⟩, ⟨y, hy⟩⟩ := odds
        exact modulo_two h m1 ⟨-x, by simp [hx]⟩ ⟨-y, by simp [hy]⟩
      obtain ⟨k, hk⟩ := hs
      exact mem_of_eq one (twos h).2 s.1 (k - s.1) (by simp) (by simp only; linarith)

/-- Step 4. Two different complements of `0 ⊕ ℤ/2`, both isomorphic to `ℤ`. -/
theorem part_d :
    (∀ c : ZMod 2, Nonempty (AddSubgroup.zmultiples ((1, c) : ℤ × ZMod 2) ≃+ ℤ) ∧
      IsCompl (AddSubgroup.zmultiples ((1, c) : ℤ × ZMod 2)) (AddSubgroup.prod ⊥ ⊤)) ∧
    AddSubgroup.zmultiples ((1, 0) : ℤ × ZMod 2) ≠ AddSubgroup.zmultiples (1, 1) := by
  refine ⟨fun c => ⟨?_, ?_⟩, ?_⟩
  · have inj : Function.Injective (zmultiplesHom (ℤ × ZMod 2) (1, c)) := by
      intro x y e
      have := congrArg Prod.fst e
      simpa using this
    exact ⟨(AddMonoidHom.ofInjective inj).symm⟩
  · constructor
    · rw [AddSubgroup.disjoint_def]
      rintro x ⟨k, rfl⟩ hx
      have : k = 0 := by simpa using (AddSubgroup.mem_prod.mp hx).1
      simp [this]
    · rw [codisjoint_iff, eq_top_iff]
      intro x _
      have h1 : x.1 • ((1, c) : ℤ × ZMod 2) ∈ AddSubgroup.zmultiples ((1, c) : ℤ × ZMod 2) :=
        ⟨x.1, rfl⟩
      have h2 : ((0, x.2 - x.1 • c) : ℤ × ZMod 2) ∈ (AddSubgroup.prod ⊥ ⊤ :
          AddSubgroup (ℤ × ZMod 2)) := AddSubgroup.mem_prod.mpr ⟨rfl, trivial⟩
      have := AddSubgroup.add_mem_sup h1 h2
      convert this using 1
      exact Prod.ext (by simp) (by simp)
  · intro e
    have : ((1, 1) : ℤ × ZMod 2) ∈ AddSubgroup.zmultiples ((1, 0) : ℤ × ZMod 2) :=
      e ▸ AddSubgroup.mem_zmultiples _
    obtain ⟨k, hk⟩ := this
    have := congrArg Prod.snd hk
    simp at this

open Polynomial in
/-- x.mod.grid.boxes.solution. (a) The box over the integers. (b) The box over the polynomials, and
the two quotients. (c) The squares that a leaper reaches. (d) The infinite cyclic part is not
determined as a subgroup. -/
theorem solution (K : Type*) [Field K] :
    ((∃ b : Basis (Fin 2) ℤ (Fin 2 → ℤ), ⇑b = ![![2, 1], ![1, 1]]) ∧ (2 : ℤ) ∣ 6 ∧
      ∃ c : Basis (Fin 2) ℤ (span ℤ {![4, 2], ![2, 4]} : Submodule ℤ (Fin 2 → ℤ)),
        (c 0 : Fin 2 → ℤ) = (2 : ℤ) • ![2, 1] ∧ (c 1 : Fin 2 → ℤ) = (6 : ℤ) • ![1, 1]) ∧
    ((∃ b : Basis (Fin 2) K[X] (Fin 2 → K[X]), ⇑b = ![![X, 1], ![1, 0]]) ∧ (1 : K[X]) ∣ X ^ 2 ∧
      (∃ c : Basis (Fin 2) K[X] (span K[X] {![X, 1], ![0, X]} : Submodule K[X] (Fin 2 → K[X])),
        (c 0 : Fin 2 → K[X]) = (1 : K[X]) • ![X, 1] ∧
        (c 1 : Fin 2 → K[X]) = (X ^ 2 : K[X]) • ![1, 0]) ∧
      Nonempty (((Fin 2 → K[X]) ⧸ span K[X] {![(X : K[X]), 1], ![0, X]}) ≃ₗ[K[X]]
        (K[X] ⧸ Ideal.span {(X : K[X]) ^ 2})) ∧
      Nonempty (((Fin 2 → K[X]) ⧸ span K[X] {![(X : K[X]), 0], ![0, X]}) ≃ₗ[K[X]]
        ((K[X] ⧸ Ideal.span {(X : K[X])}) × (K[X] ⧸ Ideal.span {(X : K[X])}))) ∧
      ¬ Nonempty (((Fin 2 → K[X]) ⧸ span K[X] {![(X : K[X]), 1], ![0, X]}) ≃ₗ[K[X]]
        ((Fin 2 → K[X]) ⧸ span K[X] {![(X : K[X]), 0], ![0, X]}))) ∧
    (∀ a b : ℕ, a.Coprime b →
      (Odd (a + b) → ∀ s, Reach a b s) ∧
      (Even (a + b) → ∀ s, Reach a b s ↔ Even (s.1 + s.2))) ∧
    ((∀ c : ZMod 2, Nonempty (AddSubgroup.zmultiples ((1, c) : ℤ × ZMod 2) ≃+ ℤ) ∧
        IsCompl (AddSubgroup.zmultiples ((1, c) : ℤ × ZMod 2)) (AddSubgroup.prod ⊥ ⊤)) ∧
      AddSubgroup.zmultiples ((1, 0) : ℤ × ZMod 2) ≠ AddSubgroup.zmultiples (1, 1)) :=
  ⟨part_a, part_b K, fun _ _ h => part_c h, part_d⟩

end Arche.Lessons.Next.N9Grid.Boxes
