import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.Module.ZMod
import Mathlib.Tactic

/-! Quadratic forms over the field with two elements and hyperbolic bases: the setting and step 3 of
`grp.linear.gl4-f2-is-a8.proof`. -/

namespace Arche.Lessons.IntegerMatrices.HyperbolicBases

/-- The field with two elements. -/
abbrev F2 := ZMod 2

variable {V : Type*} [AddCommGroup V] [Module F2 V]

/-- `β(v, w) = q(v + w) + q(v) + q(w)`. -/
def β (q : V → F2) (v w : V) : F2 := q (v + w) + q v + q w

/-- A quadratic form: `q(0) = 0` and `β` is bilinear. (`β` is symmetric, and over the field with two
elements additive maps are linear.) -/
structure IsQ (q : V → F2) : Prop where
  zero : q 0 = 0
  add : ∀ u v w, β q (u + v) w = β q u w + β q v w

/-- `e_1, f_1, …, e_k, f_k` is a hyperbolic basis. For `k = 0, 1, 2, …` such vectors are
independent, see `L_injective`. -/
structure HB (q : V → F2) {k : ℕ} (e f : Fin k → V) : Prop where
  qe : ∀ i, q (e i) = 0
  qf : ∀ i, q (f i) = 0
  ef : ∀ i j, β q (e i) (f j) = if i = j then 1 else 0
  ee : ∀ i j, β q (e i) (e j) = 0
  ff : ∀ i j, β q (f i) (f j) = 0

lemma two (a : F2) : a + a = 0 := by revert a; decide
lemma cases2 (a : F2) : a = 0 ∨ a = 1 := by revert a; decide
lemma vtwo (v : V) : v + v = 0 := by
  have : (1 + 1 : F2) • v = 0 := by rw [two, zero_smul]
  simpa [add_smul] using this

section Rules
variable {q : V → F2}

omit [Module F2 V] in
lemma β_symm (v w : V) : β q v w = β q w v := by unfold β; rw [add_comm v w]; ring

omit [Module F2 V] in
lemma q_add (v w : V) : q (v + w) = q v + q w + β q v w := by
  unfold β; linear_combination -(two (q v)) - two (q w)

variable (hq : IsQ q)
include hq

lemma β_self (v : V) : β q v v = 0 := by unfold β; rw [vtwo, hq.zero, zero_add, two]

omit [Module F2 V] in
lemma β_zero (w : V) : β q 0 w = 0 := by unfold β; rw [zero_add, hq.zero, add_zero, two]

lemma β_smul (a : F2) (v w : V) : β q (a • v) w = a * β q v w := by
  rcases cases2 a with rfl | rfl
  · rw [zero_smul, zero_mul, β_zero hq]
  · rw [one_smul, one_mul]

omit [Module F2 V] in
lemma β_add' (u v w : V) : β q w (u + v) = β q w u + β q w v := by
  rw [β_symm, hq.add, β_symm u, β_symm v]

lemma β_smul' (a : F2) (v w : V) : β q w (a • v) = a * β q w v := by
  rw [β_symm, β_smul hq, β_symm]

omit [Module F2 V] in
lemma β_sum {ι : Type*} (s : Finset ι) (z : ι → V) (w : V) :
    β q (∑ i ∈ s, z i) w = ∑ i ∈ s, β q (z i) w := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [β_zero hq]
  | insert a s ha ih => rw [Finset.sum_insert ha, hq.add, ih, Finset.sum_insert ha]

omit [Module F2 V] in
/-- `q` is additive on vectors that are orthogonal to each other. -/
lemma q_sum {ι : Type*} (s : Finset ι) (z : ι → V)
    (hz : ∀ i j, i ≠ j → β q (z i) (z j) = 0) : q (∑ i ∈ s, z i) = ∑ i ∈ s, q (z i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [hq.zero]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, q_add (q := q), ih, Finset.sum_insert ha, β_symm, β_sum hq,
      Finset.sum_eq_zero fun i hi => hz i a fun e => ha (e ▸ hi), add_zero]

end Rules

/-- The linear map from coordinates that belongs to `2 k` vectors. -/
def L {k : ℕ} (e f : Fin k → V) : (Fin k → F2) × (Fin k → F2) →ₗ[F2] V where
  toFun x := ∑ i, (x.1 i • e i + x.2 i • f i)
  map_add' x y := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply, add_smul]; abel
  map_smul' a x := by
    simp only [Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, smul_eq_mul, mul_smul, Finset.smul_sum,
      smul_add, RingHom.id_apply]

lemma L_apply {k : ℕ} (e f : Fin k → V) (x : (Fin k → F2) × (Fin k → F2)) :
    L e f x = ∑ i, (x.1 i • e i + x.2 i • f i) := rfl

section Basis
variable {q : V → F2} (hq : IsQ q) {k : ℕ} {e f : Fin k → V} (h : HB q e f)
include hq h

/-- In coordinates `q` is `x_1 y_1 + ⋯ + x_k y_k`. -/
lemma q_L (x : (Fin k → F2) × (Fin k → F2)) : q (L e f x) = ∑ i, x.1 i * x.2 i := by
  rw [L_apply, q_sum hq]
  · refine Finset.sum_congr rfl fun i _ => ?_
    have h0 : ∀ (a : F2) v, q v = 0 → q (a • v) = 0 := fun a v hv => by
      rcases cases2 a with rfl | rfl
      · rw [zero_smul, hq.zero]
      · rw [one_smul, hv]
    rw [q_add (q := q), h0 _ _ (h.qe i), h0 _ _ (h.qf i), β_smul hq, β_smul' hq, h.ef]; simp
  · intro i j hij
    simp only [hq.add, β_add' hq, β_smul hq, β_smul' hq, h.ef, h.ee, h.ff, β_symm (f i) (e j)]
    simp [hij, hij.symm]

lemma β_L_f (x : (Fin k → F2) × (Fin k → F2)) (j : Fin k) : β q (L e f x) (f j) = x.1 j := by
  rw [L_apply, β_sum hq]
  simp only [hq.add, β_smul hq, h.ef, h.ff]
  simp

lemma β_L_e (x : (Fin k → F2) × (Fin k → F2)) (j : Fin k) : β q (L e f x) (e j) = x.2 j := by
  rw [L_apply, β_sum hq]
  simp only [hq.add, β_smul hq, h.ee, β_symm (f _) (e j), h.ef]
  simp

/-- The values of `β` show that the vectors are independent. -/
lemma L_injective : Function.Injective (L e f) := fun x y hxy =>
  Prod.ext (funext fun j => by rw [← β_L_f hq h, hxy, β_L_f hq h])
    (funext fun j => by rw [← β_L_e hq h, hxy, β_L_e hq h])

/-- So they are a basis if the space has `4 ^ k` elements, that is, the dimension `2 k`. -/
lemma L_bijective [Finite V] (hc : Nat.card V = 4 ^ k) : Function.Bijective (L e f) := by
  refine (Nat.bijective_iff_injective_and_card _).mpr ⟨L_injective hq h, ?_⟩
  rw [hc, Nat.card_prod, Nat.card_fun, Nat.card_zmod, Nat.card_fin, ← mul_pow]
  norm_num

end Basis

/-- A linear isomorphism that carries one hyperbolic basis to the other carries `q` to `q'`. -/
lemma transport {V' : Type*} [AddCommGroup V'] [Module F2 V'] [Finite V] [Finite V'] {k : ℕ}
    {q : V → F2} {q' : V' → F2} (hq : IsQ q) (hq' : IsQ q') {e f : Fin k → V} {e' f' : Fin k → V'}
    (h : HB q e f) (h' : HB q' e' f') (hc : Nat.card V = 4 ^ k) (hc' : Nat.card V' = 4 ^ k) :
    ∃ φ : V ≃ₗ[F2] V', ∀ v, q' (φ v) = q v := by
  let A := LinearEquiv.ofBijective _ (L_bijective hq h hc)
  let B := LinearEquiv.ofBijective _ (L_bijective hq' h' hc')
  refine ⟨A.symm.trans B, fun v => ?_⟩
  obtain ⟨x, rfl⟩ := A.surjective v
  rw [LinearEquiv.trans_apply, LinearEquiv.symm_apply_apply]
  exact (q_L hq' h' x).trans (q_L hq h x).symm

/-! ### Step 3: the number of hyperbolic bases -/

/-- `s_k`: the number of `v ≠ 0` with `q(v) = 0`, in coordinates. -/
def s (k : ℕ) : ℕ := (Finset.univ.filter fun x : (Fin k → F2) × (Fin k → F2) =>
  x ≠ 0 ∧ ∑ i, x.1 i * x.2 i = 0).card

lemma s_one : s 1 = 2 := by decide +kernel
lemma s_two : s 2 = 9 := by decide +kernel
lemma s_three : s 3 = 35 := by decide +kernel

/-- The bound `(s_k · 4 ^ (k - 1)) ⋯ (s_1 · 1)`. -/
def bound : ℕ → ℕ
  | 0 => 1
  | k + 1 => s (k + 1) * 4 ^ k * bound k

lemma bound_three : bound 3 = 40320 := by simp [bound, s_one, s_two, s_three]

section Count
open scoped Classical

variable [Finite V] {q : V → F2} (hq : IsQ q)

/-- The vectors that can be chosen as `e_1`. -/
abbrev Sing (q : V → F2) := {v : V // v ≠ 0 ∧ q v = 0}
/-- The vectors that can then be chosen as `f_1`. -/
abbrev Partner (q : V → F2) (a : V) := {w : V // β q a w = 1 ∧ q w = 0}

include hq

lemma card_sing {k : ℕ} {e f : Fin k → V} (h : HB q e f) (hc : Nat.card V = 4 ^ k) :
    Nat.card (Sing q) = s k := by
  rw [s, ← Nat.card_eq_finsetCard]
  refine (Nat.card_congr ((Equiv.ofBijective _ (L_bijective hq h hc)).subtypeEquiv fun x => ?_)).symm
  rw [Finset.mem_filter, Equiv.ofBijective_apply, q_L hq h]
  simp [map_eq_zero_iff _ (L_injective hq h)]

/-- The vectors orthogonal to `a` and `b`. -/
def Orth (a b : V) : Submodule F2 V where
  carrier := {v | β q v a = 0 ∧ β q v b = 0}
  zero_mem' := ⟨β_zero hq _, β_zero hq _⟩
  add_mem' := fun hv hw => ⟨by rw [hq.add, hv.1, hw.1, add_zero], by rw [hq.add, hv.2, hw.2, add_zero]⟩
  smul_mem' := fun c v hv => ⟨by rw [β_smul hq, hv.1, mul_zero], by rw [β_smul hq, hv.2, mul_zero]⟩

/-- Exactly half of the `w` with `β(a, w) = 1` have `q(w) = 0`, because `q(w + a) = q(w) + 1`. -/
lemma card_partner {n : ℕ} {a : V} (ha : q a = 0) (h1 : ∃ w, β q a w = 1) (hc : Nat.card V = 4 * n) :
    Nat.card (Partner q a) = n := by
  have := Fintype.ofFinite V
  obtain ⟨w₀, hw₀⟩ := h1
  have flip : ∀ w, q (w + a) = q w + β q a w := fun w => by rw [q_add (q := q), ha, add_zero, β_symm]
  have e1 : Partner q a ≃ {w : V // β q a w = 1 ∧ q w = 1} :=
    { toFun := fun w => ⟨w.1 + a, by rw [β_add' hq, β_self hq, add_zero, w.2.1],
        by rw [flip, w.2.1, w.2.2, zero_add]⟩
      invFun := fun w => ⟨w.1 + a, by rw [β_add' hq, β_self hq, add_zero, w.2.1],
        by rw [flip, w.2.1, w.2.2, two]⟩
      left_inv := fun w => Subtype.ext (by simp [add_assoc, vtwo])
      right_inv := fun w => Subtype.ext (by simp [add_assoc, vtwo]) }
  have e2 : {w : V // β q a w = 1} ≃ {w : V // ¬ β q a w = 1} :=
    { toFun := fun w => ⟨w.1 + w₀, by rw [β_add' hq, w.2, hw₀]; decide⟩
      invFun := fun w => ⟨w.1 + w₀, by
        rw [β_add' hq, hw₀, (cases2 _).resolve_right w.2, zero_add]⟩
      left_inv := fun w => Subtype.ext (by simp [add_assoc, vtwo])
      right_inv := fun w => Subtype.ext (by simp [add_assoc, vtwo]) }
  have c1 := Nat.card_congr e1
  have c2 := Nat.card_congr e2
  have c3 : Nat.card V = Nat.card {w : V // β q a w = 1} + Nat.card {w : V // ¬ β q a w = 1} := by
    rw [← Nat.card_sum]; exact Nat.card_congr (Equiv.sumCompl _).symm
  have c4 : Nat.card {w : V // β q a w = 1} =
      Nat.card (Partner q a) + Nat.card {w : V // β q a w = 1 ∧ q w = 1} := by
    simp only [Nat.card_eq_fintype_card, Fintype.card_subtype]
    rw [← Finset.card_union_of_disjoint]
    · congr 1; ext w
      simp only [Finset.mem_filter, Finset.mem_union, Finset.mem_univ, true_and, ← and_or_left]
      exact ⟨fun h => ⟨h, cases2 _⟩, fun h => h.1⟩
    · refine Finset.disjoint_left.mpr fun w h1 h2 => ?_
      simp only [Finset.mem_filter] at h1 h2
      rw [h1.2.2] at h2; exact absurd h2.2.2 (by decide)
  omega

omit [Finite V] in
lemma card_orth {n : ℕ} {a b : V} (hab : β q a b = 1) (hc : Nat.card V = 4 * n) :
    Nat.card (Orth hq a b) = n := by
  have hba : β q b a = 1 := by rw [β_symm]; exact hab
  have e : V ≃ (F2 × F2) × Orth hq a b :=
    { toFun := fun v => ((β q v b, β q v a), ⟨v + (β q v b • a + β q v a • b), by
          rw [hq.add, hq.add, β_smul hq, β_smul hq, β_self hq, hba]; simp [two], by
          rw [hq.add, hq.add, β_smul hq, β_smul hq, β_self hq, hab]; simp [two]⟩)
      invFun := fun x => x.2.1 + (x.1.1 • a + x.1.2 • b)
      left_inv := fun v => by simp [add_assoc, vtwo]
      right_inv := by
        rintro ⟨⟨c, d⟩, ⟨v, h1, h2⟩⟩
        have k1 : β q (v + (c • a + d • b)) b = c := by
          rw [hq.add, hq.add, β_smul hq, β_smul hq, β_self hq, hab, h2]; simp
        have k2 : β q (v + (c • a + d • b)) a = d := by
          rw [hq.add, hq.add, β_smul hq, β_smul hq, β_self hq, hba, h1]; simp
        refine Prod.ext (Prod.ext k1 k2) (Subtype.ext ?_)
        change v + (c • a + d • b) + (β q _ b • a + β q _ a • b) = v
        rw [k1, k2, add_assoc, vtwo, add_zero] }
  have := Nat.card_congr e
  rw [Nat.card_prod, Nat.card_prod, Nat.card_zmod, hc] at this
  omega

end Count

/-- The hyperbolic bases with `2 k` vectors. -/
abbrev Bases (q : V → F2) (k : ℕ) := {b : (Fin k → V) × (Fin k → V) // HB q b.1 b.2}

/-- **Step 3**, the count: a space with `4 ^ k` elements has at most `bound k` hyperbolic bases. -/
theorem card_bases (k : ℕ) : ∀ {V : Type*} [AddCommGroup V] [Module F2 V] [Finite V] {q : V → F2},
    IsQ q → Nat.card V = 4 ^ k → Nat.card (Bases q k) ≤ bound k := by
  classical
  induction k with
  | zero =>
    intro V _ _ _ q hq hc
    exact Finite.card_le_one_iff_subsingleton.mpr inferInstance
  | succ k ih =>
    intro V _ _ _ q hq hc
    have := Fintype.ofFinite V
    rcases isEmpty_or_nonempty (Bases q (k + 1)) with hE | ⟨⟨⟨e, f⟩, h⟩⟩
    · rw [Nat.card_of_isEmpty]; exact Nat.zero_le _
    have hc4 : Nat.card V = 4 * 4 ^ k := by rw [hc, pow_succ']
    -- a choice of `e_1`, of `f_1`, and of a hyperbolic basis of the orthogonal space
    let Φ : Bases q (k + 1) → Σ a : Sing q, Σ b : Partner q a.1,
        Bases (fun v : Orth hq a.1 b.1 => q v) k := fun b =>
      ⟨⟨b.1.1 0, fun h0 => by
          have := b.2.ef 0 0; rw [h0, β_zero hq] at this; exact absurd this (by simp), b.2.qe 0⟩,
        ⟨b.1.2 0, by simpa using b.2.ef 0 0, b.2.qf 0⟩,
        ⟨(fun i => ⟨b.1.1 i.succ, b.2.ee _ _, by rw [b.2.ef]; simp⟩,
          fun i => ⟨b.1.2 i.succ, by rw [β_symm, b.2.ef]; simp [(Fin.succ_ne_zero i).symm], b.2.ff _ _⟩),
          { qe := fun i => b.2.qe _, qf := fun i => b.2.qf _
            ef := fun i j => (b.2.ef i.succ j.succ).trans (by simp)
            ee := fun i j => b.2.ee _ _, ff := fun i j => b.2.ff _ _ }⟩⟩
    have hΦ : Function.Injective Φ := by
      rintro ⟨⟨e, f⟩, h⟩ ⟨⟨e', f'⟩, h'⟩ hh
      let Ψ : (Σ a : Sing q, Σ b : Partner q a.1, Bases (fun v : Orth hq a.1 b.1 => q v) k) →
          (Fin (k + 1) → V) × (Fin (k + 1) → V) := fun x =>
        (Fin.cons x.1.1 fun i => (x.2.2.1.1 i).1, Fin.cons x.2.1.1 fun i => (x.2.2.1.2 i).1)
      have key : ∀ b, Ψ (Φ b) = b.1 := fun b =>
        Prod.ext (Fin.cons_self_tail b.1.1) (Fin.cons_self_tail b.1.2)
      exact Subtype.ext (by rw [← key, hh, key])
    refine (Nat.card_le_card_of_injective Φ hΦ).trans ?_
    rw [Nat.card_sigma]
    have inner : ∀ a : Sing q, Nat.card (Σ b : Partner q a.1,
        Bases (fun v : Orth hq a.1 b.1 => q v) k) ≤ 4 ^ k * bound k := fun a => by
      -- some `w` has `β(a, w) = 1`, as `a ≠ 0`
      have h1 : ∃ w, β q a.1 w = 1 := by
        by_contra! hno
        have hz : ∀ w, β q a.1 w = 0 := fun w => (cases2 _).resolve_right (hno w)
        obtain ⟨x, hx⟩ := (L_bijective hq h hc).2 a.1
        refine a.2.1 ?_
        rw [← hx]
        have : x = 0 := Prod.ext (funext fun j => by rw [← β_L_f hq h, hx, hz]; rfl)
          (funext fun j => by rw [← β_L_e hq h, hx, hz]; rfl)
        rw [this, map_zero]
      rw [Nat.card_sigma]
      calc _ ≤ ∑ _b : Partner q a.1, bound k := Finset.sum_le_sum fun b _ =>
            ih (V := Orth hq a.1 b.1) (q := fun v => q v) ⟨hq.zero, fun u v w => hq.add u v w⟩ (card_orth hq b.2.1 hc4)
        _ = _ := by
            rw [Finset.sum_const, smul_eq_mul, Finset.card_univ, ← Nat.card_eq_fintype_card,
              card_partner hq a.2.2 h1 hc4]
    calc _ ≤ ∑ _a : Sing q, 4 ^ k * bound k := Finset.sum_le_sum fun a _ => inner a
      _ = _ := by
          rw [Finset.sum_const, smul_eq_mul, Finset.card_univ, ← Nat.card_eq_fintype_card,
            card_sing hq h hc, bound, mul_assoc]

/-- The group `O` of all invertible linear maps that preserve `q`. -/
def O (q : V → F2) : Subgroup (Module.End F2 V)ˣ where
  carrier := {g | ∀ v, q (g.1 v) = q v}
  one_mem' := fun _ => rfl
  mul_mem' := fun {a b} ha hb v => (ha (b.1 v)).trans (hb v)
  inv_mem' := fun {a} ha v => by
    have h : a.1 ((a⁻¹).1 v) = v := congrArg (fun m : Module.End F2 V => m v) a.mul_inv
    rw [← ha, h]

/-- **Step 3.** `O` has at most `40320` elements: an element is determined by the image of one
hyperbolic basis, which is again a hyperbolic basis. -/
theorem card_O [Finite V] {q : V → F2} (hq : IsQ q) {e f : Fin 3 → V} (h : HB q e f)
    (hc : Nat.card V = 4 ^ 3) : Nat.card (O q) ≤ 40320 := by
  rw [← bound_three]
  refine le_trans (Nat.card_le_card_of_injective (fun g : O q =>
    (⟨(fun i => g.1.1 (e i), fun i => g.1.1 (f i)), ?_⟩ : Bases q 3)) ?_) (card_bases 3 hq hc)
  · have hβ : ∀ v w, β q (g.1.1 v) (g.1.1 w) = β q v w := fun v w => by
      unfold β; rw [← map_add, g.2, g.2, g.2]
    exact ⟨fun i => (g.2 _).trans (h.qe i), fun i => (g.2 _).trans (h.qf i),
      fun i j => (hβ _ _).trans (h.ef i j), fun i j => (hβ _ _).trans (h.ee i j),
      fun i j => (hβ _ _).trans (h.ff i j)⟩
  · intro g g' hh
    have h1 := congrArg (fun b => b.1.1) hh
    have h2 := congrArg (fun b => b.1.2) hh
    apply Subtype.ext; apply Units.ext; apply LinearMap.ext
    intro v
    obtain ⟨x, rfl⟩ := (L_bijective hq h hc).2 v
    simp only [L_apply, map_sum, map_add, map_smul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [show g.1.1 (e i) = g'.1.1 (e i) from congrFun h1 i,
      show g.1.1 (f i) = g'.1.1 (f i) from congrFun h2 i]

end Arche.Lessons.IntegerMatrices.HyperbolicBases
