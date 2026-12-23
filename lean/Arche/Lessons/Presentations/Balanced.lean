import Arche.Lessons.Presentations.Relations
import Mathlib.GroupTheory.SpecificGroups.Quaternion
import Mathlib.GroupTheory.SpecificGroups.Cyclic
import Mathlib.GroupTheory.PresentedGroup
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Tactic

namespace Arche.Lessons.Presentations.Balanced
open PresentedGroup

/-- Part (a). -/
theorem atMostThree (p : ℕ) [Fact p.Prime] (G : Type*) [Group G] [Finite G] (hG : IsPGroup p G)
    (d : ℕ) (hd : Group.rank G = d) (ρ : Fin d → FreeGroup (Fin d))
    (pres : PresentedGroup (Set.range ρ) ≃* G) : d ≤ 3 := by
  rcases subsingleton_or_nontrivial G with h | h
  · have : Group.rank G ≤ 0 := Group.rank_le (S := ∅) (Subsingleton.elim _ _)
    omega
  · have h := Relations.relations p G hG d d hd ρ pres
    by_contra! h4
    have h4 : (4 : ℝ) ≤ d := by exact_mod_cast h4
    nlinarith

instance {α : Type*} [Finite α] (R : Set (FreeGroup α)) : Group.FG (PresentedGroup R) :=
  Group.isMulFG_iff_finite.mpr ⟨_, Set.finite_range _, closure_range_of R⟩

/-- `⟨a | a ^ p⟩`. -/
abbrev Cyc (p : ℕ) := PresentedGroup (Set.range ![(FreeGroup.of (0 : Fin 1)) ^ p])

/-- Part (b), `d = 1`: the group `⟨a | a ^ p⟩` has the order `p` and needs one generator. -/
theorem cyclic (p : ℕ) [Fact p.Prime] : Nat.card (Cyc p) = p ∧ Group.rank (Cyc p) = 1 := by
  let a : Cyc p := of 0
  have ha : a ^ p = 1 := one_of_mem (rels := Set.range ![(FreeGroup.of (0 : Fin 1)) ^ p]) ⟨0, rfl⟩
  let f : Cyc p →* Multiplicative (ZMod p) := toGroup (f := fun _ => Multiplicative.ofAdd 1) (by
    rintro _ ⟨j, rfl⟩
    rw [Fin.fin_one_eq_zero j]
    change FreeGroup.lift _ (FreeGroup.of 0 ^ p) = 1
    rw [map_pow, FreeGroup.lift_apply_of, ← ofAdd_nsmul]
    simp)
  have hf : f a = Multiplicative.ofAdd 1 := toGroup.of _
  have ord : orderOf a = p := by
    refine (Fact.out : p.Prime).eq_one_or_self_of_dvd _ (orderOf_dvd_of_pow_eq_one ha)
      |>.resolve_left fun h => ?_
    rw [orderOf_eq_one_iff.mp h, map_one] at hf
    exact zero_ne_one (α := ZMod p) (congrArg Multiplicative.toAdd hf)
  have gen : Subgroup.closure ({a} : Set (Cyc p)) = ⊤ := by
    rw [← closure_range_of]
    congr 1
    ext x
    constructor
    · rintro rfl; exact ⟨0, rfl⟩
    · rintro ⟨j, rfl⟩; rw [Fin.fin_one_eq_zero j]; rfl
  have card : Nat.card (Cyc p) = p := by
    have h := Nat.card_zpowers a
    rwa [Subgroup.zpowers_eq_closure, gen, Subgroup.card_top, ord] at h
  refine ⟨card, le_antisymm ?_ ?_⟩
  · exact Group.rank_le (S := {a}) (by simpa using gen)
  · have : Nontrivial (Cyc p) := by
      by_contra h
      rw [not_nontrivial_iff_subsingleton] at h
      rw [Nat.card_unique] at card
      exact (Fact.out : p.Prime).one_lt.ne card
    exact Group.rank_pos _

/-- The relators `a² b⁻²` and `a b a b⁻¹`. -/
def quat : Fin 2 → FreeGroup (Fin 2) :=
  ![.of 0 ^ 2 * (.of 1 ^ 2)⁻¹, .of 0 * .of 1 * .of 0 * (.of 1)⁻¹]

/-- `⟨a, b | a² b⁻², a b a b⁻¹⟩`. -/
abbrev Q := PresentedGroup (Set.range quat)

/-- The generator `a`. -/
def a : Q := of 0
/-- The generator `b`. -/
def b : Q := of 1

lemma sq : a ^ 2 = b ^ 2 :=
  mul_inv_eq_one.mp (one_of_mem (rels := Set.range quat) ⟨0, rfl⟩)

/-- The relator `a b a b⁻¹` says `b a b⁻¹ = a⁻¹`. -/
lemma conj : b * a * b⁻¹ = a⁻¹ := by
  have h : a * b * a * b⁻¹ = 1 := one_of_mem (rels := Set.range quat) ⟨1, rfl⟩
  exact eq_inv_of_mul_eq_one_right (by simpa [mul_assoc] using h)

/-- Conjugation by `b` sends `a²` to `a⁻²` and `b²` to itself, so `a⁴ = 1`. -/
lemma four : a ^ 4 = 1 := by
  have h1 : b * a ^ 2 * b⁻¹ = (a ^ 2)⁻¹ := by rw [← conj_pow, conj, inv_pow]
  have h2 : b * a ^ 2 * b⁻¹ = a ^ 2 := by rw [sq]; group
  rw [h2] at h1
  calc a ^ 4 = a ^ 2 * a ^ 2 := by group
    _ = (a ^ 2)⁻¹ * a ^ 2 := by rw [← h1]
    _ = 1 := inv_mul_cancel _

lemma conj_zpow' (i : ℤ) : b * a ^ i = a ^ (-i) * b := by
  have : b * a ^ i * b⁻¹ = a ^ (-i) := by rw [← conj_zpow, conj, inv_zpow, zpow_neg]
  rw [← this]; group

lemma conj_zpow'' (i : ℤ) : b⁻¹ * a ^ i = a ^ (-i) * b⁻¹ := by
  have := conj_zpow' (-i)
  rw [neg_neg] at this
  calc b⁻¹ * a ^ i = b⁻¹ * (a ^ i * b) * b⁻¹ := by group
    _ = b⁻¹ * (b * a ^ (-i)) * b⁻¹ := by rw [this]
    _ = _ := by group

lemma gens : Subgroup.closure ({a, b} : Set Q) = ⊤ := by
  rw [← closure_range_of]
  congr 1
  ext x
  constructor
  · rintro (rfl | rfl)
    · exact ⟨0, rfl⟩
    · exact ⟨1, rfl⟩
  · rintro ⟨j, rfl⟩
    fin_cases j
    · exact Or.inl rfl
    · exact Or.inr rfl

/-- Every element is `a ^ i b ^ j` with `0 ≤ i < 4` and `0 ≤ j < 2`. -/
lemma normal : Function.Surjective fun q : Fin 4 × Fin 2 => a ^ (q.1 : ℕ) * b ^ (q.2 : ℕ) := by
  have form : ∀ x : Q, ∃ i j : ℤ, x = a ^ i * b ^ j := by
    intro x
    have hx : x ∈ Subgroup.closure ({a, b} : Set Q) := gens ▸ Subgroup.mem_top x
    induction hx using Subgroup.closure_induction_left with
    | one => exact ⟨0, 0, by simp⟩
    | mul_left s hs y _ ih =>
      obtain ⟨i, j, rfl⟩ := ih
      rcases hs with rfl | rfl
      · exact ⟨i + 1, j, by group⟩
      · exact ⟨-i, j + 1, by rw [← mul_assoc, conj_zpow', zpow_add, zpow_one]; group⟩
    | inv_mul_cancel s hs y _ ih =>
      obtain ⟨i, j, rfl⟩ := ih
      rcases hs with rfl | rfl
      · exact ⟨i - 1, j, by group⟩
      · exact ⟨-i, j - 1, by rw [← mul_assoc, conj_zpow'']; group⟩
  intro x
  obtain ⟨i, j, rfl⟩ := form x
  -- `b² = a²` and `a⁴ = 1`
  let m := i + 2 * (j / 2)
  have h4 : a ^ (4 : ℤ) = 1 := by exact_mod_cast four
  have hb : b ^ (2 : ℤ) = a ^ (2 : ℤ) := by exact_mod_cast sq.symm
  refine ⟨(⟨(m % 4).toNat, by omega⟩, ⟨(j % 2).toNat, by omega⟩), ?_⟩
  change a ^ (m % 4).toNat * b ^ (j % 2).toNat = _
  rw [← zpow_natCast, ← zpow_natCast, Int.toNat_of_nonneg (by omega), Int.toNat_of_nonneg (by omega)]
  have e1 : a ^ i * b ^ j = a ^ m * b ^ (j % 2) := by
    conv_lhs => rw [← Int.mul_ediv_add_emod j 2, zpow_add, zpow_mul, hb, ← zpow_mul, ← mul_assoc,
      ← zpow_add]
  have e2 : a ^ m = a ^ (m % 4) := by
    conv_lhs => rw [← Int.mul_ediv_add_emod m 4, zpow_add, zpow_mul, h4, one_zpow, one_mul]
  rw [e1, e2]

/-- The quaternions satisfy the relations and generate a group of order `8`. -/
lemma toQuaternion : ∃ f : Q →* QuaternionGroup 2, Function.Surjective f := by
  let v : Fin 2 → QuaternionGroup 2 := ![.a 1, .xa 0]
  have h : ∀ r ∈ Set.range quat, FreeGroup.lift v r = 1 := by
    rintro _ ⟨j, rfl⟩
    fin_cases j
    · change FreeGroup.lift v (.of 0 ^ 2 * (.of 1 ^ 2)⁻¹) = 1
      simp only [map_mul, map_inv, map_pow, FreeGroup.lift_apply_of]
      decide
    · change FreeGroup.lift v (.of 0 * .of 1 * .of 0 * (.of 1)⁻¹) = 1
      simp only [map_mul, map_inv, FreeGroup.lift_apply_of]
      decide
  let f : Q →* QuaternionGroup 2 := toGroup h
  have fa : f a = .a 1 := toGroup.of h
  have fb : f b = .xa 0 := toGroup.of h
  refine ⟨f, fun q => ?_⟩
  have : ∀ q : QuaternionGroup 2, ∃ i : Fin 4, ∃ j : Fin 2,
      (QuaternionGroup.a 1 : QuaternionGroup 2) ^ (i : ℕ) * .xa 0 ^ (j : ℕ) = q := by decide
  obtain ⟨i, j, h⟩ := this q
  exact ⟨a ^ (i : ℕ) * b ^ (j : ℕ), by rw [map_mul, map_pow, map_pow, fa, fb, h]⟩

/-- Part (b), `d = 2`: the group `⟨a, b | a² b⁻², a b a b⁻¹⟩` is the quaternion group, has the order
`8` and needs two generators. -/
theorem quaternion : Nonempty (Q ≃* QuaternionGroup 2) ∧ Nat.card Q = 8 ∧ Group.rank Q = 2 := by
  classical
  obtain ⟨f, hf⟩ := toQuaternion
  have : Finite Q := Finite.of_surjective _ normal
  have c8 : Nat.card (QuaternionGroup 2) = 8 := by
    rw [Nat.card_eq_fintype_card, QuaternionGroup.card]
  have le : Nat.card Q ≤ 8 := by
    have := Nat.card_le_card_of_surjective _ normal
    simpa using this
  have ge : 8 ≤ Nat.card Q := c8 ▸ Nat.card_le_card_of_surjective _ hf
  have card : Nat.card Q = 8 := le.antisymm ge
  have bij : Function.Bijective f := (Nat.bijective_iff_surjective_and_card f).mpr ⟨hf, by rw [card, c8]⟩
  refine ⟨⟨MulEquiv.ofBijective f bij⟩, card, le_antisymm ?_ ?_⟩
  · refine (Group.rank_le (S := {a, b}) (by simpa using gens)).trans Finset.card_le_two
  · -- it is not cyclic, as it is not commutative
    by_contra! lt
    obtain ⟨S, hS, e⟩ := Group.rank_spec Q
    obtain ⟨g, hg⟩ : ∃ g, S ⊆ {g} := Finset.card_le_one_iff_subset_singleton.mp (by omega)
    have top : Subgroup.zpowers g = ⊤ := by
      rw [eq_top_iff, ← e, Subgroup.zpowers_eq_closure]
      exact Subgroup.closure_mono (by exact_mod_cast hg)
    have comm : ∀ x y : QuaternionGroup 2, x * y = y * x := by
      intro x y
      obtain ⟨x, rfl⟩ := hf x
      obtain ⟨y, rfl⟩ := hf y
      obtain ⟨i, rfl⟩ := Subgroup.mem_zpowers_iff.mp (top ▸ Subgroup.mem_top x)
      obtain ⟨j, rfl⟩ := Subgroup.mem_zpowers_iff.mp (top ▸ Subgroup.mem_top y)
      rw [← map_mul, ← map_mul, zpow_mul_comm]
    exact absurd (comm (.a 1) (.xa 0)) (by decide)

/-- The group `(ℤ/p)⁶`. -/
abbrev E (p : ℕ) := Multiplicative (Fin 6 → ZMod p)

/-- Coordinates in `(ℤ/p)⁶`. -/
lemma coordinates {p : ℕ} [NeZero p] (v : Fin 6 → ZMod p) :
    ∑ i, (v i).val • (Pi.single i 1 : Fin 6 → ZMod p) = v := by
  ext j
  rw [Finset.sum_apply, Finset.sum_eq_single j]
  · rw [Pi.smul_apply, Pi.single_eq_same, nsmul_eq_mul, ZMod.natCast_zmod_val, mul_one]
  · intro i _ h; rw [Pi.smul_apply, Pi.single_eq_of_ne h.symm, smul_zero]
  · simp

/-- `(ℤ/p)⁶` needs six generators. -/
lemma rankE (p : ℕ) [Fact p.Prime] : Group.rank (E p) = 6 := by
  classical
  apply le_antisymm
  · let S : Finset (E p) := Finset.univ.image fun i : Fin 6 => Multiplicative.ofAdd (Pi.single i 1)
    refine (Group.rank_le (S := S) ?_).trans (Finset.card_image_le.trans (by simp))
    refine (Subgroup.eq_top_iff' _).mpr fun v => ?_
    have : v = ∏ i, Multiplicative.ofAdd (Pi.single i (1 : ZMod p) : Fin 6 → ZMod p) ^ (v.toAdd i).val := by
      apply Multiplicative.toAdd.injective
      rw [toAdd_prod]
      exact (coordinates v.toAdd).symm
    rw [this]
    exact Subgroup.prod_mem _ fun i _ => Subgroup.pow_mem _ (Subgroup.subset_closure (by
      simp [S])) _
  · obtain ⟨S, hS, e⟩ := Group.rank_spec (E p)
    rw [← hS]
    let T : Finset (Fin 6 → ZMod p) := S.image Multiplicative.toAdd
    have span : Submodule.span (ZMod p) (T : Set (Fin 6 → ZMod p)) = ⊤ := by
      refine Submodule.eq_top_iff'.mpr fun v => ?_
      have hv : Multiplicative.ofAdd v ∈ Subgroup.closure (S : Set (E p)) := e ▸ Subgroup.mem_top _
      suffices ∀ w : E p, w ∈ Subgroup.closure (S : Set (E p)) →
          w.toAdd ∈ Submodule.span (ZMod p) (T : Set (Fin 6 → ZMod p)) from this _ hv
      intro w hw
      induction hw using Subgroup.closure_induction with
      | mem w hw => exact Submodule.subset_span (Finset.mem_coe.mpr (Finset.mem_image_of_mem _ hw))
      | one => exact zero_mem _
      | mul x y _ _ hx hy => exact add_mem hx hy
      | inv x _ hx => exact neg_mem hx
    have := finrank_span_finset_le_card (R := ZMod p) T
    rw [Set.finrank, span, finrank_top, Module.finrank_fin_fun] at this
    exact this.trans Finset.card_image_le

/-- Part (c), the bound: a presentation of `(ℤ/p)⁶` with six generators has at least ten relators. -/
theorem atLeastTen (p : ℕ) [Fact p.Prime] (r : ℕ) (ρ : Fin r → FreeGroup (Fin 6))
    (pres : PresentedGroup (Set.range ρ) ≃* E p) : 10 ≤ r := by
  have pg : IsPGroup p (E p) := fun v => ⟨1, by
    apply Multiplicative.toAdd.injective
    rw [pow_one, toAdd_pow]
    ext i
    simp⟩
  have h := Relations.relations p (E p) pg 6 r (rankE p) ρ pres
  have : 9 < r := by norm_num at h; exact_mod_cast h
  exact this

/-- The indices of the obvious relators: six powers and the commutators of the pairs. -/
abbrev Obv := Fin 6 ⊕ {q : Fin 6 × Fin 6 // q.1 < q.2}

/-- The obvious relators `x_i ^ p` and `[x_i, x_j]` for `i < j`. -/
def obvious (p : ℕ) : Obv → FreeGroup (Fin 6)
  | .inl i => .of i ^ p
  | .inr q => .of q.1.1 * .of q.1.2 * (.of q.1.1)⁻¹ * (.of q.1.2)⁻¹

/-- Part (c), the obvious presentation: it presents `(ℤ/p)⁶` and has `21` relators. -/
theorem twentyOne (p : ℕ) [Fact p.Prime] :
    Nonempty (PresentedGroup (Set.range (obvious p)) ≃* E p) ∧ Nat.card Obv = 21 := by
  refine ⟨?_, by rw [Nat.card_eq_fintype_card]; decide⟩
  let G := PresentedGroup (Set.range (obvious p))
  let x : Fin 6 → G := of
  have pw (i) : x i ^ p = 1 := one_of_mem (rels := Set.range (obvious p)) ⟨.inl i, rfl⟩
  have lt (i j) (h : i < j) : x i * x j = x j * x i := by
    have : x i * x j * (x i)⁻¹ * (x j)⁻¹ = 1 :=
      one_of_mem (rels := Set.range (obvious p)) ⟨.inr ⟨(i, j), h⟩, rfl⟩
    exact mul_inv_eq_iff_eq_mul.mp (mul_inv_eq_one.mp this)
  have com (i j) : x i * x j = x j * x i := by
    rcases lt_trichotomy i j with h | rfl | h
    · exact lt i j h
    · rfl
    · exact (lt j i h).symm
  have all (g h : G) : g * h = h * g := by
    have := Subgroup.isMulCommutative_closure (k := Set.range x) (by
      rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩ _; exact com i j)
    have hg (g : G) : g ∈ Subgroup.closure (Set.range x) := by
      rw [closure_range_of]; exact Subgroup.mem_top g
    exact congrArg Subtype.val (mul_comm' (⟨g, hg g⟩ : Subgroup.closure (Set.range x)) ⟨h, hg h⟩)
  let : CommGroup G := { (inferInstance : Group G) with mul_comm := all }
  let f : G →* E p := toGroup (f := fun i => Multiplicative.ofAdd (Pi.single i 1)) (by
    rintro _ ⟨i | q, rfl⟩
    · change FreeGroup.lift _ (FreeGroup.of i ^ p) = 1
      rw [map_pow, FreeGroup.lift_apply_of, ← ofAdd_nsmul]
      apply Multiplicative.toAdd.injective
      ext j; simp
    · change FreeGroup.lift _ (FreeGroup.of _ * FreeGroup.of _ * (FreeGroup.of _)⁻¹ *
        (FreeGroup.of _)⁻¹) = 1
      simp only [map_mul, map_inv, mul_inv_cancel_comm, mul_inv_cancel])
  have fx (i) : f (x i) = Multiplicative.ofAdd (Pi.single i 1) := toGroup.of _
  let g : E p →* G :=
    { toFun := fun v => ∏ i, x i ^ (v.toAdd i).val
      map_one' := by simp
      map_mul' := fun u v => by
        rw [← Finset.prod_mul_distrib]
        refine Finset.prod_congr rfl fun i _ => ?_
        rw [← pow_add, toAdd_mul, Pi.add_apply, ZMod.val_add, ← pow_eq_pow_mod _ (pw i)] }
  refine ⟨MonoidHom.toMulEquiv f g (PresentedGroup.ext fun i => ?_) (MonoidHom.ext fun v => ?_)⟩
  · change g (f (x i)) = x i
    rw [fx]
    change ∏ j, x j ^ ((Pi.single i 1 : Fin 6 → ZMod p) j).val = x i
    rw [Finset.prod_eq_single i]
    · rw [Pi.single_eq_same, ZMod.val_one, pow_one]
    · intro j _ hj; rw [Pi.single_eq_of_ne hj, ZMod.val_zero, pow_zero]
    · simp
  · change f (∏ i, x i ^ (v.toAdd i).val) = v
    apply Multiplicative.toAdd.injective
    simp only [map_prod, map_pow, fx, toAdd_prod]
    exact coordinates v.toAdd

/-- x.grp.presentations.balanced.solution. -/
theorem solution (p : ℕ) [Fact p.Prime] :
    (∀ (G : Type) [Group G] [Finite G], IsPGroup p G → ∀ (d : ℕ), Group.rank G = d →
      ∀ ρ : Fin d → FreeGroup (Fin d), Nonempty (PresentedGroup (Set.range ρ) ≃* G) → d ≤ 3) ∧
    (Nat.card (Cyc p) = p ∧ Group.rank (Cyc p) = 1) ∧
    (Nonempty (Q ≃* QuaternionGroup 2) ∧ Nat.card Q = 8 ∧ Group.rank Q = 2) ∧
    (∀ (r : ℕ) (ρ : Fin r → FreeGroup (Fin 6)),
      Nonempty (PresentedGroup (Set.range ρ) ≃* E p) → 10 ≤ r) ∧
    Nonempty (PresentedGroup (Set.range (obvious p)) ≃* E p) ∧ Nat.card Obv = 21 :=
  ⟨fun G _ _ hG d hd ρ ⟨e⟩ => atMostThree p G hG d hd ρ e, cyclic p, quaternion,
    fun r ρ ⟨e⟩ => atLeastTen p r ρ e, twentyOne p⟩

end Arche.Lessons.Presentations.Balanced
