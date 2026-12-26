import Mathlib.GroupTheory.FiniteAbelian.Basic
import Mathlib.Tactic

/-!
# Catch every map, and be caught by none

Certificate for `x.cat.middle.catch.solution`: an injective homomorphism from `ℤ ⊕ ℤ/6` to a
divisible group, the fractions with a power of two below modulo the integers, and the finite abelian
groups that are projective among the finite abelian groups.
-/

namespace Arche.Lessons.Next.N6Middle.Catch

open Function

/-- One can divide by each `n ≥ 1`. -/
def Divisible (G : Type*) [AddCommGroup G] : Prop := ∀ n : ℕ, 1 ≤ n → ∀ x : G, ∃ y : G, n • y = x

/-! ### Step 1 -/

/-- The fractions modulo one. -/
abbrev QZ : Type := ℚ ⧸ AddSubgroup.zmultiples (1 : ℚ)

lemma divisible_rat : Divisible ℚ := fun n hn x =>
  ⟨x / n, by
    have : (n : ℚ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
    rw [nsmul_eq_mul]; field_simp⟩

lemma divisible_quotient {G : Type*} [AddCommGroup G] (hG : Divisible G) (H : AddSubgroup G) :
    Divisible (G ⧸ H) := fun n hn x => by
  obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective x
  obtain ⟨y, rfl⟩ := hG n hn x
  exact ⟨QuotientAddGroup.mk y, rfl⟩

lemma divisible_prod {G H : Type*} [AddCommGroup G] [AddCommGroup H] (hG : Divisible G)
    (hH : Divisible H) : Divisible (G × H) := fun n hn x => by
  obtain ⟨y, hy⟩ := hG n hn x.1
  obtain ⟨z, hz⟩ := hH n hn x.2
  exact ⟨(y, z), Prod.ext hy hz⟩

/-- The class of a fraction is zero exactly if the fraction is an integer. -/
lemma mk_eq_zero (q : ℚ) : (QuotientAddGroup.mk q : QZ) = 0 ↔ ∃ z : ℤ, (z : ℚ) = q := by
  rw [QuotientAddGroup.eq_zero_iff, AddSubgroup.mem_zmultiples_iff]
  simp

/-- The integer `b` is sent to the class of `b / 6`. -/
def sixth : ℤ →+ QZ :=
  (QuotientAddGroup.mk' (AddSubgroup.zmultiples (1 : ℚ))).comp
    ((AddMonoidHom.mulRight (1 / 6 : ℚ)).comp (Int.castAddHom ℚ))

lemma sixth_apply (b : ℤ) : sixth b = QuotientAddGroup.mk ((b : ℚ) / 6) := by
  change (QuotientAddGroup.mk ((b : ℚ) * (1 / 6)) : QZ) = _
  rw [mul_one_div]

/-- The class of `b / 6` is zero only if `6` divides `b`. -/
lemma sixth_eq_zero (b : ℤ) : sixth b = 0 ↔ (6 : ℤ) ∣ b := by
  rw [sixth_apply, mk_eq_zero]
  constructor
  · rintro ⟨z, hz⟩
    refine ⟨z, ?_⟩
    have : (b : ℚ) = 6 * z := by rw [hz]; ring
    exact_mod_cast this
  · rintro ⟨z, rfl⟩
    exact ⟨z, by push_cast; ring⟩

/-- The homomorphism of part (a). -/
def embed : ℤ × ZMod 6 →+ ℚ × QZ :=
  (Int.castAddHom ℚ).prodMap (ZMod.lift 6 ⟨sixth, (sixth_eq_zero _).mpr (by norm_num)⟩)

lemma embed_apply (a b : ℤ) :
    embed (a, (b : ZMod 6)) = ((a : ℚ), QuotientAddGroup.mk ((b : ℚ) / 6)) := by
  refine Prod.ext rfl ?_
  exact (ZMod.lift_coe 6 ⟨sixth, (sixth_eq_zero _).mpr (by norm_num)⟩ b).trans (sixth_apply b)

lemma embed_injective : Injective embed := by
  rw [injective_iff_map_eq_zero]
  rintro ⟨a, c⟩ h
  obtain ⟨b, rfl⟩ := ZMod.intCast_surjective c
  rw [embed_apply, Prod.mk_eq_zero, ← sixth_apply, sixth_eq_zero] at h
  refine Prod.ext (by exact_mod_cast h.1) ?_
  exact (ZMod.intCast_zmod_eq_zero_iff_dvd b 6).mpr (by exact_mod_cast h.2)

/-! ### Step 2 -/

/-- The group of all fractions `a / 2 ^ k`. -/
def Dyadic : AddSubgroup ℚ where
  carrier := {q | ∃ (a : ℤ) (k : ℕ), q = a / 2 ^ k}
  zero_mem' := ⟨0, 0, by simp⟩
  add_mem' := by
    rintro _ _ ⟨a, k, rfl⟩ ⟨b, l, rfl⟩
    exact ⟨a * 2 ^ l + b * 2 ^ k, k + l, by push_cast; rw [pow_add]; field_simp⟩
  neg_mem' := by
    rintro _ ⟨a, k, rfl⟩
    exact ⟨-a, k, by push_cast; ring⟩

/-- The integers, as a subgroup of the group of all fractions `a / 2 ^ k`. -/
def Integers : AddSubgroup Dyadic := (Int.castAddHom ℚ).range.addSubgroupOf Dyadic

/-- The group `L`. -/
abbrev L : Type := Dyadic ⧸ Integers

/-- The class of `a / 2 ^ k`. -/
def frac (a : ℤ) (k : ℕ) : L := QuotientAddGroup.mk ⟨a / 2 ^ k, a, k, rfl⟩

lemma frac_surjective (x : L) : ∃ a k, x = frac a k := by
  obtain ⟨⟨_, a, k, rfl⟩, rfl⟩ := QuotientAddGroup.mk_surjective x
  exact ⟨a, k, rfl⟩

/-- Two fractions have the same class if their difference is an integer. -/
lemma frac_eq {a b : ℤ} {k l : ℕ} (z : ℤ) (h : (b : ℚ) / 2 ^ l = a / 2 ^ k + z) :
    frac a k = frac b l := by
  refine QuotientAddGroup.eq.mpr (AddSubgroup.mem_addSubgroupOf.mpr ⟨z, ?_⟩)
  change (z : ℚ) = -(a / 2 ^ k) + b / 2 ^ l
  rw [h]; ring

lemma frac_eq_zero (a : ℤ) (k : ℕ) : frac a k = 0 ↔ (2 ^ k : ℤ) ∣ a := by
  rw [frac, QuotientAddGroup.eq_zero_iff, Integers, AddSubgroup.mem_addSubgroupOf]
  constructor
  · rintro ⟨z, hz⟩
    have hz' : (z : ℚ) = a / 2 ^ k := hz
    refine ⟨z, ?_⟩
    have : (a : ℚ) = 2 ^ k * z := by rw [hz']; field_simp
    exact_mod_cast this
  · rintro ⟨z, rfl⟩
    refine ⟨z, ?_⟩
    change (z : ℚ) = ((2 ^ k * z : ℤ) : ℚ) / 2 ^ k
    push_cast; field_simp

lemma zsmul_frac (m a : ℤ) (k : ℕ) : m • frac a k = frac (m * a) k := by
  refine congrArg QuotientAddGroup.mk (Subtype.ext ?_)
  change m • ((a : ℚ) / 2 ^ k) = ((m * a : ℤ) : ℚ) / 2 ^ k
  rw [zsmul_eq_mul]; push_cast; ring

lemma divisible_L : Divisible L := by
  intro n hn x
  obtain ⟨a, k, rfl⟩ := frac_surjective x
  obtain ⟨j, u, hu, rfl⟩ := Nat.exists_eq_two_pow_mul_odd (by omega : n ≠ 0)
  -- an inverse of `u` modulo `2 ^ k`
  obtain ⟨v, w, hv⟩ : ∃ v w : ℤ, u * v - 1 = 2 ^ k * w := by
    have hco : IsCoprime (u : ℤ) (2 ^ k : ℤ) := by
      exact_mod_cast Nat.isCoprime_iff_coprime.mpr (hu.coprime_two_right.pow_right k)
    obtain ⟨v, w, h⟩ := hco
    exact ⟨v, -w, by linear_combination h⟩
  refine ⟨frac (a * v) (k + j), ?_⟩
  rw [← natCast_zsmul, zsmul_frac]
  -- the difference of `a u v / 2 ^ k` and `a / 2 ^ k` is the integer `a w`
  refine (frac_eq (a * w) ?_).symm
  have hv' : (u : ℚ) * v - 1 = 2 ^ k * w := by exact_mod_cast hv
  push_cast
  rw [pow_add]
  field_simp
  linear_combination (a : ℚ) * hv'

/-- The classes of the fractions with the denominator `2 ^ k`. -/
def Rung (k : ℕ) : AddSubgroup L := AddSubgroup.zmultiples (frac 1 k)

lemma mem_rung (k : ℕ) (x : L) : x ∈ Rung k ↔ ∃ a : ℤ, x = frac a k := by
  rw [Rung, AddSubgroup.mem_zmultiples_iff]
  simp only [zsmul_frac, mul_one, eq_comm]

lemma card_rung (k : ℕ) : Nat.card (Rung k) = 2 ^ k := by
  rw [Rung, Nat.card_zmultiples]
  have key (m : ℕ) : m • frac 1 k = 0 ↔ 2 ^ k ∣ m := by
    rw [← natCast_zsmul, zsmul_frac, mul_one, frac_eq_zero]
    exact_mod_cast Iff.rfl
  exact Nat.dvd_antisymm (addOrderOf_dvd_iff_nsmul_eq_zero.mpr ((key _).mpr dvd_rfl))
    ((key _).mp (addOrderOf_nsmul_eq_zero _))

lemma rung_le (k : ℕ) : Rung k ≤ Rung (k + 1) := by
  intro x hx
  obtain ⟨a, rfl⟩ := (mem_rung k x).mp hx
  refine (mem_rung _ _).mpr ⟨2 * a, frac_eq 0 ?_⟩
  push_cast
  rw [pow_succ]; field_simp; simp

/-! ### Step 3 -/

/-- Projective among the finite abelian groups. -/
def ProjectiveAmongFinite (P : Type*) [AddCommGroup P] : Prop :=
  ∀ (B C : Type) [AddCommGroup B] [AddCommGroup C] [Finite B] [Finite C] (p : B →+ C),
    Surjective p → ∀ f : P →+ C, ∃ g : P →+ B, p.comp g = f

/-- A finite abelian group that is not zero has a surjective homomorphism to some `ℤ/m`, `m > 1`. -/
lemma exists_surjective (P : Type*) [AddCommGroup P] [Finite P] [Nontrivial P] :
    ∃ m : ℕ, 1 < m ∧ ∃ f : P →+ ZMod m, Surjective f := by
  classical
  obtain ⟨ι, _, m, hm, ⟨e⟩⟩ := AddCommGroup.equiv_directSum_zmod_of_finite' P
  have hι : Nonempty ι := by
    by_contra h
    rw [not_nonempty_iff] at h
    obtain ⟨x, y, hxy⟩ := exists_pair_ne P
    exact hxy (e.injective (DFinsupp.ext fun i => isEmptyElim i))
  obtain ⟨i⟩ := hι
  refine ⟨m i, hm i, (DFinsupp.evalAddMonoidHom i).comp e.toAddMonoidHom, fun y => ?_⟩
  refine ⟨e.symm (DirectSum.of (fun i => ZMod (m i)) i y), ?_⟩
  change (e (e.symm _)) i = y
  rw [e.apply_symm_apply]
  exact DirectSum.of_eq_same _ _

lemma not_projective (P : Type*) [AddCommGroup P] [Finite P] [Nontrivial P] :
    ¬ ProjectiveAmongFinite P := by
  intro hP
  obtain ⟨m, hm, f, hf⟩ := exists_surjective P
  let N := Nat.card P
  have hN : N ≠ 0 := Nat.card_pos.ne'
  have : NeZero m := ⟨by omega⟩
  have : NeZero (m * N) := ⟨mul_ne_zero (by omega) hN⟩
  let p : ZMod (m * N) →+ ZMod m := (ZMod.castHom (dvd_mul_right m N) (ZMod m)).toAddMonoidHom
  have hp (b : ℤ) : p b = b := map_intCast (ZMod.castHom (dvd_mul_right m N) (ZMod m)) b
  obtain ⟨g, hg⟩ := hP _ _ p (fun y => by
    obtain ⟨b, rfl⟩ := ZMod.intCast_surjective y
    exact ⟨b, hp b⟩) f
  obtain ⟨x, hx⟩ := hf ((1 : ℤ) : ZMod m)
  obtain ⟨b, hb⟩ := ZMod.intCast_surjective (g x)
  -- `N g(x) = 0`, so `g(x)` is the class of a multiple of `m`
  have h1 : N • g x = 0 := by rw [← map_nsmul, card_nsmul_eq_zero', map_zero]
  have h2 : (m : ℤ) ∣ b := by
    rw [← hb, nsmul_eq_mul] at h1
    have h3 : ((m * N : ℕ) : ℤ) ∣ N * b :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp (by push_cast; exact_mod_cast h1)
    rw [Nat.cast_mul, mul_comm (N : ℤ) b] at h3
    exact (mul_dvd_mul_iff_right (by exact_mod_cast hN)).mp h3
  -- so `f(x) = p(g(x)) = 0`
  have h4 : f x = 0 := by
    rw [← hg, AddMonoidHom.comp_apply, ← hb, hp]
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr h2
  rw [hx, ZMod.intCast_zmod_eq_zero_iff_dvd] at h4
  have := Int.le_of_dvd one_pos h4
  omega

/-- **Certificate for `x.cat.middle.catch.solution`**, parts (a), (b) and (c). -/
theorem catchEveryMap :
    -- (a)
    (Divisible (ℚ × QZ) ∧ ∃ f : ℤ × ZMod 6 →+ ℚ × QZ,
      (∀ a b : ℤ, f (a, (b : ZMod 6)) = ((a : ℚ), QuotientAddGroup.mk ((b : ℚ) / 6))) ∧
      Injective f) ∧
    -- (b)
    (Divisible L ∧ (∀ k x, x ∈ Rung k ↔ ∃ a : ℤ, x = frac a k) ∧
      (∀ k, IsAddCyclic (Rung k) ∧ Nat.card (Rung k) = 2 ^ k ∧ Rung k ≤ Rung (k + 1)) ∧
      ∀ x : L, ∃ k, x ∈ Rung k) ∧
    -- (c)
    ∀ (P : Type) [AddCommGroup P] [Finite P], ProjectiveAmongFinite P ↔ Subsingleton P := by
  refine ⟨⟨divisible_prod divisible_rat (divisible_quotient divisible_rat _), embed, embed_apply,
    embed_injective⟩, ⟨divisible_L, mem_rung, fun k => ⟨?_, card_rung k, rung_le k⟩, fun x => ?_⟩,
    fun P _ _ => ⟨fun h => ?_, fun h B C _ _ _ _ p _ f => ⟨0, ?_⟩⟩⟩
  · unfold Rung; infer_instance
  · obtain ⟨a, k, rfl⟩ := frac_surjective x
    exact ⟨k, (mem_rung _ _).mpr ⟨a, rfl⟩⟩
  · by_contra hn
    rw [not_subsingleton_iff_nontrivial] at hn
    exact not_projective P h
  · ext x
    rw [Subsingleton.elim x 0]; simp

end Arche.Lessons.Next.N6Middle.Catch
