import Mathlib.RingTheory.LaurentSeries
import Mathlib.RingTheory.HahnSeries.Valuation
import Arche.Lessons.Galois.ArtinSchreier
import Arche.Lessons.LocalFields.Basic

/-!
In characteristic `p` a field of Laurent series has infinitely many extensions of degree `p`.
-/

namespace Arche.Lessons.LocalFields.FalseCount

open IntermediateField Module Polynomial Basic

section Values
variable {K : Type*} [Field K] (v : AddValuation K (WithTop ℤ))

/-- The values of `y^p - y`: a negative value is divisible by `p`. -/
lemma value {p : ℕ} (hp : 2 ≤ p) {y : K} {n : ℤ} (h : v (y ^ p - y) = n) (neg : n < 0) :
    (p : ℤ) ∣ n := by
  by_cases h0 : 0 ≤ v y
  · -- if `v y ≥ 0`, then `v (y^p - y) ≥ 0`
    have : ((0 : ℤ) : WithTop ℤ) ≤ v (y ^ p - y) :=
      v.map_le_sub (by simpa using coe_mul_le_pow v (m := 0) h0 p) h0
    rw [h, WithTop.coe_le_coe] at this
    omega
  · -- if `v y < 0`, then `v (y^p) = p v(y) < v y`
    have hy : y ≠ 0 := by rintro rfl; simp at h0
    have hm : ord v y < 0 := by
      rw [← coe_ord v hy] at h0; exact_mod_cast not_le.mp h0
    have hpow : v (y ^ p) = ((p * ord v y : ℤ) : WithTop ℤ) := by
      rw [← coe_ord v (pow_ne_zero p hy), ord_pow v hy]
    have lt : v (y ^ p) < v (-y) := by
      rw [v.map_neg, hpow, ← coe_ord v hy, WithTop.coe_lt_coe]
      have : (2 : ℤ) ≤ p := by exact_mod_cast hp
      nlinarith
    rw [sub_eq_add_neg, map_add_of_lt v lt, hpow, WithTop.coe_eq_coe] at h
    exact ⟨_, h.symm⟩

end Values

variable (p : ℕ) [hp : Fact p.Prime]

/-- The field `𝔽_p((t))`. -/
abbrev F := LaurentSeries (ZMod p)

/-- Its valuation: the smallest index with a nonzero coefficient. -/
noncomputable abbrev val : AddValuation (F p) (WithTop ℤ) := HahnSeries.addVal ℤ (ZMod p)

/-- The constants `𝔽_p → 𝔽_p((t))`. -/
noncomputable def const : ZMod p →+* F p := HahnSeries.C

/-- The element `t^{-m}`. -/
noncomputable def pole (m : ℕ) : F p := HahnSeries.single (-(m : ℤ)) 1

variable {p}

lemma val_smul (b : ZMod p) (hb : b ≠ 0) (m : ℕ) :
    val p (const p b * pole p m) = ((-(m : ℤ) : ℤ) : WithTop ℤ) := by
  have e : const p b * pole p m = HahnSeries.single (-(m : ℤ)) b := by
    rw [show const p b = HahnSeries.single 0 b from rfl, pole, HahnSeries.single_mul_single, zero_add, mul_one]
  rw [e, HahnSeries.addVal_apply_of_ne (by simpa using hb), HahnSeries.order_single hb]

instance : CharP (F p) p := charP_of_injective_ringHom (const p).injective p

/-- `t^{-m}` is not `y^p - y` if `p` does not divide `m`. -/
lemma none {m : ℕ} (hm : ¬ p ∣ m) (y : F p) : y ^ p - y ≠ pole p m := by
  intro h
  have := val_smul (p := p) 1 one_ne_zero m
  rw [map_one, one_mul, ← h] at this
  have d := value _ hp.out.two_le this (by
    have : m ≠ 0 := by rintro rfl; simp at hm
    omega)
  rw [dvd_neg] at d
  exact hm (by exact_mod_cast d)

/-- The elements with `x^p = x` are those of `𝔽_p`. -/
lemma prime_field {E : Type*} [Field E] [Algebra (ZMod p) E] {x : E} (h : x ^ p = x) :
    ∃ c : ZMod p, x = algebraMap (ZMod p) E c := by
  have : CharP E p := charP_of_injective_algebraMap (algebraMap (ZMod p) E).injective p
  have m := (Subfield.mem_bot_iff_pow_eq_self (F := E) (p := p)).mpr h
  have := (bot_le : (⊥ : Subfield E) ≤ (algebraMap (ZMod p) E).fieldRange) m
  obtain ⟨c, hc⟩ := this
  exact ⟨c, hc.symm⟩

variable {Ω : Type} [Field Ω] [Algebra (F p) Ω]

/-- The degree: a root of `x^p - x - t^{-m}` generates an extension of degree `p`. -/
lemma degree {m : ℕ} (hm : ¬ p ∣ m) {α : Ω} (h : α ^ p - α = algebraMap (F p) Ω (pole p m)) :
    IsGalois (F p) (F p)⟮α⟯ ∧ Nat.card Gal((F p)⟮α⟯/F p) = p ∧ finrank (F p) (F p)⟮α⟯ = p := by
  obtain ⟨_, g, _, c⟩ := Galois.ArtinSchreier.translates (pole p m) (none hm) α h
  have : FiniteDimensional (F p) (F p)⟮α⟯ := by
    have := (Nat.finite_of_card_ne_zero (c.trans_ne hp.out.ne_zero))
    exact IsGalois.finiteDimensional_of_finite _ _
  exact ⟨g, c, by rw [← IsGalois.card_aut_eq_finrank, c]⟩

/-- The fields are different. -/
lemma different {l m : ℕ} (hlm : l < m) (hm : ¬ p ∣ m) {α β : Ω}
    (hα : α ^ p - α = algebraMap (F p) Ω (pole p m))
    (hβ : β ^ p - β = algebraMap (F p) Ω (pole p l)) : (F p)⟮β⟯ ≠ (F p)⟮α⟯ := by
  intro eq
  obtain ⟨gal, card, -⟩ := degree hm hα
  let E := (F p)⟮α⟯
  let x : E := AdjoinSimple.gen (F p) α
  let y : E := ⟨β, by change β ∈ (F p)⟮α⟯; rw [← eq]; exact mem_adjoin_simple_self _ _⟩
  have hx : x ^ p - x = algebraMap (F p) E (pole p m) := Subtype.ext hα
  have hy : y ^ p - y = algebraMap (F p) E (pole p l) := Subtype.ext hβ
  have ch : CharP E p := charP_of_injective_algebraMap (algebraMap (F p) E).injective p
  let _ : Algebra (ZMod p) E := ((algebraMap (F p) E).comp (const p)).toAlgebra
  have tower (c : ZMod p) :
      algebraMap (ZMod p) E c = algebraMap (F p) E (const p c) := rfl
  -- an automorphism `σ ≠ 1`
  have : Finite Gal(E/F p) := Nat.finite_of_card_ne_zero (card.trans_ne hp.out.ne_zero)
  have : Nontrivial Gal(E/F p) :=
    Finite.one_lt_card_iff_nontrivial.mp (by rw [card]; exact hp.out.one_lt)
  have : FiniteDimensional (F p) E := IsGalois.finiteDimensional_of_finite _ _
  obtain ⟨σ, hσ⟩ := exists_ne (1 : Gal(E/F p))
  -- `σ` moves a root by an element of `𝔽_p`
  have move {z : E} {c : F p} (hz : z ^ p - z = algebraMap (F p) E c) :
      ∃ a : ZMod p, σ z = z + algebraMap (ZMod p) E a := by
    have s := congrArg σ hz
    rw [map_sub, map_pow, σ.commutes, ← hz] at s
    obtain ⟨a, ha⟩ := prime_field (p := p) (x := σ z - z) (by
      rw [sub_pow_char]; linear_combination s)
    exact ⟨a, by rw [← ha]; ring⟩
  obtain ⟨a, ha⟩ := move hx
  obtain ⟨b, hb⟩ := move hy
  -- `β` generates the field, so `b ≠ 0`
  have b0 : b ≠ 0 := by
    rintro rfl
    rw [map_zero, add_zero] at hb
    apply hσ
    have fix : ∀ z ∈ (F p)⟮β⟯, ∀ h : z ∈ E, σ ⟨z, h⟩ = ⟨z, h⟩ := by
      have le : (F p)⟮β⟯ ≤ (fixedField (Subgroup.zpowers σ)).map E.val := by
        rw [adjoin_simple_le_iff]
        refine ⟨y, ?_, rfl⟩
        rintro ⟨_, k, rfl⟩
        change (σ ^ k) y = y
        exact (MulAction.stabilizer Gal(E/F p) y).zpow_mem hb k
      intro z hz h
      obtain ⟨w, hw, e⟩ := le hz
      have : w = ⟨z, h⟩ := Subtype.ext e
      rw [← this]
      exact hw ⟨σ, Subgroup.mem_zpowers σ⟩
    ext z
    exact congrArg Subtype.val (fix z (by rw [eq]; exact z.2) z.2)
  -- `bα - aβ` is fixed by the group
  let w : E := algebraMap (ZMod p) E b * x - algebraMap (ZMod p) E a * y
  have fixed : σ w = w := by
    have c (c : ZMod p) : σ (algebraMap (ZMod p) E c) = algebraMap (ZMod p) E c := by
      rw [tower]; exact σ.commutes _
    simp only [w, map_sub, map_mul, c, ha, hb]; ring
  have base : w ∈ Set.range (algebraMap (F p) E) := by
    apply (IsGalois.mem_range_algebraMap_iff_fixed w).mpr
    intro τ
    obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.mp (mem_zpowers_of_prime_card (g' := τ) card hσ)
    exact (MulAction.stabilizer Gal(E/F p) w).zpow_mem fixed k
  obtain ⟨u, hu⟩ := base
  have key : u ^ p - u =
      const p b * pole p m - const p a * pole p l := by
    apply (algebraMap (F p) E).injective
    rw [map_sub, map_pow, hu, map_sub, map_mul, map_mul, ← hx, ← hy, ← tower, ← tower]
    simp only [w]
    rw [sub_pow_char, mul_pow, mul_pow, ← map_pow, ← map_pow, ZMod.pow_card, ZMod.pow_card]
    ring
  -- this element has the value `-m`
  have valm : val p (u ^ p - u) = ((-(m : ℤ) : ℤ) : WithTop ℤ) := by
    rw [key, ← val_smul b b0 m, sub_eq_add_neg]
    apply map_add_of_lt
    rw [val_smul b b0 m, AddValuation.map_neg]
    by_cases a0 : a = 0
    · rw [a0, map_zero, zero_mul, AddValuation.map_zero]; exact WithTop.coe_lt_top _
    · rw [val_smul a a0 l, WithTop.coe_lt_coe]; omega
  have d := value _ hp.out.two_le valm (by omega)
  rw [dvd_neg] at d
  exact hm (by exact_mod_cast d)

/-- `nt.local-fields.false-count.witness`. For every prime `p` the field `𝔽_p((t))` has infinitely
many extensions of degree `p` in an algebraic closure. -/
theorem falseCount (p : ℕ) [hp : Fact p.Prime] (Ω : Type) [Field Ω] [Algebra (LaurentSeries (ZMod p)) Ω]
    [IsAlgClosure (LaurentSeries (ZMod p)) Ω] :
    ¬ {L : IntermediateField (LaurentSeries (ZMod p)) Ω |
        finrank (LaurentSeries (ZMod p)) L = p}.Finite := by
  have : IsAlgClosed Ω := IsAlgClosure.isAlgClosed (F p)
  have root (m : ℕ) : ∃ α : Ω, α ^ p - α = algebraMap (F p) Ω (pole p m) := by
    have deg : (X ^ p - X - C (pole p m)).natDegree = p := by
      rw [sub_sub, natDegree_sub_eq_left_of_natDegree_lt (by simp [hp.out.one_lt]), natDegree_X_pow]
    obtain ⟨a, ha⟩ := IsAlgClosed.exists_aeval_eq_zero Ω (X ^ p - X - C (pole p m))
      (fun h => hp.out.ne_zero (deg.symm.trans (by simp [Polynomial.natDegree, h])))
    exact ⟨a, sub_eq_zero.mp (by simpa using ha)⟩
  choose α hα using root
  let i (n : ℕ) : ℕ := p * n + 1
  have hi (n : ℕ) : ¬ p ∣ i n := by
    rw [Nat.dvd_add_right (dvd_mul_right p n)]
    simpa using hp.out.one_lt.ne'
  refine Set.infinite_of_injective_forall_mem (f := fun n => (F p)⟮α (i n)⟯) ?_
    fun n => (degree (hi n) (hα _)).2.2
  have lt {a b : ℕ} (h : a < b) : i a < i b := by
    have := Nat.mul_lt_mul_of_pos_left h hp.out.pos
    simp only [i]; omega
  intro a b h
  rcases lt_trichotomy a b with k | k | k
  · exact absurd h (different (lt k) (hi _) (hα _) (hα _))
  · exact k
  · exact absurd h.symm (different (lt k) (hi _) (hα _) (hα _))

end Arche.Lessons.LocalFields.FalseCount
