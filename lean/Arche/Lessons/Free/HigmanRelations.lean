import Mathlib

namespace Arche.Lessons.Free.HigmanRelations

variable {G : Type*} [Group G]

/-- grp.free.higman-relations-no-finite-quotients and its two and three generator
specializations. The successor function includes the closing edge. -/
def rels {ι : Type} (next : ι → ι) : Set (FreeGroup ι) :=
  Set.range fun i => FreeGroup.of i * FreeGroup.of (next i) * (FreeGroup.of i)⁻¹ *
    (FreeGroup.of (next i) ^ 2)⁻¹

/-- grp.free.higman-relations-no-finite-quotients, presented-group.
Part 2 of grp.free.presentation-is-largest-model via PresentedGroup.mk_eq_mk_of_mul_inv_mem. -/
private theorem relation {ι : Type} (next : ι → ι) (i : ι) :
    let x := PresentedGroup.of (rels := rels next)
    x i * x (next i) * (x i)⁻¹ = x (next i) ^ 2 := by
  have h := PresentedGroup.mk_eq_mk_of_mul_inv_mem (rels := rels next)
    (x := FreeGroup.of i * FreeGroup.of (next i) * (FreeGroup.of i)⁻¹)
    (y := FreeGroup.of (next i) ^ 2) ⟨i, rfl⟩
  simpa only [PresentedGroup.of, map_mul, map_inv, map_pow] using h

/-- grp.free.higman-two-generators-trivial and grp.free.higman-three-generators-trivial,
presented-group. Part 1 of grp.free.presentation-is-largest-model via PresentedGroup.generated_by. -/
private theorem generated {ι : Type} (next : ι → ι)
    (h : ∀ i, PresentedGroup.of (rels := rels next) i = 1)
    (g : PresentedGroup (rels next)) : g = 1 :=
  PresentedGroup.generated_by _ ⊥ h g

/-- grp.free.higman-two-generators-trivial, collapse by cancellation. -/
private theorem collapse {x : G} (h : x = x ^ 2) : x = 1 := by
  apply mul_left_cancel (a := x)
  rw [mul_one, ← sq, ← h]

/-- grp.free.higman-two-generators-trivial.proof-substitute-one-relation-into-the-other,
steps 1–3. -/
private theorem twoElements (a b : G) (r₁ : a * b * a⁻¹ = b ^ 2)
    (r₂ : b * a * b⁻¹ = a ^ 2) : a = 1 ∧ b = 1 := by
  -- rules
  have rule₁ := mul_inv_eq_iff_eq_mul.mp r₁
  have rule₂ := mul_inv_eq_iff_eq_mul.mp r₂
  -- product-is-identity
  have product : b * a = 1 := by
    have hab : a * b = b * a ^ 2 * b := calc
      _ = b ^ 2 * a := rule₁
      _ = b * (b * a) := by rw [sq, mul_assoc]
      _ = b * (a ^ 2 * b) := by rw [rule₂]
      _ = _ := (mul_assoc ..).symm
    have ha : a = b * a ^ 2 := mul_right_cancel hab
    apply mul_right_cancel (b := a)
    rw [one_mul, mul_assoc, ← sq, ← ha]
  -- collapse
  have ha : a = b⁻¹ := eq_inv_of_mul_eq_one_right product
  have hb : b = 1 := collapse (by simpa [ha] using r₁)
  exact ⟨by rw [ha, hb, inv_one], hb⟩

/-- grp.free.higman-two-generators-trivial and
grp.free.higman-two-generators-trivial.proof-substitute-one-relation-into-the-other.
Indices 0 and 1 name a and b. -/
theorem twoGenerators :
    (∀ a b : G, a * b * a⁻¹ = b ^ 2 → b * a * b⁻¹ = a ^ 2 → a = 1 ∧ b = 1) ∧
    ∀ g : PresentedGroup (rels fun i : Fin 2 => i + 1), g = 1 := by
  refine ⟨twoElements, ?_⟩
  -- presented-group
  let next := fun i : Fin 2 => i + 1
  let x := PresentedGroup.of (rels := rels next)
  have h := twoElements (x 0) (x 1) (relation next 0) (relation next 1)
  apply generated
  intro i
  fin_cases i
  · exact h.1
  · exact h.2

/-- grp.free.higman-three-generators-trivial.proof-conjugate-by-a-squared-in-two-ways,
steps 1–4. Negative powers are written as inverses of natural powers. -/
private theorem threeElements (a b c : G) (r₁ : a * b * a⁻¹ = b ^ 2)
    (r₂ : b * c * b⁻¹ = c ^ 2) (r₃ : c * a * c⁻¹ = a ^ 2) :
    a = 1 ∧ b = 1 ∧ c = 1 := by
  -- moving-rules
  have inv₃ : c * a⁻¹ * c⁻¹ = (a ^ 2)⁻¹ := by rw [← r₃]; group
  have M1 : c * a⁻¹ = (a ^ 2)⁻¹ * c := mul_inv_eq_iff_eq_mul.mp inv₃
  have M2 : a * c * a⁻¹ = a⁻¹ * c := by rw [mul_assoc, M1]; group
  have M3 : c⁻¹ * b * c = c * b := by
    have bc : b * c = c ^ 2 * b := mul_inv_eq_iff_eq_mul.mp r₂
    rw [mul_assoc, bc]
    group
  have M4 : b * c⁻¹ = (c ^ 2)⁻¹ * b := by
    apply mul_inv_eq_iff_eq_mul.mp
    rw [← r₂]
    group
  have M5 : a * b ^ 2 * a⁻¹ = b ^ 4 ∧ a ^ 2 * b * (a ^ 2)⁻¹ = b ^ 4 := by
    have first : a * b ^ 2 * a⁻¹ = b ^ 4 := calc
      _ = (a * b * a⁻¹) ^ 2 := by rw [sq (a * b * a⁻¹), sq b]; group
      _ = (b ^ 2) ^ 2 := by rw [r₁]
      _ = b ^ 4 := by group
    refine ⟨first, ?_⟩
    calc
      _ = a * (a * b * a⁻¹) * a⁻¹ := by rw [sq a]; group
      _ = a * b ^ 2 * a⁻¹ := by rw [r₁]
      _ = b ^ 4 := first
  -- squares-relation: evaluate the same conjugate from the inside out.
  have S : b ^ 2 * c ^ 2 = (a ^ 2)⁻¹ := by
    have second : a ^ 2 * b * (a ^ 2)⁻¹ = (a ^ 2)⁻¹ * (c ^ 2)⁻¹ * b ^ 2 := calc
      _ = c * a * c⁻¹ * b * (c * a⁻¹ * c⁻¹) := by rw [inv₃, r₃]
      _ = c * a * (c⁻¹ * b * c) * a⁻¹ * c⁻¹ := by group
      _ = c * a * (c * b) * a⁻¹ * c⁻¹ := by rw [M3]
      _ = c * ((a * c * a⁻¹) * (a * b * a⁻¹)) * c⁻¹ := by group
      _ = c * (a⁻¹ * c * b ^ 2) * c⁻¹ := by rw [M2, r₁]
      _ = (c * a⁻¹) * c * b ^ 2 * c⁻¹ := by group
      _ = (a ^ 2)⁻¹ * (c ^ 2 * b ^ 2 * c⁻¹) := by rw [M1, sq c]; group
      _ = (a ^ 2)⁻¹ * ((c ^ 2)⁻¹ * b ^ 2) := by
        congr 1
        calc
          _ = b * c * b⁻¹ * b ^ 2 * c⁻¹ := by rw [r₂]
          _ = b * c * (b * c⁻¹) := by group
          _ = b * c * ((c ^ 2)⁻¹ * b) := by rw [M4]
          _ = (b * c⁻¹) * b := by group
          _ = (c ^ 2)⁻¹ * b * b := by rw [M4]
          _ = _ := by rw [sq b, mul_assoc]
      _ = _ := (mul_assoc ..).symm
    have fourth := M5.2.symm.trans second
    have half : b ^ 2 = (a ^ 2)⁻¹ * (c ^ 2)⁻¹ := by
      apply mul_right_cancel (b := b ^ 2)
      exact (show b ^ 2 * b ^ 2 = b ^ 4 by group).trans fourth
    exact eq_mul_inv_iff_mul_eq.mp half
  -- b-squared-is-a-cubed
  have cube : b ^ 2 = a ^ 3 := by
    have lhs : a * (b ^ 2 * c ^ 2) * a⁻¹ = b ^ 4 * a⁻¹ * c * a⁻¹ * c := calc
      _ = (a * b ^ 2 * a⁻¹) * (a * c * a⁻¹) ^ 2 := by
        rw [sq (a * c * a⁻¹), sq c]
        group
      _ = b ^ 4 * (a⁻¹ * c) ^ 2 := by rw [M5.1, M2]
      _ = _ := by rw [sq]; group
    have conjugated : b ^ 4 * a⁻¹ * c * a⁻¹ * c = b ^ 2 * c ^ 2 := calc
      _ = a * (b ^ 2 * c ^ 2) * a⁻¹ := lhs.symm
      _ = a * (a ^ 2)⁻¹ * a⁻¹ := by rw [S]
      _ = (a ^ 2)⁻¹ := by group
      _ = _ := S.symm
    have reduced : b ^ 2 * a⁻¹ * c * a⁻¹ = c := by
      apply mul_right_cancel (b := c)
      apply mul_left_cancel (a := b ^ 2)
      calc
        _ = b ^ 4 * a⁻¹ * c * a⁻¹ * c := by group
        _ = b ^ 2 * c ^ 2 := conjugated
        _ = _ := by rw [sq c]
    have hc : b ^ 2 * (a ^ 3)⁻¹ * c = c := calc
      _ = b ^ 2 * a⁻¹ * ((a ^ 2)⁻¹ * c) := by group
      _ = b ^ 2 * a⁻¹ * (c * a⁻¹) := by rw [M1]
      _ = c := by rw [← mul_assoc, reduced]
    have he : b ^ 2 * (a ^ 3)⁻¹ = 1 := mul_right_cancel (hc.trans (one_mul c).symm)
    exact eq_of_mul_inv_eq_one he
  -- collapse
  have fixed : a * b ^ 2 * a⁻¹ = b ^ 2 := by rw [cube]; group
  have fourth := M5.1.symm.trans fixed
  have square : b ^ 2 = 1 := collapse (fourth.symm.trans (by group))
  have hb : b = 1 := by
    calc
      _ = a⁻¹ * (a * b * a⁻¹) * a := by group
      _ = 1 := by rw [r₁, square]; group
  have hc : c = 1 := collapse (by simpa [hb] using r₂)
  have ha : a = 1 := collapse (by simpa [hc] using r₃)
  exact ⟨ha, hb, hc⟩

/-- grp.free.higman-three-generators-trivial and
grp.free.higman-three-generators-trivial.proof-conjugate-by-a-squared-in-two-ways.
Indices 0, 1 and 2 name a, b and c. -/
theorem threeGenerators :
    (∀ a b c : G, a * b * a⁻¹ = b ^ 2 → b * c * b⁻¹ = c ^ 2 →
      c * a * c⁻¹ = a ^ 2 → a = 1 ∧ b = 1 ∧ c = 1) ∧
    ∀ g : PresentedGroup (rels fun i : Fin 3 => i + 1), g = 1 := by
  refine ⟨threeElements, ?_⟩
  -- presented-group
  let next := fun i : Fin 3 => i + 1
  let x := PresentedGroup.of (rels := rels next)
  have h := threeElements (x 0) (x 1) (x 2)
    (relation next 0) (relation next 1) (relation next 2)
  apply generated
  intro i
  fin_cases i
  · exact h.1
  · exact h.2.1
  · exact h.2.2

/-- grp.free.higman-relations-no-finite-quotients.proof-smallest-prime-divisor-decreases-round-the-cycle,
conjugate-repeatedly. Part 1 of grp.foundations.order-of-conjugate is map_pow for MulAut.conj. -/
private theorem repeated {a b : G} (h : a * b * a⁻¹ = b ^ 2) (k : ℕ) :
    a ^ k * b * (a ^ k)⁻¹ = b ^ (2 ^ k) := by
  induction k with
  | zero => simp
  | succ k ih =>
    calc
      _ = a * (a ^ k * b * (a ^ k)⁻¹) * a⁻¹ := by
        rw [pow_succ' a, mul_inv_rev]
        simp only [mul_assoc]
      _ = a * b ^ (2 ^ k) * a⁻¹ := by rw [ih]
      _ = (a * b * a⁻¹) ^ (2 ^ k) := map_pow (MulAut.conj a) b _
      _ = (b ^ 2) ^ (2 ^ k) := by rw [h]
      _ = _ := by rw [← pow_mul, pow_succ' 2 k]

variable [Finite G]

/-- grp.free.higman-relations-no-finite-quotients.proof-smallest-prime-divisor-decreases-round-the-cycle,
order-divides. The exponent criterion is orderOf_dvd_iff_pow_eq_one. -/
private theorem orderDivides {a b : G} (h : a * b * a⁻¹ = b ^ 2) :
    orderOf b ∣ 2 ^ orderOf a - 1 := by
  have hb : b = b ^ (2 ^ orderOf a) := by
    simpa only [pow_orderOf_eq_one, inv_one, one_mul, mul_one] using repeated h (orderOf a)
  apply orderOf_dvd_iff_pow_eq_one.mpr
  have bound : 1 < 2 ^ orderOf a := one_lt_pow₀ (by norm_num) (orderOf_pos a).ne'
  rw [pow_sub b bound.le, pow_one, ← hb, mul_inv_cancel]

/-- grp.free.higman-relations-no-finite-quotients.proof-smallest-prime-divisor-decreases-round-the-cycle,
smallest-prime-drops. Compute the order in the unit group itself. -/
private theorem primeDrop {a b : G} (h : a * b * a⁻¹ = b ^ 2) (hb : b ≠ 1) :
    a ≠ 1 ∧ (orderOf a).minFac < (orderOf b).minFac := by
  let k := orderOf a
  have hk : 0 < k := orderOf_pos a
  let p := (orderOf b).minFac
  have hp : p.Prime := Nat.minFac_prime (mt orderOf_eq_one_iff.mp hb)
  have hpdiv : p ∣ 2 ^ k - 1 := (Nat.minFac_dvd _).trans (orderDivides h)
  have congruence : (↑(2 ^ k : ℕ) : ZMod p) = 1 := by
    have hz := (ZMod.natCast_eq_zero_iff _ _).mpr hpdiv
    have bound : 1 ≤ 2 ^ k := Nat.one_le_iff_ne_zero.mpr (by positivity)
    rwa [Nat.cast_sub bound, Nat.cast_one, sub_eq_zero] at hz
  have hpne : p ≠ 2 := by
    intro he
    rw [he] at hpdiv
    have even : 2 ∣ 2 ^ k := dvd_pow_self 2 hk.ne'
    have pos : 0 < 2 ^ k := by positivity
    omega
  have hcop : Nat.Coprime 2 p := hp.coprime_iff_not_dvd.mpr (by
    intro hd
    exact hpne ((Nat.le_of_dvd (by norm_num) hd).antisymm hp.two_le)) |>.symm
  let : NeZero p := ⟨hp.ne_zero⟩
  let u := ZMod.unitOfCoprime 2 hcop
  let d := orderOf u
  have power : u ^ k = 1 := by
    apply Units.ext
    simpa only [u, Units.val_pow_eq_pow_val, ZMod.coe_unitOfCoprime, Units.val_one,
      Nat.cast_pow] using congruence
  have dividesK : d ∣ k := orderOf_dvd_iff_pow_eq_one.mpr power
  -- grp.foundations.units-mod-n-form-a-group and grp.foundations.order-divides-group-order
  have dividesPred : d ∣ p - 1 := by
    have lagrange : d ∣ Fintype.card (ZMod p)ˣ := orderOf_dvd_card
    rwa [ZMod.card_units_eq_totient, Nat.totient_prime hp] at lagrange
  have dBound : d ≤ p - 1 := Nat.le_of_dvd (Nat.sub_pos_of_lt hp.one_lt) dividesPred
  have dNe : d ≠ 1 := by
    intro hd
    have hu : u = 1 := orderOf_eq_one_iff.mp hd
    have ht : (↑(2 : ℕ) : ZMod p) = 1 := by
      simpa only [u, ZMod.coe_unitOfCoprime, Units.val_one] using congrArg Units.val hu
    have bad : p ∣ 2 - 1 := by
      apply (ZMod.natCast_eq_zero_iff _ _).mp
      rw [Nat.cast_sub (by norm_num : 1 ≤ 2), Nat.cast_one, ht, sub_self]
    exact hp.not_dvd_one bad
  have dPos : 0 < d := orderOf_pos u
  have dLower : 2 ≤ d := by omega
  let q := d.minFac
  have qPrime : q.Prime := Nat.minFac_prime (Nat.ne_of_gt dLower)
  have qDiv : q ∣ d := Nat.minFac_dvd d
  have qDivK : q ∣ k := qDiv.trans dividesK
  have kNe : k ≠ 1 := fun e => qPrime.not_dvd_one (e ▸ qDivK)
  have aNe : a ≠ 1 := mt orderOf_eq_one_iff.mpr kNe
  have qBound : q ≤ p - 1 := (Nat.le_of_dvd dPos qDiv).trans dBound
  exact ⟨aNe, (Nat.minFac_le_of_dvd qPrime.two_le qDivK).trans_lt
    (qBound.trans_lt (Nat.sub_lt hp.pos Nat.one_pos))⟩

/-- grp.free.higman-relations-no-finite-quotients.proof-smallest-prime-divisor-decreases-round-the-cycle,
round-the-cycle. The predecessor of zero wraps around, even for n = 1. -/
private theorem cycle {n : ℕ} [NeZero n] (x : ZMod n → G)
    (h : ∀ i, x i * x (i + 1) * (x i)⁻¹ = x (i + 1) ^ 2) (i : ZMod n) : x i = 1 := by
  by_contra hi
  let s := {j | x j ≠ 1}
  obtain ⟨j, hj, least⟩ := Set.exists_min_image s (fun j => (orderOf (x j)).minFac)
    (Set.toFinite s) ⟨i, hi⟩
  have edge := h (j - 1)
  rw [sub_add_cancel] at edge
  obtain ⟨hne, hlt⟩ := primeDrop edge hj
  exact (least (j - 1) hne).not_gt hlt

/-- grp.free.higman-relations-no-finite-quotients, the cyclic presentation H_n. -/
abbrev Higman (n : ℕ) := PresentedGroup (rels fun i : ZMod n => i + 1)

/-- grp.free.higman-relations-no-finite-quotients.proof-smallest-prime-divisor-decreases-round-the-cycle,
presented-group. PresentedGroup.generated_by applied to the kernel extends the
generator calculation to every word. -/
private theorem trivialMap {n : ℕ} [NeZero n] (f : Higman n →* G) (g : Higman n) :
    f g = 1 := by
  let next := fun i : ZMod n => i + 1
  let x := PresentedGroup.of (rels := rels next)
  let y := fun i => f (x i)
  have hy : ∀ i, y i * y (i + 1) * (y i)⁻¹ = y (i + 1) ^ 2 := by
    intro i
    simpa only [map_mul, map_inv, map_pow] using congrArg f (relation next i)
  exact PresentedGroup.generated_by _ f.ker (cycle y hy) g

/-- grp.free.higman-relations-no-finite-quotients and
grp.free.higman-relations-no-finite-quotients.proof-smallest-prime-divisor-decreases-round-the-cycle.
The prose generator numbered i corresponds to residue i - 1. -/
theorem noFiniteQuotients (n : ℕ) [NeZero n] :
    (∀ x : ZMod n → G, (∀ i, x i * x (i + 1) * (x i)⁻¹ = x (i + 1) ^ 2) →
      ∀ i, x i = 1) ∧
    (∀ f : Higman n →* G, ∀ g, f g = 1) ∧
    ∀ (N : Subgroup (Higman n)) [N.Normal] [Finite (Higman n ⧸ N)], N = ⊤ := by
  refine ⟨cycle, trivialMap, ?_⟩
  -- presented-group: specialize to the quotient map, using QuotientGroup.eq_one_iff.
  intro N _ _
  apply top_unique
  intro g _
  exact (QuotientGroup.eq_one_iff g).mp (trivialMap (QuotientGroup.mk' N) g)

#print axioms twoGenerators
#print axioms threeGenerators
#print axioms noFiniteQuotients

end Arche.Lessons.Free.HigmanRelations
