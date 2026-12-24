import Mathlib

/-! Certificates for the involution, quaternion, and Sylow atoms about SL₂. -/

namespace Arche.Lessons.Linear.SylowOfSL2

open Matrix

local notation "SL₂" => Matrix.SpecialLinearGroup (Fin 2)
local notation "Mat₂" => Matrix (Fin 2) (Fin 2)

variable {F : Type*} [Field F]

/-- Source: grp.linear.elements-of-order-two-in-sl2.
The two-by-two trace and determinant identity with determinant one. -/
private theorem squareIdentity (A : SL₂ F) :
    (A : Mat₂ F) * (A : Mat₂ F) = trace (A : Mat₂ F) • (A : Mat₂ F) - 1 := by
  have hd := A.det_coe
  rw [det_fin_two] at hd
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, trace, Fin.sum_univ_two] <;>
    first | linear_combination -hd | ring

/-- Source: grp.linear.elements-of-order-two-in-sl2.
Squaring to the identity is the scalar matrix equation in the proof atom. -/
private theorem squareOneIff (A : SL₂ F) :
    A * A = 1 ↔ trace (A : Mat₂ F) • (A : Mat₂ F) = (2 : F) • (1 : Mat₂ F) := by
  have hcoe : A * A = 1 ↔ (A : Mat₂ F) * (A : Mat₂ F) = 1 :=
    ⟨fun h => congrArg (fun B : SL₂ F => (B : Mat₂ F)) h, fun h => Subtype.ext h⟩
  rw [hcoe, squareIdentity, sub_eq_iff_eq_add, two_smul]

/-- Source: grp.linear.elements-of-order-two-in-sl2, part 1.
Over a field where two is nonzero, the only square roots of the identity are ±I. -/
theorem squareOneOdd (h2 : (2 : F) ≠ 0) (A : SL₂ F) :
    A * A = 1 ↔ A = 1 ∨ A = -1 := by
  constructor
  · intro h
    have hs := (squareOneIff A).mp h
    have htrace : trace (A : Mat₂ F) ≠ 0 := by
      intro hz
      have hh := congrArg (fun M : Mat₂ F => M 0 0) hs
      simp [hz] at hh
      exact h2 hh.symm
    have hscalar : (A : Mat₂ F) = (2 / trace (A : Mat₂ F)) • (1 : Mat₂ F) := by
      apply (smul_right_injective (Mat₂ F) htrace)
      change trace (A : Mat₂ F) • (A : Mat₂ F) =
        trace (A : Mat₂ F) • ((2 / trace (A : Mat₂ F)) • (1 : Mat₂ F))
      rw [smul_smul, mul_div_cancel₀ _ htrace]
      exact hs
    let a : F := 2 / trace (A : Mat₂ F)
    change (A : Mat₂ F) = a • (1 : Mat₂ F) at hscalar
    have hd := A.det_coe
    rw [hscalar] at hd
    have ha : a ^ 2 = 1 := by simpa [det_smul, a] using hd
    rcases (sq_eq_one_iff.mp ha) with hp | hm
    · left
      apply Subtype.ext
      simpa [hp] using hscalar
    · right
      apply Subtype.ext
      simpa [hm] using hscalar
  · rintro (rfl | rfl) <;> simp

/-- Source: grp.linear.elements-of-order-two-in-sl2, part 2.
Over a field where two is zero, squaring to the identity is equivalent to trace zero. -/
theorem squareOneEven (h2 : (2 : F) = 0) (A : SL₂ F) :
    A * A = 1 ↔ trace (A : Mat₂ F) = 0 := by
  rw [squareOneIff, h2, zero_smul, smul_eq_zero]
  have hn : (A : Mat₂ F) ≠ 0 := by
    intro hz
    have hd := A.det_coe
    rw [hz, det_zero] at hd
    exact zero_ne_one hd
  simp [hn]

/-- Once the square roots of the identity are known to be ±I, only -I has order two. -/
theorem orderTwoOfSquareOne (h2 : (2 : F) ≠ 0) (A : SL₂ F)
    (square : A * A = 1 ↔ A = 1 ∨ A = -1) :
    orderOf A = 2 ↔ A = -1 := by
  have hn : (-1 : SL₂ F) ≠ 1 := by
    intro h
    have e := congrArg (fun B : SL₂ F => (B : Mat₂ F) 0 0) h
    have e' : -(1 : F) = 1 := by simpa using e
    exact h2 (by linear_combination -e')
  rw [orderOf_eq_prime_iff, pow_two, square]
  aesop

/-- Source: grp.linear.elements-of-order-two-in-sl2, part 1.
The negative identity is the unique element of order two. -/
theorem orderTwoOdd (h2 : (2 : F) ≠ 0) (A : SL₂ F) :
    orderOf A = 2 ↔ A = -1 :=
  orderTwoOfSquareOne h2 A (squareOneOdd h2 A)

/-- Source: grp.linear.elements-of-order-two-in-sl2, part 2.
In characteristic two, the involutions are the nonidentity matrices of trace zero. -/
theorem orderTwoEven (h2 : (2 : F) = 0) (A : SL₂ F) :
    orderOf A = 2 ↔ trace (A : Mat₂ F) = 0 ∧ A ≠ 1 := by
  rw [orderOf_eq_prime_iff, pow_two, squareOneEven h2 A]

/-- Source: grp.linear.elements-of-order-two-in-sl2, part 2 (finite count).
The two off-diagonal entries parametrize the trace-zero matrices because
squaring is bijective in a finite field of characteristic two. -/
theorem cardOrderTwoEven [Finite F] (h2 : (2 : F) = 0) :
    Nat.card { A : SL₂ F // orderOf A = 2 } = Nat.card F ^ 2 - 1 := by
  classical
  have : CharP F 2 := (CharP.charP_iff_prime_eq_zero Nat.prime_two).2 (by exact_mod_cast h2)
  let T := { A : SL₂ F // trace (A : Mat₂ F) = 0 }
  let project : T → F × F := fun A => ((A.val : Mat₂ F) 0 1, (A.val : Mat₂ F) 1 0)
  have diagonal (A : T) : (A.val : Mat₂ F) 1 1 = (A.val : Mat₂ F) 0 0 := by
    have ht := A.property
    simp [trace, Fin.sum_univ_two] at ht
    linear_combination ht - h2 * (A.val : Mat₂ F) 0 0
  have square (A : T) : (A.val : Mat₂ F) 0 0 ^ 2 = 1 + (project A).1 * (project A).2 := by
    have hd := A.val.det_coe
    rw [det_fin_two, diagonal A] at hd
    exact (by linear_combination hd)
  have cardT : Nat.card T = Nat.card F ^ 2 := by
    rw [pow_two, ← Nat.card_prod]
    refine Nat.card_congr (Equiv.ofBijective project ⟨?_, ?_⟩)
    · intro A B e
      have ea : (A.val : Mat₂ F) 0 0 = (B.val : Mat₂ F) 0 0 := by
        apply frobenius_inj F 2
        change (A.val : Mat₂ F) 0 0 ^ 2 = (B.val : Mat₂ F) 0 0 ^ 2
        rw [square, square, e]
      have eb := congrArg Prod.fst e
      have ec := congrArg Prod.snd e
      apply Subtype.ext
      apply Subtype.ext
      ext i j
      fin_cases i <;> fin_cases j
      · exact ea
      · exact eb
      · exact ec
      · exact (diagonal A).trans (ea.trans (diagonal B).symm)
    · rintro ⟨b, c⟩
      obtain ⟨a, ha⟩ := isSquare_of_charTwo' (1 + b*c)
      refine ⟨⟨⟨!![a, b; c, a], ?_⟩, ?_⟩, rfl⟩
      · simp [det_fin_two]
        linear_combination -ha
      · change Matrix.trace (!![a, b; c, a] : Mat₂ F) = 0
        simp [trace, Fin.sum_univ_two]
        linear_combination h2 * a
  let e : {A : SL₂ F // orderOf A = 2} ≃ {A : T // A.val ≠ 1} :=
    { toFun := fun A => ⟨⟨A.val, (squareOneEven h2 A.val).1
          (by simpa [pow_two] using (orderOf_eq_prime_iff.1 A.property).1)⟩,
          (orderOf_eq_prime_iff.1 A.property).2⟩
      invFun := fun A => ⟨A.val.val, orderOf_eq_prime
          (by simpa [pow_two] using (squareOneEven h2 A.val.val).2 A.val.property) A.property⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  let identity : T := ⟨1, (squareOneEven h2 1).1 (by simp)⟩
  let e' : {A : T // A.val ≠ 1} ≃ {A : T // ¬ A = identity} :=
    Equiv.subtypeEquivRight (fun A => not_congr ⟨fun h => Subtype.ext h, congrArg Subtype.val⟩)
  let : Fintype T := Fintype.ofFinite T
  rw [Nat.card_congr (e.trans e'), Nat.card_eq_fintype_card, Fintype.card_subtype_compl,
    Fintype.card_subtype_eq, ← Nat.card_eq_fintype_card, cardT]

/-- Source: grp.linear.elements-of-order-two-in-sl2, parts 1 and 2.
The square-one and order-two criteria over any field, and the finite characteristic-two count. -/
theorem involutionClassification :
    (∀ A : SL₂ F, (2 : F) ≠ 0 →
      (A * A = 1 ↔ A = 1 ∨ A = -1) ∧ (orderOf A = 2 ↔ A = -1)) ∧
    (∀ A : SL₂ F, (2 : F) = 0 →
      (A * A = 1 ↔ trace (A : Mat₂ F) = 0) ∧
      (orderOf A = 2 ↔ trace (A : Mat₂ F) = 0 ∧ A ≠ 1)) ∧
    (∀ [Finite F], (2 : F) = 0 →
      Nat.card { A : SL₂ F // orderOf A = 2 } = Nat.card F ^ 2 - 1) :=
  ⟨fun A h₂ => ⟨squareOneOdd h₂ A, orderTwoOdd h₂ A⟩,
    fun A h₂ => ⟨squareOneEven h₂ A, orderTwoEven h₂ A⟩,
    fun h₂ => cardOrderTwoEven h₂⟩

/-- Source: grp.linear.quaternion-subgroup-of-sl2, part 1.
The determinant, square, and anticommutation identities for the displayed matrices. -/
theorem quaternionRelations (x y : F) (h : x^2 + y^2 = -1) :
    let w : Mat₂ F := !![0, 1; -1, 0]
    let b : Mat₂ F := !![x, y; y, -x]
    w.det = 1 ∧ b.det = 1 ∧ w*w = -1 ∧ b*b = -1 ∧ b*w = -(w*b) := by
  dsimp only
  refine ⟨by simp [det_fin_two], ?_, ?_, ?_, ?_⟩
  · simp [det_fin_two]
    linear_combination -h
  all_goals
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two] <;>
      first | linear_combination h | ring

/-- Source: grp.linear.quaternion-subgroup-of-sl2, part 4 (existence of the scalars).
Mathlib supplies a sum of two squares already in the prime subfield, in place of
counting the squares in the whole field. -/
theorem existsQuaternionScalars [Finite F] : ∃ x y : F, x^2 + y^2 = -1 := by
  have : NeZero (ringChar F) := ⟨CharP.ringChar_ne_zero_of_finite F⟩
  obtain ⟨x, y, h⟩ := CharP.sq_add_sq F (ringChar F) (-1)
  exact ⟨x, y, by simpa using h⟩

/-- Source: grp.linear.quaternion-subgroup-of-sl2, parts 2 and 3.
The eight normal forms in Mathlib's quaternion group are sent to the displayed products. -/
private def quaternionValue (w b c : SL₂ F) : QuaternionGroup 2 → SL₂ F
  | .a i => (![1, w, -1, -w] : Fin 4 → SL₂ F) i
  | .xa i => (![b, -c, -b, c] : Fin 4 → SL₂ F) i

/-- Source: grp.linear.quaternion-subgroup-of-sl2, parts 2 and 3.
The normal forms multiply as in the quaternion group. -/
private def quaternionMap (w b : SL₂ F) (hw : w*w = -1) (hb : b*b = -1)
    (hwb : b*w = -(w*b)) : QuaternionGroup 2 →* SL₂ F := by
  let c := w*b
  have hc : c*c = -1 := calc
    c*c = w * ((b*w)*b) := by simp only [c, mul_assoc]
    _ = -(w*w*(b*b)) := by simp only [hwb, neg_mul, mul_neg, mul_assoc]
    _ = -1 := by simp [hw, hb]
  have hbw : b*w = -c := hwb
  have hwc : w*c = -b := by simp [c, ← mul_assoc, hw]
  have hcw : c*w = b := by
    calc
      c*w = w*(b*w) := mul_assoc ..
      _ = -(w*c) := by rw [hbw, mul_neg]
      _ = b := by simp [hwc]
  have hcb : c*b = -w := by simp [c, mul_assoc, hb]
  have hbc : b*c = w := by
    calc
      b*c = (b*w)*b := (mul_assoc ..).symm
      _ = -(c*b) := by rw [hbw, neg_mul]
      _ = w := by simp [hcb]
  refine { toFun := quaternionValue w b c, map_one' := rfl, map_mul' := ?_ }
  rintro (i | i) (j | j) <;>
    simp only [QuaternionGroup.a_mul_a, QuaternionGroup.a_mul_xa,
      QuaternionGroup.xa_mul_a, QuaternionGroup.xa_mul_xa] <;>
    change Fin 4 at i j <;>
    fin_cases i <;> fin_cases j <;>
    simp [quaternionValue, hw, hb, hc, hbw, hwc, hcw, hcb, hbc, show w*b = c from rfl] <;> rfl

/-- Source: grp.linear.quaternion-subgroup-of-sl2, parts 2 and 3.
The quaternion homomorphism is injective when the two scalar matrices are distinct. -/
private theorem quaternionMapInjective (w b : SL₂ F) (hw : w*w = -1) (hb : b*b = -1)
    (hwb : b*w = -(w*b)) (hn : (-1 : SL₂ F) ≠ 1) :
    Function.Injective (quaternionMap w b hw hb hwb) := by
  have hc : (w*b)*(w*b) = -1 := calc
    (w*b)*(w*b) = w*((b*w)*b) := by simp only [mul_assoc]
    _ = -(w*w*(b*b)) := by simp only [hwb, neg_mul, mul_neg, mul_assoc]
    _ = -1 := by simp [hw, hb]
  have squareNe (g : SL₂ F) (hs : g*g = -1) : g ≠ 1 ∧ -g ≠ 1 := by
    constructor
    · rintro rfl
      exact hn (by simpa using hs.symm)
    · intro he
      apply hn
      calc
        (-1 : SL₂ F) = (-g)*(-g) := by simpa using hs.symm
        _ = 1 := by simp [he]
  apply (MonoidHom.ker_eq_bot_iff _).1
  apply le_antisymm ?_ bot_le
  intro z he
  change quaternionValue w b (w*b) z = 1 at he
  change z = 1
  cases z with
  | a i =>
    change Fin 4 at i
    fin_cases i
    · rfl
    · exact (squareNe w hw).1 he |>.elim
    · exact (hn he).elim
    · exact (squareNe w hw).2 he |>.elim
  | xa i =>
    change Fin 4 at i
    fin_cases i
    · exact (squareNe b hb).1 he |>.elim
    · exact (squareNe (w*b) hc).2 he |>.elim
    · exact (squareNe b hb).2 he |>.elim
    · exact (squareNe (w*b) hc).1 he |>.elim

/-- Source: grp.linear.quaternion-subgroup-of-sl2, parts 2 and 3.
The displayed signed matrices are the image of the quaternion group. In odd
characteristic the map is an isomorphism taking its two generators to w and b. -/
theorem displayedQuaternionSubgroup (x y : F) (h : x^2 + y^2 = -1) :
    ∃ w b : SL₂ F, (w : Mat₂ F) = !![0, 1; -1, 0] ∧ (b : Mat₂ F) = !![x, y; y, -x] ∧
      ∃ H : Subgroup (SL₂ F),
        (H : Set (SL₂ F)) = {1, -1, w, -w, b, -b, w*b, -(w*b)} ∧
        ((2 : F) ≠ 0 → ∃ e : QuaternionGroup 2 ≃* H,
          (e (.a 1)).val = w ∧ (e (.xa 0)).val = b) := by
  obtain ⟨hdetw, hdetb, hw, hb, hwb⟩ := quaternionRelations x y h
  let w : SL₂ F := ⟨!![0, 1; -1, 0], hdetw⟩
  let b : SL₂ F := ⟨!![x, y; y, -x], hdetb⟩
  have hw' : w*w = -1 := Subtype.ext hw
  have hb' : b*b = -1 := Subtype.ext hb
  have hwb' : b*w = -(w*b) := Subtype.ext hwb
  let f := quaternionMap w b hw' hb' hwb'
  refine ⟨w, b, rfl, rfl, f.range, ?_, ?_⟩
  · ext g
    change (∃ z, f z = g) ↔ g ∈ ({1, -1, w, -w, b, -b, w*b, -(w*b)} : Set (SL₂ F))
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨z, rfl⟩
      have he : f z = quaternionValue w b (w*b) z := rfl
      rw [he]
      cases z with
      | a i =>
        change Fin 4 at i
        fin_cases i <;> simp [quaternionValue]
      | xa i =>
        change Fin 4 at i
        fin_cases i <;> simp [quaternionValue]
    · rintro (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl)
      · exact ⟨.a 0, rfl⟩
      · exact ⟨.a 2, rfl⟩
      · exact ⟨.a 1, rfl⟩
      · exact ⟨.a 3, rfl⟩
      · exact ⟨.xa 0, rfl⟩
      · exact ⟨.xa 2, rfl⟩
      · exact ⟨.xa 3, rfl⟩
      · exact ⟨.xa 1, rfl⟩
  · intro h2
    have hn : (-1 : SL₂ F) ≠ 1 := by
      intro he
      have e := congrArg (fun B : SL₂ F => (B : Mat₂ F) 0 0) he
      have e' : -(1 : F) = 1 := by simpa using e
      exact h2 (by linear_combination -e')
    exact ⟨MonoidHom.ofInjective (quaternionMapInjective w b hw' hb' hwb' hn), rfl, rfl⟩

/-- Source: grp.linear.quaternion-subgroup-of-sl2, part 4.
A finite field in which two is nonzero admits a quaternion subgroup. -/
theorem existsQuaternionSubgroup [Finite F] (h2 : (2 : F) ≠ 0) :
    ∃ H : Subgroup (SL₂ F), Nonempty (QuaternionGroup 2 ≃* H) := by
  obtain ⟨x, y, h⟩ := existsQuaternionScalars (F := F)
  obtain ⟨_, _, _, _, H, _, he⟩ := displayedQuaternionSubgroup x y h
  obtain ⟨e, _, _⟩ := he h2
  exact ⟨H, ⟨e⟩⟩

/-- Source: grp.linear.sylow-subgroups-of-sl2, part 1.
The additive parameters of the upper unipotent matrices multiply by addition. -/
def unipotentMap : Multiplicative F →* SL₂ F where
  toFun a := ⟨!![1, a.toAdd; 0, 1], by simp [det_fin_two]⟩
  map_one' := by
    apply Subtype.ext
    ext i j
    fin_cases i <;> fin_cases j <;> simp
  map_mul' a b := by
    apply Subtype.ext
    change (!![1, a.toAdd + b.toAdd; 0, 1] : Mat₂ F) =
      !![1, a.toAdd; 0, 1] * !![1, b.toAdd; 0, 1]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two, add_comm]

/-- Source: grp.linear.sylow-subgroups-of-sl2, part 1.
The image subgroup is isomorphic to the additive field. -/
noncomputable def unipotentEquiv : Multiplicative F ≃* (unipotentMap (F := F)).range :=
  MulEquiv.ofBijective unipotentMap.rangeRestrict ⟨by
    intro a b h
    exact congrArg (fun g : (unipotentMap (F := F)).range => (g.val : Mat₂ F) 0 1) h,
    (unipotentMap (F := F)).rangeRestrict_surjective⟩

/-- Source: grp.linear.sylow-subgroups-of-sl2, part 1.
The order of the unipotent subgroup equals the cardinality of the field. -/
theorem cardUnipotent : Nat.card (unipotentMap (F := F)).range = Nat.card F :=
  Nat.card_congr (unipotentEquiv (F := F)).symm.toEquiv

/-- Source: grp.linear.sylow-subgroups-of-sl2, the group order used in parts 1–4.
Specialise Mathlib's general formula for the cardinality of SL to two dimensions. -/
theorem cardSL2 [Finite F] :
    Nat.card (SL₂ F) = Nat.card F * (Nat.card F - 1) * (Nat.card F + 1) := by
  let : Fintype F := Fintype.ofFinite F
  let q := Nat.card F
  have hq : 1 < q := Finite.one_lt_card
  have hpoly : q ^ 2 - 1 = (q - 1) * (q + 1) := by
    simpa [mul_comm] using Nat.sq_sub_sq q 1
  have hprod : q ^ 2 - q = q * (q - 1) := by
    rw [Nat.mul_sub, mul_one, pow_two]
  have h := Matrix.card_SL_field (𝔽 := F) 2
  rw [Fin.prod_univ_two, ← Nat.card_eq_fintype_card] at h
  change Nat.card (SL₂ F) = ((q ^ 2 - q ^ 0) * (q ^ 2 - q ^ 1)) / (q - 1) at h
  rw [h, pow_zero, pow_one, hpoly, hprod]
  rw [show (q - 1) * (q + 1) * (q * (q - 1)) =
    (q * (q - 1) * (q + 1)) * (q - 1) by ring]
  exact Nat.mul_div_cancel _ (by omega)


/-- Source: grp.linear.sylow-subgroups-of-sl2, part 1.
The unipotent subgroup is a Sylow subgroup at the characteristic prime. -/
noncomputable def unipotentSylow [Finite F] (p : ℕ) [CharP F p] [Fact p.Prime] :
    Sylow p (SL₂ F) := by
  let : Fintype F := Fintype.ofFinite F
  refine Sylow.ofCard unipotentMap.range ?_
  rw [cardUnipotent, cardSL2]
  let q := Nat.card F
  have hq : 1 < q := Finite.one_lt_card
  have hp : p.Prime := Fact.out
  obtain ⟨n, _, hn⟩ := FiniteField.card F p
  have hqn : q = p ^ (n : ℕ) := by simpa [q, Nat.card_eq_fintype_card] using hn
  have hqd : p ∣ q := by
    rw [hqn]
    exact dvd_pow_self p (by exact n.pos.ne')
  have hp₁ : ¬ p ∣ q - 1 := by
    intro h
    apply hp.not_dvd_one
    have := Nat.dvd_sub hqd h
    convert this using 1
    omega
  have hp₂ : ¬ p ∣ q + 1 := fun h =>
    hp.not_dvd_one ((Nat.dvd_add_iff_left hqd).2 (by simpa [add_comm] using h))
  change q = p ^ (q * (q - 1) * (q + 1)).factorization p
  rw [Nat.factorization_mul (Nat.mul_ne_zero (by omega) (by omega)) (by omega), add_apply,
    Nat.factorization_mul (by omega) (by omega), add_apply,
    Nat.factorization_eq_zero_of_not_dvd hp₁, Nat.factorization_eq_zero_of_not_dvd hp₂,
    add_zero, add_zero, hqn, Nat.factorization_pow_self hp]

/-- Source: grp.linear.sylow-subgroups-of-sl2, part 1.
The underlying subgroup of the defining-characteristic Sylow subgroup is exactly U. -/
theorem coeUnipotentSylow [Finite F] (p : ℕ) [CharP F p] [Fact p.Prime] :
    (unipotentSylow (F := F) p : Subgroup (SL₂ F)) = unipotentMap.range := rfl

/-- Source: grp.linear.sylow-subgroups-of-sl2, part 1.
Every unipotent element has p-th power one in characteristic p. -/
theorem unipotentPowChar (p : ℕ) [CharP F p] (u : (unipotentMap (F := F)).range) :
    u ^ p = 1 := by
  let e := unipotentEquiv (F := F)
  obtain ⟨a, rfl⟩ := e.surjective u
  rw [← map_pow, ← map_one e]
  congr 1
  change p • a.toAdd = 0
  rw [nsmul_eq_mul, CharP.cast_eq_zero, zero_mul]

/-- Source: grp.linear.sylow-subgroups-of-sl2, part 1.
The normalizer of the unipotent subgroup is the upper triangular subgroup.
Here the forward implication reads the lower-left entry of one conjugate. -/
theorem memUnipotentNormalizer [Finite F] (g : SL₂ F) :
    g ∈ Subgroup.normalizer ((unipotentMap (F := F)).range : Set (SL₂ F)) ↔ (g : Mat₂ F) 1 0 = 0 := by
  let U := (unipotentMap (F := F)).range
  let M := (g : Mat₂ F)
  change g ∈ Subgroup.normalizer (U : Set (SL₂ F)) ↔ M 1 0 = 0
  constructor
  · intro hn
    let x := Multiplicative.ofAdd (1 : F)
    obtain ⟨t, ht⟩ := ((Subgroup.mem_normalizer_iff.mp hn) (unipotentMap x)).mp
      (show unipotentMap x ∈ U from ⟨x, rfl⟩)
    have h := congrArg (fun A : SL₂ F => (A : Mat₂ F) 1 0) ht
    change 0 = (M * (!![1, 1; 0, 1] : Mat₂ F) * M.adjugate) 1 0 at h
    simp [Matrix.adjugate_fin_two, Matrix.mul_apply, Fin.sum_univ_two] at h
    have hz : (M 1 0)^2 = 0 := by linear_combination h
    exact eq_zero_of_pow_eq_zero hz
  · intro hz
    apply Subgroup.mem_normalizer_fintype
    rintro _ ⟨t, rfl⟩
    refine ⟨Multiplicative.ofAdd (M 0 0 ^ 2 * t.toAdd), ?_⟩
    apply Subtype.ext
    change (!![1, M 0 0 ^ 2 * t.toAdd; 0, 1] : Mat₂ F) =
      M * !![1, t.toAdd; 0, 1] * M.adjugate
    have hd : M.det = 1 := g.det_coe
    rw [det_fin_two, hz, mul_zero, sub_zero] at hd
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.adjugate_fin_two, Matrix.mul_apply, Fin.sum_univ_two, hz] <;>
      first | exact hd.symm | linear_combination -hd | ring

/-- Source: grp.linear.sylow-subgroups-of-sl2, part 1.
An upper triangular determinant-one matrix is parametrized by its first
diagonal entry, which is a unit, and its upper-right entry. -/
theorem cardUnipotentNormalizer [Finite F] :
    Nat.card (Subgroup.normalizer ((unipotentMap (F := F)).range : Set (SL₂ F))) = Nat.card F * (Nat.card F - 1) := by
  let U := (unipotentMap (F := F)).range
  let B := Subgroup.normalizer (U : Set (SL₂ F))
  have lowerLeft (g : B) : (g.val : Mat₂ F) 1 0 = 0 :=
    (memUnipotentNormalizer g.val).mp g.property
  have diagonal (g : B) : (g.val : Mat₂ F) 0 0 * (g.val : Mat₂ F) 1 1 = 1 := by
    have h := g.val.det_coe
    rw [det_fin_two, lowerLeft g, mul_zero, sub_zero] at h
    exact h
  let e : B → Fˣ × F := fun g =>
    (Units.mk0 ((g.val : Mat₂ F) 0 0) (left_ne_zero_of_mul_eq_one (diagonal g)),
      (g.val : Mat₂ F) 0 1)
  have he : Function.Bijective e := by
    constructor
    · intro a b h
      have ha := congrArg (fun x : Fˣ × F => (x.1 : F)) h
      have hb := congrArg Prod.snd h
      change (a.val : Mat₂ F) 0 0 = (b.val : Mat₂ F) 0 0 at ha
      have hd : (a.val : Mat₂ F) 1 1 = (b.val : Mat₂ F) 1 1 := by
        apply mul_left_cancel₀ (left_ne_zero_of_mul_eq_one (diagonal a))
        calc
          _ = 1 := diagonal a
          _ = (b.val : Mat₂ F) 0 0 * (b.val : Mat₂ F) 1 1 := (diagonal b).symm
          _ = _ := by rw [ha]
      apply Subtype.ext
      apply Subtype.ext
      ext i j
      fin_cases i <;> fin_cases j
      · exact ha
      · exact hb
      · exact (lowerLeft a).trans (lowerLeft b).symm
      · exact hd
    · rintro ⟨a, b⟩
      let g : SL₂ F := ⟨!![(a : F), b; 0, (↑a⁻¹ : F)], by simp [det_fin_two]⟩
      refine ⟨⟨g, (memUnipotentNormalizer g).2 rfl⟩, ?_⟩
      apply Prod.ext
      · apply Units.ext
        rfl
      · rfl
  change Nat.card B = _
  rw [Nat.card_congr (Equiv.ofBijective e he), Nat.card_prod, Nat.card_units, mul_comm]

/-- Source: grp.linear.sylow-subgroups-of-sl2, part 1.
There are exactly q+1 Sylow subgroups at the defining characteristic. -/
theorem countDefiningSylows [Finite F] (p : ℕ) [CharP F p] [Fact p.Prime] :
    Nat.card (Sylow p (SL₂ F)) = Nat.card F + 1 := by
  let P := unipotentSylow (F := F) p
  let B := Subgroup.normalizer ((unipotentMap (F := F)).range : Set (SL₂ F))
  change Nat.card (Sylow p (SL₂ F)) = Nat.card F + 1
  rw [Sylow.card_eq_index_normalizer P]
  change B.index = Nat.card F + 1
  have h := B.card_mul_index
  rw [show Nat.card B = _ from cardUnipotentNormalizer (F := F), cardSL2] at h
  have hq : 1 < Nat.card F := Finite.one_lt_card
  exact Nat.eq_of_mul_eq_mul_left (Nat.mul_pos (by omega) (by omega)) h

/-- Source: grp.linear.sylow-subgroups-of-sl2, part 2.
An odd non-defining prime dividing the order divides exactly one of q−1 and q+1,
and the order of its Sylow subgroup is the prime part of that factor. -/
theorem oddSylowCard [Finite F] (p r : ℕ) [CharP F p] [Fact r.Prime]
    (hr₂ : r ≠ 2) (hrp : r ≠ p) (hr : r ∣ Nat.card (SL₂ F)) (S : Sylow r (SL₂ F)) :
    let q := Nat.card F
    (r ∣ q-1 ∧ ¬ r ∣ q+1 ∧ Nat.card S = r ^ (q-1).factorization r) ∨
    (r ∣ q+1 ∧ ¬ r ∣ q-1 ∧ Nat.card S = r ^ (q+1).factorization r) := by
  let : Fintype F := Fintype.ofFinite F
  let q := Nat.card F
  have hq : 1 < q := Finite.one_lt_card
  have rp : r.Prime := Fact.out
  obtain ⟨n, pp, hn⟩ := FiniteField.card F p
  have hqn : q = p ^ (n : ℕ) := by simpa [q, Nat.card_eq_fintype_card] using hn
  have hnr : ¬ r ∣ q := by
    rw [hqn]
    exact fun h => hrp (Nat.prime_eq_prime_of_dvd_pow rp pp h)
  have notBoth (h₁ : r ∣ q-1) (h₂ : r ∣ q+1) : False := by
    have h := Nat.dvd_sub h₂ h₁
    have hd : r ∣ 2 := by
      convert h using 1
      omega
    exact hr₂ ((Nat.prime_dvd_prime_iff_eq rp Nat.prime_two).mp hd)
  have hc := S.card_eq_multiplicity
  rw [cardSL2] at hc hr
  change Nat.card S = r ^ (q * (q - 1) * (q + 1)).factorization r at hc
  change r ∣ q * (q - 1) * (q + 1) at hr
  rw [Nat.factorization_mul (Nat.mul_ne_zero (by omega) (by omega)) (by omega), add_apply,
    Nat.factorization_mul (by omega) (by omega), add_apply,
    Nat.factorization_eq_zero_of_not_dvd hnr, zero_add] at hc
  rcases rp.dvd_mul.mp hr with h | h
  · have h₁ := (rp.dvd_mul.mp h).resolve_left hnr
    have h₂ := notBoth h₁
    exact Or.inl ⟨h₁, h₂, by simpa only [Nat.factorization_eq_zero_of_not_dvd h₂, add_zero] using hc⟩
  · have h₁ := fun h₁ => notBoth h₁ h
    exact Or.inr ⟨h, h₁, by simpa only [Nat.factorization_eq_zero_of_not_dvd h₁, zero_add] using hc⟩

/-- Source: grp.linear.sylow-subgroups-of-sl2, part 3.
The order of a Sylow 2-subgroup in odd characteristic is the 2-part of q²−1. -/
theorem sylowTwoCard [Finite F] (h2 : (2 : F) ≠ 0) (S : Sylow 2 (SL₂ F)) :
    Nat.card S = 2 ^ (Nat.card F ^ 2 - 1).factorization 2 := by
  let : Fintype F := Fintype.ofFinite F
  let q := Nat.card F
  have hq : 1 < q := Finite.one_lt_card
  have hchar : ringChar F ≠ 2 := by
    intro h
    apply h2
    have : CharP F 2 := h ▸ (ringChar.charP F)
    exact_mod_cast CharP.cast_eq_zero F 2
  have hodd : q % 2 = 1 := by
    simpa [q, Nat.card_eq_fintype_card] using FiniteField.odd_card_of_char_ne_two hchar
  have hnd : ¬ 2 ∣ q := by omega
  have hpoly : q ^ 2 - 1 = (q - 1) * (q + 1) := by
    simpa [mul_comm] using Nat.sq_sub_sq q 1
  have hc := S.card_eq_multiplicity
  rw [cardSL2] at hc
  change Nat.card S = 2 ^ (q * (q - 1) * (q + 1)).factorization 2 at hc
  change Nat.card S = 2 ^ (q ^ 2 - 1).factorization 2
  rw [hpoly]
  rw [mul_assoc, Nat.factorization_mul (by omega) (Nat.mul_ne_zero (by omega) (by omega)),
    add_apply, Nat.factorization_eq_zero_of_not_dvd hnd, zero_add] at hc
  exact hc

/-- Source: grp.linear.sylow-subgroups-of-sl2, part 3.
Any Sylow 2-subgroup contains the ambient negative identity as its unique involution. -/
theorem sylowTwoUniqueInvolution [Finite F] (h2 : (2 : F) ≠ 0) (S : Sylow 2 (SL₂ F)) :
    ∃ a : S, a.val = -1 ∧ ∀ b : S, orderOf b = 2 ↔ b = a := by
  have hdvd : 2 ∣ Nat.card (SL₂ F) := by
    rw [cardSL2]
    let q := Nat.card F
    change 2 ∣ q * (q - 1) * (q + 1)
    by_cases h : 2 ∣ q
    · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left h _) _
    · exact dvd_mul_of_dvd_right (show 2 ∣ q + 1 by omega) _
  obtain ⟨a, ha⟩ := exists_prime_orderOf_dvd_card' 2 (S.dvd_card_of_dvd_card hdvd)
  have imageOrder (b : S) : orderOf b.val = orderOf b :=
    orderOf_injective (S : Subgroup (SL₂ F)).subtype Subtype.val_injective b
  have ea := (orderTwoOdd h2 a.val).mp ((imageOrder a).trans ha)
  refine ⟨a, ea, fun b => ⟨?_, fun h => h.symm ▸ ha⟩⟩
  intro hb
  apply Subtype.ext
  exact ((orderTwoOdd h2 b.val).mp ((imageOrder b).trans hb)).trans ea.symm

/-- Source: grp.linear.sylow-subgroups-of-sl2, part 3.
A Sylow 2-subgroup in odd characteristic is not cyclic because a conjugate
contains a copy of the quaternion group of order eight. -/
theorem sylowTwoNotCyclic [Finite F] (h2 : (2 : F) ≠ 0) (S : Sylow 2 (SL₂ F)) :
    ¬ IsCyclic S := by
  intro hS
  obtain ⟨H, ⟨e⟩⟩ := existsQuaternionSubgroup h2
  have hc : Nat.card H = 2 ^ 3 := by
    rw [← Nat.card_congr e.toEquiv, Nat.card_eq_fintype_card, QuaternionGroup.card]
    decide
  obtain ⟨T, hHT⟩ := (IsPGroup.of_card hc).exists_le_sylow
  have : IsCyclic T := (S.equiv T).isCyclic.mp hS
  have : IsCyclic H := Subgroup.isCyclic_of_le hHT
  have : IsCyclic (QuaternionGroup 2) := e.isCyclic.mpr this
  have hn : (QuaternionGroup.a 1 : QuaternionGroup 2) * QuaternionGroup.xa 0 ≠
      QuaternionGroup.xa 0 * QuaternionGroup.a 1 := by decide
  exact hn (IsMulCommutative.is_comm.comm _ _)

/-- Source: grp.linear.sylow-subgroups-of-sl2, part 4.
The centre consists precisely of the two indicated scalar matrices. -/
theorem memCentreIff (A : SL₂ F) :
    A ∈ Subgroup.center (SL₂ F) ↔ A = 1 ∨ A = -1 := by
  rw [Matrix.SpecialLinearGroup.mem_center_iff]
  constructor
  · rintro ⟨r, hr, hm⟩
    have hr' : r ^ 2 = 1 := by simpa using hr
    rcases sq_eq_one_iff.mp hr' with rfl | rfl
    · left
      apply Subtype.ext
      rw [← hm]
      ext i j
      fin_cases i <;> fin_cases j <;> simp [Matrix.scalar_apply]
    · right
      apply Subtype.ext
      rw [← hm]
      ext i j
      fin_cases i <;> fin_cases j <;> simp [Matrix.scalar_apply]
  · rintro (rfl | rfl)
    · refine ⟨1, by simp, ?_⟩
      ext i j
      fin_cases i <;> fin_cases j <;> simp [Matrix.scalar_apply]
    · refine ⟨-1, by simp, ?_⟩
      ext i j
      fin_cases i <;> fin_cases j <;> simp [Matrix.scalar_apply]

/-- Source: grp.linear.elements-of-order-two-in-sl2, centrality remarks.
The negative identity is central over every field, and characteristic-two
involutions are noncentral. Use the independent description of the centre. -/
theorem involutionCentrality :
    (-1 : SL₂ F) ∈ Subgroup.center (SL₂ F) ∧
    ((2 : F) = 0 → ∀ A : SL₂ F, orderOf A = 2 → A ∉ Subgroup.center (SL₂ F)) := by
  refine ⟨(memCentreIff _).2 (Or.inr rfl), ?_⟩
  intro h₂ A ho hA
  have hn : (-1 : SL₂ F) = 1 := by
    have e : -(1 : F) = 1 := neg_eq_iff_add_eq_zero.2 (by rwa [one_add_one_eq_two])
    apply Subtype.ext
    ext i j
    fin_cases i <;> fin_cases j <;> simp [e]
  have h := (orderTwoEven h₂ A).1 ho
  exact h.2 (((memCentreIff A).1 hA).elim id (fun e => e.trans hn))

/-- Source: grp.linear.sylow-subgroups-of-sl2, parts 3 and 4.
For odd q greater than one the multiplicity of two in q²−1 is at least three,
and is exactly three precisely for residues three and five modulo eight. -/
theorem twoExponentBound (q : ℕ) (hq : 1 < q) (hodd : q % 2 = 1) :
    let n := (q ^ 2 - 1).factorization 2
    3 ≤ n ∧ (n = 3 ↔ q % 8 = 3 ∨ q % 8 = 5) := by
  dsimp only
  have hpow : 1 < q ^ 2 := by nlinarith
  have h₈ : q ^ 2 % 8 = 1 := by
    have hm := Nat.mul_mod q q 8
    rw [← pow_two] at hm
    have hlt : q % 8 < 8 := Nat.mod_lt _ (by decide)
    have ho : q % 8 % 2 = 1 := by omega
    generalize q % 8 = k at hm hlt ho
    interval_cases k <;> norm_num at * <;> exact hm
  have h₁₆ : q ^ 2 % 16 ≠ 1 ↔ q % 8 = 3 ∨ q % 8 = 5 := by
    have hm := Nat.mul_mod q q 16
    rw [← pow_two] at hm
    have hlt : q % 16 < 16 := Nat.mod_lt _ (by decide)
    have ho : q % 16 % 2 = 1 := by omega
    have he : q % 8 = q % 16 % 8 := by omega
    generalize q % 16 = k at hm hlt ho he
    interval_cases k <;> norm_num at * <;> omega
  have hd : q ^ 2 - 1 ≠ 0 := by omega
  have mul₈ : 8 ∣ q ^ 2 - 1 := by omega
  have hn := (Nat.prime_two.pow_dvd_iff_le_factorization (k := 3) hd).mp mul₈
  have h₄ := Nat.prime_two.pow_dvd_iff_le_factorization (k := 4) hd
  refine ⟨hn, ?_⟩
  rw [← h₁₆]
  change (16 ∣ q ^ 2 - 1 ↔ 4 ≤ (q ^ 2 - 1).factorization 2) at h₄
  omega

/-- Source: grp.linear.sylow-subgroups-of-sl2, part 4.
The centre has order two in odd characteristic. -/
theorem cardCentreOdd (h2 : (2 : F) ≠ 0) : Nat.card (Subgroup.center (SL₂ F)) = 2 := by
  have hn : (-1 : F) ≠ 1 := fun h => h2 (by linear_combination -h)
  have hprim : IsPrimitiveRoot (-1 : F) 2 :=
    IsPrimitiveRoot.iff_orderOf.2 (orderOf_eq_prime (by simp) hn)
  have e := Matrix.SpecialLinearGroup.center_equiv_rootsOfUnity' (R := F) (0 : Fin 2)
  have hcard := Nat.card_congr e.toEquiv
  rw [Fintype.card_fin, hprim.card_rootsOfUnity] at hcard
  exact hcard

/-- Source: grp.linear.sylow-subgroups-of-sl2, part 4.
Every Sylow 2-subgroup of the projective quotient is the image of one in SL₂.
Each image has half the order of its preimage Sylow subgroup. -/
theorem sylowTwoProjective [Finite F] (h2 : (2 : F) ≠ 0) :
    let Z := Subgroup.center (SL₂ F)
    let image := fun S : Sylow 2 (SL₂ F) => S.mapSurjective (QuotientGroup.mk'_surjective Z)
    Function.Surjective image ∧ ∀ S : Sylow 2 (SL₂ F), Nat.card (image S) * 2 = Nat.card S := by
  dsimp only
  refine ⟨Sylow.mapSurjective_surjective (QuotientGroup.mk'_surjective _) 2, ?_⟩
  intro S
  let Z := Subgroup.center (SL₂ F)
  have hcard := Subgroup.card_eq_card_quotient_mul_card_subgroup Z
  rw [cardCentreOdd h2] at hcard
  have hfac := congrArg (fun n : ℕ => n.factorization 2) hcard
  change (Nat.card (SL₂ F)).factorization 2 = (Nat.card ((SL₂ F) ⧸ Z) * 2).factorization 2 at hfac
  rw [Nat.factorization_mul Nat.card_pos.ne' (by decide), add_apply,
    Nat.prime_two.factorization_self] at hfac
  rw [Sylow.card_eq_multiplicity, Sylow.card_eq_multiplicity, hfac, pow_succ]

/-- Source: grp.linear.sylow-subgroups-of-sl2, part 4.
The projection to the quotient by the centre is injective on each odd Sylow
subgroup, sends it to a Sylow subgroup, and gives every Sylow subgroup there. -/
theorem oddSylowProjective [Finite F] (r : ℕ) [Fact r.Prime] (hr : r ≠ 2)
    (h2 : (2 : F) ≠ 0) :
    let Z := Subgroup.center (SL₂ F)
    let π := QuotientGroup.mk' Z
    let image := fun S : Sylow r (SL₂ F) => S.mapSurjective (QuotientGroup.mk'_surjective Z)
    Function.Surjective image ∧
      ∀ S : Sylow r (SL₂ F), ∃ e : S ≃* (image S), ∀ s : S, (e s).val = π s.val := by
  dsimp only
  constructor
  · exact Sylow.mapSurjective_surjective (QuotientGroup.mk'_surjective _) r
  · intro S
    let Z := Subgroup.center (SL₂ F)
    let f := (QuotientGroup.mk' Z).comp (S : Subgroup (SL₂ F)).subtype
    have hf : Function.Injective f := by
      apply (MonoidHom.ker_eq_bot_iff f).1
      apply le_antisymm ?_ bot_le
      intro s hs
      have hz : s.val ∈ Z := by
        rw [← QuotientGroup.ker_mk' Z, MonoidHom.mem_ker]
        exact hs
      apply Subgroup.mem_bot.mpr
      rcases (memCentreIff s.val).mp hz with he | he
      · exact Subtype.ext he
      · have ho : orderOf s = 2 := by
          rw [← orderOf_injective (S : Subgroup (SL₂ F)).subtype Subtype.val_injective s]
          exact (orderTwoOdd h2 s.val).2 he
        obtain ⟨k, hk⟩ := S.isPGroup.exists_orderOf_dvd_pow s
        rw [ho] at hk
        exact (hr (Nat.prime_eq_prime_of_dvd_pow Nat.prime_two Fact.out hk).symm).elim
    have hRange : f.range = (S : Subgroup (SL₂ F)).map (QuotientGroup.mk' Z) := by
      simp [f, MonoidHom.range_comp]
    refine ⟨(MonoidHom.ofInjective hf).trans (MulEquiv.subgroupCongr hRange), ?_⟩
    intro s
    rfl

end Arche.Lessons.Linear.SylowOfSL2
