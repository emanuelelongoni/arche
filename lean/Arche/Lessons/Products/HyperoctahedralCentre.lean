import Mathlib
import Arche.Lessons.Products.Hyperoctahedral

noncomputable section
namespace Arche.Lessons.Products.HyperoctahedralCentre
open Arche.Lessons.Products.Hyperoctahedral
open Matrix Equiv Function SemidirectProduct
variable {n : ℕ}

/-- Source: grp.products.hyperoctahedral-centre-and-rotations.proof-commute-with-sign-changes-and-permutations.
Finiteness from the order already calculated. -/
instance : Finite (B n) := Nat.finite_of_card_ne_zero (by rw [orderB]; positivity)

/-- Source: grp.products.hyperoctahedral-centre-and-rotations.proof-commute-with-sign-changes-and-permutations.
Matrix extensionality for group elements. -/
theorem matInj : Injective (mat (n := n)) := fun _ _ h => Subtype.ext h

/-- Source: grp.products.hyperoctahedral-centre-and-rotations.proof-commute-with-sign-changes-and-permutations.
index-two: orthogonality makes the determinant a sign. -/
theorem detSign (b : B n) : ∃ u : ℤˣ, signR u = (mat b).det := by
  have h := congrArg Matrix.det (orthogonal (mat b) b.property)
  rw [det_mul, det_transpose, det_one] at h
  rcases sq_eq_one_iff.mp (show (mat b).det ^ 2 = 1 by rw [sq, h]) with e | e
  · exact ⟨1, by simp [e, signR]⟩
  · exact ⟨-1, by simp [e, signR]⟩

/-- Source: grp.products.hyperoctahedral-centre-and-rotations.proof-commute-with-sign-changes-and-permutations.
index-two: restriction of determinant with codomain the two units. -/
def orientation (n : ℕ) : B n →* ℤˣ where
  toFun b := (detSign b).choose
  map_one' := signInj (by rw [(detSign _).choose_spec, matOne, det_one]; simp [signR])
  map_mul' a b := by
    apply signInj
    have mul (u v : ℤˣ) : signR (u*v) = signR u * signR v := by simp [signR]
    rw [(detSign _).choose_spec, matMul, det_mul, mul, (detSign a).choose_spec,
      (detSign b).choose_spec]

/-- Source: grp.products.hyperoctahedral-centre-and-rotations.proof-commute-with-sign-changes-and-permutations.
Determinant in real coordinates. -/
theorem orientation_eq (b : B n) : signR (orientation n b) = (mat b).det :=
  (detSign b).choose_spec

/-- Source: grp.products.hyperoctahedral-centre-and-rotations.proof-commute-with-sign-changes-and-permutations.
Rotation subgroup. -/
def Rot (n : ℕ) := (orientation n).ker

/-- Source: grp.products.hyperoctahedral-centre-and-rotations.proof-commute-with-sign-changes-and-permutations.
Membership in the rotation subgroup. -/
theorem rot_iff (b : B n) : b ∈ Rot n ↔ (mat b).det = 1 := by
  change orientation n b = 1 ↔ _
  rw [← signInj.eq_iff, orientation_eq]
  simp [signR]

/-- Source: grp.products.hyperoctahedral-centre-and-rotations.proof-commute-with-sign-changes-and-permutations.
The diagonal sign matrix attached to f. -/
theorem matBase (f : Fin n → ℤˣ) : mat (base n f) = diagS f := by
  change rep (inl f : Wreath n) = _
  simp [rep, P, permMatrix_one]

/-- Source: grp.products.hyperoctahedral-centre-and-rotations.proof-commute-with-sign-changes-and-permutations.
The single sign change E_j. -/
def changeAt (j : Fin n) : Fin n → ℤˣ := fun i => if i = j then -1 else 1

/-- Source: grp.products.hyperoctahedral-centre-and-rotations.proof-commute-with-sign-changes-and-permutations.
index-two: E₁ hits the negative sign. Apply the kernel index formula. -/
theorem indexTwo (n : ℕ) [NeZero n] :
    Surjective (orientation n) ∧ (Rot n).Normal ∧ (Rot n).index = 2 ∧
    Nat.card (Rot n) = 2^(n-1) * n.factorial := by
  have sur : Surjective (orientation n) := by
    intro u
    rcases Int.units_eq_one_or u with rfl | rfl
    · exact ⟨1, map_one _⟩
    · refine ⟨base n (changeAt 0), signInj ?_⟩
      rw [orientation_eq, matBase, diagS, det_diagonal]
      rw [Finset.prod_eq_single (0 : Fin n)]
      · simp [changeAt]
      · intro i _ hi
        simp [changeAt, hi, signR]
      · simp
  have idx : (Rot n).index = 2 := by
    rw [Rot, Subgroup.index_ker, MonoidHom.range_eq_top.mpr sur,
      Nat.card_congr (Subgroup.topEquiv.toEquiv), Nat.card_eq_fintype_card,
      Fintype.card_units_int]
  refine ⟨sur, by unfold Rot; infer_instance, idx, ?_⟩
  have h := (Rot n).card_mul_index
  rw [idx, orderB] at h
  apply Nat.eq_of_mul_eq_mul_right (show 0 < 2 by decide)
  rw [h, show 2^n = 2^(n-1)*2 by
    rw [← pow_succ, Nat.sub_add_cancel (NeZero.one_le : 1 ≤ n)]]
  ring

/-- Source: grp.products.hyperoctahedral-centre-and-rotations.proof-commute-with-sign-changes-and-permutations.
Scalar signs in B. -/
def scalar (n : ℕ) : ℤˣ →* B n where
  toFun u := base n (fun _ => u)
  map_one' := map_one (base n)
  map_mul' _ _ := map_mul (base n) _ _

/-- Source: grp.products.hyperoctahedral-centre-and-rotations.proof-commute-with-sign-changes-and-permutations.
The negative scalar is -I. -/
theorem negative (n : ℕ) : mat (scalar n (-1)) = -1 := by
  change mat (base n _) = _
  rw [matBase, diagS]
  ext i j
  by_cases e : i = j <;> simp [e, signR]

/-- Source: grp.products.hyperoctahedral-centre-and-rotations.proof-commute-with-sign-changes-and-permutations.
Distinct scalars in positive degree. -/
theorem scalarInj (n : ℕ) [NeZero n] : Injective (scalar n) :=
  fun _ _ h => congrFun ((wreathIsomorphism n).1 h) 0

/-- Source: grp.products.hyperoctahedral-centre-and-rotations.proof-commute-with-sign-changes-and-permutations.
centre: both scalar signs commute with every matrix. -/
theorem scalarCentral (u : ℤˣ) : scalar n u ∈ Subgroup.center (B n) := by
  rw [Subgroup.mem_center_iff]
  intro b
  rcases Int.units_eq_one_or u with rfl | rfl
  · simp
  · apply matInj
    rw [matMul, matMul, negative]
    simp

/-- Source: grp.products.hyperoctahedral-centre-and-rotations.proof-commute-with-sign-changes-and-permutations.
centre: commute with E_j, cancel the diagonal, then use each swap. -/
theorem centre (n : ℕ) [NeZero n] : Subgroup.center (B n) = (scalar n).range := by
  ext z
  constructor
  · obtain ⟨a, rfl⟩ := (psi n).surjective z
    intro hz
    have comm (b : Wreath n) : b * a = a * b := by
      apply (psi n).injective
      rw [map_mul, map_mul]
      exact Subgroup.mem_center_iff.mp hz _
    have hp : a.right = 1 := by
      apply Equiv.ext
      intro j
      have e := congrArg (fun w : Wreath n => w.left (a.right j)) (comm (inl (changeAt j)))
      change changeAt j (a.right j) * a.left (a.right j) =
        a.left (a.right j) * changeAt j (a.right.symm (a.right j)) at e
      rw [mul_comm, a.right.symm_apply_apply, mul_right_inj] at e
      by_contra h
      change a.right j ≠ j at h
      norm_num [changeAt, h] at e
    have hd (i j : Fin n) : a.left j = a.left i := by
      have e := congrArg (fun w : Wreath n => w.left i) (comm (inr (Equiv.swap i j)))
      change 1 * a.left ((Equiv.swap i j).symm i) = a.left i * 1 at e
      simpa using e
    refine ⟨a.left 0, ?_⟩
    change psi n (inl _) = psi n a
    apply congrArg (psi n)
    exact SemidirectProduct.ext (funext fun i => hd i 0) hp.symm
  · rintro ⟨u, rfl⟩
    exact scalarCentral u


/-- Source: grp.products.hyperoctahedral-centre-and-rotations.proof-commute-with-sign-changes-and-permutations.
centre: count the two central elements. -/
theorem centreOrder (n : ℕ) [NeZero n] : Nat.card (Subgroup.center (B n)) = 2 := by
  rw [centre, ← Nat.card_congr (MonoidHom.ofInjective (scalarInj n)).toEquiv,
    Nat.card_eq_fintype_card, Fintype.card_units_int]

/-- Source: grp.products.hyperoctahedral-centre-and-rotations.proof-commute-with-sign-changes-and-permutations.
odd-splits: multiplication of commuting factors. -/
def assemble (n : ℕ) : Rot n × ℤˣ →* B n where
  toFun x := x.1.val * scalar n x.2
  map_one' := by simp
  map_mul' x y := by
    change x.1.val * y.1.val * scalar n (x.2*y.2) = _ * (_ * _)
    rw [map_mul, mul_assoc, ← mul_assoc y.1.val, Subgroup.mem_center_iff.mp
      (scalarCentral x.2) y.1.val, mul_assoc, mul_assoc]

open scoped Pointwise

/-- Source: grp.products.hyperoctahedral-centre-and-rotations.proof-commute-with-sign-changes-and-permutations.
odd-splits: the negative scalar represents the second determinant coset. -/
theorem oddSplits (n : ℕ) [NeZero n] (hn : Odd n) :
    scalar n (-1) ∉ Rot n ∧ (Rot n).IsComplement' (Subgroup.center (B n)) ∧
    Nonempty (B n ≃* Rot n × ℤˣ) := by
  have neg : orientation n (scalar n (-1)) = -1 := by
    apply signInj
    rw [orientation_eq, negative, det_neg, Fintype.card_fin, hn.neg_one_pow]
    simp [signR]
  have out : scalar n (-1) ∉ Rot n := by
    change orientation n _ ≠ 1
    rw [neg]
    decide
  have dis : Disjoint (Rot n) (Subgroup.center (B n)) := by
    rw [centre, Subgroup.disjoint_def]
    rintro _ hr ⟨u, rfl⟩
    rcases Int.units_eq_one_or u with rfl | rfl
    · exact map_one _
    · exact (out hr).elim
  have sur : Surjective (assemble n) := by
    intro g
    rcases Int.units_eq_one_or (orientation n g) with h | h
    · exact ⟨(⟨g, h⟩, 1), by change g * scalar n 1 = g; simp⟩
    · have hrot : g * (scalar n (-1))⁻¹ ∈ Rot n := by
        change orientation n _ = 1
        rw [map_mul, map_inv, h, neg, mul_inv_cancel]
      exact ⟨(⟨_, hrot⟩, -1), inv_mul_cancel_right _ _⟩
  have cover : (Rot n : Set (B n)) * (Subgroup.center (B n) : Set (B n)) = Set.univ := by
    apply Set.eq_univ_of_forall
    intro g
    obtain ⟨⟨r,u⟩, rfl⟩ := sur g
    exact ⟨_, r.property, _, scalarCentral u, rfl⟩
  refine ⟨out, Subgroup.isComplement'_of_disjoint_and_mul_eq_univ dis cover,
    ⟨(MulEquiv.ofBijective (assemble n) ((Nat.bijective_iff_surjective_and_card _).mpr
      ⟨sur, ?_⟩)).symm⟩⟩
  rw [Nat.card_prod, Nat.card_eq_fintype_card (α := ℤˣ), Fintype.card_units_int,
    ← (indexTwo n).2.2.1, Subgroup.card_mul_index]

/-- Source: grp.products.hyperoctahedral-centre-and-rotations.proof-commute-with-sign-changes-and-permutations.
even-does-not-split: the four pairs of central signs give a cardinal obstruction. -/
theorem evenDoesNotSplit (n : ℕ) [NeZero n] (hn : Even n) :
    scalar n (-1) ∈ Rot n ∧ 4 ≤ Nat.card (Subgroup.center (Rot n × ℤˣ)) ∧
    ¬ Nonempty (B n ≃* Rot n × ℤˣ) := by
  have inside (u : ℤˣ) : scalar n u ∈ Rot n := by
    rcases Int.units_eq_one_or u with rfl | rfl
    · rw [map_one]; exact (Rot n).one_mem
    · rw [rot_iff, negative, det_neg, Fintype.card_fin, hn.neg_one_pow, det_one, one_mul]
  let four : ℤˣ × ℤˣ → Subgroup.center (Rot n × ℤˣ) := fun x =>
    ⟨(⟨_, inside x.1⟩, x.2), Subgroup.mem_center_iff.mpr fun y =>
      Prod.ext (Subtype.ext (Subgroup.mem_center_iff.mp (scalarCentral x.1) y.1.val))
        (mul_comm y.2 x.2)⟩
  have inj : Injective four := by
    intro x y he
    exact Prod.ext (scalarInj n (congrArg (fun z => z.val.1.val) he))
      (congrArg (fun z => z.val.2) he)
  have size := Nat.card_le_card_of_injective four inj
  rw [Nat.card_prod, Nat.card_eq_fintype_card, Fintype.card_units_int] at size
  refine ⟨inside _, size, ?_⟩
  rintro ⟨e⟩
  rw [← Nat.card_congr (Subgroup.centerCongr e).toEquiv, centreOrder] at size
  norm_num at size


/-- Source: grp.products.hyperoctahedral-centre-and-rotations.proof-commute-with-sign-changes-and-permutations.
degree-two: quarter turn. -/
def r : B 2 := psi 2 ⟨![-1,1], Equiv.swap 0 1⟩

/-- Source: grp.products.hyperoctahedral-centre-and-rotations.proof-commute-with-sign-changes-and-permutations.
degree-two: reflection. -/
def s : B 2 := base 2 ![1,-1]

/-- Source: grp.products.hyperoctahedral-centre-and-rotations.proof-commute-with-sign-changes-and-permutations.
degree-two: evaluate the two matrices. -/
theorem generators : mat r = !![0,-1;1,0] ∧ mat s = !![1,0;0,-1] := by
  constructor
  · change rep (⟨![-1,1], Equiv.swap 0 1⟩ : Wreath 2) = _
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [entry, signR, Equiv.swap_apply_def]
  · rw [s, matBase, diagS]
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [signR]

/-- Source: grp.products.hyperoctahedral-centre-and-rotations.proof-commute-with-sign-changes-and-permutations.
degree-two: compute squares, conjugation and determinants. -/
theorem relations : r^2 = scalar 2 (-1) ∧ r^4 = 1 ∧ s^2 = 1 ∧
    s*r*s⁻¹ = r⁻¹ ∧ orderOf r = 4 ∧ r ∈ Rot 2 ∧ s ∉ Rot 2 := by
  have r2 : r^2 = scalar 2 (-1) := by
    apply matInj
    rw [sq, matMul, negative, generators.1]
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [Matrix.mul_apply, Fin.sum_univ_two]
  have r4 : r^4 = 1 := by
    rw [show 4 = 2*2 by decide, pow_mul, r2, ← map_pow, neg_sq, one_pow, map_one]
  have s2 : s^2 = 1 := by
    apply matInj
    rw [sq, matMul, generators.2, matOne]
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [Matrix.mul_apply, Fin.sum_univ_two]
  have conj : s*r*s⁻¹ = r⁻¹ := by
    have si : s⁻¹ = s := inv_eq_of_mul_eq_one_right (by rw [← sq, s2])
    rw [si, ← mul_eq_one_iff_eq_inv]
    apply matInj
    simp only [matMul, generators.1, generators.2, matOne]
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [Matrix.mul_apply, Fin.sum_univ_two]
  refine ⟨r2, r4, s2, conj, ?_, ?_, ?_⟩
  · apply orderOf_eq_prime_pow (p := 2) (n := 1) _ r4
    rw [pow_one, r2, ← map_one (scalar 2), (scalarInj 2).eq_iff]
    decide
  · rw [rot_iff, generators.1, det_fin_two]; norm_num
  · rw [rot_iff, generators.2, det_fin_two]; norm_num

/-- Source: grp.products.hyperoctahedral-centre-and-rotations.proof-commute-with-sign-changes-and-permutations.
degree-two: powers indexed modulo four. -/
def turn (i : ZMod 4) := r ^ i.val

/-- Source: grp.products.hyperoctahedral-centre-and-rotations.proof-commute-with-sign-changes-and-permutations.
degree-two: addition of exponents uses r⁴ = 1. -/
theorem turnAdd (i j : ZMod 4) : turn (i+j) = turn i * turn j := by
  unfold turn
  rw [ZMod.val_add, ← pow_add]
  simpa only [relations.2.2.2.2.1] using pow_mod_orderOf r (i.val+j.val)

/-- Source: grp.products.hyperoctahedral-centre-and-rotations.proof-commute-with-sign-changes-and-permutations.
degree-two: move the reflection past the powers using the relation. -/
theorem turnSlide (i : ZMod 4) : turn i * s = s * turn (-i) := by
  have conj : s * turn i * s⁻¹ = (turn i)⁻¹ := by
    rw [turn, ← conj_pow, relations.2.2.2.1, inv_pow]
  have neg : turn (-i) = (turn i)⁻¹ := by
    rw [← mul_eq_one_iff_eq_inv, ← turnAdd, neg_add_cancel]
    simp [turn]
  have si : s⁻¹ = s := inv_eq_of_mul_eq_one_right (by rw [← sq, relations.2.2.1])
  rw [neg, ← conj, si, ← mul_assoc, ← mul_assoc, ← sq, relations.2.2.1, one_mul]

/-- Source: grp.products.hyperoctahedral-centre-and-rotations.proof-commute-with-sign-changes-and-permutations.
degree-two: Mathlib writes reflections s r^i. The slide rule converts to r^k s. -/
def squareHom : DihedralGroup 4 →* B 2 where
  toFun
    | .r i => turn i
    | .sr i => s * turn i
  map_one' := by rw [DihedralGroup.one_def]; simp [turn]
  map_mul' x y := by
    cases x <;> cases y <;> simp only [DihedralGroup.r_mul_r, DihedralGroup.sr_mul_r,
      DihedralGroup.r_mul_sr, DihedralGroup.sr_mul_sr]
    · exact turnAdd _ _
    · rw [sub_eq_add_neg, add_comm, turnAdd, ← mul_assoc, ← turnSlide, mul_assoc]
    · rw [turnAdd, mul_assoc]
    · rw [sub_eq_add_neg, add_comm, turnAdd, mul_assoc, ← mul_assoc (turn _), turnSlide,
        mul_assoc s, ← mul_assoc s s, ← sq, relations.2.2.1, one_mul]

/-- Source: grp.products.hyperoctahedral-centre-and-rotations.proof-commute-with-sign-changes-and-permutations.
degree-two: the four powers and their other coset exhaust the eight matrices. -/
theorem degreeTwo : Nat.card (B 2) = 8 ∧ Bijective squareHom ∧
    Nonempty (B 2 ≃* DihedralGroup 4) ∧ (∀ b : B 2, ∃ i : ZMod 4,
      b = turn i ∨ b = turn i * s) ∧ Rot 2 = Subgroup.zpowers r ∧
    Nat.card (Rot 2) = 4 := by
  have card : Nat.card (B 2) = 8 := by rw [orderB]; decide
  have src : Nat.card (Rot 2) = 4 := by rw [(indexTwo 2).2.2.2]; decide
  have hr := relations.2.2.2.2.2.1
  have hs := relations.2.2.2.2.2.2
  have ord := relations.2.2.2.2.1
  have bij : Bijective squareHom := by
    refine (Nat.bijective_iff_injective_and_card _).mpr ⟨?_, by rw [card, DihedralGroup.nat_card]⟩
    rw [injective_iff_map_eq_one]
    rintro (i | i) h
    · change r ^ i.val = 1 at h
      have hv := orderOf_dvd_of_pow_eq_one h
      rw [ord] at hv
      have hi : i.val = 0 := Nat.eq_zero_of_dvd_of_lt hv (ZMod.val_lt i)
      rw [(ZMod.val_eq_zero i).mp hi, DihedralGroup.r_zero]
    · change s * r ^ i.val = 1 at h
      exact (hs ((mul_eq_one_iff_eq_inv.mp h).symm ▸
        (Rot 2).inv_mem ((Rot 2).pow_mem hr i.val) : s ∈ Rot 2)).elim
  refine ⟨card, bij, ⟨(MulEquiv.ofBijective squareHom bij).symm⟩, ?_, ?_, src⟩
  · intro b
    obtain ⟨i | i, rfl⟩ := bij.2 b
    · exact ⟨i, Or.inl rfl⟩
    · exact ⟨-i, Or.inr (by rw [turnSlide, neg_neg]; rfl)⟩
  · symm
    exact Subgroup.eq_of_le_of_card_ge (Subgroup.zpowers_le.mpr hr)
      (by rw [Nat.card_zpowers, ord, src])


/-- Source: grp.products.hyperoctahedral-centre-and-rotations.proof-commute-with-sign-changes-and-permutations.
degree-three: label a long diagonal by the two relative signs x₀x₁, x₀x₂. -/
def label (x : Fin 3 → ℤˣ) : ℤˣ × ℤˣ := (x 0 * x 1, x 0 * x 2)

/-- Source: grp.products.hyperoctahedral-centre-and-rotations.proof-commute-with-sign-changes-and-permutations.
degree-three: endpoint with first sign positive. -/
def endpoint (d : ℤˣ × ℤˣ) : Fin 3 → ℤˣ := ![1, d.1, d.2]

/-- Source: grp.products.hyperoctahedral-centre-and-rotations.proof-commute-with-sign-changes-and-permutations.
degree-three: relative signs forget precisely the common sign. -/
theorem line (x : Fin 3 → ℤˣ) (i : Fin 3) : endpoint (label x) i = x 0 * x i := by
  fin_cases i <;> simp [endpoint, label, Int.units_mul_self]

/-- Source: grp.products.hyperoctahedral-centre-and-rotations.proof-commute-with-sign-changes-and-permutations.
degree-three: signed coordinate action on vertices. -/
def move (a : Wreath 3) (x : Fin 3 → ℤˣ) (i : Fin 3) :=
  a.left i * x (a.right.symm i)

/-- Source: grp.products.hyperoctahedral-centre-and-rotations.proof-commute-with-sign-changes-and-permutations.
degree-three: this is the action of the actual real matrix. -/
theorem moveReal (a : Wreath 3) (x : Fin 3 → ℤˣ) :
    mat (psi 3 a) *ᵥ (signR ∘ x) = signR ∘ move a x := by
  funext i
  change (rep a *ᵥ _) i = _
  rw [act]
  simp [move, signR]

/-- Source: grp.products.hyperoctahedral-centre-and-rotations.proof-commute-with-sign-changes-and-permutations.
degree-three: action on opposite pairs. -/
def onLines (a : Wreath 3) (d : ℤˣ × ℤˣ) := label (move a (endpoint d))

/-- Source: grp.products.hyperoctahedral-centre-and-rotations.proof-commute-with-sign-changes-and-permutations.
degree-three: changing both endpoints by a common sign does not change the line. -/
theorem onLabel (a : Wreath 3) (x : Fin 3 → ℤˣ) :
    onLines a (label x) = label (move a x) := by
  have e (i : Fin 3) : move a (endpoint (label x)) i = x 0 * move a x i := by
    rw [move, line, move]
    ac_rfl
  unfold onLines
  unfold label at e
  simp only [label, e, mul_mul_mul_comm (x 0) _ (x 0), Int.units_mul_self, one_mul]

/-- Source: grp.products.hyperoctahedral-centre-and-rotations.proof-commute-with-sign-changes-and-permutations.
degree-three: compatibility with composition. -/
theorem onMul (a b : Wreath 3) (d : ℤˣ × ℤˣ) :
    onLines (a*b) d = onLines a (onLines b d) := by
  change _ = onLines a (label _)
  rw [onLabel]
  apply congrArg label
  funext i
  exact mul_assoc _ _ _

/-- Source: grp.products.hyperoctahedral-centre-and-rotations.proof-commute-with-sign-changes-and-permutations.
degree-three: the identity fixes each line. -/
theorem onOne (d : ℤˣ × ℤˣ) : onLines 1 d = d := by
  change label (fun i => (1 : ℤˣ) * endpoint d i) = d
  simp [label, endpoint]

/-- Source: grp.products.hyperoctahedral-centre-and-rotations.proof-commute-with-sign-changes-and-permutations.
degree-three: the permutation representation. -/
def diagonalAction : Wreath 3 →* Perm (ℤˣ × ℤˣ) where
  toFun a := {
    toFun := onLines a
    invFun := onLines a⁻¹
    left_inv := fun d => by rw [← onMul, inv_mul_cancel, onOne]
    right_inv := fun d => by rw [← onMul, mul_inv_cancel, onOne] }
  map_one' := Equiv.ext onOne
  map_mul' a b := Equiv.ext (onMul a b)

/-- Source: grp.products.hyperoctahedral-centre-and-rotations.proof-commute-with-sign-changes-and-permutations.
degree-three: fixing every diagonal forces a scalar.
The all-positive line gives constant row signs. Multiplying the three
coordinates then determines the common sign on every other line. -/
theorem fixesLines (a : Wreath 3) (h : diagonalAction a = 1) :
    ∃ c : ℤˣ, scalar 3 c = psi 3 a := by
  have same (x : Fin 3 → ℤˣ) : label (move a x) = label x := by
    rw [← onLabel]
    exact DFunLike.congr_fun h (label x)
  have common (x : Fin 3 → ℤˣ) : ∃ c : ℤˣ, ∀ i, move a x i = c * x i := by
    refine ⟨move a x 0 * x 0, fun i => ?_⟩
    have e := line (move a x) i
    rw [same, line] at e
    rw [mul_assoc, e, ← mul_assoc, Int.units_mul_self, one_mul]
  obtain ⟨c, hc⟩ := common 1
  have const (i) : a.left i = c := by simpa [move] using hc i
  have fixes (x : Fin 3 → ℤˣ) (i) : x (a.right.symm i) = x i := by
    obtain ⟨d, hd⟩ := common x
    have eq (j) : c * x (a.right.symm j) = d * x j := by simpa [move, const] using hd j
    have prod := Finset.prod_congr (s₁ := Finset.univ) rfl (fun j _ => eq j)
    rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, Equiv.prod_comp a.right.symm x,
      mul_left_inj, Finset.prod_const, Finset.prod_const, Finset.card_univ,
      Fintype.card_fin] at prod
    have cd : c = d := by
      simpa only [pow_succ, pow_zero, one_mul, Int.units_mul_self] using prod
    exact mul_left_cancel (show c * _ = c * _ by simpa only [← cd] using eq i)
  have hp : a.right = 1 := by
    apply Equiv.ext
    intro i
    have e := fixes (changeAt i) (a.right i)
    rw [a.right.symm_apply_apply] at e
    by_contra ne
    change a.right i ≠ i at ne
    norm_num [changeAt, ne] at e
  exact ⟨c, congrArg (psi 3) (show (inl (fun _ => c) : Wreath 3) = a from
    SemidirectProduct.ext (funext fun i => (const i).symm) hp.symm)⟩


/-- Source: grp.products.hyperoctahedral-centre-and-rotations.proof-commute-with-sign-changes-and-permutations.
degree-three: restrict to rotations and number the four opposite pairs. -/
def rotationAction : Rot 3 →* Perm (Fin 4) :=
  let names : ℤˣ × ℤˣ ≃ Fin 4 := Fintype.equivOfCardEq (by simp [Fintype.card_units_int])
  names.permCongrHom.toMonoidHom.comp
    (diagonalAction.comp ((psi 3).symm.toMonoidHom.comp (Rot 3).subtype))

/-- Source: grp.products.hyperoctahedral-centre-and-rotations.proof-commute-with-sign-changes-and-permutations.
degree-three: rotations are orthogonal determinant-one cube symmetries.
The diagonal action is faithful since the negative scalar reverses orientation. -/
theorem degreeThree : Nat.card (B 3) = 48 ∧ Nat.card (Rot 3) = 24 ∧
    (∀ g : Mat 3, (∃ b : Rot 3, mat b.val = g) ↔
      gᵀ * g = 1 ∧ g.det = 1 ∧ g.mulVec '' Q 3 = Q 3) ∧
    Bijective rotationAction ∧ Nonempty (Rot 3 ≃* Perm (Fin 4)) ∧
    Nonempty (B 3 ≃* Perm (Fin 4) × ℤˣ) := by
  have card : Nat.card (Rot 3) = 24 := by rw [(indexTwo 3).2.2.2]; decide
  have odd := oddSplits 3 (by decide)
  refine ⟨by rw [orderB]; decide, card, ?_, ?_⟩
  · intro g
    constructor
    · rintro ⟨b, rfl⟩
      exact ⟨orthogonal _ b.val.property, (rot_iff _).mp b.property,
        (signedPermutationsPreserveTheCube _ b.val.property).1⟩
    · rintro ⟨_, hd, hq⟩
      let b : B 3 := ⟨g, verticesForceASignedPermutation g (cubeForcesVertices g hq).2⟩
      exact ⟨⟨b, (rot_iff b).mpr hd⟩, rfl⟩
  have bij : Bijective rotationAction := by
    refine (Nat.bijective_iff_injective_and_card _).mpr ⟨?_, ?_⟩
    · rw [injective_iff_map_eq_one]
      intro b hb
      let names : ℤˣ × ℤˣ ≃ Fin 4 := Fintype.equivOfCardEq (by simp [Fintype.card_units_int])
      have ker : diagonalAction ((psi 3).symm b.val) = 1 :=
        names.permCongrHom.injective (hb.trans (map_one names.permCongrHom).symm)
      obtain ⟨c, hc⟩ := fixesLines _ ker
      rw [MulEquiv.apply_symm_apply] at hc
      rcases Int.units_eq_one_or c with rfl | rfl
      · rw [map_one] at hc
        exact Subtype.ext hc.symm
      · exact (odd.1 (hc.symm ▸ b.property)).elim
    · rw [card, Nat.card_perm, Nat.card_fin]; decide
  let e := MulEquiv.ofBijective rotationAction bij
  exact ⟨bij, ⟨e⟩, ⟨odd.2.2.some.trans (e.prodCongr (MulEquiv.refl _))⟩⟩

/-- Source: grp.products.hyperoctahedral-centre-and-rotations.proof-commute-with-sign-changes-and-permutations.
All six conclusions, with the concrete square and cube actions. -/
def Claims (n : ℕ) : Prop :=
  (Surjective (orientation n) ∧ (Rot n).Normal ∧ (Rot n).index = 2 ∧
    Nat.card (Rot n) = 2^(n-1) * n.factorial) ∧
  Subgroup.center (B n) = (scalar n).range ∧
  (Subgroup.center (B n)).Normal ∧
  (Odd n → scalar n (-1) ∉ Rot n ∧ (Rot n).IsComplement' (Subgroup.center (B n)) ∧
    Nonempty (B n ≃* Rot n × ℤˣ)) ∧
  (Even n → scalar n (-1) ∈ Rot n ∧ 4 ≤ Nat.card (Subgroup.center (Rot n × ℤˣ)) ∧
    ¬ Nonempty (B n ≃* Rot n × ℤˣ)) ∧
  (r^2 = scalar 2 (-1) ∧ r^4 = 1 ∧ s^2 = 1 ∧ s*r*s⁻¹ = r⁻¹ ∧
    orderOf r = 4 ∧ r ∈ Rot 2 ∧ s ∉ Rot 2) ∧
  (Nat.card (B 2) = 8 ∧ Bijective squareHom ∧ Nonempty (B 2 ≃* DihedralGroup 4) ∧
    (∀ b : B 2, ∃ i : ZMod 4, b = turn i ∨ b = turn i * s) ∧
    Rot 2 = Subgroup.zpowers r ∧ Nat.card (Rot 2) = 4) ∧
  (Nat.card (B 3) = 48 ∧ Nat.card (Rot 3) = 24 ∧
    (∀ g : Mat 3, (∃ b : Rot 3, mat b.val = g) ↔
      gᵀ * g = 1 ∧ g.det = 1 ∧ g.mulVec '' Q 3 = Q 3) ∧
    Bijective rotationAction ∧ Nonempty (Rot 3 ≃* Perm (Fin 4)) ∧
    Nonempty (B 3 ≃* Perm (Fin 4) × ℤˣ))

/-- Source: grp.products.hyperoctahedral-centre-and-rotations.proof-commute-with-sign-changes-and-permutations.
Assemble the six named steps in order. -/
theorem commuteWithSignChangesAndPermutations (n : ℕ) [NeZero n] : Claims n :=
  ⟨indexTwo n, centre n, inferInstance, oddSplits n, evenDoesNotSplit n, relations, degreeTwo, degreeThree⟩

/-- Source: grp.products.hyperoctahedral-centre-and-rotations.
The degree-one remark by the order formula and the two distinct scalars. -/
theorem degreeOne : Surjective (scalar 1) ∧ Nat.card (Rot 1) = 1 := by
  refine ⟨((Nat.bijective_iff_injective_and_card _).mpr ⟨scalarInj 1, ?_⟩).2, ?_⟩
  · rw [Nat.card_eq_fintype_card, Fintype.card_units_int, orderB]; decide
  · rw [(indexTwo 1).2.2.2]; decide

/-- Source: grp.products.hyperoctahedral-centre-and-rotations. All numbered parts. -/
theorem centreAndRotations (n : ℕ) [NeZero n] :
    Claims n ∧ Surjective (scalar 1) ∧ Nat.card (Rot 1) = 1 ∧
    Nonempty (Wreath 2 ≃* DihedralGroup 4) ∧ Nonempty (Wreath 3 ≃* Perm (Fin 4) × ℤˣ) :=
  ⟨commuteWithSignChangesAndPermutations n, degreeOne.1, degreeOne.2,
    ⟨(psi 2).trans degreeTwo.2.2.1.some⟩, ⟨(psi 3).trans degreeThree.2.2.2.2.2.some⟩⟩

/-- Source: grp.products.false-hyperoctahedral-is-rotations-times-c2.witness.
The reflection does not commute with the quarter turn. The product is abelian. -/
theorem squareWitness : ¬ IsMulCommutative (B 2) ∧ IsCyclic (Rot 2) ∧
    Nat.card (Rot 2) = 4 ∧ IsMulCommutative (Rot 2 × ℤˣ) ∧
    ¬ Nonempty (B 2 ≃* Rot 2 × ℤˣ) ∧ Nonempty (B 1 ≃* Rot 1 × ℤˣ) ∧
    Nat.card (B 4) = 384 ∧ Nat.card (Rot 4 × ℤˣ) = 384 := by
  have noncomm : ¬ IsMulCommutative (B 2) := by
    intro h
    have e := relations.2.2.2.1
    rw [isMulCommutative_iff.mp h s r, mul_inv_cancel_right] at e
    have sqr : r^2 = 1 := by rw [sq]; exact mul_eq_one_iff_eq_inv.mpr e
    have bad := orderOf_dvd_of_pow_eq_one sqr
    rw [relations.2.2.2.2.1] at bad
    norm_num at bad
  have cyc : IsCyclic (Rot 2) := by
    rw [degreeTwo.2.2.2.2.1]
    exact Subgroup.isCyclic_zpowers _
  have ab : IsMulCommutative (Rot 2 × ℤˣ) := by
    let _ : CommGroup (Rot 2) := IsCyclic.commGroup
    exact isMulCommutative_iff.mpr fun a b => mul_comm a b
  refine ⟨noncomm, cyc, degreeTwo.2.2.2.2.2, ab, ?_, (oddSplits 1 (by decide)).2.2,
    by rw [orderB]; decide, ?_⟩
  · rintro ⟨e⟩
    exact noncomm (isMulCommutative_iff.mpr fun a b => e.injective (by
      rw [map_mul, map_mul, isMulCommutative_iff.mp ab]))
  · rw [Nat.card_prod, (indexTwo 4).2.2.2, Nat.card_eq_fintype_card, Fintype.card_units_int]
    decide

end Arche.Lessons.Products.HyperoctahedralCentre
