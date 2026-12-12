import Mathlib
import Arche.Lessons.Cosets.CentreAndCentralisers
import Arche.Lessons.Homomorphisms.Isomorphisms
import Arche.Lessons.Products.DirectProduct
import Arche.Lessons.Products.InternalDirectProduct

namespace Arche.Lessons.Linear.OrthogonalSplit

open Matrix

variable {n : ℕ}

local notation "Mat" => Matrix (Fin n) (Fin n) ℝ
local notation "Orth" => orthogonalGroup (Fin n) ℝ
local notation "Special" => specialOrthogonalGroup (Fin n) ℝ

/-- grp.linear.odd-orthogonal-groups-split. The single sign change. -/
private noncomputable def flipAt (i : Fin n) : Mat :=
  diagonal (fun k => if k = i then -1 else 1)

/-- grp.linear.odd-orthogonal-groups-split. Sign changes reverse orientation. -/
private theorem flip_spec (i : Fin n) : flipAt i ∈ Orth ∧ (flipAt i).det = -1 := by
  constructor
  · rw [mem_orthogonalGroup_iff, flipAt, diagonal_transpose, diagonal_mul_diagonal]
    apply Matrix.ext
    intro a b
    by_cases h : a = b
    · subst b
      by_cases e : a = i <;> simp [e]
    · simp [h]
  · simp [flipAt, det_diagonal]

/-- grp.linear.odd-orthogonal-groups-split. Quarter turns have determinant one. -/
private theorem turn_mem (i j : Fin n) (h : i ≠ j) :
    flipAt i * swap ℝ i j ∈ Special := by
  refine mem_specialOrthogonalGroup_iff.mpr ⟨(orthogonalGroup (Fin n) ℝ).mul_mem (flip_spec i).1 ?_, ?_⟩
  · rw [mem_orthogonalGroup_iff, transpose_swap, swap_mul_self]
  · rw [det_mul, (flip_spec i).2, Matrix.swap, det_permutation, Equiv.Perm.sign_swap h]
    simp

/-- grp.linear.odd-orthogonal-groups-split.proof-commute-with-sign-changes-and-quarter-turns. diagonal (a), coordinate k of column i. -/
private theorem singleFlip (Z : Mat) (i k : Fin n) (hki : k ≠ i)
    (comm : flipAt i * Z = Z * flipAt i) : Z k i = 0 := by
  have e := congrArg (fun B : Mat => B k i) comm
  simp [flipAt, diagonal_mul, mul_diagonal, hki] at e
  linarith

/-- grp.linear.odd-orthogonal-groups-split.proof-commute-with-sign-changes-and-quarter-turns. diagonal (b), flip i and a third coordinate j. -/
private theorem doubleFlip (hn : 3 ≤ n) (Z : Mat)
    (comm : ∀ i j : Fin n, i ≠ j → flipAt i * flipAt j * Z = Z * (flipAt i * flipAt j))
    (i k : Fin n) (hki : k ≠ i) : Z k i = 0 := by
  obtain ⟨j,hji,hjk⟩ := Fin.exists_ne_and_ne_of_two_lt i k hn
  have e := comm i j hji.symm
  rw [Matrix.mul_assoc, ← Matrix.mul_assoc Z] at e
  have f := congrArg (fun B : Mat => B k i) e
  simp [flipAt, diagonal_mul, mul_diagonal, hki, hji.symm, hjk.symm] at f
  linarith

/-- grp.linear.odd-orthogonal-groups-split.proof-commute-with-sign-changes-and-quarter-turns. scalar (c), the two multiples of e_j in column i. -/
private theorem quarterTurn (Z : Mat) (off : ∀ k i, k ≠ i → Z k i = 0)
    (i j : Fin n) (h : i ≠ j)
    (comm : flipAt i * swap ℝ i j * Z = Z * (flipAt i * swap ℝ i j)) :
    Z i i = Z j j := by
  have diag : Z = diagonal (fun k => Z k k) := by
    ext a b
    by_cases hab : a = b
    · subst b; simp
    · simp [off a b hab, hab]
  let R := flipAt i * swap ℝ i j
  have rij : R j i = 1 := by
    simp [R, flipAt, diagonal_mul, h.symm, Matrix.swap, Equiv.Perm.permMatrix,
      PEquiv.toMatrix_apply]
  have left : (R * Z) j i = Z i i := by
    conv => lhs; rw [diag, mul_diagonal, rij, one_mul]
  have right : (Z * R) j i = Z j j := by
    conv => lhs; rw [diag, diagonal_mul, rij, mul_one]
  exact left.symm.trans ((congrArg (fun B : Mat => B j i) comm).trans right)

/-- grp.linear.odd-orthogonal-groups-split.proof-commute-with-sign-changes-and-quarter-turns. scalar: the common diagonal entry squares to one. -/
private theorem scalar_sign (hn : 1 ≤ n) (A : Mat) (ha : A ∈ Orth)
    (off : ∀ i j, i ≠ j → A i j = 0)
    (turn : ∀ B ∈ Special, B * A = A * B) : A = 1 ∨ A = -1 := by
  let k : Fin n := ⟨0, hn⟩
  have diag (i : Fin n) : A i i = A k k := by
    by_cases h : i = k
    · rw [h]
    exact quarterTurn A off i k h (turn _ (turn_mem i k h))
  have eq : A = diagonal (fun _ => A k k) := by
    ext i j
    by_cases h : i = j
    · subst j
      simp [diag i]
    · simp [off i j h, h]
  have e := (mem_orthogonalGroup_iff _ _).mp ha
  rw [eq, diagonal_transpose, diagonal_mul_diagonal] at e
  have sq : A k k * A k k = 1 := by
    simpa using congrArg (fun B : Mat => B k k) e
  rcases mul_self_eq_one_iff.mp sq with h | h
  · left
    rw [eq, h, diagonal_one]
  · right
    rw [eq, h, ← diagonal_neg, diagonal_one]

/-- grp.linear.odd-orthogonal-groups-split, part 1. Step 1(a) compares entries. -/
theorem centerOrthogonal (hn : 1 ≤ n) (A : Orth) :
    A ∈ Subgroup.center Orth ↔ A.val = 1 ∨ A.val = -1 := by
  rw [Subgroup.mem_center_iff]
  constructor
  · intro h
    have comm (B : Mat) (hb : B ∈ Orth) : B * A.val = A.val * B :=
      congrArg Subtype.val (h ⟨B, hb⟩)
    refine scalar_sign hn _ A.property ?_ (fun B hb =>
      comm B (mem_specialOrthogonalGroup_iff.mp hb).1)
    exact fun k i hki => singleFlip _ i k hki (comm _ (flip_spec i).1)
  · intro h B
    apply Subtype.ext
    change B.val * A.val = A.val * B.val
    rcases h with h | h <;> simp [h]

/-- grp.linear.odd-orthogonal-groups-split. SO as a subgroup of O. -/
noncomputable def rotations (n : ℕ) : Subgroup (orthogonalGroup (Fin n) ℝ) :=
  (Matrix.detMonoidHom.comp (orthogonalGroup (Fin n) ℝ).subtype).ker

/-- grp.linear.odd-orthogonal-groups-split. Identify the kernel with Mathlib's SO. -/
theorem mem_rotations (A : Orth) : A ∈ rotations n ↔ A.val ∈ Special := by
  rw [mem_specialOrthogonalGroup_iff]
  exact ⟨fun h => ⟨A.property, h⟩, fun h => h.2⟩

/-- grp.linear.odd-orthogonal-groups-split. The negative identity in O. -/
noncomputable def minusId (n : ℕ) : orthogonalGroup (Fin n) ℝ :=
  ⟨-1, by rw [mem_orthogonalGroup_iff]; simp⟩

/-- grp.linear.odd-orthogonal-groups-split. The two central signs are distinct. -/
theorem minus_ne (hn : 1 ≤ n) : minusId n ≠ 1 := by
  intro h
  have e : (-1 : Mat) = 1 := congrArg Subtype.val h
  let i : Fin n := ⟨0, hn⟩
  have := congrArg (fun A : Mat => A i i) e
  norm_num at this

/-- grp.linear.odd-orthogonal-groups-split, part 3, even case. -/
theorem even_sign (he : Even n) : minusId n ∈ rotations n := by
  change (-1 : Mat).det = 1
  simp [det_neg, he.neg_one_pow]

/-- grp.linear.odd-orthogonal-groups-split, part 3. The second factor is
identified with the two signs by centerOrthogonal and minus_ne. -/
theorem odd_split (hn : 1 ≤ n) (ho : Odd n) :
    (rotations n).Normal ∧ (Subgroup.center Orth).Normal ∧
    rotations n ⊓ Subgroup.center Orth = ⊥ ∧
    ∀ A : Orth, ∃ B ∈ rotations n, ∃ C ∈ Subgroup.center Orth, A = B * C := by
  -- product: grp.linear.orthogonal-group and grp.cosets.centre
  refine ⟨by unfold rotations; infer_instance,
    (Cosets.CentreAndCentralisers.centrePropertiesByCommuting _ le_rfl).2.1, ?_, ?_⟩
  · apply eq_bot_iff.mpr
    intro A h
    have hd : A.val.det = 1 := h.1
    rcases (centerOrthogonal hn A).mp h.2 with e | e
    · exact Subgroup.mem_bot.mpr (Subtype.ext e)
    · rw [e, det_neg, Fintype.card_fin, ho.neg_one_pow, det_one] at hd
      norm_num at hd
  · intro A
    have e := congrArg det ((mem_orthogonalGroup_iff _ _).mp A.property)
    rw [det_mul, det_transpose, det_one] at e
    rcases mul_self_eq_one_iff.mp e with h | h
    · exact ⟨A, h, 1, (Subgroup.center _).one_mem, (mul_one A).symm⟩
    · refine ⟨A * minusId n, ?_, minusId n, (centerOrthogonal hn _).mpr (.inr rfl), ?_⟩
      · change (A.val * (-1 : Mat)).det = 1
        rw [det_mul, det_neg, Fintype.card_fin, ho.neg_one_pow, h, det_one]
        norm_num
      · apply Subtype.ext
        change A.val = A.val * (-1 : Mat) * (-1 : Mat)
        simp

/-- grp.linear.odd-orthogonal-groups-split, part 2. For n ≥ 3 use doubleFlip on each column. -/
theorem centerSpecial (hn : 1 ≤ n) (hne : n ≠ 2) (A : Special) :
    A ∈ Subgroup.center Special ↔ A.val = 1 ∨ A.val = -1 := by
  by_cases one : n = 1
  · subst n
    have d := (mem_specialOrthogonalGroup_iff.mp A.property).2
    rw [det_fin_one] at d
    have eq : A.val = 1 := by
      ext i j
      fin_cases i
      fin_cases j
      simpa using d
    have e : A = 1 := Subtype.ext eq
    exact iff_of_true (e.symm ▸ (Subgroup.center _).one_mem) (.inl eq)
  rw [Subgroup.mem_center_iff]
  constructor
  · intro h
    have comm (B : Mat) (hb : B ∈ Special) : B * A.val = A.val * B :=
      congrArg Subtype.val (h ⟨B, hb⟩)
    refine scalar_sign hn _ (mem_specialOrthogonalGroup_iff.mp A.property).1 ?_ comm
    intro k i hki
    refine doubleFlip (by omega) A.val ?_ i k hki
    intro u v _
    exact comm _ (mem_specialOrthogonalGroup_iff.mpr
      ⟨(orthogonalGroup (Fin n) ℝ).mul_mem (flip_spec u).1 (flip_spec v).1,
        by rw [det_mul, (flip_spec u).2, (flip_spec v).2]; norm_num⟩)
  · intro h B
    apply Subtype.ext
    change B.val * A.val = A.val * B.val
    rcases h with h | h <;> simp [h]

/-- grp.linear.odd-orthogonal-groups-split, part 2. Use the algebraic
description of plane rotations instead of angle addition.
quoted result: grp.linear.o2-rotations-and-reflections and grp.linear.rotation-reflection-rules. -/
theorem plane_comm (A B : specialOrthogonalGroup (Fin 2) ℝ) : A * B = B * A := by
  obtain ⟨a, b, _⟩ := mem_specialOrthogonalGroup_fin_two_iff.mp A.property
  obtain ⟨c, d, _⟩ := mem_specialOrthogonalGroup_fin_two_iff.mp B.property
  apply Subtype.ext
  change A.val * B.val = B.val * A.val
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two, a, b, c, d] <;> ring

/-- grp.linear.odd-orthogonal-groups-split, part 4. In every positive even
dimension two distinct nonidentity central elements in the product suffice.
This avoids a separate abelianness argument at 2 and works for any nontrivial
abelian second factor, in particular Multiplicative (ZMod 2). -/
theorem noIso (hn : 1 ≤ n) (he : Even n) {C : Type} [CommGroup C] [Nontrivial C] :
    IsEmpty (Orth ≃* (Special × C)) := by
  constructor
  intro e
  have unique (x : Special × C) (hx : x ≠ 1) (hc : ∀ y, y * x = x * y) :
      e.symm x = minusId n := by
    have hz : e.symm x ∈ Subgroup.center Orth := by
      rw [Subgroup.mem_center_iff]
      intro g
      apply e.injective
      simpa only [map_mul, MulEquiv.apply_symm_apply] using hc (e g)
    rcases (centerOrthogonal hn _).mp hz with h | h
    · have h1 : e.symm x = 1 := Subtype.ext h
      exact (hx (e.symm.injective (h1.trans (map_one e.symm).symm))).elim
    · exact Subtype.ext h
  let S : Special := ⟨(minusId n).val, (mem_rotations _).mp (even_sign he)⟩
  have hs : S ≠ 1 := fun h => minus_ne hn (Subtype.ext (congrArg (fun A : Special => A.val) h))
  obtain ⟨c, hc⟩ := exists_ne (1 : C)
  have a := unique (S, 1) (fun h => hs (congrArg Prod.fst h)) (by
    rintro ⟨B, b⟩
    apply Prod.ext
    · apply Subtype.ext
      change B.val * (-1 : Mat) = (-1 : Mat) * B.val
      simp
    · exact mul_comm b 1)
  have b := unique (1, c) (fun h => hc (congrArg Prod.snd h)) (by
    rintro ⟨B, b⟩
    exact Prod.ext ((mul_one B).trans (one_mul B).symm) (mul_comm b c))
  exact hs (congrArg Prod.fst (e.symm.injective (a.trans b.symm)))

/-- grp.linear.false-even-orthogonal-groups-split.witness. Both the intersection
and product conditions fail. The reflection in the first axis is missing. -/
theorem planeWitness :
    minusId 2 ≠ 1 ∧ minusId 2 ∈ rotations 2 ⊓ Subgroup.center (orthogonalGroup (Fin 2) ℝ) ∧
    ∃ R : orthogonalGroup (Fin 2) ℝ, R.val = flipAt 1 ∧
      ∀ B ∈ rotations 2, ∀ C ∈ Subgroup.center (orthogonalGroup (Fin 2) ℝ), R ≠ B * C := by
  have he : Even 2 := by decide
  refine ⟨minus_ne (by decide), ⟨even_sign he,
    (centerOrthogonal (by decide : 1 ≤ 2) _).mpr (.inr rfl)⟩,
    ⟨_, (flip_spec (1 : Fin 2)).1⟩, rfl, ?_⟩
  intro B hb C hc eq
  have hd : B.val.det = 1 := hb
  have e : flipAt (1 : Fin 2) = B.val * C.val := congrArg Subtype.val eq
  have f := (flip_spec (1 : Fin 2)).2
  rw [e, det_mul, hd] at f
  rcases (centerOrthogonal (by decide : 1 ≤ 2) C).mp hc with h | h <;>
    norm_num [h, det_neg] at f

/-- grp.linear.odd-orthogonal-groups-split. In odd dimension multiplication
is bijective, so the signed expression is unique. -/
noncomputable def oddEquiv (hn : 1 ≤ n) (ho : Odd n) :
    (Special × Subgroup.center Orth) ≃* Orth := by
  let incl : Special → Orth := fun S =>
    ⟨S.val, (mem_specialOrthogonalGroup_iff.mp S.property).1⟩
  let f : (Special × Subgroup.center Orth) →* Orth := {
    toFun := fun x => incl x.1 * x.2.val
    map_one' := one_mul _
    map_mul' := by
      rintro ⟨A, X⟩ ⟨B, Y⟩
      change incl A * incl B * (X.val * Y.val) = incl A * X.val * (incl B * Y.val)
      rw [← mul_assoc, mul_assoc (incl A) (incl B),
        (Subgroup.mem_center_iff.mp X.property (incl B)), mul_assoc, mul_assoc, mul_assoc] }
  obtain ⟨_, _, meet, cover⟩ := odd_split hn ho
  refine MulEquiv.ofBijective f ⟨f.ker_eq_bot_iff.mp ?_, ?_⟩
  · apply eq_bot_iff.mpr
    rintro ⟨A, X⟩ h
    change incl A * X.val = 1 at h
    have e : incl A = X.val⁻¹ := eq_inv_of_mul_eq_one_left h
    have ha : incl A ∈ rotations n ⊓ Subgroup.center Orth :=
      ⟨(mem_rotations _).mpr A.property, e.symm ▸ (Subgroup.center _).inv_mem X.property⟩
    rw [meet, Subgroup.mem_bot] at ha
    rw [ha, one_mul] at h
    exact Subgroup.mem_bot.mpr (Prod.ext
      (Subtype.ext (congrArg (fun B : Orth => B.val) ha)) (Subtype.ext h))
  · intro A
    obtain ⟨B, hb, C, hc, h⟩ := cover A
    exact ⟨(⟨B.val, (mem_rotations B).mp hb⟩, ⟨C, hc⟩), h.symm⟩

/-- grp.linear.odd-orthogonal-groups-split, part 4. Instead of counting
cosets, a normal subgroup disjoint from the kernel is central because
each commutator belongs to both subgroups. -/
theorem noComplement (hn : 1 ≤ n) (he : Even n) (K : Subgroup Orth)
    (hk : K.Normal) (meet : rotations n ⊓ K = ⊥) :
    ¬ ∀ A : Orth, ∃ B ∈ rotations n, ∃ C ∈ K, A = B * C := by
  intro cover
  let i : Fin n := ⟨0, hn⟩
  let R : Orth := ⟨flipAt i, (flip_spec i).1⟩
  obtain ⟨B, hb, C, hc, e⟩ := cover R
  have central : C ∈ Subgroup.center Orth := by
    rw [Subgroup.mem_center_iff]
    intro g
    have key : g * C * g⁻¹ * C⁻¹ ∈ rotations n ⊓ K := by
      refine ⟨?_, K.mul_mem (hk.conj_mem C hc g) (K.inv_mem hc)⟩
      let d : Orth →* ℝ := Matrix.detMonoidHom.comp (orthogonalGroup (Fin n) ℝ).subtype
      change d (g * C * g⁻¹ * C⁻¹) = 1
      simp only [map_mul]
      rw [mul_right_comm (d g), ← map_mul, mul_inv_cancel, map_one, one_mul,
        ← map_mul, mul_inv_cancel, map_one]
    rw [meet, Subgroup.mem_bot, mul_inv_eq_one, mul_inv_eq_iff_eq_mul] at key
    exact key
  have hr : R ∈ rotations n := by
    rw [e]
    apply (rotations n).mul_mem hb
    rcases (centerOrthogonal hn C).mp central with h | h
    · exact (show C = 1 from Subtype.ext h).symm ▸ (rotations n).one_mem
    · exact (show C = minusId n from Subtype.ext h).symm ▸ even_sign he
  have bad : (flipAt i).det = 1 := hr
  rw [(flip_spec i).2] at bad
  norm_num at bad

/-- grp.linear.odd-orthogonal-groups-split. Count the central signs. -/
theorem centerOrder (hn : 1 ≤ n) : Nat.card (Subgroup.center Orth) = 2 := by
  let z : Subgroup.center Orth := ⟨minusId n, (centerOrthogonal hn _).mpr (.inr rfl)⟩
  apply (Nat.card_eq_two_iff' (1 : Subgroup.center Orth)).mpr
  refine ⟨z, fun h => minus_ne hn (congrArg (fun x : Subgroup.center Orth => x.val) h), ?_⟩
  intro x hx
  rcases (centerOrthogonal hn _).mp x.property with h | h
  · exact (hx (Subtype.ext (Subtype.ext h))).elim
  · exact Subtype.ext (Subtype.ext h)

/-- grp.linear.odd-orthogonal-groups-split. All four parts, with the
order-two centre as the odd-dimensional external factor. -/
theorem orthogonalSplit (hn : 1 ≤ n) :
    (∀ A : Orth, A ∈ Subgroup.center Orth ↔ A.val = 1 ∨ A.val = -1) ∧
    Nat.card (Subgroup.center Orth) = 2 ∧
    (n ≠ 2 → ∀ A : Special, A ∈ Subgroup.center Special ↔ A.val = 1 ∨ A.val = -1) ∧
    (∀ A B : specialOrthogonalGroup (Fin 2) ℝ, A * B = B * A) ∧
    (Odd n → (rotations n).Normal ∧ (Subgroup.center Orth).Normal ∧
      rotations n ⊓ Subgroup.center Orth = ⊥ ∧
      (∀ A : Orth, ∃ B ∈ rotations n, ∃ C ∈ Subgroup.center Orth, A = B * C) ∧
      Nonempty ((Special × Subgroup.center Orth) ≃* Orth)) ∧
    (Even n → minusId n ∈ rotations n ∧
      IsEmpty (Orth ≃* (Special × Multiplicative (ZMod 2))) ∧
      ∀ K : Subgroup Orth, K.Normal → rotations n ⊓ K = ⊥ →
        ¬ ∀ A : Orth, ∃ B ∈ rotations n, ∃ C ∈ K, A = B * C) := by
  refine ⟨centerOrthogonal hn, centerOrder hn, centerSpecial hn, plane_comm, ?_,
    fun he => ⟨even_sign he, noIso hn he, noComplement hn he⟩⟩
  intro ho
  obtain ⟨a, b, c, d⟩ := odd_split hn ho
  exact ⟨a, b, c, d, ⟨oddEquiv hn ho⟩⟩

/-- grp.linear.false-even-orthogonal-groups-split.witness. The reflection
and quarter turn do not commute, by entry comparison instead of angle rules.
quoted result: grp.linear.rotation-reflection-rules. -/
theorem plane_noncommuting :
    ∃ R T : orthogonalGroup (Fin 2) ℝ, R.val = flipAt 1 ∧
      T.val = flipAt 0 * swap ℝ 0 1 ∧ R * T ≠ T * R := by
  let D := flipAt (1 : Fin 2)
  let Q := flipAt (0 : Fin 2) * swap ℝ 0 1
  refine ⟨⟨D, (flip_spec _).1⟩,
    ⟨Q, (mem_specialOrthogonalGroup_iff.mp (turn_mem 0 1 (by decide))).1⟩, rfl, rfl, ?_⟩
  intro h
  have e : D * Q = Q * D := congrArg Subtype.val h
  have f := congrArg (fun A : Matrix (Fin 2) (Fin 2) ℝ => A 1 0) e
  norm_num [D, Q, flipAt, diagonal_mul, mul_diagonal, Matrix.swap,
    Equiv.Perm.permMatrix, PEquiv.toMatrix_apply] at f

open scoped Pointwise
open Homomorphisms.Isomorphisms

/-- grp.linear.odd-orthogonal-groups-split.proof-commute-with-sign-changes-and-quarter-turns. quoted result: grp.linear.orthogonal-group.
The two determinant values give the two cosets, witnessed by a single flip. -/
private theorem rotationsIndex (hn : 1 ≤ n) : (rotations n).index = 2 := by
  let i : Fin n := ⟨0,hn⟩
  let R : Orth := ⟨flipAt i, (flip_spec i).1⟩
  refine Subgroup.index_eq_two_iff_exists_notMem_and.mpr ⟨R,?_,?_⟩
  · change (flipAt i).det ≠ 1
    rw [(flip_spec i).2]
    norm_num
  · intro A
    have e := congrArg det ((mem_orthogonalGroup_iff _ _).mp A.property)
    rw [det_mul, det_transpose, det_one] at e
    rcases mul_self_eq_one_iff.mp e with h | h
    · exact .inr h
    · left
      change (A.val * flipAt i).det = 1
      rw [det_mul, h, (flip_spec i).2]
      norm_num

/-- grp.linear.odd-orthogonal-groups-split.proof-commute-with-sign-changes-and-quarter-turns. product and no-isomorphism use the multiplication
isomorphism of grp.products.internal-direct-product, identifying SO with the kernel. -/
private noncomputable def factorIso (K : Subgroup Orth) [K.Normal]
    (meet : rotations n ⊓ K = ⊥)
    (cover : ∀ A : Orth, ∃ B ∈ rotations n, ∃ C ∈ K, A = B * C) :
    (Special × K) ≃* Orth := by
  have : (rotations n).Normal := by unfold rotations; infer_instance
  let e : Special ≃* rotations n := {
    toFun := fun A => ⟨⟨A.val,(mem_specialOrthogonalGroup_iff.mp A.property).1⟩,
      (mem_rotations _).mpr A.property⟩
    invFun := fun A => ⟨A.val.val,(mem_rotations _).mp A.property⟩
    left_inv := fun _ => rfl
    right_inv := fun _ => rfl
    map_mul' := fun _ _ => rfl }
  have full : (rotations n : Set Orth) * (K : Set Orth) = Set.univ := by
    apply Set.eq_univ_of_forall
    intro A
    obtain ⟨B,hb,C,hc,eq⟩ := cover A
    exact ⟨B,hb,C,hc,eq.symm⟩
  exact (e.prodCongr (MulEquiv.refl K)).trans
    (Products.InternalDirectProduct.internalIsoByMultiplication _ _ meet full)

local notation "Two" => Multiplicative (ZMod 2)

/-- grp.linear.odd-orthogonal-groups-split.proof-commute-with-sign-changes-and-quarter-turns. no-isomorphism: compare commutativity at two and centre orders above two. -/
private theorem distinguish (hn : 1 ≤ n) (he : Even n) :
    IsEmpty (Orth ≃* (Special × Two)) := by
  constructor
  intro e
  -- grp.homs.isomorphism-invariants: transportCommutative and transportCentre
  by_cases h : n = 2
  · subst n
    obtain ⟨R,T,_,_,ne⟩ := plane_noncommuting
    exact ne ((transportCommutative e).mpr
      (fun a b => Prod.ext (plane_comm a.1 b.1) (mul_comm a.2 b.2)) R T)
  have so : Nat.card (Subgroup.center Special) = 2 := by
    let S : Special := ⟨(minusId n).val,(mem_rotations _).mp (even_sign he)⟩
    let z : Subgroup.center Special := ⟨S,(centerSpecial hn h S).mpr (.inr rfl)⟩
    apply (Nat.card_eq_two_iff' (1 : Subgroup.center Special)).mpr
    refine ⟨z,?_,?_⟩
    · intro eq
      exact minus_ne hn (Subtype.ext (congrArg (fun x : Subgroup.center Special => x.val.val) eq))
    · intro x hx
      rcases (centerSpecial hn h _).mp x.property with eq | eq
      · exact (hx (Subtype.ext (Subtype.ext eq))).elim
      · exact Subtype.ext (Subtype.ext eq)
  -- grp.products.centre-of-product
  have four : Nat.card (Subgroup.center (Special × Two)) = 4 := by
    rw [Products.DirectProduct.centreByTestingTheFactors,
      Nat.card_congr (Subgroup.prodEquiv _ _).toEquiv, Nat.card_prod, so,
      Subgroup.center_eq_top, Subgroup.card_top, show Nat.card Two = 2 by simp]
  have same := Nat.card_congr (transportSubgroupEquiv e (Subgroup.center Orth))
  rw [transportCentre, four, centerOrder hn] at same
  contradiction

/-- grp.linear.odd-orthogonal-groups-split.proof-commute-with-sign-changes-and-quarter-turns. no-isomorphism: representatives k correspond bijectively
to right cosets SO(n)k, forcing K to have order two. -/
private theorem excludeFactor (hn : 1 ≤ n) (he : Even n) (K : Subgroup Orth)
    (hk : K.Normal) (meet : rotations n ⊓ K = ⊥) :
    ¬ ∀ A : Orth, ∃ B ∈ rotations n, ∃ C ∈ K, A = B * C := by
  intro cover
  let split := (factorIso K meet cover).symm
  let q : K → Quotient (QuotientGroup.rightRel (rotations n)) := fun k => Quotient.mk _ k.val
  have onto : Function.Surjective q := by
    intro y
    induction y using Quotient.inductionOn with
    | _ A =>
      obtain ⟨B,hb,C,hc,rfl⟩ := cover A
      refine ⟨⟨C,hc⟩, Quotient.sound (QuotientGroup.rightRel_apply.mpr ?_)⟩
      change B * C * C⁻¹ ∈ rotations n
      simpa using hb
  have inj : Function.Injective q := by
    intro k l eq
    have mem : l.val * k.val⁻¹ ∈ rotations n ⊓ K :=
      ⟨QuotientGroup.rightRel_apply.mp (Quotient.exact eq), K.mul_mem l.property (K.inv_mem k.property)⟩
    rw [meet, Subgroup.mem_bot, mul_inv_eq_one] at mem
    exact Subtype.ext mem.symm
  have card : Nat.card K = 2 :=
    (Nat.card_congr ((Equiv.ofBijective q ⟨inj,onto⟩).trans
      (QuotientGroup.quotientRightRelEquivQuotientLeftRel (rotations n)))).trans (rotationsIndex hn)
  let iso : K ≃* Two := mulEquivOfPrimeCardEq card (by simp)
  exact (distinguish hn he).false (split.trans ((MulEquiv.refl _).prodCongr iso))

/-- grp.linear.odd-orthogonal-groups-split.proof-commute-with-sign-changes-and-quarter-turns. The four steps in order. -/
theorem commuteWithSignChanges (hn : 1 ≤ n) :
    (∀ A : Orth, A ∈ Subgroup.center Orth ↔ A.val = 1 ∨ A.val = -1) ∧
    Nat.card (Subgroup.center Orth) = 2 ∧
    (n ≠ 2 → ∀ A : Special, A ∈ Subgroup.center Special ↔ A.val = 1 ∨ A.val = -1) ∧
    (∀ A B : specialOrthogonalGroup (Fin 2) ℝ, A * B = B * A) ∧
    (Odd n → (rotations n).Normal ∧ (Subgroup.center Orth).Normal ∧
      rotations n ⊓ Subgroup.center Orth = ⊥ ∧
      (∀ A : Orth, ∃ B ∈ rotations n, ∃ C ∈ Subgroup.center Orth, A = B * C) ∧
      Nonempty ((Special × Subgroup.center Orth) ≃* Orth)) ∧
    (Even n → minusId n ∈ rotations n ∧
      IsEmpty (Orth ≃* (Special × Multiplicative (ZMod 2))) ∧
      ∀ K : Subgroup Orth, K.Normal → rotations n ⊓ K = ⊥ →
        ¬ ∀ A : Orth, ∃ B ∈ rotations n, ∃ C ∈ K, A = B * C) := by
  -- diagonal: singleFlip and doubleFlip, used by the two centre lemmas
  -- scalar: quarterTurn and scalar_sign, then count the signs
  have centres := centerOrthogonal hn
  have order := centerOrder hn
  have special := centerSpecial hn
  -- product: odd_split uses the two determinant cases. In even dimension
  -- the intersection contains minusId, distinct from one by minus_ne.
  have product := odd_split hn
  have evenMeet (he : Even n) : rotations n ⊓ Subgroup.center Orth ≠ ⊥ := by
    intro eq
    have mem : minusId n ∈ rotations n ⊓ Subgroup.center Orth :=
      ⟨even_sign he, (centres _).mpr (.inr rfl)⟩
    rw [eq, Subgroup.mem_bot] at mem
    exact minus_ne hn mem
  have meetIff : rotations n ⊓ Subgroup.center Orth = ⊥ ↔ Odd n := by
    refine ⟨fun eq => ?_, fun ho => (product ho).2.2.1⟩
    exact (Nat.even_or_odd n).resolve_left (fun he => evenMeet he eq)
  -- no-isomorphism
  refine ⟨centres, order, special, plane_comm, ?_,
    fun he => ⟨even_sign he, distinguish hn he, excludeFactor hn he⟩⟩
  intro ho
  obtain ⟨a,b,_,d⟩ := product ho
  have c := meetIff.mpr ho
  exact ⟨a,b,c,d,⟨factorIso _ c d⟩⟩

end Arche.Lessons.Linear.OrthogonalSplit
