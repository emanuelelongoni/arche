import Mathlib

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

/-- grp.linear.odd-orthogonal-groups-split. Step 1(c) uses the (j,i) entry.
In fact this entry comparison works before establishing diagonality. -/
private theorem scalar_sign (hn : 1 ≤ n) (A : Mat) (ha : A ∈ Orth)
    (off : ∀ i j, i ≠ j → A i j = 0)
    (turn : ∀ B ∈ Special, B * A = A * B) : A = 1 ∨ A = -1 := by
  let k : Fin n := ⟨0, hn⟩
  have diag (i : Fin n) : A i i = A k k := by
    by_cases h : i = k
    · rw [h]
    have e := turn _ (turn_mem i k h)
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc A] at e
    simpa [flipAt, diagonal_mul, mul_diagonal, Ne.symm h] using
      congrArg (fun B : Mat => B k i) e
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
    intro i j hij
    have e := congrArg (fun B : Mat => B i j) (comm _ (flip_spec i).1)
    simp [flipAt, diagonal_mul, mul_diagonal, hij.symm] at e
    linarith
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
  refine ⟨by unfold rotations; infer_instance, inferInstance, ?_, ?_⟩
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

/-- grp.linear.odd-orthogonal-groups-split, part 2. Step 1(b) kills the
(i,j) entry by choosing a third coordinate k and flipping i and k. -/
theorem centerSpecial (hn : 1 ≤ n) (hne : n ≠ 2) (A : Special) :
    A ∈ Subgroup.center Special ↔ A.val = 1 ∨ A.val = -1 := by
  rw [Subgroup.mem_center_iff]
  constructor
  · intro h
    have comm (B : Mat) (hb : B ∈ Special) : B * A.val = A.val * B :=
      congrArg Subtype.val (h ⟨B, hb⟩)
    refine scalar_sign hn _ (mem_specialOrthogonalGroup_iff.mp A.property).1 ?_ comm
    intro i j hij
    have big : 2 < n := by omega
    obtain ⟨k, hki, hkj⟩ := Fin.exists_ne_and_ne_of_two_lt i j big
    have hb : flipAt i * flipAt k ∈ Special := by
      exact mem_specialOrthogonalGroup_iff.mpr
        ⟨(orthogonalGroup (Fin n) ℝ).mul_mem (flip_spec i).1 (flip_spec k).1,
          by rw [det_mul, (flip_spec i).2, (flip_spec k).2]; norm_num⟩
    have e := comm _ hb
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc A.val] at e
    have f := congrArg (fun B : Mat => B i j) e
    simp [flipAt, diagonal_mul, mul_diagonal, hij.symm, hki.symm, hkj.symm] at f
    linarith
  · intro h B
    apply Subtype.ext
    change B.val * A.val = A.val * B.val
    rcases h with h | h <;> simp [h]

/-- grp.linear.odd-orthogonal-groups-split, part 2. Use the algebraic
description of plane rotations instead of angle addition. -/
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
and quarter turn do not commute, by entry comparison instead of angle rules. -/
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

end Arche.Lessons.Linear.OrthogonalSplit
