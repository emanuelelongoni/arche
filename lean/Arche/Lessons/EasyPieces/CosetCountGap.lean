import Mathlib

/-! Certificate of `x.grp.free.presentations-of-standard-groups.11.solution`. Written in River Pilot, set up with DeepSeek V4.1 Flash (the run does not record its model); read against the text by two Opus 5.6 sessions. -/

namespace Arche.Lessons.EasyPieces.CosetCountGap

/-!
# Exercise 30

The presented group `G = <a, b | a^2, b^3, (ab)^4>`, its subgroup `H = <b>`,
and the six-coset argument together with the corrected eight-coset count.
-/

open scoped Pointwise

namespace Exercise30

/-- Relators for the presentation `G = <a, b | a^2, b^3, (ab)^4>`. -/
def rels : Set (FreeGroup (Fin 2)) :=
  {FreeGroup.of (0 : Fin 2) ^ 2,
   FreeGroup.of (1 : Fin 2) ^ 3,
   (FreeGroup.of (0 : Fin 2) * FreeGroup.of (1 : Fin 2)) ^ 4}

/-- The presented group `G`. -/
abbrev G : Type := PresentedGroup rels

/-- The generator `a`. -/
def a : G := PresentedGroup.of (0 : Fin 2)

/-- The generator `b`. -/
def b : G := PresentedGroup.of (1 : Fin 2)

/-- The cyclic subgroup `H = <b>`. -/
def H : Subgroup G := Subgroup.zpowers b

/-- Right cosets of `H`, represented as a quotient by the right-coset relation. -/
noncomputable def rc (g : G) : Quotient (QuotientGroup.rightRel H) :=
  Quotient.mk'' g

/-- Representatives of the six cosets in the argument and the two further cosets. -/
def r : Fin 8 → G
  | 0 => 1
  | 1 => a
  | 2 => a * b
  | 3 => a * b * a
  | 4 => a * b ^ 2
  | 5 => a * b * a * b
  | 6 => a * b * a * b ^ 2
  | 7 => a * b * a * b ^ 2 * a

/-- Intermediate elements in the `(ab)^4` walk from coset 1 in step 4. -/
def X : G := r 5 * a
def Y : G := X * b
def Z : G := Y * a

/-- Embedding of `Fin 6` into `Fin 8`. -/
def idx6 (i : Fin 6) : Fin 8 := Fin.castLE (by decide : 6 ≤ 8) i

/-- The image is one of cosets 1 through 6. -/
def InFirst6 (q : Quotient (QuotientGroup.rightRel H)) : Prop :=
  q = rc (r 0) ∨ q = rc (r 1) ∨ q = rc (r 2) ∨
    q = rc (r 3) ∨ q = rc (r 4) ∨ q = rc (r 5)

/-- The image is one of cosets 1 through 7. -/
def InFirst7 (q : Quotient (QuotientGroup.rightRel H)) : Prop :=
  InFirst6 q ∨ q = rc (r 6)

/-- Closure of the six listed cosets under both generators, as claimed in step 5. -/
def Closed6 : Prop :=
  (∀ i : Fin 6, ∃ j : Fin 6, rc (r (idx6 i) * a) = rc (r (idx6 j))) ∧
  (∀ i : Fin 6, ∃ j : Fin 6, rc (r (idx6 i) * b) = rc (r (idx6 j)))

/-- Closure of the corrected list of eight cosets under both generators. -/
def Closed8 : Prop :=
  (∀ i : Fin 8, ∃ j : Fin 8, rc (r i * a) = rc (r j)) ∧
  (∀ i : Fin 8, ∃ j : Fin 8, rc (r i * b) = rc (r j))

/-- Step 2 of the argument. -/
def Step2 : Prop :=
  rc (r 0 * b) = rc (r 0) ∧
  rc (r 1 * a) = rc (r 0) ∧
  rc (r 3 * a) = rc (r 2)

/-- Step 3 of the argument. -/
def Step3 : Prop :=
  rc (r 4 * b) = rc (r 1)

/-- Step 4 of the argument. -/
def Step4 : Prop :=
  rc (Z * b) = rc (r 0) ∧
  rc Z = rc (r 0) ∧
  rc Y = rc (r 1) ∧
  rc X = rc (r 4) ∧
  rc (r 5 * a) = rc (r 4) ∧
  rc (r 4 * a) = rc (r 5)

/-- The table of generator images established in steps 1--5. -/
def Step5Table : Prop :=
  (rc (r 0 * a) = rc (r 1) ∧
    rc (r 1 * a) = rc (r 0) ∧
    rc (r 2 * a) = rc (r 3) ∧
    rc (r 3 * a) = rc (r 2) ∧
    rc (r 4 * a) = rc (r 5) ∧
    rc (r 5 * a) = rc (r 4)) ∧
  (rc (r 0 * b) = rc (r 0) ∧
    rc (r 1 * b) = rc (r 2) ∧
    rc (r 2 * b) = rc (r 4) ∧
    rc (r 4 * b) = rc (r 1) ∧
    rc (r 3 * b) = rc (r 5))

/-- The missing `b`-image of coset 6 is not among the six cosets. -/
def MissingSixB : Prop :=
  ¬ ∃ j : Fin 6, rc (r 5 * b) = rc (r (idx6 j))

/-- The claim of step 5 that the six cosets are closed under both generators. -/
def SixClosedClaim : Prop := Closed6

/-- The five `b`-images found in step 5 are all different from coset 4. -/
def FiveBImagesNot4 : Prop :=
  rc (r 0 * b) ≠ rc (r 3) ∧
  rc (r 1 * b) ≠ rc (r 3) ∧
  rc (r 2 * b) ≠ rc (r 3) ∧
  rc (r 4 * b) ≠ rc (r 3) ∧
  rc (r 3 * b) ≠ rc (r 3)

/-- The seventh and eighth coset identifications and their distinction from the list. -/
def SeventhEighth : Prop :=
  rc (r 6) = rc (r 5 * b) ∧
  rc (r 7) = rc (r 6 * a) ∧
  ¬ InFirst6 (rc (r 6)) ∧
  ¬ InFirst7 (rc (r 7))

/-- The extra generator images that close the corrected eight-coset list. -/
def ExtraEightTable : Prop :=
  rc (r 6 * b) = rc (r 3) ∧
  rc (r 6 * a) = rc (r 7) ∧
  rc (r 7 * a) = rc (r 6) ∧
  rc (r 7 * b) = rc (r 7)

/-- The presentation relators hold. -/
lemma rel_a2 : a ^ 2 = 1 := by
  have h := PresentedGroup.one_of_mem (rels := rels)
    (x := FreeGroup.of (0 : Fin 2) ^ 2) (by simp [rels])
  simpa [a, PresentedGroup.of] using h

lemma rel_b3 : b ^ 3 = 1 := by
  have h := PresentedGroup.one_of_mem (rels := rels)
    (x := FreeGroup.of (1 : Fin 2) ^ 3) (by simp [rels])
  simpa [b, PresentedGroup.of] using h

lemma rel_ab4 : (a * b) ^ 4 = 1 := by
  have h := PresentedGroup.one_of_mem (rels := rels)
    (x := (FreeGroup.of (0 : Fin 2) * FreeGroup.of (1 : Fin 2)) ^ 4)
    (by simp [rels])
  simpa [a, b, PresentedGroup.of] using h

/-- Equality of right cosets, expressed by membership in `H`. -/
lemma rc_eq_iff {x y : G} : rc x = rc y ↔ y * x⁻¹ ∈ H := by
  unfold rc
  rw [Quotient.eq'', QuotientGroup.rightRel_apply]

lemma mem_H_b : b ∈ H := Subgroup.mem_zpowers b

lemma rc_mul_right {x y g : G} (h : rc x = rc y) : rc (x * g) = rc (y * g) := by
  rw [rc_eq_iff] at h ⊢
  simpa [mul_assoc] using h

lemma rc_mul_right_cancel {x y g : G} (h : rc (x * g) = rc (y * g)) : rc x = rc y := by
  rw [rc_eq_iff] at h ⊢
  simpa [mul_assoc] using h

lemma rc_mul_right_iff {x y g : G} : rc (x * g) = rc (y * g) ↔ rc x = rc y :=
  ⟨rc_mul_right_cancel, fun h => rc_mul_right h⟩

lemma rel_a_mul : a * a = 1 := by simpa [pow_two] using rel_a2

lemma rel_b2_mul_b : b ^ 2 * b = 1 := by
  have h : b ^ 3 = b ^ 2 * b := by rw [pow_succ]
  rw [← h, rel_b3]

lemma rel_b_mul_b2 : b * b ^ 2 = 1 := by
  have h : b ^ 3 = b * b ^ 2 := by rw [pow_succ']
  rw [← h, rel_b3]

lemma rel_ab4_expand : (a * b) * (a * b) * (a * b) * (a * b) = 1 := by
  have h : (a * b) ^ 4 = (a * b) * (a * b) * (a * b) * (a * b) := by
    rw [show (4 : ℕ) = 3 + 1 by norm_num, pow_succ,
      show (3 : ℕ) = 2 + 1 by norm_num, pow_succ, pow_two]
  have h' := rel_ab4
  rw [h] at h'
  exact h'

lemma step2 : Step2 := by
  refine ⟨?_, ?_, ?_⟩
  · have hb : b⁻¹ ∈ H := Subgroup.inv_mem H mem_H_b
    simpa [r, rc_eq_iff] using hb
  · have h : r 1 * a = r 0 := by
      simpa [r, mul_assoc, rel_a_mul] using congrArg (fun t => a * t) rel_a_mul
    rw [h]
  · have h : r 3 * a = r 2 := by
      simpa [r, mul_assoc, rel_a_mul] using congrArg (fun t => a * b * t) rel_a_mul
    rw [h]

lemma step3 : Step3 := by
  have h : r 4 * b = r 1 := by
    simpa [r, mul_assoc, rel_b2_mul_b] using congrArg (fun t => a * t) rel_b2_mul_b
  show rc (r 4 * b) = rc (r 1)
  rw [h]

lemma step4 : Step4 := by
  have hZb : Z * b = 1 := by
    simpa [Z, Y, X, r, mul_assoc] using rel_ab4_expand
  have hZb_coset : rc (Z * b) = rc (r 0) := by
    rw [hZb]
    simp [r]
  have hstep2b : rc (r 0 * b) = rc (r 0) := step2.1
  have hZ : rc Z = rc (r 0) := by
    apply rc_mul_right_cancel (g := b)
    rw [hZb_coset, ← hstep2b]
  have hYa : rc (Y * a) = rc (r 1 * a) := by
    have hYZ : Y * a = Z := rfl
    rw [hYZ, hZ]
    exact (step2.2.1).symm
  have hY : rc Y = rc (r 1) := by
    apply rc_mul_right_cancel (g := a)
    exact hYa
  have hXb : rc (X * b) = rc (r 4 * b) := by
    have hXY : X * b = Y := rfl
    rw [hXY, hY]
    exact step3.symm
  have hX : rc X = rc (r 4) := by
    apply rc_mul_right_cancel (g := b)
    exact hXb
  have h5a : rc (r 5 * a) = rc (r 4) := by
    have hXeq : r 5 * a = X := rfl
    rw [hXeq]
    exact hX
  have h4a : rc (r 4 * a) = rc (r 5) := by
    have h := rc_mul_right (g := a) h5a
    have h' : rc (r 5 * a * a) = rc (r 4 * a) := by simpa [mul_assoc] using h
    have h5 : r 5 * a * a = r 5 := by
      simpa [mul_assoc, rel_a_mul] using congrArg (fun t => r 5 * t) rel_a_mul
    rw [h5] at h'
    exact h'.symm
  exact ⟨hZb_coset, hZ, hY, hX, h5a, h4a⟩

lemma step5Table : Step5Table := by
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_⟩⟩
  · simp [r]
  · exact step2.2.1
  · rfl
  · exact step2.2.2
  · exact step4.2.2.2.2.2
  · exact step4.2.2.2.2.1
  · exact step2.1
  · rfl
  · simpa [r, pow_two, mul_assoc]
  · exact step3
  · rfl

/-- Model transposition for `a` in `S_4`. -/
def s4a : Equiv.Perm (Fin 4) := Equiv.swap (0 : Fin 4) 1

/-- Model 3-cycle for `b` in `S_4`. -/
def s4b : Equiv.Perm (Fin 4) :=
  Equiv.swap (1 : Fin 4) 2 * Equiv.swap (2 : Fin 4) 3

lemma s4a_sq : s4a ^ 2 = 1 := by decide
lemma s4b_cube : s4b ^ 3 = 1 := by decide
lemma s4ab_pow4 : (s4a * s4b) ^ 4 = 1 := by decide

def s4gen : Fin 2 → Equiv.Perm (Fin 4)
  | 0 => s4a
  | 1 => s4b

/-- The homomorphism from the presented group onto `S_4`. -/
def s4Hom : G →* Equiv.Perm (Fin 4) :=
  PresentedGroup.toGroup (rels := rels) (f := s4gen) (by
    intro r hr
    simp [rels] at hr
    rcases hr with rfl | rfl | rfl
    · simpa [s4gen, s4a_sq]
    · simpa [s4gen, s4b_cube]
    · simpa [s4gen, s4ab_pow4])

lemma s4Hom_a : s4Hom a = s4a := by
  simp [s4Hom, a, s4gen, PresentedGroup.toGroup.of]

lemma s4Hom_b : s4Hom b = s4b := by
  simp [s4Hom, b, s4gen, PresentedGroup.toGroup.of]

lemma s4Hom_map_H : H.map s4Hom = Subgroup.zpowers s4b := by
  simp [H, s4Hom_b, MonoidHom.map_zpowers]

/-- If the images in `S_4` are not in the same `<b>` coset, the group cosets differ. -/
lemma rc_ne_of_s4_not_mem {x y : G}
    (h : s4Hom y * (s4Hom x)⁻¹ ∉ Subgroup.zpowers s4b) :
    rc x ≠ rc y := by
  intro hxy
  have hmem : y * x⁻¹ ∈ H := rc_eq_iff.mp hxy
  have himg : s4Hom (y * x⁻¹) ∈ Subgroup.zpowers s4b := by
    rw [← s4Hom_map_H]
    exact ⟨y * x⁻¹, hmem, rfl⟩
  rw [map_mul, map_inv] at himg
  exact h himg

/-- There is a surjective homomorphism from `G` onto `S_4`. -/
def HasS4Image : Prop :=
  ∃ φ : G →* Equiv.Perm (Fin 4), Function.Surjective φ

lemma s4b_apply_zero : s4b 0 = 0 := by decide
lemma s4b_apply_one : s4b 1 = 2 := by decide
lemma s4b_apply_two : s4b 2 = 3 := by decide
lemma s4b_apply_three : s4b 3 = 1 := by decide

lemma s4b2_apply_zero : (s4b ^ 2) 0 = 0 := by decide
lemma s4b2_apply_one : (s4b ^ 2) 1 = 3 := by decide

lemma swap_zero_mem_range (i : Fin 4) :
    Equiv.swap (0 : Fin 4) i ∈ s4Hom.range := by
  have ha : Equiv.swap (0 : Fin 4) 1 ∈ s4Hom.range := by
    refine ⟨a, ?_⟩
    simpa [s4a] using s4Hom_a
  have hb : s4b ∈ s4Hom.range := ⟨b, s4Hom_b⟩
  have hb2 : s4b ^ 2 ∈ s4Hom.range := by
    refine ⟨b ^ 2, ?_⟩
    simp [s4Hom_b]
  fin_cases i
  · refine ⟨1, ?_⟩
    rw [map_one]
    decide
  · simpa using ha
  · change Equiv.swap (0 : Fin 4) 2 ∈ s4Hom.range
    have h := Equiv.swap_apply_apply s4b (0 : Fin 4) 1
    rw [s4b_apply_zero, s4b_apply_one] at h
    rw [h]
    exact Subgroup.mul_mem _ (Subgroup.mul_mem _ hb ha) (Subgroup.inv_mem _ hb)
  · change Equiv.swap (0 : Fin 4) 3 ∈ s4Hom.range
    have h := Equiv.swap_apply_apply (s4b ^ 2) (0 : Fin 4) 1
    rw [s4b2_apply_zero, s4b2_apply_one] at h
    rw [h]
    exact Subgroup.mul_mem _ (Subgroup.mul_mem _ hb2 ha) (Subgroup.inv_mem _ hb2)

lemma isSwap_mem_range {σ : Equiv.Perm (Fin 4)} (hσ : σ.IsSwap) :
    σ ∈ s4Hom.range := by
  rcases hσ with ⟨x, y, hxy, rfl⟩
  by_cases hx0 : x = 0
  · subst x
    simpa using swap_zero_mem_range y
  · have hform : Equiv.swap x y =
        Equiv.swap (0 : Fin 4) y * Equiv.swap (0 : Fin 4) x * Equiv.swap (0 : Fin 4) y := by
      rw [Equiv.swap_comm x y]
      have h := Equiv.swap_mul_swap_mul_swap (x := x) (y := (0 : Fin 4)) (z := y) hx0 hxy
      simpa [Equiv.swap_comm x 0] using h.symm
    rw [hform]
    exact Subgroup.mul_mem _
      (Subgroup.mul_mem _ (swap_zero_mem_range y) (swap_zero_mem_range x))
      (swap_zero_mem_range y)

lemma s4Hom_surjective : Function.Surjective s4Hom := by
  rw [← MonoidHom.range_eq_top]
  apply top_unique
  rw [← Equiv.Perm.closure_isSwap]
  rw [Subgroup.closure_le]
  intro σ hσ
  exact isSwap_mem_range hσ

lemma hasS4Image : HasS4Image := ⟨s4Hom, s4Hom_surjective⟩

lemma s4_card : Nat.card (Equiv.Perm (Fin 4)) = 24 := by
  rw [Nat.card_perm]
  norm_num

lemma H_finite : Finite H := by
  have hord : IsOfFinOrder b :=
    (isOfFinOrder_iff_pow_eq_one (x := b)).mpr ⟨3, by norm_num, rel_b3⟩
  rw [H]
  exact (finite_zpowers (a := b)).mpr hord

lemma H_card_le_three : Nat.card H ≤ 3 := by
  rw [H, Nat.card_zpowers]
  exact orderOf_le_of_pow_eq_one (by norm_num : 0 < 3) rel_b3

lemma mem_zpowers_s4b {p : Equiv.Perm (Fin 4)} (hp : p ∈ Subgroup.zpowers s4b) :
    p = 1 ∨ p = s4b ∨ p = s4b ^ 2 := by
  rw [Subgroup.zpowers_eq_closure] at hp
  induction hp using Subgroup.closure_induction with
  | mem x hx =>
      simp only [Set.mem_singleton_iff] at hx
      subst x
      right; left; rfl
  | one => left; rfl
  | mul x y hx hy ihx ihy =>
      rcases ihx with rfl | rfl | rfl <;> rcases ihy with rfl | rfl | rfl <;> decide
  | inv x hx ihx =>
      rcases ihx with rfl | rfl | rfl <;> decide

lemma not_mem_zpowers_s4b {p : Equiv.Perm (Fin 4)}
    (h1 : p ≠ 1) (h2 : p ≠ s4b) (h3 : p ≠ s4b ^ 2) :
    p ∉ Subgroup.zpowers s4b := by
  intro hp
  rcases mem_zpowers_s4b hp with rfl | rfl | rfl
  · exact h1 rfl
  · exact h2 rfl
  · exact h3 rfl

lemma r5_mul_b_eq_r6 : r 5 * b = r 6 := by
  simp [r, pow_two, mul_assoc]

lemma r6_mul_b_eq_r3 : r 6 * b = r 3 := by
  simpa [r, mul_assoc, rel_b2_mul_b] using
    congrArg (fun t => ((a * b) * a) * t) rel_b2_mul_b

lemma r6_mul_a_eq_r7 : r 6 * a = r 7 := rfl

lemma r7_mul_a_eq_r6 : r 7 * a = r 6 := by
  simpa [r, mul_assoc, rel_a_mul] using
    congrArg (fun t => ((a * b) * a) * (b ^ 2) * t) rel_a_mul

lemma rc_r_ne {i j : Fin 8} (hij : i ≠ j) : rc (r i) ≠ rc (r j) := by
  fin_cases i <;> fin_cases j <;> simp at hij
  all_goals
    apply rc_ne_of_s4_not_mem
    apply not_mem_zpowers_s4b
    all_goals
      simp [s4Hom_a, s4Hom_b, r, map_mul, map_pow, s4a, s4b] <;> try decide

lemma rel_b_mul_b_mul_b : b * b * b = 1 := by
  have h : b * b * b = b ^ 3 := by
    rw [show (3 : ℕ) = 2 + 1 by norm_num, pow_succ, pow_two]
  rw [h]
  exact rel_b3

lemma rel_ba4_expand : b * a * b * a * b * a * b * a = 1 := by
  have h := congrArg (fun x : G => b * x * b⁻¹) rel_ab4_expand
  simpa [mul_assoc] using h

lemma rel_ab6 : a * b * a * b * a * b = b ^ 2 * a := by
  apply mul_right_cancel (b := a * b)
  calc
    (a * b * a * b * a * b) * (a * b) = 1 := by
      simpa [mul_assoc] using rel_ab4_expand
    _ = (b ^ 2 * a) * (a * b) := by
      symm
      calc
        (b ^ 2 * a) * (a * b) = b ^ 2 * (a * a) * b := by group
        _ = b ^ 2 * b := by simp [rel_a_mul]
        _ = 1 := rel_b2_mul_b

lemma rel_ba6 : b * a * b * a * b * a = a * b ^ 2 := by
  apply mul_right_cancel (b := b * a)
  calc
    (b * a * b * a * b * a) * (b * a) = 1 := by
      simpa [mul_assoc] using rel_ba4_expand
    _ = (a * b ^ 2) * (b * a) := by
      symm
      calc
        (a * b ^ 2) * (b * a) = a * (b ^ 2 * b) * a := by group
        _ = a * a := by simp [rel_b2_mul_b]
        _ = 1 := rel_a_mul

lemma r7_sq : r 7 * r 7 = 1 := by
  change (a * b * a * b ^ 2 * a) * (a * b * a * b ^ 2 * a) = 1
  calc
    (a * b * a * b ^ 2 * a) * (a * b * a * b ^ 2 * a)
        = (a * b * a * b ^ 2) * (a * a) * (b * a * b ^ 2 * a) := by group
    _ = (a * b * a) * (b ^ 2 * b) * (a * b ^ 2 * a) := by
      rw [rel_a_mul]
      group
    _ = (a * b * a) * (a * b ^ 2 * a) := by
      rw [rel_b2_mul_b, mul_one]
    _ = a * b * (a * a) * (b ^ 2 * a) := by group
    _ = a * b * (b ^ 2 * a) := by
      rw [rel_a_mul, mul_one]
    _ = a * (b * b ^ 2) * a := by group
    _ = a * a := by
      rw [rel_b_mul_b2, mul_one]
    _ = 1 := rel_a_mul

lemma r7_inv : (r 7)⁻¹ = r 7 := inv_eq_of_mul_eq_one_right r7_sq

lemma r7_b_r7_b : r 7 * b * r 7 * b = 1 := by
  have h1 : r 7 * b * r 7 * b =
      (a * b * a * b) * (b * a * b * a * b * a) * (b * b * a * b) := by
    simp [r, pow_two, mul_assoc]
  rw [h1, rel_ba6]
  have h2 : (a * b * a * b) * (a * b ^ 2) * (b * b * a * b) =
      (a * b * a * b * a * b) * (b * b * b * a * b) := by
    simp [pow_two, mul_assoc]
  rw [h2, rel_ab6]
  calc
    b ^ 2 * (a * (b * (b * (b * (a * b)))))
        = b ^ 2 * (a * ((b * b * b) * (a * b))) := by group
    _ = b ^ 2 * (a * (a * b)) := by
      rw [rel_b_mul_b_mul_b, one_mul]
    _ = (b ^ 2 * (a * a)) * b := by group
    _ = b ^ 2 * b := by
      rw [rel_a_mul, mul_one]
    _ = 1 := rel_b2_mul_b

lemma r7_b_r7 : r 7 * b * r 7 = b ^ 2 := by
  apply mul_right_cancel (b := b)
  calc
    (r 7 * b * r 7) * b = 1 := r7_b_r7_b
    _ = b ^ 2 * b := by rw [rel_b2_mul_b]

lemma rc_r7b_eq_r7 : rc (r 7 * b) = rc (r 7) := by
  rw [rc_eq_iff]
  have hmem_eq : r 7 * (r 7 * b)⁻¹ = b := by
    calc
      r 7 * (r 7 * b)⁻¹ = r 7 * (b⁻¹ * (r 7)⁻¹) := by rw [mul_inv_rev]
      _ = r 7 * (b⁻¹ * r 7) := by rw [r7_inv]
      _ = (r 7 * b * r 7)⁻¹ := by
        rw [mul_inv_rev, mul_inv_rev, r7_inv]
      _ = (b ^ 2)⁻¹ := by rw [r7_b_r7]
      _ = b := inv_eq_of_mul_eq_one_right rel_b2_mul_b
  rw [hmem_eq]
  exact mem_H_b

lemma missingSixB_prop : MissingSixB := by
  rintro ⟨j, hj⟩
  rw [r5_mul_b_eq_r6] at hj
  have hne : (6 : Fin 8) ≠ idx6 j := by
    fin_cases j <;> decide
  exact rc_r_ne hne hj

lemma fiveBImagesNot4_prop : FiveBImagesNot4 := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [step2.1]
    exact rc_r_ne (by decide : (0 : Fin 8) ≠ 3)
  · rw [step5Table.2.2.1]
    exact rc_r_ne (by decide : (2 : Fin 8) ≠ 3)
  · rw [step5Table.2.2.2.1]
    exact rc_r_ne (by decide : (4 : Fin 8) ≠ 3)
  · rw [step3]
    exact rc_r_ne (by decide : (1 : Fin 8) ≠ 3)
  · rw [step5Table.2.2.2.2.2]
    exact rc_r_ne (by decide : (5 : Fin 8) ≠ 3)

lemma rc_r6_not_first6 : ¬ InFirst6 (rc (r 6)) := by
  intro h
  unfold InFirst6 at h
  rcases h with h0 | h1 | h2 | h3 | h4 | h5
  · exact rc_r_ne (by decide : (6 : Fin 8) ≠ 0) h0
  · exact rc_r_ne (by decide : (6 : Fin 8) ≠ 1) h1
  · exact rc_r_ne (by decide : (6 : Fin 8) ≠ 2) h2
  · exact rc_r_ne (by decide : (6 : Fin 8) ≠ 3) h3
  · exact rc_r_ne (by decide : (6 : Fin 8) ≠ 4) h4
  · exact rc_r_ne (by decide : (6 : Fin 8) ≠ 5) h5

lemma rc_r7_not_first6 : ¬ InFirst6 (rc (r 7)) := by
  intro h
  unfold InFirst6 at h
  rcases h with h0 | h1 | h2 | h3 | h4 | h5
  · exact rc_r_ne (by decide : (7 : Fin 8) ≠ 0) h0
  · exact rc_r_ne (by decide : (7 : Fin 8) ≠ 1) h1
  · exact rc_r_ne (by decide : (7 : Fin 8) ≠ 2) h2
  · exact rc_r_ne (by decide : (7 : Fin 8) ≠ 3) h3
  · exact rc_r_ne (by decide : (7 : Fin 8) ≠ 4) h4
  · exact rc_r_ne (by decide : (7 : Fin 8) ≠ 5) h5

lemma SeventhEighth_prop : SeventhEighth := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [r5_mul_b_eq_r6]
  · rw [r6_mul_a_eq_r7]
  · exact rc_r6_not_first6
  · intro h
    unfold InFirst7 at h
    rcases h with hfirst | h6
    · exact rc_r7_not_first6 hfirst
    · exact rc_r_ne (by decide : (7 : Fin 8) ≠ 6) h6

lemma ExtraEightTable_prop : ExtraEightTable := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [r6_mul_b_eq_r3]
  · rw [r6_mul_a_eq_r7]
  · rw [r7_mul_a_eq_r6]
  · exact rc_r7b_eq_r7

lemma notSixClosedClaim : ¬ SixClosedClaim := by
  intro h
  obtain ⟨j, hj⟩ := h.2 (5 : Fin 6)
  apply missingSixB_prop
  refine ⟨j, ?_⟩
  simpa [idx6] using hj

lemma r5bb_eq : rc ((r 5 * b) * b) = rc (r 3) := by
  rw [r5_mul_b_eq_r6, r6_mul_b_eq_r3]

lemma closed8_prop : Closed8 := by
  constructor
  · intro i
    fin_cases i
    · exact ⟨1, step5Table.1.1⟩
    · exact ⟨0, step5Table.1.2.1⟩
    · exact ⟨3, step5Table.1.2.2.1⟩
    · exact ⟨2, step5Table.1.2.2.2.1⟩
    · exact ⟨5, step5Table.1.2.2.2.2.1⟩
    · exact ⟨4, step5Table.1.2.2.2.2.2⟩
    · exact ⟨7, by simpa using congrArg rc r6_mul_a_eq_r7⟩
    · exact ⟨6, by simpa using congrArg rc r7_mul_a_eq_r6⟩
  · intro i
    fin_cases i
    · exact ⟨0, step5Table.2.1⟩
    · exact ⟨2, step5Table.2.2.1⟩
    · exact ⟨4, step5Table.2.2.2.1⟩
    · exact ⟨5, step5Table.2.2.2.2.2⟩
    · exact ⟨1, step5Table.2.2.2.2.1⟩
    · exact ⟨6, by simpa using congrArg rc r5_mul_b_eq_r6⟩
    · exact ⟨3, by simpa using congrArg rc r6_mul_b_eq_r3⟩
    · exact ⟨7, rc_r7b_eq_r7⟩

lemma rc_cover (g : G) : ∃ i : Fin 8, rc g = rc (r i) := by
  let P : G → Prop := fun x => ∃ i : Fin 8, rc x = rc (r i)
  have hPa : ∀ x, P x → P (x * a) := by
    rintro x ⟨i, hi⟩
    obtain ⟨j, hj⟩ := closed8_prop.1 i
    exact ⟨j, (rc_mul_right (g := a) hi).trans hj⟩
  have hPb : ∀ x, P x → P (x * b) := by
    rintro x ⟨i, hi⟩
    obtain ⟨j, hj⟩ := closed8_prop.2 i
    exact ⟨j, (rc_mul_right (g := b) hi).trans hj⟩
  let L : Subgroup G := {
    carrier := {x | ∀ g, P g ↔ P (g * x)}
    one_mem' := by
      intro g
      simp
    mul_mem' := by
      intro x y hx hy g
      calc
        P g ↔ P (g * x) := hx g
        _ ↔ P ((g * x) * y) := hy (g * x)
        _ ↔ P (g * (x * y)) := by rw [mul_assoc]
    inv_mem' := by
      intro x hx g
      have h := hx (g * x⁻¹)
      have hg : (g * x⁻¹) * x = g := by group
      rw [hg] at h
      exact h.symm
  }
  have ha_mem : a ∈ L := by
    intro g
    constructor
    · intro hg
      exact hPa g hg
    · intro hga
      have h := hPa (g * a) hga
      have heq : (g * a) * a = g := by
        calc
          (g * a) * a = g * (a * a) := by rw [mul_assoc]
          _ = g := by rw [rel_a_mul, mul_one]
      rwa [heq] at h
  have hb_mem : b ∈ L := by
    intro g
    constructor
    · intro hg
      exact hPb g hg
    · intro hgb
      have h1 := hPb (g * b) hgb
      have h2 := hPb ((g * b) * b) h1
      have heq : ((g * b) * b) * b = g := by
        calc
          ((g * b) * b) * b = g * (b * b * b) := by group
          _ = g := by rw [rel_b_mul_b_mul_b, mul_one]
      rwa [heq] at h2
  have hclosure : Subgroup.closure ({a, b} : Set G) ≤ L := by
    rw [Subgroup.closure_le]
    intro x hx
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    rcases hx with rfl | rfl
    · exact ha_mem
    · exact hb_mem
  have htop_le : (⊤ : Subgroup G) ≤ Subgroup.closure ({a, b} : Set G) := by
    intro x _
    exact PresentedGroup.generated_by rels (Subgroup.closure ({a, b} : Set G))
      (by
        intro j
        fin_cases j
        · exact Subgroup.subset_closure (by simp [a])
        · exact Subgroup.subset_closure (by simp [b])
      ) x
  have htop : Subgroup.closure ({a, b} : Set G) = ⊤ := le_antisymm le_top htop_le
  have hgL : g ∈ L := by
    have hg : g ∈ Subgroup.closure ({a, b} : Set G) := by
      rw [htop]
      exact Subgroup.mem_top g
    exact hclosure hg
  have hiff := hgL (1 : G)
  have hP1 : P 1 := ⟨0, rfl⟩
  have hPg : P (1 * g) := (hiff.mp hP1)
  simpa [P] using hPg

lemma G_finite_and_card_le : Finite G ∧ Nat.card G ≤ 24 := by
  haveI : Finite H := H_finite
  let f : H × Fin 8 → G := fun p => (p.1 : G) * r p.2
  have hf : Function.Surjective f := by
    intro g
    obtain ⟨i, hi⟩ := rc_cover g
    have hmem : r i * g⁻¹ ∈ H := rc_eq_iff.mp hi
    let hH : H := ⟨(r i * g⁻¹)⁻¹, Subgroup.inv_mem H hmem⟩
    refine ⟨(hH, i), ?_⟩
    change (r i * g⁻¹)⁻¹ * r i = g
    group
  have hfinG : Finite G := Finite.of_surjective f hf
  haveI : Finite G := hfinG
  have hcard_le_dom : Nat.card G ≤ Nat.card (H × Fin 8) :=
    Nat.card_le_card_of_surjective f hf
  have hdom : Nat.card (H × Fin 8) ≤ 24 := by
    rw [Nat.card_prod, Nat.card_fin]
    calc
      Nat.card H * 8 ≤ 3 * 8 := Nat.mul_le_mul_right 8 H_card_le_three
      _ = 24 := by norm_num
  exact ⟨hfinG, hcard_le_dom.trans hdom⟩

lemma G_card_eq : Nat.card G = 24 := by
  haveI : Finite G := G_finite_and_card_le.1
  have hle : Nat.card G ≤ 24 := G_finite_and_card_le.2
  have hge : 24 ≤ Nat.card G := by
    have h := Nat.card_le_card_of_surjective s4Hom s4Hom_surjective
    simpa only [s4_card] using h
  omega

lemma not_finite_le18 : ¬ (Finite G ∧ Nat.card G ≤ 18) := by
  rintro ⟨hfin, hle⟩
  have h := G_card_eq
  omega

/-- The complete statement of Exercise 30 and its solution. -/
theorem main :
    (a ^ 2 = 1 ∧ b ^ 3 = 1 ∧ (a * b) ^ 4 = 1 ∧
      b ∈ H ∧ Finite H ∧ Nat.card H ≤ 3) ∧
    Step2 ∧ Step3 ∧ Step4 ∧ Step5Table ∧
    ¬ SixClosedClaim ∧ MissingSixB ∧
    (rc ((r 5 * b) * b) = rc (r 3)) ∧
    FiveBImagesNot4 ∧
    SeventhEighth ∧
    ExtraEightTable ∧
    Closed8 ∧
    (Finite G ∧ Nat.card G ≤ 24) ∧
    HasS4Image ∧
    Nat.card (Equiv.Perm (Fin 4)) = 24 ∧
    Nat.card G = 24 ∧
    ¬ (Finite G ∧ Nat.card G ≤ 18) := by
  refine ⟨⟨rel_a2, rel_b3, rel_ab4, mem_H_b, H_finite, H_card_le_three⟩,
    step2, step3, step4, step5Table, notSixClosedClaim, missingSixB_prop,
    r5bb_eq, fiveBImagesNot4_prop, SeventhEighth_prop, ExtraEightTable_prop,
    closed8_prop, G_finite_and_card_le, hasS4Image, s4_card, G_card_eq,
    not_finite_le18⟩

end Exercise30

end Arche.Lessons.EasyPieces.CosetCountGap
