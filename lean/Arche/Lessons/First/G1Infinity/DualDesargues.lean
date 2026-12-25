import Arche.Lessons.First.G1Infinity.Harmonic
import Arche.Lessons.First.G1Infinity.Desargues

set_option autoImplicit false

/-!
Certificate for `x.geo.infinity.dual-desargues.solution`.

The plane is `ℙ K W` with `finrank K W = 3`. A line is a subspace `l` of `W` with `finrank K l = 2`,
and the common point of two different lines `a`, `b` is given by the subspace `a ⊓ b` of dimension 1.
The dual plane is `ℙ K (Dual K W)`. The line `l` is there the point `l.dualAnnihilator`, and the lines
through the point `X` are the points of the line `X.submodule.dualAnnihilator`.
-/

namespace Arche.Lessons.First.G1Infinity.DualDesargues

open scoped LinearAlgebra.Projectivization
open Module Arche.Lessons.First.G1Infinity.CrossRatio Arche.Lessons.First.G1Infinity.Harmonic

variable {K W : Type*} [Field K] [AddCommGroup W] [Module K W]

section Duality

theorem finrank_ann (hW : finrank K W = 3) (U : Submodule K W) :
    finrank K U + finrank K U.dualAnnihilator = 3 := by
  have : FiniteDimensional K W := FiniteDimensional.of_finrank_pos (by omega)
  rw [← hW]
  exact Subspace.finrank_add_finrank_dualAnnihilator_eq U

/-- A line of the plane as a point of the dual plane. -/
theorem exists_dual (hW : finrank K W = 3) {l : Submodule K W} (hl : finrank K l = 2) :
    ∃ p : ℙ K (Dual K W), p.submodule = l.dualAnnihilator :=
  ⟨Projectivization.mk'' l.dualAnnihilator (by have := finrank_ann hW l; omega),
    Projectivization.submodule_mk'' _ _⟩

/-- The lines through a point of the plane are a line of the dual plane. -/
theorem finrank_ann_point (hW : finrank K W = 3) (X : ℙ K W) :
    finrank K X.submodule.dualAnnihilator = 2 := by
  have := finrank_ann hW X.submodule
  rw [X.finrank_submodule] at this
  omega

theorem ann_le_iff {U U' : Submodule K W} : U.dualAnnihilator ≤ U'.dualAnnihilator ↔ U' ≤ U :=
  Subspace.dualAnnihilator_le_dualAnnihilator_iff

theorem ann_inf (hW : finrank K W = 3) (U U' : Submodule K W) :
    (U ⊓ U').dualAnnihilator = U.dualAnnihilator ⊔ U'.dualAnnihilator := by
  have : FiniteDimensional K W := FiniteDimensional.of_finrank_pos (by omega)
  exact Subspace.dualAnnihilator_inf_eq U U'

/-- Each subspace of the dual space belongs to a subspace of `W`. -/
theorem exists_ann (hW : finrank K W = 3) (Φ : Submodule K (Dual K W)) :
    ∃ U : Submodule K W, U.dualAnnihilator = Φ := by
  have : FiniteDimensional K W := FiniteDimensional.of_finrank_pos (by omega)
  exact ⟨Φ.dualCoannihilator, Subspace.dualCoannihilator_dualAnnihilator_eq⟩

/-- Translation of "the lines `ab` and `a'b'` of the dual plane have exactly one common point". -/
theorem existsUnique_line (hW : finrank K W = 3) {a b a' b' : Submodule K W}
    {p q p' q' : ℙ K (Dual K W)} (hp : p.submodule = a.dualAnnihilator)
    (hq : q.submodule = b.dualAnnihilator) (hp' : p'.submodule = a'.dualAnnihilator)
    (hq' : q'.submodule = b'.dualAnnihilator)
    (h : ∃! R : ℙ K (Dual K W), R.submodule ≤ p.submodule ⊔ q.submodule ∧
      R.submodule ≤ p'.submodule ⊔ q'.submodule) :
    ∃! l : Submodule K W, finrank K l = 2 ∧ a ⊓ b ≤ l ∧ a' ⊓ b' ≤ l := by
  rw [hp, hq, hp', hq', ← ann_inf hW, ← ann_inf hW] at h
  obtain ⟨R, ⟨h1, h2⟩, hu⟩ := h
  obtain ⟨l, hl⟩ := exists_ann hW R.submodule
  rw [← hl, ann_le_iff] at h1 h2
  have h3 := finrank_ann hW l
  rw [hl, R.finrank_submodule] at h3
  refine ⟨l, ⟨by omega, h1, h2⟩, ?_⟩
  rintro m ⟨hm, h4, h5⟩
  obtain ⟨M, hM⟩ := exists_dual hW hm
  have := hu M ⟨by rw [hM]; exact ann_le_iff.2 h4, by rw [hM]; exact ann_le_iff.2 h5⟩
  subst this
  exact Subspace.dualAnnihilator_inj.1 (hM.symm.trans hl.symm)

/-- Two different lines of the plane have exactly one common point. -/
theorem finrank_inf (hW : finrank K W = 3) {a b : Submodule K W} {p q : ℙ K (Dual K W)}
    (hp : p.submodule = a.dualAnnihilator) (hq : q.submodule = b.dualAnnihilator) (hpq : p ≠ q) :
    finrank K ↥(a ⊓ b) = 1 := by
  have h1 := finrank_ann hW (a ⊓ b)
  have h2 := finrank_sup hpq
  rw [hp, hq, ← ann_inf hW] at h2
  omega

end Duality

/-- Step 1, part (a): the theorem of Desargues in the dual plane, read in the plane. The points `X`,
`Y`, `Z` of the line `o` are common points of `a, a'` and of `b, b'` and of `c, c'`. -/
theorem dual (hW : finrank K W = 3) {o a b c a' b' c' : Submodule K W} (ho : finrank K o = 2)
    (ha : finrank K a = 2) (hb : finrank K b = 2) (hc : finrank K c = 2)
    (ha' : finrank K a' = 2) (hb' : finrank K b' = 2) (hc' : finrank K c' = 2)
    {X Y Z : ℙ K W} (hXY : X ≠ Y) (hYZ : Y ≠ Z) (hZX : Z ≠ X)
    (hXo : X.submodule ≤ o) (hYo : Y.submodule ≤ o) (hZo : Z.submodule ≤ o)
    (hXa : X.submodule ≤ a) (hXa' : X.submodule ≤ a') (hYb : Y.submodule ≤ b)
    (hYb' : Y.submodule ≤ b') (hZc : Z.submodule ≤ c) (hZc' : Z.submodule ≤ c')
    (hoa : o ≠ a) (hoa' : o ≠ a') (haa' : a ≠ a') (hob : o ≠ b) (hob' : o ≠ b') (hbb' : b ≠ b')
    (hoc : o ≠ c) (hoc' : o ≠ c') (hcc' : c ≠ c') :
    (finrank K ↥(a ⊓ b) = 1 ∧ finrank K ↥(a' ⊓ b') = 1 ∧ finrank K ↥(b ⊓ c) = 1 ∧
      finrank K ↥(b' ⊓ c') = 1 ∧ finrank K ↥(c ⊓ a) = 1 ∧ finrank K ↥(c' ⊓ a') = 1) ∧
    (∃! l : Submodule K W, finrank K l = 2 ∧ a ⊓ b ≤ l ∧ a' ⊓ b' ≤ l) ∧
    (∃! l : Submodule K W, finrank K l = 2 ∧ b ⊓ c ≤ l ∧ b' ⊓ c' ≤ l) ∧
    (∃! l : Submodule K W, finrank K l = 2 ∧ c ⊓ a ≤ l ∧ c' ⊓ a' ≤ l) ∧
    ∀ r p q : Submodule K W, finrank K r = 2 → finrank K p = 2 → finrank K q = 2 →
      a ⊓ b ≤ r → a' ⊓ b' ≤ r → b ⊓ c ≤ p → b' ⊓ c' ≤ p → c ⊓ a ≤ q → c' ⊓ a' ≤ q →
      ∃ T : ℙ K W, T.submodule ≤ r ∧ T.submodule ≤ p ∧ T.submodule ≤ q := by
  -- the seven lines are points of the dual plane
  obtain ⟨O, hO⟩ := exists_dual hW ho
  obtain ⟨A, hA⟩ := exists_dual hW ha
  obtain ⟨B, hB⟩ := exists_dual hW hb
  obtain ⟨C, hC⟩ := exists_dual hW hc
  obtain ⟨A', hA'⟩ := exists_dual hW ha'
  obtain ⟨B', hB'⟩ := exists_dual hW hb'
  obtain ⟨C', hC'⟩ := exists_dual hW hc'
  have ne : ∀ {P Q : ℙ K (Dual K W)} {l m : Submodule K W}, P.submodule = l.dualAnnihilator →
      Q.submodule = m.dualAnnihilator → l ≠ m → P ≠ Q := by
    rintro P Q l m hP hQ hlm rfl
    exact hlm (Subspace.dualAnnihilator_inj.1 (hP.symm.trans hQ))
  have le : ∀ {P : ℙ K (Dual K W)} {l : Submodule K W} {T : ℙ K W},
      P.submodule = l.dualAnnihilator → T.submodule ≤ l →
      P.submodule ≤ T.submodule.dualAnnihilator := by
    intro P l T hP hT
    rw [hP]
    exact ann_le_iff.2 hT
  have ne' : ∀ {S T : ℙ K W}, S ≠ T → S.submodule.dualAnnihilator ≠ T.submodule.dualAnnihilator :=
    fun h e => h (Projectivization.submodule_injective (Subspace.dualAnnihilator_inj.1 e))
  -- the theorem of Desargues in the dual plane; the lines through `o` belong to `X`, `Y`, `Z`
  obtain ⟨⟨n1, n2, n3, n4, n5, n6⟩, hR, hP, hQ, hl⟩ := Desargues.desargues
    (finrank_ann_point hW X) (finrank_ann_point hW Y) (finrank_ann_point hW Z)
    (ne' hXY) (ne' hYZ) (ne' hZX) (le hO hXo) (le hO hYo) (le hO hZo)
    (le hA hXa) (le hA' hXa') (le hB hYb) (le hB' hYb') (le hC hZc) (le hC' hZc')
    (ne hO hA hoa) (ne hO hA' hoa') (ne hA hA' haa') (ne hO hB hob) (ne hO hB' hob')
    (ne hB hB' hbb') (ne hO hC hoc) (ne hO hC' hoc') (ne hC hC' hcc')
  refine ⟨⟨finrank_inf hW hA hB n1, finrank_inf hW hA' hB' n2, finrank_inf hW hB hC n3,
      finrank_inf hW hB' hC' n4, finrank_inf hW hC hA n5, finrank_inf hW hC' hA' n6⟩,
    existsUnique_line hW hA hB hA' hB' hR, existsUnique_line hW hB hC hB' hC' hP,
    existsUnique_line hW hC hA hC' hA' hQ, ?_⟩
  -- three points of the dual plane on one line are three lines through one point
  intro r p q hr hp hq r1 r2 p1 p2 q1 q2
  obtain ⟨R, hR⟩ := exists_dual hW hr
  obtain ⟨P, hP⟩ := exists_dual hW hp
  obtain ⟨Q, hQ⟩ := exists_dual hW hq
  obtain ⟨L, hL, h1, h2, h3⟩ := hl P Q R
    (by rw [hR, hA, hB, ← ann_inf hW]; exact ann_le_iff.2 r1)
    (by rw [hR, hA', hB', ← ann_inf hW]; exact ann_le_iff.2 r2)
    (by rw [hP, hB, hC, ← ann_inf hW]; exact ann_le_iff.2 p1)
    (by rw [hP, hB', hC', ← ann_inf hW]; exact ann_le_iff.2 p2)
    (by rw [hQ, hC, hA, ← ann_inf hW]; exact ann_le_iff.2 q1)
    (by rw [hQ, hC', hA', ← ann_inf hW]; exact ann_le_iff.2 q2)
  obtain ⟨U, rfl⟩ := exists_ann hW L
  have hU : finrank K U = 1 := by
    have := finrank_ann hW U
    omega
  rw [hP, ann_le_iff] at h1
  rw [hQ, ann_le_iff] at h2
  rw [hR, ann_le_iff] at h3
  refine ⟨Projectivization.mk'' U hU, ?_, ?_, ?_⟩ <;> rw [Projectivization.submodule_mk''] <;>
    assumption

/-- Two corners of a triangle are different. -/
theorem corner_ne (hW : finrank K W = 3) {A B C : ℙ K W} (h : ¬ OnLine A B C) : A ≠ B := by
  rintro rfl
  have : FiniteDimensional K W := FiniteDimensional.of_finrank_pos (by omega)
  obtain ⟨L, hL, hS⟩ := exists_line hW (S := A.submodule ⊔ C.submodule) fun e => by
    have h1 := Submodule.finrank_add_le_finrank_add_finrank A.submodule C.submodule
    rw [e, finrank_top, hW, A.finrank_submodule, C.finrank_submodule] at h1
    omega
  exact h ⟨L, hL, le_sup_left.trans hS, le_sup_left.trans hS, le_sup_right.trans hS⟩

theorem OnLine.rotate {A B C : ℙ K W} (h : ¬ OnLine A B C) : ¬ OnLine B C A :=
  fun ⟨L, hL, h1, h2, h3⟩ => h ⟨L, hL, h3, h1, h2⟩

/-- Two sides of a triangle are different, and they meet in a corner only. -/
theorem side_ne {A B C : ℙ K W} (hBC : B ≠ C) (h : ¬ OnLine A B C) :
    B.submodule ⊔ C.submodule ≠ C.submodule ⊔ A.submodule := fun e =>
  h ⟨_, finrank_sup hBC, e ▸ le_sup_right, le_sup_left, le_sup_right⟩

/-- If exactly one line contains the points `C` and `C'`, and two lines contain `C`, then `C ≠ C'`. -/
theorem ne_of_existsUnique {C C' : ℙ K W} {m n a b a' b' : Submodule K W} (hm : finrank K m = 2)
    (hn : finrank K n = 2) (hmn : m ≠ n) (hCm : C.submodule ≤ m) (hCn : C.submodule ≤ n)
    (e : a ⊓ b = C.submodule) (e' : a' ⊓ b' = C'.submodule)
    (h : ∃! l : Submodule K W, finrank K l = 2 ∧ a ⊓ b ≤ l ∧ a' ⊓ b' ≤ l) : C ≠ C' := by
  rintro rfl
  rw [e, e'] at h
  exact hmn (h.unique ⟨hm, hCm, hCm⟩ ⟨hn, hCn, hCn⟩)

/-- Step 2, part (b): the converse of the theorem of Desargues, from part (a) for the sides. -/
theorem converse (hW : finrank K W = 3) {A B C A' B' C' : ℙ K W} (hT : ¬ OnLine A B C)
    (hT' : ¬ OnLine A' B' C')
    (h1 : B.submodule ⊔ C.submodule ≠ B'.submodule ⊔ C'.submodule)
    (h2 : C.submodule ⊔ A.submodule ≠ C'.submodule ⊔ A'.submodule)
    (h3 : A.submodule ⊔ B.submodule ≠ A'.submodule ⊔ B'.submodule)
    {X Y Z : ℙ K W}
    (hX : X.submodule ≤ B.submodule ⊔ C.submodule) (hX' : X.submodule ≤ B'.submodule ⊔ C'.submodule)
    (hY : Y.submodule ≤ C.submodule ⊔ A.submodule) (hY' : Y.submodule ≤ C'.submodule ⊔ A'.submodule)
    (hZ : Z.submodule ≤ A.submodule ⊔ B.submodule) (hZ' : Z.submodule ≤ A'.submodule ⊔ B'.submodule)
    (hXY : X ≠ Y) (hYZ : Y ≠ Z) (hZX : Z ≠ X) {o : Submodule K W} (ho : finrank K o = 2)
    (hXo : X.submodule ≤ o) (hYo : Y.submodule ≤ o) (hZo : Z.submodule ≤ o)
    (o1 : o ≠ B.submodule ⊔ C.submodule) (o2 : o ≠ C.submodule ⊔ A.submodule)
    (o3 : o ≠ A.submodule ⊔ B.submodule) (o1' : o ≠ B'.submodule ⊔ C'.submodule)
    (o2' : o ≠ C'.submodule ⊔ A'.submodule) (o3' : o ≠ A'.submodule ⊔ B'.submodule) :
    A ≠ A' ∧ B ≠ B' ∧ C ≠ C' ∧ ∃ T : ℙ K W, T.submodule ≤ A.submodule ⊔ A'.submodule ∧
      T.submodule ≤ B.submodule ⊔ B'.submodule ∧ T.submodule ≤ C.submodule ⊔ C'.submodule := by
  have hAB := corner_ne hW hT
  have hBC := corner_ne hW (OnLine.rotate hT)
  have hCA := corner_ne hW (OnLine.rotate (OnLine.rotate hT))
  have hAB' := corner_ne hW hT'
  have hBC' := corner_ne hW (OnLine.rotate hT')
  have hCA' := corner_ne hW (OnLine.rotate (OnLine.rotate hT'))
  obtain ⟨⟨f1, f2, f3, f4, f5, f6⟩, u1, u2, u3, h⟩ := dual hW ho (finrank_sup hBC)
    (finrank_sup hCA) (finrank_sup hAB) (finrank_sup hBC') (finrank_sup hCA') (finrank_sup hAB')
    hXY hYZ hZX hXo hYo hZo hX hX' hY hY' hZ hZ' o1 o1' h1 o2 o2' h2 o3 o3' h3
  -- the common point of two sides is a corner
  have corner : ∀ {P : ℙ K W} {l m : Submodule K W}, P.submodule ≤ l → P.submodule ≤ m →
      finrank K ↥(l ⊓ m) = 1 → l ⊓ m = P.submodule := by
    intro P l m hl hm hf
    have : FiniteDimensional K ↥(l ⊓ m) := FiniteDimensional.of_finrank_pos (by omega)
    exact (Submodule.eq_of_le_of_finrank_eq (le_inf hl hm) (P.finrank_submodule.trans hf.symm)).symm
  have eC := corner (P := C) le_sup_right le_sup_left f1
  have eC' := corner (P := C') le_sup_right le_sup_left f2
  have eA := corner (P := A) le_sup_right le_sup_left f3
  have eA' := corner (P := A') le_sup_right le_sup_left f4
  have eB := corner (P := B) le_sup_right le_sup_left f5
  have eB' := corner (P := B') le_sup_right le_sup_left f6
  have hC : C ≠ C' := ne_of_existsUnique (finrank_sup hBC) (finrank_sup hCA) (side_ne hBC hT)
    le_sup_right le_sup_left eC eC' u1
  have hA : A ≠ A' := ne_of_existsUnique (finrank_sup hCA) (finrank_sup hAB)
    (side_ne hCA (OnLine.rotate hT)) le_sup_right le_sup_left eA eA' u2
  have hB : B ≠ B' := ne_of_existsUnique (finrank_sup hAB) (finrank_sup hBC)
    (side_ne hAB (OnLine.rotate (OnLine.rotate hT))) le_sup_right le_sup_left eB eB' u3
  obtain ⟨T, t1, t2, t3⟩ := h _ _ _ (finrank_sup hC) (finrank_sup hA) (finrank_sup hB)
    (eC.le.trans le_sup_left) (eC'.le.trans le_sup_right) (eA.le.trans le_sup_left) (eA'.le.trans le_sup_right)
    (eB.le.trans le_sup_left) (eB'.le.trans le_sup_right)
  exact ⟨hA, hB, hC, T, t2, t3, t1⟩

/-- Certifies `x.geo.infinity.dual-desargues.solution`: part (a) and part (b). -/
theorem dual_desargues (hW : finrank K W = 3) :
    (∀ o a b c a' b' c' : Submodule K W, finrank K o = 2 → finrank K a = 2 → finrank K b = 2 →
      finrank K c = 2 → finrank K a' = 2 → finrank K b' = 2 → finrank K c' = 2 →
      ∀ X Y Z : ℙ K W, X ≠ Y → Y ≠ Z → Z ≠ X →
      X.submodule ≤ o → Y.submodule ≤ o → Z.submodule ≤ o →
      X.submodule ≤ a → X.submodule ≤ a' → Y.submodule ≤ b → Y.submodule ≤ b' →
      Z.submodule ≤ c → Z.submodule ≤ c' →
      o ≠ a → o ≠ a' → a ≠ a' → o ≠ b → o ≠ b' → b ≠ b' → o ≠ c → o ≠ c' → c ≠ c' →
      (finrank K ↥(a ⊓ b) = 1 ∧ finrank K ↥(a' ⊓ b') = 1 ∧ finrank K ↥(b ⊓ c) = 1 ∧
        finrank K ↥(b' ⊓ c') = 1 ∧ finrank K ↥(c ⊓ a) = 1 ∧ finrank K ↥(c' ⊓ a') = 1) ∧
      (∃! l : Submodule K W, finrank K l = 2 ∧ a ⊓ b ≤ l ∧ a' ⊓ b' ≤ l) ∧
      (∃! l : Submodule K W, finrank K l = 2 ∧ b ⊓ c ≤ l ∧ b' ⊓ c' ≤ l) ∧
      (∃! l : Submodule K W, finrank K l = 2 ∧ c ⊓ a ≤ l ∧ c' ⊓ a' ≤ l) ∧
      ∀ r p q : Submodule K W, finrank K r = 2 → finrank K p = 2 → finrank K q = 2 →
        a ⊓ b ≤ r → a' ⊓ b' ≤ r → b ⊓ c ≤ p → b' ⊓ c' ≤ p → c ⊓ a ≤ q → c' ⊓ a' ≤ q →
        ∃ T : ℙ K W, T.submodule ≤ r ∧ T.submodule ≤ p ∧ T.submodule ≤ q) ∧
    (∀ A B C A' B' C' : ℙ K W, ¬ OnLine A B C → ¬ OnLine A' B' C' →
      B.submodule ⊔ C.submodule ≠ B'.submodule ⊔ C'.submodule →
      C.submodule ⊔ A.submodule ≠ C'.submodule ⊔ A'.submodule →
      A.submodule ⊔ B.submodule ≠ A'.submodule ⊔ B'.submodule →
      ∀ X Y Z : ℙ K W,
      X.submodule ≤ B.submodule ⊔ C.submodule → X.submodule ≤ B'.submodule ⊔ C'.submodule →
      Y.submodule ≤ C.submodule ⊔ A.submodule → Y.submodule ≤ C'.submodule ⊔ A'.submodule →
      Z.submodule ≤ A.submodule ⊔ B.submodule → Z.submodule ≤ A'.submodule ⊔ B'.submodule →
      X ≠ Y → Y ≠ Z → Z ≠ X → ∀ o : Submodule K W, finrank K o = 2 →
      X.submodule ≤ o → Y.submodule ≤ o → Z.submodule ≤ o →
      o ≠ B.submodule ⊔ C.submodule → o ≠ C.submodule ⊔ A.submodule →
      o ≠ A.submodule ⊔ B.submodule → o ≠ B'.submodule ⊔ C'.submodule →
      o ≠ C'.submodule ⊔ A'.submodule → o ≠ A'.submodule ⊔ B'.submodule →
      A ≠ A' ∧ B ≠ B' ∧ C ≠ C' ∧ ∃ T : ℙ K W, T.submodule ≤ A.submodule ⊔ A'.submodule ∧
        T.submodule ≤ B.submodule ⊔ B'.submodule ∧
        T.submodule ≤ C.submodule ⊔ C'.submodule) := by
  constructor
  · intro o a b c a' b' c' ho ha hb hc ha' hb' hc' X Y Z h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12
      h13 h14 h15 h16 h17 h18 h19 h20 h21
    exact dual hW ho ha hb hc ha' hb' hc' h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16
      h17 h18 h19 h20 h21
  · intro A B C A' B' C' hT hT' h1 h2 h3 X Y Z hX hX' hY hY' hZ hZ' hXY hYZ hZX o ho hXo hYo hZo
      o1 o2 o3 o1' o2' o3'
    exact converse hW hT hT' h1 h2 h3 hX hX' hY hY' hZ hZ' hXY hYZ hZX ho hXo hYo hZo o1 o2 o3
      o1' o2' o3'

end Arche.Lessons.First.G1Infinity.DualDesargues
