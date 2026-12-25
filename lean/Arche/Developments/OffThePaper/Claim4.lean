import Arche.Lessons.First.G1Infinity.DualDesargues
import Arche.Lessons.First.G1Affine.Lines

set_option autoImplicit false

/-!
Certificate for the claim `m4` of `dev.geo.infinity.duality.off-the-paper`: the right column of the
table in "Read it again", and the pause after it.

The plane is `ℙ K W` with `finrank K W = 3`. A line is a subspace `l` of `W` with `finrank K l = 2`,
and the point `P` lies on it if `P.submodule ≤ l`. The affine plane `A` with the direction `V` and the
origin `O` lies in the projective plane `ℙ K (K × V)`: the point `R` becomes `hat O R = K (1, R - O)`.
-/

namespace Arche.Developments.OffThePaper.Claim4

open scoped LinearAlgebra.Projectivization
open Module Arche.Lessons.First.G1Infinity Arche.Lessons.First.G1Infinity.CrossRatio
open Arche.Lessons.First.G1Infinity.DualDesargues Arche.Lessons.First.G1Infinity.Desargues
open Arche.Lessons.First.G1Affine.Lines (line self_mem_line line_rebase line_smul)

section Plane
variable {K W : Type*} [Field K] [AddCommGroup W] [Module K W]

/-- The point `P` lies on the line `l`. -/
def On (P : ℙ K W) (l : Submodule K W) : Prop := P.submodule ≤ l

/-- The six steps of the right column of the table, for the given lines `l`, `m` and the given point
`X`, with the conditions on the choices. The points `U = b ∩ l`, `V = c ∩ m`, `P`, `Q`, `T = a ∩ a'`,
`D = o ∩ b`, `E = o ∩ c` and `Y = b' ∩ c'` have no name in the table, except as such common points. -/
structure Drawing (l m : Submodule K W) (X : ℙ K W) (b c a a' o b' c' : Submodule K W)
    (U V P Q T D E Y : ℙ K W) : Prop where
  /-- all letters `b, c, a, a', o, b', c'` are lines -/
  lines : finrank K b = 2 ∧ finrank K c = 2 ∧ finrank K a = 2 ∧ finrank K a' = 2 ∧
    finrank K o = 2 ∧ finrank K b' = 2 ∧ finrank K c' = 2
  /-- 1. Choose two lines `b`, `c` through `X`. -/
  step1 : On X b ∧ On X c ∧ b ≠ c
  /-- 2. The point `U` of `b` and `l` and the point `V` of `c` and `m` are joined by `a`. -/
  step2 : (On U b ∧ On U l) ∧ (On V c ∧ On V m) ∧ On U a ∧ On V a
  /-- 3. Another point `P` on `l` and another one `Q` on `m` are joined by `a'`. -/
  step3 : (On P l ∧ P ≠ U) ∧ (On Q m ∧ Q ≠ V) ∧ P ≠ Q ∧ On P a' ∧ On Q a'
  /-- 4. Choose a line `o` through the point `T` of `a` and `a'`. -/
  step4 : On T a ∧ On T a' ∧ On T o
  /-- 5. The point `D` of `o` and `b` and the point `P` are joined by `b'`. The same for `c'`. -/
  step5 : (On D o ∧ On D b ∧ On D b' ∧ On P b') ∧ (On E o ∧ On E c ∧ On E c' ∧ On Q c')
  /-- 6. The point `Y` of `b'` and `c'`; it is joined to `X`. -/
  step6 : On Y b' ∧ On Y c'
  /-- The line `o` goes through none of the five points that were there before. -/
  free : ¬ On X o ∧ ¬ On U o ∧ ¬ On V o ∧ ¬ On P o ∧ ¬ On Q o

/-- The six steps of the right column of the table, without a condition on the line `o`: these are the
fields of `Drawing` except the last one. -/
structure Steps (l m : Submodule K W) (X : ℙ K W) (b c a a' o b' c' : Submodule K W)
    (U V P Q T D E Y : ℙ K W) : Prop where
  /-- all letters `b, c, a, a', o, b', c'` are lines -/
  lines : finrank K b = 2 ∧ finrank K c = 2 ∧ finrank K a = 2 ∧ finrank K a' = 2 ∧
    finrank K o = 2 ∧ finrank K b' = 2 ∧ finrank K c' = 2
  /-- 1. Choose two lines `b`, `c` through `X`. -/
  step1 : On X b ∧ On X c ∧ b ≠ c
  /-- 2. The point `U` of `b` and `l` and the point `V` of `c` and `m` are joined by `a`. -/
  step2 : (On U b ∧ On U l) ∧ (On V c ∧ On V m) ∧ On U a ∧ On V a
  /-- 3. Another point `P` on `l` and another one `Q` on `m` are joined by `a'`. -/
  step3 : (On P l ∧ P ≠ U) ∧ (On Q m ∧ Q ≠ V) ∧ P ≠ Q ∧ On P a' ∧ On Q a'
  /-- 4. Choose a line `o` through the point `T` of `a` and `a'`. -/
  step4 : On T a ∧ On T a' ∧ On T o
  /-- 5. The point `D` of `o` and `b` and the point `P` are joined by `b'`. The same for `c'`. -/
  step5 : (On D o ∧ On D b ∧ On D b' ∧ On P b') ∧ (On E o ∧ On E c ∧ On E c' ∧ On Q c')
  /-- 6. The point `Y` of `b'` and `c'`; it is joined to `X`. -/
  step6 : On Y b' ∧ On Y c'

/-- The conditions of the page: `a, b, c` do not go through one point, nor do `a', b', c'`, and `o` is
none of these six lines and does not go through `X`. -/
def PageConditions (X : ℙ K W) (b c a a' o b' c' : Submodule K W) : Prop :=
  (¬ ∃ Z : ℙ K W, On Z a ∧ On Z b ∧ On Z c) ∧ (¬ ∃ Z : ℙ K W, On Z a' ∧ On Z b' ∧ On Z c') ∧
  (o ≠ a ∧ o ≠ b ∧ o ≠ c ∧ o ≠ a' ∧ o ≠ b' ∧ o ≠ c') ∧ ¬ On X o

/-- If the common part of two lines is a point, it is any point that lies on both. -/
theorem corner {P : ℙ K W} {l m : Submodule K W} (hl : On P l) (hm : On P m)
    (hf : finrank K ↥(l ⊓ m) = 1) : l ⊓ m = P.submodule := by
  have : FiniteDimensional K ↥(l ⊓ m) := FiniteDimensional.of_finrank_pos (by omega)
  exact (Submodule.eq_of_le_of_finrank_eq (le_inf hl hm) (P.finrank_submodule.trans hf.symm)).symm

/-- A common part of dimension 1 is a point. -/
theorem exists_point {U : Submodule K W} (h : finrank K U = 1) : ∃ P : ℙ K W, U = P.submodule :=
  ⟨Projectivization.mk'' U h, (Projectivization.submodule_mk'' _ _).symm⟩

/-- Through two different points there is exactly one line. -/
theorem one_line {P Q : ℙ K W} (h : P ≠ Q) :
    ∃! l : Submodule K W, finrank K l = 2 ∧ On P l ∧ On Q l :=
  ⟨P.submodule ⊔ Q.submodule, ⟨finrank_sup h, le_sup_left, le_sup_right⟩,
    fun _ hl => eq_sup hl.1 hl.2.1 hl.2.2 h⟩

/-- Two different lines have exactly one common point. -/
theorem one_point (hW : finrank K W = 3) {l m : Submodule K W} (hl : finrank K l = 2)
    (hm : finrank K m = 2) (h : l ≠ m) : ∃! P : ℙ K W, On P l ∧ On P m := by
  obtain ⟨p, hp⟩ := exists_dual hW hl
  obtain ⟨q, hq⟩ := exists_dual hW hm
  have hpq : p ≠ q := by
    rintro rfl
    exact h (Subspace.dualAnnihilator_inj.1 (hp.symm.trans hq))
  obtain ⟨P, hP⟩ := exists_point (finrank_inf hW hp hq hpq)
  exact ⟨P, ⟨hP.ge.trans inf_le_left, hP.ge.trans inf_le_right⟩,
    fun Q hQ => common_unique hl hm h hQ.1 hQ.2 (hP.ge.trans inf_le_left) (hP.ge.trans inf_le_right)⟩

/-- One half of the step from the conditions of the page to those of `Drawing`: the line `o` contains
neither the first point `U` on `l` nor the second one `P`. The other half is the same with the letters
of `m`. -/
theorem free_half (hW : finrank K W = 3) {l : Submodule K W} (hl : finrank K l = 2) {X : ℙ K W}
    (hXl : ¬ On X l) {b a a' o b' c' : Submodule K W} {U P T D : ℙ K W} (hb : finrank K b = 2)
    (ha : finrank K a = 2) (ha' : finrank K a' = 2) (ho : finrank K o = 2) (hb' : finrank K b' = 2)
    (hc' : finrank K c' = 2) (Xb : On X b) (Ub : On U b) (Ul : On U l) (Ua : On U a) (Pl : On P l)
    (hPU : P ≠ U) (Pa' : On P a') (Ta : On T a) (Ta' : On T a') (To : On T o) (Do : On D o)
    (Db : On D b) (Db' : On D b') (Pb' : On P b')
    (hn : ¬ ∃ Z : ℙ K W, On Z a' ∧ On Z b' ∧ On Z c') (hoa : o ≠ a) (hob : o ≠ b)
    (hob' : o ≠ b') : ¬ On U o ∧ ¬ On P o := by
  constructor
  · intro Uo
    -- then `T = U`, as `o` and `a` are different, and `a'` contains `U` and `P`, so `a' = l`
    obtain rfl := common_unique ho ha hoa Uo Ua To Ta
    -- and `D = U`, so `b'` contains `U` and `P` as well, and `a' = b'`
    obtain rfl := common_unique ho hb hob Uo Ub Do Db
    have e : a' = b' := (eq_sup ha' Pa' Ta' hPU).trans (eq_sup hb' Pb' Db' hPU).symm
    by_cases h : b' = c'
    · exact hn ⟨P, Pa', Pb', h ▸ Pb'⟩
    · obtain ⟨Z, ⟨h1, h2⟩, -⟩ := one_point hW hb' hc' h
      exact hn ⟨Z, e ▸ h1, h1, h2⟩
  · intro Po
    by_cases hDP : D = P
    · -- then `b` contains `P` and `U`, so `b = l`, but `X` is on `b` and not on `l`
      subst hDP
      exact hXl ((eq_sup hb Db Ub hPU).trans (eq_sup hl Pl Ul hPU).symm ▸ Xb)
    · -- otherwise `o` and `b'` both contain `D` and `P`
      exact hob' ((eq_sup ho Do Po hDP).trans (eq_sup hb' Db' Pb' hDP).symm)

/-- The conditions of the page imply those of `Drawing`. -/
theorem drawing_of_page (hW : finrank K W = 3) {l m : Submodule K W} (hl : finrank K l = 2)
    (hm : finrank K m = 2) {X : ℙ K W} (hXl : ¬ On X l) (hXm : ¬ On X m)
    {b c a a' o b' c' : Submodule K W} {U V P Q T D E Y : ℙ K W}
    (h : Steps l m X b c a a' o b' c' U V P Q T D E Y) (h' : PageConditions X b c a a' o b' c') :
    Drawing l m X b c a a' o b' c' U V P Q T D E Y := by
  obtain ⟨-, hn, ⟨hoa, hob, hoc, -, hob', hoc'⟩, hXo⟩ := h'
  refine ⟨h.lines, h.step1, h.step2, h.step3, h.step4, h.step5, h.step6, ?_⟩
  obtain ⟨⟨hb, hc, ha, ha', ho, hb', hc'⟩, ⟨Xb, Xc, -⟩, ⟨⟨Ub, Ul⟩, ⟨Vc, Vm⟩, Ua, Va⟩,
    ⟨⟨Pl, hPU⟩, ⟨Qm, hQV⟩, -, Pa', Qa'⟩, ⟨Ta, Ta', To⟩,
    ⟨⟨Do, Db, Db', Pb'⟩, Eo, Ec, Ec', Qc'⟩, -⟩ := h
  obtain ⟨h1, h2⟩ := free_half hW hl hXl hb ha ha' ho hb' hc' Xb Ub Ul Ua Pl hPU Pa' Ta Ta' To Do Db
    Db' Pb' hn hoa hob hob'
  obtain ⟨h3, h4⟩ := free_half hW hm hXm hc ha ha' ho hc' hb' Xc Vc Vm Va Qm hQV Qa' Ta Ta' To Eo Ec
    Ec' Qc' (fun ⟨Z, z1, z2, z3⟩ => hn ⟨Z, z1, z3, z2⟩) hoa hoc hoc'
  exact ⟨hXo, h1, h3, h2, h4⟩

/-- Conversely the conditions of `Drawing` imply those of the page. -/
theorem page_of_drawing {l m : Submodule K W} {X : ℙ K W} (hXl : ¬ On X l) (hXm : ¬ On X m)
    {b c a a' o b' c' : Submodule K W} {U V P Q T D E Y : ℙ K W}
    (h : Drawing l m X b c a a' o b' c' U V P Q T D E Y) :
    Steps l m X b c a a' o b' c' U V P Q T D E Y ∧ PageConditions X b c a a' o b' c' := by
  refine ⟨⟨h.lines, h.step1, h.step2, h.step3, h.step4, h.step5, h.step6⟩, ?_⟩
  obtain ⟨⟨hb, hc, ha, ha', ho, hb', hc'⟩, ⟨Xb, Xc, hbc⟩, ⟨⟨Ub, Ul⟩, ⟨Vc, Vm⟩, Ua, Va⟩,
    ⟨-, -, hPQ, Pa', Qa'⟩, ⟨Ta, Ta', To⟩, ⟨⟨Do, Db, Db', Pb'⟩, Eo, Ec, Ec', Qc'⟩, -,
    Xo, Uo, Vo, Po, Qo⟩ := h
  have hUc : ¬ On U c := fun h => hXl (common_unique hb hc hbc Ub h Xb Xc ▸ Ul)
  have hVb : ¬ On V b := fun h => hXm (common_unique hb hc hbc h Vc Xb Xc ▸ Vm)
  have hab : a ≠ b := by rintro rfl; exact hVb Va
  have hac : a ≠ c := by rintro rfl; exact hUc Ua
  have hoa' : o ≠ a' := by rintro rfl; exact Po Pa'
  have hTD : T ≠ D := by
    rintro rfl
    exact Uo (common_unique ha hb hab Ua Ub Ta Db ▸ To)
  have hTE : T ≠ E := by
    rintro rfl
    exact Vo (common_unique ha hc hac Va Vc Ta Ec ▸ To)
  refine ⟨fun ⟨Z, z1, z2, z3⟩ => hUc (common_unique ha hb hab z1 z2 Ua Ub ▸ z3),
    fun ⟨Z, z1, z2, z3⟩ => ?_, ⟨?_, ?_, ?_, hoa', ?_, ?_⟩, Xo⟩
  · by_cases e : a' = b'
    · exact hoa' ((eq_sup ho To Do hTD).trans (eq_sup ha' Ta' (e ▸ Db') hTD).symm)
    · -- the common point is `P`, and so `c'` is the line `PQ`, which is `a'`
      have Pc' : On P c' := common_unique ha' hb' e z1 z2 Pa' Pb' ▸ z3
      have e' : a' = c' := (eq_sup ha' Pa' Qa' hPQ).trans (eq_sup hc' Pc' Qc' hPQ).symm
      exact hoa' ((eq_sup ho To Eo hTE).trans (eq_sup ha' Ta' (e' ▸ Ec') hTE).symm)
  · rintro rfl; exact Uo Ua
  · rintro rfl; exact Uo Ub
  · rintro rfl; exact Vo Vc
  · rintro rfl; exact Po Pb'
  · rintro rfl; exact Qo Qc'

/-- The six steps are possible, and the last line goes through the common point of `l` and `m`. -/
theorem drawing_right (hW : finrank K W = 3) {l m : Submodule K W} (hl : finrank K l = 2)
    (hm : finrank K m = 2) (hlm : l ≠ m) {X : ℙ K W} (hXl : ¬ On X l) (hXm : ¬ On X m)
    {b c a a' o b' c' : Submodule K W} {U V P Q T D E Y : ℙ K W}
    (h : Drawing l m X b c a a' o b' c' U V P Q T D E Y) :
    (b ≠ l ∧ c ≠ m ∧ U ≠ V ∧ a ≠ a' ∧ o ≠ b ∧ o ≠ c ∧ D ≠ P ∧ E ≠ Q ∧ b' ≠ c' ∧ X ≠ Y) ∧
    ∀ S : ℙ K W, On S l → On S m → ∀ n : Submodule K W, finrank K n = 2 → On X n → On Y n →
      On S n := by
  obtain ⟨⟨hb, hc, ha, ha', ho, hb', hc'⟩, ⟨Xb, Xc, hbc⟩, ⟨⟨Ub, Ul⟩, ⟨Vc, Vm⟩, Ua, Va⟩,
    ⟨⟨Pl, hPU⟩, ⟨Qm, hQV⟩, -, Pa', Qa'⟩, ⟨Ta, Ta', To⟩,
    ⟨⟨Do, Db, Db', Pb'⟩, Eo, Ec, Ec', Qc'⟩, ⟨Yb', Yc'⟩, Xo, Uo, Vo, Po, Qo⟩ := h
  have hbl : b ≠ l := by rintro rfl; exact hXl Xb
  have hcm : c ≠ m := by rintro rfl; exact hXm Xc
  have hUX : U ≠ X := by rintro rfl; exact hXl Ul
  have hVX : V ≠ X := by rintro rfl; exact hXm Vm
  have hUc : ¬ On U c := fun h => hUX (common_unique hb hc hbc Ub h Xb Xc)
  have hVb : ¬ On V b := fun h => hVX (common_unique hb hc hbc h Vc Xb Xc)
  have hUV : U ≠ V := by rintro rfl; exact hVb Ub
  have hab : a ≠ b := by rintro rfl; exact hVb Va
  have hac : a ≠ c := by rintro rfl; exact hUc Ua
  have haa' : a ≠ a' := by
    rintro rfl
    exact hlm (((eq_sup hl Pl Ul hPU).trans (eq_sup ha Pa' Ua hPU).symm).trans
      ((eq_sup ha Qa' Va hQV).trans (eq_sup hm Qm Vm hQV).symm))
  have hbb' : b ≠ b' := by
    rintro rfl
    exact hbl ((eq_sup hb Pb' Ub hPU).trans (eq_sup hl Pl Ul hPU).symm)
  have hcc' : c ≠ c' := by
    rintro rfl
    exact hcm ((eq_sup hc Qc' Vc hQV).trans (eq_sup hm Qm Vm hQV).symm)
  have hoa : o ≠ a := by rintro rfl; exact Uo Ua
  have hoa' : o ≠ a' := by rintro rfl; exact Po Pa'
  have hob : o ≠ b := by rintro rfl; exact Uo Ub
  have hob' : o ≠ b' := by rintro rfl; exact Po Pb'
  have hoc : o ≠ c := by rintro rfl; exact Vo Vc
  have hoc' : o ≠ c' := by rintro rfl; exact Qo Qc'
  have hTD : T ≠ D := by
    rintro rfl
    exact Uo (common_unique ha hb hab Ua Ub Ta Db ▸ To)
  have hDE : D ≠ E := by
    rintro rfl
    exact Xo (common_unique hb hc hbc Xb Xc Db Ec ▸ Do)
  have hET : E ≠ T := by
    rintro rfl
    exact Vo (common_unique ha hc hac Va Vc Ta Ec ▸ To)
  have hDP : D ≠ P := by rintro rfl; exact Po Do
  have hEQ : E ≠ Q := by rintro rfl; exact Qo Eo
  -- the theorem of Desargues in the plane of lines
  obtain ⟨⟨f1, f2, f3, f4, f5, f6⟩, -, u, -, H⟩ := dual hW ho ha hb hc ha' hb' hc' hTD hDE hET
    To Do Eo Ta Ta' Db Db' Ec Ec' hoa hoa' haa' hob hob' hbb' hoc hoc' hcc'
  have eX := corner Xb Xc f3
  have eY := corner Yb' Yc' f4
  have hbc' : b' ≠ c' := by
    rintro rfl
    rw [inf_idem] at f4
    omega
  refine ⟨⟨hbl, hcm, hUV, haa', hob, hoc, hDP, hEQ, hbc',
    ne_of_existsUnique hb hc hbc Xb Xc eX eY u⟩, fun S Sl Sm n hn Xn Yn => ?_⟩
  obtain ⟨S', h1, h2, h3⟩ := H l n m hl hn hm ((corner Ua Ub f1).le.trans Ul)
    ((corner Pa' Pb' f2).le.trans Pl) (eX.le.trans Xn) (eY.le.trans Yn)
    ((corner Vc Va f5).le.trans Vm) ((corner Qc' Qa' f6).le.trans Qm)
  exact common_unique hl hm hlm Sl Sm h1 h3 ▸ h2

/-- The converse of the theorem of Desargues, in the words of the pause. -/
theorem converse (hW : finrank K W = 3) {a b c a' b' c' o : Submodule K W} (ha : finrank K a = 2)
    (hb : finrank K b = 2) (hc : finrank K c = 2) (ha' : finrank K a' = 2) (hb' : finrank K b' = 2)
    (hc' : finrank K c' = 2) (ho : finrank K o = 2) {R S T : ℙ K W} (hR : a ⊓ a' = R.submodule)
    (hS : b ⊓ b' = S.submodule) (hT : c ⊓ c' = T.submodule) (hRS : R ≠ S) (hST : S ≠ T)
    (hTR : T ≠ R) (Ro : On R o) (So : On S o) (To : On T o)
    (h1 : o ≠ a) (h2 : o ≠ b) (h3 : o ≠ c) (h1' : o ≠ a') (h2' : o ≠ b') (h3' : o ≠ c') :
    ∃ A B C A' B' C' : ℙ K W,
      (b ⊓ c = A.submodule ∧ c ⊓ a = B.submodule ∧ a ⊓ b = C.submodule) ∧
      (b' ⊓ c' = A'.submodule ∧ c' ⊓ a' = B'.submodule ∧ a' ⊓ b' = C'.submodule) ∧
      (A ≠ A' ∧ B ≠ B' ∧ C ≠ C') ∧
      ∃ Z : ℙ K W, On Z (A.submodule ⊔ A'.submodule) ∧ On Z (B.submodule ⊔ B'.submodule) ∧
        On Z (C.submodule ⊔ C'.submodule) := by
  have ne : ∀ {l l' : Submodule K W} {R : ℙ K W}, finrank K l = 2 → l ⊓ l' = R.submodule →
      l ≠ l' := by
    rintro l l' R hl e rfl
    rw [inf_idem] at e
    rw [e, R.finrank_submodule] at hl
    omega
  obtain ⟨⟨f1, f2, f3, f4, f5, f6⟩, u1, u2, u3, H⟩ := dual hW ho ha hb hc ha' hb' hc' hRS hST hTR
    Ro So To (hR.ge.trans inf_le_left) (hR.ge.trans inf_le_right) (hS.ge.trans inf_le_left)
    (hS.ge.trans inf_le_right) (hT.ge.trans inf_le_left) (hT.ge.trans inf_le_right)
    h1 h1' (ne ha hR) h2 h2' (ne hb hS) h3 h3' (ne hc hT)
  obtain ⟨C, eC⟩ := exists_point f1
  obtain ⟨C', eC'⟩ := exists_point f2
  obtain ⟨A, eA⟩ := exists_point f3
  obtain ⟨A', eA'⟩ := exists_point f4
  obtain ⟨B, eB⟩ := exists_point f5
  obtain ⟨B', eB'⟩ := exists_point f6
  have hC : C ≠ C' := ne_of_existsUnique ha hb (ne ha eC) (eC.ge.trans inf_le_left)
    (eC.ge.trans inf_le_right) eC eC' u1
  have hA : A ≠ A' := ne_of_existsUnique hb hc (ne hb eA) (eA.ge.trans inf_le_left)
    (eA.ge.trans inf_le_right) eA eA' u2
  have hB : B ≠ B' := ne_of_existsUnique hc ha (ne hc eB) (eB.ge.trans inf_le_left)
    (eB.ge.trans inf_le_right) eB eB' u3
  obtain ⟨Z, z1, z2, z3⟩ := H _ _ _ (finrank_sup hC) (finrank_sup hA) (finrank_sup hB)
    (eC.le.trans le_sup_left) (eC'.le.trans le_sup_right) (eA.le.trans le_sup_left)
    (eA'.le.trans le_sup_right) (eB.le.trans le_sup_left) (eB'.le.trans le_sup_right)
  exact ⟨A, B, C, A', B', C', ⟨eA, eB, eC⟩, ⟨eA', eB', eC'⟩, ⟨hA, hB, hC⟩, Z, z2, z3, z1⟩

end Plane

section Affine
variable {K V A : Type*} [Field K] [AddCommGroup V] [Module K V] [AddTorsor V A]

/-- The projective line that belongs to the affine line `P + K v`: it is spanned by the point `P` and
by the point at infinity `K (0, v)`. -/
def bar (O P : A) (v : V) : Submodule K (K × V) := Submodule.span K {((1 : K), P -ᵥ O), ((0 : K), v)}

theorem mem_bar {O P : A} {v : V} {x : K × V} :
    x ∈ bar O P v ↔ ∃ s t : K, s • ((1 : K), P -ᵥ O) + t • ((0 : K), v) = x :=
  Submodule.mem_span_pair

/-- The affine points of the projective line are the points of the affine line. -/
theorem on_bar {O P R : A} {v : V} : On (hat (K := K) O R) (bar O P v) ↔ R ∈ line K P v := by
  rw [On, (isPt_hat O R).le_iff, mem_bar]
  constructor
  · rintro ⟨s, t, h⟩
    have h1 : s = 1 := by simpa using congrArg Prod.fst h
    have h2 : s • (P -ᵥ O) + t • v = R -ᵥ O := by simpa using congrArg Prod.snd h
    refine ⟨t, ?_⟩
    rw [h1, one_smul] at h2
    rw [← vsub_vadd R O, ← h2, add_comm, add_vadd, vsub_vadd]
  · rintro ⟨t, rfl⟩
    refine ⟨1, t, ?_⟩
    rw [vadd_vsub_assoc]
    ext
    · simp
    · simp [add_comm]

theorem finrank_bar (O P : A) {v : V} (hv : v ≠ 0) : finrank K (bar (K := K) O P v) = 2 := by
  have h0 : ((0 : K), v) ≠ 0 := fun h => hv (congrArg Prod.snd h)
  have hI : IsPt (Projectivization.mk K ((0 : K), v) h0) ((0 : K), v) := ⟨h0, rfl⟩
  have h := finrank_sup (infinity_ne_hat hI O P).symm
  rwa [(isPt_hat O P).sup hI] at h

/-- The point at infinity lies on the projective lines of all parallels. -/
theorem on_infinity {S : ℙ K (K × V)} {v : V} (hS : IsPt S ((0 : K), v)) (O P : A) :
    On S (bar O P v) :=
  (hS.le_iff _).2 (Submodule.subset_span (by simp))

/-- If `l` and `m` are parallel, the drawing gives the parallel through `X`. -/
theorem parallel (hV : finrank K V = 2) (O : A) {P Q x : A} {v : V} (hv : v ≠ 0)
    (hPQ : line K P v ≠ line K Q v) (hxl : x ∉ line K P v) (hxm : x ∉ line K Q v)
    {b c a a' o b' c' : Submodule K (K × V)} {U U' R R' T D E Y : ℙ K (K × V)}
    (h : Drawing (bar O P v) (bar O Q v) (hat O x) b c a a' o b' c' U U' R R' T D E Y) :
    hat O x ≠ Y ∧
    (∀ n : Submodule K (K × V), finrank K n = 2 → On (hat O x) n → On Y n → n = bar O x v) ∧
    ∀ y : A, Y = hat O y → x ≠ y ∧ line K x (y -ᵥ x) = line K x v := by
  have : FiniteDimensional K V := .of_finrank_pos (by omega)
  have hW : finrank K (K × V) = 3 := by rw [finrank_prod, finrank_self, hV]
  have hne : bar (K := K) O P v ≠ bar O Q v := fun e =>
    hPQ (Set.ext fun R => by rw [← on_bar (O := O), e, on_bar])
  obtain ⟨⟨-, -, -, -, -, -, -, -, -, hXY⟩, H⟩ := drawing_right hW (finrank_bar O P hv)
    (finrank_bar O Q hv) hne (mt on_bar.1 hxl) (mt on_bar.1 hxm) h
  have h0 : ((0 : K), v) ≠ 0 := fun h => hv (congrArg Prod.snd h)
  have hI : IsPt (Projectivization.mk K ((0 : K), v) h0) ((0 : K), v) := ⟨h0, rfl⟩
  have key : ∀ n : Submodule K (K × V), finrank K n = 2 → On (hat O x) n → On Y n →
      n = bar O x v := fun n hn Xn Yn =>
    (one_line (infinity_ne_hat hI O x).symm).unique
      ⟨hn, Xn, H _ (on_infinity hI O P) (on_infinity hI O Q) n hn Xn Yn⟩
      ⟨finrank_bar O x hv, on_bar.2 (self_mem_line x v), on_infinity hI O x⟩
  refine ⟨hXY, key, ?_⟩
  rintro y rfl
  have hxy : x ≠ y := fun e => hXY (e ▸ rfl)
  refine ⟨hxy, ?_⟩
  have hy : On (hat (K := K) O y) (bar O x v) := by
    rw [← key _ (finrank_sup hXY) le_sup_left le_sup_right]
    exact le_sup_right
  obtain ⟨t, rfl⟩ : y ∈ line K x v := on_bar.1 hy
  have ht : t ≠ 0 := by
    rintro rfl
    exact hxy (by rw [zero_smul, zero_vadd])
  rw [vadd_vsub, line_smul (K := K) x v ht]

end Affine

section Example

/-- The line `r + s x + t y = 0` of the plane `ℚ²`, as a line of the projective plane. -/
def eqn (r s t : ℚ) : Submodule ℚ (ℚ × ℚ × ℚ) :=
  LinearMap.ker (r • LinearMap.fst ℚ ℚ (ℚ × ℚ) +
    s • (LinearMap.fst ℚ ℚ ℚ ∘ₗ LinearMap.snd ℚ ℚ (ℚ × ℚ)) +
    t • (LinearMap.snd ℚ ℚ ℚ ∘ₗ LinearMap.snd ℚ ℚ (ℚ × ℚ)))

theorem mem_eqn {r s t : ℚ} {x : ℚ × ℚ × ℚ} :
    x ∈ eqn r s t ↔ r * x.1 + s * x.2.1 + t * x.2.2 = 0 := by
  simp [eqn]

/-- The point `(x, y)` of the plane `ℚ²`. -/
def pt (x y : ℚ) : ℙ ℚ (ℚ × ℚ × ℚ) := hat ((0, 0) : ℚ × ℚ) (x, y)

theorem on_eqn {r s t x y : ℚ} : On (pt x y) (eqn r s t) ↔ r + s * x + t * y = 0 := by
  rw [On, pt, (isPt_hat _ _).le_iff, mem_eqn]
  simp

theorem pt_ne {x y x' y' : ℚ} (h : x ≠ x' ∨ y ≠ y') : pt x y ≠ pt x' y' := by
  intro e
  have := hat_injective _ e
  rw [Prod.mk.injEq] at this
  tauto

theorem finrank_eqn {r s t : ℚ} (h : r ≠ 0 ∨ s ≠ 0 ∨ t ≠ 0) : finrank ℚ (eqn r s t) = 2 := by
  have h1 := LinearMap.finrank_range_add_finrank_ker (r • LinearMap.fst ℚ ℚ (ℚ × ℚ) +
    s • (LinearMap.fst ℚ ℚ ℚ ∘ₗ LinearMap.snd ℚ ℚ (ℚ × ℚ)) +
    t • (LinearMap.snd ℚ ℚ ℚ ∘ₗ LinearMap.snd ℚ ℚ (ℚ × ℚ)))
  rw [LinearMap.range_eq_top.2 (LinearMap.surjective fun h0 => ?_), finrank_top, finrank_self,
    finrank_prod, finrank_prod, finrank_self] at h1
  · change 1 + finrank ℚ (eqn r s t) = _ at h1
    omega
  · have e1 := LinearMap.congr_fun h0 (1, 0, 0)
    have e2 := LinearMap.congr_fun h0 (0, 1, 0)
    have e3 := LinearMap.congr_fun h0 (0, 0, 1)
    simp at e1 e2 e3
    tauto

/-- The horizontal line through `(0, y)`. -/
theorem bar_eq (y : ℚ) : bar ((0, 0) : ℚ × ℚ) (0, y) ((1, 0) : ℚ × ℚ) = eqn (-y) 0 1 := by
  have hv : ((1, 0) : ℚ × ℚ) ≠ 0 := by simp
  have h2 := finrank_eqn (r := -y) (s := 0) (t := 1) (by simp)
  refine Submodule.eq_of_le_of_finrank_eq ?_ ((finrank_bar _ _ hv).trans h2.symm)
  rw [bar, Submodule.span_le]
  rintro x (rfl | rfl) <;> exact mem_eqn.2 (by simp)

/-- An example with parallel lines: `l` is `y = 0`, `m` is `y = 3`, and `X = (0, 1)`. The last line
joins `X` to `Y = (1, 1)`. -/
theorem example_drawing :
    Drawing (bar ((0, 0) : ℚ × ℚ) (0, 0) ((1, 0) : ℚ × ℚ))
      (bar ((0, 0) : ℚ × ℚ) (0, 3) ((1, 0) : ℚ × ℚ)) (hat ((0, 0) : ℚ × ℚ) (0, 1))
      (eqn 0 1 0) (eqn 1 1 (-1)) (eqn 0 3 (-2)) (eqn 9 (-3) (-2)) (eqn 3 1 (-2)) (eqn 3 (-1) (-2))
      (eqn 1 (-1) 0) (pt 0 0) (pt 2 3) (pt 3 0) (pt 1 3) (pt (3 / 2) (9 / 4)) (pt 0 (3 / 2))
      (pt 1 2) (hat ((0, 0) : ℚ × ℚ) (1, 1)) := by
  rw [bar_eq, bar_eq]
  change Drawing _ _ (pt 0 1) _ _ _ _ _ _ _ _ _ _ _ _ _ _ (pt 1 1)
  have hbc : eqn 0 1 0 ≠ eqn 1 1 (-1) := fun e => by
    have h : On (pt 0 0) (eqn 0 1 0) := on_eqn.2 (by norm_num)
    rw [e, on_eqn] at h
    norm_num at h
  constructor
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> exact finrank_eqn (by norm_num)
  · exact ⟨on_eqn.2 (by norm_num), on_eqn.2 (by norm_num), hbc⟩
  · simp only [on_eqn]; norm_num
  · refine ⟨⟨on_eqn.2 (by norm_num), pt_ne (by norm_num)⟩,
      ⟨on_eqn.2 (by norm_num), pt_ne (by norm_num)⟩, pt_ne (by norm_num),
      on_eqn.2 (by norm_num), on_eqn.2 (by norm_num)⟩
  · simp only [on_eqn]; norm_num
  · simp only [on_eqn]; norm_num
  · simp only [on_eqn]; norm_num
  · simp only [on_eqn]; norm_num

end Example

/-- The claim `m4`. -/
theorem certificate :
    (∀ (K W : Type*) [Field K] [AddCommGroup W] [Module K W], finrank K W = 3 →
      -- each step has one result: two different points have exactly one line, and two different lines
      -- have exactly one common point
      (∀ P Q : ℙ K W, P ≠ Q → ∃! l : Submodule K W, finrank K l = 2 ∧ On P l ∧ On Q l) ∧
      (∀ l m : Submodule K W, finrank K l = 2 → finrank K m = 2 → l ≠ m →
        ∃! P : ℙ K W, On P l ∧ On P m) ∧
      -- the point off the paper: `l`, `m` are different lines, and `X` lies on neither
      (∀ l m : Submodule K W, finrank K l = 2 → finrank K m = 2 → l ≠ m →
        ∀ X : ℙ K W, ¬ On X l → ¬ On X m →
        ∀ (b c a a' o b' c' : Submodule K W) (U V P Q T D E Y : ℙ K W),
        Drawing l m X b c a a' o b' c' U V P Q T D E Y →
        -- the lines whose common point is used are different, and so are the points that are joined
        (b ≠ l ∧ c ≠ m ∧ U ≠ V ∧ a ≠ a' ∧ o ≠ b ∧ o ≠ c ∧ D ≠ P ∧ E ≠ Q ∧ b' ≠ c' ∧ X ≠ Y) ∧
        -- the line through `X` and `Y = b' ∩ c'` goes through the common point `S` of `l` and `m`
        ∀ S : ℙ K W, On S l → On S m → ∀ n : Submodule K W, finrank K n = 2 → On X n → On Y n →
          On S n) ∧
      -- the conditions of the page are enough for this. If the six steps are done, then the following
      -- two are the same: the lines `a, b, c` do not go through one point, nor do `a', b', c'`, and
      -- `o` is none of these six lines and does not go through `X`; or, as in `Drawing`, `o` goes
      -- through none of the five points that were there before
      (∀ l m : Submodule K W, finrank K l = 2 → finrank K m = 2 → l ≠ m →
        ∀ X : ℙ K W, ¬ On X l → ¬ On X m →
        ∀ (b c a a' o b' c' : Submodule K W) (U V P Q T D E Y : ℙ K W),
        (Steps l m X b c a a' o b' c' U V P Q T D E Y ∧ PageConditions X b c a a' o b' c' ↔
          Drawing l m X b c a a' o b' c' U V P Q T D E Y) ∧
        -- and so, under the conditions of the page, the last line goes through the point of `l` and `m`
        (Steps l m X b c a a' o b' c' U V P Q T D E Y → PageConditions X b c a a' o b' c' →
          X ≠ Y ∧ ∀ S : ℙ K W, On S l → On S m →
            ∀ n : Submodule K W, finrank K n = 2 → On X n → On Y n → On S n)) ∧
      -- the converse of the theorem of Desargues, for the sides `a, b, c` and `a', b', c'`
      ∀ a b c a' b' c' o : Submodule K W, finrank K a = 2 → finrank K b = 2 → finrank K c = 2 →
        finrank K a' = 2 → finrank K b' = 2 → finrank K c' = 2 → finrank K o = 2 →
        -- the common points of corresponding sides are three different points of the line `o`
        ∀ R S T : ℙ K W, a ⊓ a' = R.submodule → b ⊓ b' = S.submodule → c ⊓ c' = T.submodule →
        R ≠ S → S ≠ T → T ≠ R → On R o → On S o → On T o →
        -- `o` is none of the six sides
        o ≠ a → o ≠ b → o ≠ c → o ≠ a' → o ≠ b' → o ≠ c' →
        -- then there are the corners, corresponding corners are different, and the lines that join
        -- them go through one point `Z`
        ∃ A B C A' B' C' : ℙ K W,
          (b ⊓ c = A.submodule ∧ c ⊓ a = B.submodule ∧ a ⊓ b = C.submodule) ∧
          (b' ⊓ c' = A'.submodule ∧ c' ⊓ a' = B'.submodule ∧ a' ⊓ b' = C'.submodule) ∧
          (A ≠ A' ∧ B ≠ B' ∧ C ≠ C') ∧
          ∃ Z : ℙ K W, On Z (A.submodule ⊔ A'.submodule) ∧ On Z (B.submodule ⊔ B'.submodule) ∧
            On Z (C.submodule ⊔ C'.submodule)) ∧
    -- the affine plane `A`, with the lines `P + K v`; `bar O P v` is the projective line that
    -- belongs to `P + K v`
    (∀ (K V A : Type*) [Field K] [AddCommGroup V] [Module K V] [AddTorsor V A],
      finrank K V = 2 → ∀ (O P : A) (v : V), v ≠ 0 →
      (finrank K (bar (K := K) O P v) = 2 ∧
        ∀ R : A, On (hat (K := K) O R) (bar O P v) ↔ R ∈ line K P v) ∧
      -- `l = P + K v` and `m = Q + K v` are parallel and different, and `x` lies on neither
      ∀ Q x : A, line K P v ≠ line K Q v → x ∉ line K P v → x ∉ line K Q v →
        ∀ (b c a a' o b' c' : Submodule K (K × V)) (U U' R R' T D E Y : ℙ K (K × V)),
        Drawing (bar O P v) (bar O Q v) (hat O x) b c a a' o b' c' U U' R R' T D E Y →
        -- the last line of the drawing is the projective line of the parallel `x + K v`
        hat O x ≠ Y ∧
        (∀ n : Submodule K (K × V), finrank K n = 2 → On (hat O x) n → On Y n → n = bar O x v) ∧
        -- and if `b'` and `c'` meet in the affine point `y`, the affine line through `x` and `y` is
        -- this parallel
        ∀ y : A, Y = hat O y → x ≠ y ∧ line K x (y -ᵥ x) = line K x v) ∧
    -- the conditions can be met: an example in `ℚ²` with `l : y = 0`, `m : y = 3`, `x = (0, 1)`, and
    -- there `b'` and `c'` meet in the affine point `(1, 1)`
    ∃ (b c a a' o b' c' : Submodule ℚ (ℚ × ℚ × ℚ)) (U V P Q T D E : ℙ ℚ (ℚ × ℚ × ℚ)),
      Drawing (bar ((0, 0) : ℚ × ℚ) (0, 0) ((1, 0) : ℚ × ℚ))
        (bar ((0, 0) : ℚ × ℚ) (0, 3) ((1, 0) : ℚ × ℚ)) (hat ((0, 0) : ℚ × ℚ) (0, 1))
        b c a a' o b' c' U V P Q T D E (hat ((0, 0) : ℚ × ℚ) (1, 1)) := by
  refine ⟨?_, ?_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, example_drawing⟩
  · intro K W _ _ _ hW
    refine ⟨fun P Q => one_line, fun l m => one_point hW, ?_, ?_, ?_⟩
    · intro l m hl hm hlm X hXl hXm b c a a' o b' c' U V P Q T D E Y h
      exact drawing_right hW hl hm hlm hXl hXm h
    · intro l m hl hm hlm X hXl hXm b c a a' o b' c' U V P Q T D E Y
      refine ⟨⟨fun h => drawing_of_page hW hl hm hXl hXm h.1 h.2, page_of_drawing hXl hXm⟩,
        fun h h' => ?_⟩
      have d := drawing_of_page hW hl hm hXl hXm h h'
      obtain ⟨⟨-, -, -, -, -, -, -, -, -, h1⟩, h2⟩ := drawing_right hW hl hm hlm hXl hXm d
      exact ⟨h1, h2⟩
    · intro a b c a' b' c' o ha hb hc ha' hb' hc' ho R S T hR hS hT hRS hST hTR Ro So To h1 h2 h3
        h1' h2' h3'
      exact converse hW ha hb hc ha' hb' hc' ho hR hS hT hRS hST hTR Ro So To h1 h2 h3 h1' h2' h3'
  · intro K V A _ _ _ _ hV O P v hv
    refine ⟨⟨finrank_bar O P hv, fun R => on_bar⟩, ?_⟩
    intro Q x hPQ hxl hxm b c a a' o b' c' U U' R R' T D E Y h
    exact parallel hV O hv hPQ hxl hxm h

end Arche.Developments.OffThePaper.Claim4
