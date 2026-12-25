import Arche.Developments.OffThePaper.Claim1
import Arche.Lessons.First.G1Infinity.DualDesargues

set_option autoImplicit false

/-!
Certificate for the claim `m3` of `dev.geo.infinity.duality.off-the-paper`, the six steps of the
section "The short ruler".

The conventions are those of the certificate of `geo.infinity.desargues`: a line is a subspace `l`
with `finrank K l = 2`, the point `P` lies on it if `P.submodule ≤ l`, and the line through two
different points `P`, `Q` is `P.submodule ⊔ Q.submodule`. The plane is `ℙ K W` with `finrank K W = 3`.
-/

namespace Arche.Developments.OffThePaper.Claim3

open scoped LinearAlgebra.Projectivization
open Module Arche.Lessons.First.G1Infinity Arche.Lessons.First.G1Infinity.CrossRatio
open Arche.Lessons.First.G1Infinity.Desargues Arche.Lessons.First.G1Infinity.Harmonic
open Arche.Developments.OffThePaper.Claim1

section
variable {K W : Type*} [Field K] [AddCommGroup W] [Module K W]

/-- The situation after step 5. `L ≠ M` are points that do not lie on the line `x`.
1. `B ≠ C` lie on `x`. 2. `A` lies on the lines `BL` and `CM`. 3. `l'` is another line through `L` and
`m'` another line through `M`, and `A'` is their common point. 4. `O` lies on the line `AA'`.
5. `B'` lies on `OB` and `l'`, and `C'` on `OC` and `m'`. -/
def Steps (x l' m' : Submodule K W) (L M B C A A' O B' C' : ℙ K W) : Prop :=
  (finrank K x = 2 ∧ finrank K l' = 2 ∧ finrank K m' = 2) ∧
  (L ≠ M ∧ ¬ L.submodule ≤ x ∧ ¬ M.submodule ≤ x) ∧
  (B ≠ C ∧ B.submodule ≤ x ∧ C.submodule ≤ x) ∧
  (A.submodule ≤ B.submodule ⊔ L.submodule ∧ A.submodule ≤ C.submodule ⊔ M.submodule) ∧
  ((L.submodule ≤ l' ∧ l' ≠ B.submodule ⊔ L.submodule) ∧
    (M.submodule ≤ m' ∧ m' ≠ C.submodule ⊔ M.submodule) ∧
    l' ≠ m' ∧ A'.submodule ≤ l' ∧ A'.submodule ≤ m') ∧
  O.submodule ≤ A.submodule ⊔ A'.submodule ∧
  (B'.submodule ≤ O.submodule ⊔ B.submodule ∧ B'.submodule ≤ l') ∧
  (C'.submodule ≤ O.submodule ⊔ C.submodule ∧ C'.submodule ≤ m')

/-- The conditions of the theorem of Desargues: `O, A, A'` are different, so are `O, B, B'` and
`O, C, C'`, and `OA`, `OB`, `OC` are three different lines. -/
def Seen (A B C A' B' C' O : ℙ K W) : Prop :=
  (O ≠ A ∧ O ≠ A' ∧ A ≠ A') ∧ (O ≠ B ∧ O ≠ B' ∧ B ≠ B') ∧ (O ≠ C ∧ O ≠ C' ∧ C ≠ C') ∧
  O.submodule ⊔ A.submodule ≠ O.submodule ⊔ B.submodule ∧
  O.submodule ⊔ B.submodule ≠ O.submodule ⊔ C.submodule ∧
  O.submodule ⊔ C.submodule ≠ O.submodule ⊔ A.submodule

/-- The lines `BL` and `CM` of step 2 are different, and their common point is not on `x`. -/
theorem step_two {x : Submodule K W} (hx : finrank K x = 2) {L M B C : ℙ K W}
    (hL : ¬ L.submodule ≤ x) (hM : ¬ M.submodule ≤ x) (hBC : B ≠ C) (hB : B.submodule ≤ x)
    (hC : C.submodule ≤ x) :
    B ≠ L ∧ C ≠ M ∧ B.submodule ⊔ L.submodule ≠ C.submodule ⊔ M.submodule ∧
      ∀ A : ℙ K W, A.submodule ≤ B.submodule ⊔ L.submodule →
        A.submodule ≤ C.submodule ⊔ M.submodule → ¬ A.submodule ≤ x := by
  have hBL : B ≠ L := fun e => hL (e ▸ hB)
  have hCM : C ≠ M := fun e => hM (e ▸ hC)
  have n1 : B.submodule ⊔ L.submodule ≠ x := fun e => hL (e ▸ le_sup_right)
  have n2 : C.submodule ⊔ M.submodule ≠ x := fun e => hM (e ▸ le_sup_right)
  refine ⟨hBL, hCM, fun e => n1 ?_, fun A h1 h2 h3 => hBC ?_⟩
  · rw [eq_sup hx hB hC hBC]
    exact eq_sup (finrank_sup hBL) le_sup_left (e ▸ le_sup_left) hBC
  · exact (common_unique (finrank_sup hBL) hx n1 h1 h3 le_sup_left hB).symm.trans
      (common_unique (finrank_sup hCM) hx n2 h2 h3 le_sup_left hC)

/-- Another line `l'` through `L` does not contain `B`. -/
theorem not_on {l' : Submodule K W} (hl : finrank K l' = 2) {B L : ℙ K W} (hBL : B ≠ L)
    (hL : L.submodule ≤ l') (h : l' ≠ B.submodule ⊔ L.submodule) : ¬ B.submodule ≤ l' :=
  fun hB => h (eq_sup hl hB hL hBL)

/-- If `A` lies on `BL`, `A'` and `B'` on `l'`, and `B'` on `OB`, then `OA = OB` gives `A' = B'`. -/
theorem lines_ne {l' : Submodule K W} (hl : finrank K l' = 2) {A B L A' O B' : ℙ K W} (hBL : B ≠ L)
    (hAB : A ≠ B) (hA : A.submodule ≤ B.submodule ⊔ L.submodule) (hL : L.submodule ≤ l')
    (h : l' ≠ B.submodule ⊔ L.submodule) (hA' : A'.submodule ≤ l') (hB' : B'.submodule ≤ l')
    (hOA : O ≠ A) (hA'O : A'.submodule ≤ O.submodule ⊔ A.submodule)
    (hB'O : B'.submodule ≤ O.submodule ⊔ B.submodule) (hne : A' ≠ B') :
    O.submodule ⊔ A.submodule ≠ O.submodule ⊔ B.submodule := by
  intro e
  have hn := finrank_sup hOA
  have e1 := eq_sup hn le_sup_right (e ▸ le_sup_right) hAB
  have e2 := eq_sup (finrank_sup hBL) hA le_sup_left hAB
  rw [← e, e1, ← e2] at hB'O
  rw [e1, ← e2] at hA'O
  exact hne ((common_unique hl (finrank_sup hBL) h hA' hA'O hL le_sup_right).trans
    (common_unique hl (finrank_sup hBL) h hB' hB'O hL le_sup_right).symm)

/-- `A'` lies on the line `OA`. -/
theorem on_ray {A A' O : ℙ K W} (hAA' : A ≠ A') (hOA : O ≠ A)
    (hO : O.submodule ≤ A.submodule ⊔ A'.submodule) :
    A'.submodule ≤ O.submodule ⊔ A.submodule := by
  rw [← eq_sup (finrank_sup hAA') hO le_sup_left hOA]
  exact le_sup_right

/-- Under the conditions of the theorem of Desargues the construction gives the point on `LM`. -/
theorem found {x l' m' : Submodule K W} {L M B C A A' O B' C' : ℙ K W}
    (h : Steps x l' m' L M B C A A' O B' C') (s : Seen A B C A' B' C' O) :
    B' ≠ C' ∧ B'.submodule ⊔ C'.submodule ≠ x ∧ L.submodule ⊔ M.submodule ≠ x ∧
      ∃ P : ℙ K W,
        (∀ Y : ℙ K W, (Y.submodule ≤ B'.submodule ⊔ C'.submodule ∧ Y.submodule ≤ x) ↔ Y = P) ∧
        (∀ Y : ℙ K W, (Y.submodule ≤ L.submodule ⊔ M.submodule ∧ Y.submodule ≤ x) ↔ Y = P) := by
  obtain ⟨⟨hx, hl, hm⟩, ⟨hLM, hLx, hMx⟩, ⟨hBC, hB, hC⟩, ⟨hA1, hA2⟩, ⟨⟨hL, -⟩, ⟨hM, -⟩, -, hA'l,
    hA'm⟩, hO, ⟨hB'O, hB'l⟩, hC'O, hC'm⟩ := h
  obtain ⟨⟨a1, a2, a3⟩, ⟨b1, b2, b3⟩, ⟨c1, c2, c3⟩, n1, n2, n3⟩ := s
  obtain ⟨hBL, hCM, -, hAx⟩ := step_two hx hLx hMx hBC hB hC
  have hAx := hAx A hA1 hA2
  have hAB : A ≠ B := fun e => hAx (e ▸ hB)
  have hCA : C ≠ A := fun e => hAx (e ▸ hC)
  obtain ⟨⟨-, d1, -, d2, -, d3⟩, -, ⟨P, ⟨p1, p2⟩, pu⟩, -, hl0⟩ := desargues (finrank_sup a1)
    (finrank_sup b1) (finrank_sup c1) n1 n2 n3 le_sup_left le_sup_left le_sup_left le_sup_right
    (on_ray a3 a1 hO) le_sup_right hB'O le_sup_right hC'O a1 a2 a3 b1 b2 b3 c1 c2 c3
  -- the sides of the two triangles
  have eAB := eq_sup (finrank_sup hBL) hA1 le_sup_left hAB
  have eCA := eq_sup (finrank_sup hCM) le_sup_left hA2 hCA
  have eA'B' := eq_sup hl hA'l hB'l d1
  have eC'A' := eq_sup hm hC'm hA'm d3
  have eBC := eq_sup hx hB hC hBC
  -- `L` is the common point of `AB` and `A'B'`, and `M` is that of `CA` and `C'A'`
  obtain ⟨l, hl2, q1, q2, q3⟩ := hl0 P M L (eAB ▸ le_sup_right) (eA'B' ▸ hL) p1 p2
    (eCA ▸ le_sup_right) (eC'A' ▸ hM)
  have hPLM : P.submodule ≤ L.submodule ⊔ M.submodule := eq_sup hl2 q3 q2 hLM ▸ q1
  have hLMx : L.submodule ⊔ M.submodule ≠ x := fun e => hLx (e ▸ le_sup_left)
  rw [← eBC] at p1 pu
  refine ⟨d2, fun e => b3 ?_, hLMx, P, fun Y => ⟨fun hY => pu Y ⟨hY.2, hY.1⟩, ?_⟩,
    fun Y => ⟨fun hY => common_unique (finrank_sup hLM) hx hLMx hY.1 hY.2 hPLM p1, ?_⟩⟩
  · exact (pu B ⟨hB, e ▸ hB⟩).trans (pu B' ⟨e ▸ le_sup_left, le_sup_left⟩).symm
  · rintro rfl
    exact ⟨p2, p1⟩
  · rintro rfl
    exact ⟨hPLM, p1⟩

/-- If `A'B'C'` is a triangle and `O` is none of `A, A', B', C'` and not on `x`, the conditions of the
theorem of Desargues hold. -/
theorem seen_of (hW : finrank K W = 3) {x l' m' : Submodule K W} {L M B C A A' O B' C' : ℙ K W}
    (h : Steps x l' m' L M B C A A' O B' C') (hT : ¬ OnLine A' B' C') (hOA : O ≠ A) (hOA' : O ≠ A')
    (hOB' : O ≠ B') (hOC' : O ≠ C') (hOx : ¬ O.submodule ≤ x) :
    ¬ OnLine A B C ∧ Seen A B C A' B' C' O := by
  obtain ⟨⟨hx, hl, hm⟩, ⟨hLM, hLx, hMx⟩, ⟨hBC, hB, hC⟩, ⟨hA1, hA2⟩, ⟨⟨hL, hl'⟩, ⟨hM, hm'⟩, -, hA'l,
    hA'm⟩, hO, ⟨hB'O, hB'l⟩, hC'O, hC'm⟩ := h
  obtain ⟨hBL, hCM, -, hAx⟩ := step_two hx hLx hMx hBC hB hC
  have hAx := hAx A hA1 hA2
  have hAB : A ≠ B := fun e => hAx (e ▸ hB)
  have hAC : A ≠ C := fun e => hAx (e ▸ hC)
  have hOB : O ≠ B := fun e => hOx (e ▸ hB)
  have hOC : O ≠ C := fun e => hOx (e ▸ hC)
  have hAA' : A ≠ A' := by
    rintro rfl
    exact hLM ((common_unique hl (finrank_sup hBL) hl' hA'l hA1 hL le_sup_right).symm.trans
      (common_unique hm (finrank_sup hCM) hm' hA'm hA2 hM le_sup_right))
  have hBB' : B ≠ B' := fun e => not_on hl hBL hL hl' (e ▸ hB'l)
  have hCC' : C ≠ C' := fun e => not_on hm hCM hM hm' (e ▸ hC'm)
  have r := on_ray hAA' hOA hO
  have t1 := DualDesargues.corner_ne hW hT
  have t2 := DualDesargues.corner_ne hW
    (DualDesargues.OnLine.rotate (DualDesargues.OnLine.rotate hT))
  refine ⟨fun ⟨n, hn, h1, h2, h3⟩ => hAx ?_, ⟨hOA, hOA', hAA'⟩, ⟨hOB, hOB', hBB'⟩,
    ⟨hOC, hOC', hCC'⟩, lines_ne hl hBL hAB hA1 hL hl' hA'l hB'l hOA r hB'O t1, fun e => hOx ?_,
    (lines_ne hm hCM hAC hA2 hM hm' hA'm hC'm hOA r hC'O t2.symm).symm⟩
  · rw [eq_sup hx hB hC hBC, ← eq_sup hn h2 h3 hBC]
    exact h1
  · rw [eq_sup hx hB hC hBC, ← eq_sup (finrank_sup hOB) le_sup_right (e ▸ le_sup_right) hBC]
    exact le_sup_left

end

section Example

/-- The line with the equation `ax + by + cz = 0` as a subspace. -/
theorem finrank_ker {u : Fin 3 → ℚ} (hu : u ≠ 0) : finrank ℚ (LinearMap.ker (coord u)) = 2 := by
  have h := (Dimension.hasDim_projFlat.1 (line_hasDim hu)).2
  omega

theorem on_ker {P : ℙ ℚ (Fin 3 → ℚ)} {w : Fin 3 → ℚ} (h : IsPt P w) (u : Fin 3 → ℚ) :
    P.submodule ≤ LinearMap.ker (coord u) ↔ u 0 * w 0 + u 1 * w 1 + u 2 * w 2 = 0 := by
  rw [h.le_iff, LinearMap.mem_ker, coord_apply]

/-- Two points are different if a line contains one of them and not the other. -/
theorem ne_of_ker {P Q : ℙ ℚ (Fin 3 → ℚ)} {v w : Fin 3 → ℚ} (hP : IsPt P v) (hQ : IsPt Q w)
    (u : Fin 3 → ℚ) (h : u 0 * v 0 + u 1 * v 1 + u 2 * v 2 ≠ 0)
    (h' : u 0 * w 0 + u 1 * w 1 + u 2 * w 2 = 0) : P ≠ Q := by
  rintro rfl
  exact h ((on_ker hP u).1 ((on_ker hQ u).2 h'))

theorem triangle {A B C : ℙ ℚ (Fin 3 → ℚ)} {l : Submodule ℚ (Fin 3 → ℚ)} (hl : finrank ℚ l = 2)
    (hAB : A ≠ B) (hA : A.submodule ≤ l) (hB : B.submodule ≤ l) (hC : ¬ C.submodule ≤ l) :
    ¬ OnLine A B C := fun ⟨n, hn, h1, h2, h3⟩ => hC (by
  rw [eq_sup hl hA hB hAB, ← eq_sup hn h1 h2 hAB]
  exact h3)

/-- A drawing over `ℚ`: in the affine coordinates `(X, Y)` the line `x` is `Y = 0`, and
`L = (0, 1)`, `M = (2, 2)`, `B = (0, 0)`, `C = (1, 0)`, `A = (0, -2)`, `l'` is `Y = X + 1`, `m'` is
`X = 2`, `A' = (2, 3)`. With `O = (2/5, -1)` all conditions hold. With `O = (4/5, 0)`, the point of
`AA'` on `x`, all of them hold except `O ∉ x`, and there `B'C'` is the line `x`. -/
theorem drawings :
    (∃ (x l' m' : Submodule ℚ (Fin 3 → ℚ)) (L M B C A A' O B' C' : ℙ ℚ (Fin 3 → ℚ)),
      Steps x l' m' L M B C A A' O B' C' ∧ ¬ OnLine A' B' C' ∧ (O ≠ A ∧ O ≠ A' ∧ O ≠ B' ∧ O ≠ C') ∧
        ¬ O.submodule ≤ x ∧ ¬ A.submodule ≤ L.submodule ⊔ M.submodule) ∧
    (∃ (x l' m' : Submodule ℚ (Fin 3 → ℚ)) (L M B C A A' O B' C' : ℙ ℚ (Fin 3 → ℚ)),
      Steps x l' m' L M B C A A' O B' C' ∧ ¬ OnLine A B C ∧ ¬ OnLine A' B' C' ∧
        (O ≠ A ∧ O ≠ B ∧ O ≠ C ∧ O ≠ A' ∧ O ≠ B' ∧ O ≠ C') ∧ O.submodule ≤ x ∧
        B'.submodule ⊔ C'.submodule = x) := by
  have pt : ∀ w : Fin 3 → ℚ, w ≠ 0 → ∃ P : ℙ ℚ (Fin 3 → ℚ), IsPt P w :=
    fun w h => ⟨_, h, rfl⟩
  obtain ⟨L, hL⟩ := pt ![0, 1, 1] (fun h => by simpa using congrFun h 1)
  obtain ⟨M, hM⟩ := pt ![2, 2, 1] (fun h => by simpa using congrFun h 1)
  obtain ⟨B, hB⟩ := pt ![0, 0, 1] (fun h => by simpa using congrFun h 2)
  obtain ⟨C, hC⟩ := pt ![1, 0, 1] (fun h => by simpa using congrFun h 0)
  obtain ⟨A, hA⟩ := pt ![0, -2, 1] (fun h => by simpa using congrFun h 1)
  obtain ⟨A', hA'⟩ := pt ![2, 3, 1] (fun h => by simpa using congrFun h 1)
  have x2 := finrank_ker (u := ![0, 1, 0]) (fun h => by simpa using congrFun h 1)
  have l2 := finrank_ker (u := ![1, -1, 1]) (fun h => by simpa using congrFun h 0)
  have m2 := finrank_ker (u := ![1, 0, -2]) (fun h => by simpa using congrFun h 0)
  have LM2 := finrank_ker (u := ![1, -2, 2]) (fun h => by simpa using congrFun h 0)
  have hLM : L ≠ M := ne_of_ker hL hM ![1, 0, -2] (by norm_num) (by norm_num)
  have hBC : B ≠ C := ne_of_ker hB hC ![1, 0, -1] (by norm_num) (by norm_num)
  have s1 : L ≠ M ∧ ¬ L.submodule ≤ LinearMap.ker (coord ![0, 1, 0]) ∧
      ¬ M.submodule ≤ LinearMap.ker (coord ![0, 1, 0]) :=
    ⟨hLM, by rw [on_ker hL]; norm_num, by rw [on_ker hM]; norm_num⟩
  have s2 : B ≠ C ∧ B.submodule ≤ LinearMap.ker (coord ![0, 1, 0]) ∧
      C.submodule ≤ LinearMap.ker (coord ![0, 1, 0]) :=
    ⟨hBC, by rw [on_ker hB]; norm_num, by rw [on_ker hC]; norm_num⟩
  have s3 : A.submodule ≤ B.submodule ⊔ L.submodule ∧ A.submodule ≤ C.submodule ⊔ M.submodule :=
    ⟨(hA.le_sup_iff hB hL).2 ⟨3, -2, by ext i; fin_cases i <;> norm_num⟩,
      (hA.le_sup_iff hC hM).2 ⟨2, -1, by ext i; fin_cases i <;> norm_num⟩⟩
  have Bl : ¬ B.submodule ≤ LinearMap.ker (coord ![1, -1, 1]) := by rw [on_ker hB]; norm_num
  have Cm : ¬ C.submodule ≤ LinearMap.ker (coord ![1, 0, -2]) := by rw [on_ker hC]; norm_num
  have Ll : L.submodule ≤ LinearMap.ker (coord ![1, -1, 1]) := by rw [on_ker hL]; norm_num
  have Lm : ¬ L.submodule ≤ LinearMap.ker (coord ![1, 0, -2]) := by rw [on_ker hL]; norm_num
  have A'l : A'.submodule ≤ LinearMap.ker (coord ![1, -1, 1]) := by rw [on_ker hA']; norm_num
  have s4 : (L.submodule ≤ LinearMap.ker (coord ![1, -1, 1]) ∧
        LinearMap.ker (coord ![1, -1, 1]) ≠ B.submodule ⊔ L.submodule) ∧
      (M.submodule ≤ LinearMap.ker (coord ![1, 0, -2]) ∧
        LinearMap.ker (coord ![1, 0, -2]) ≠ C.submodule ⊔ M.submodule) ∧
      LinearMap.ker (coord ![(1 : ℚ), -1, 1]) ≠ LinearMap.ker (coord ![1, 0, -2]) ∧
      A'.submodule ≤ LinearMap.ker (coord ![1, -1, 1]) ∧
      A'.submodule ≤ LinearMap.ker (coord ![1, 0, -2]) :=
    ⟨⟨Ll, fun e => Bl (e ▸ le_sup_left)⟩,
      ⟨by rw [on_ker hM]; norm_num, fun e => Cm (e ▸ le_sup_left)⟩, fun e => Lm (e ▸ Ll), A'l,
      by rw [on_ker hA']; norm_num⟩
  constructor
  · obtain ⟨O, hO⟩ := pt ![2, -5, 5] (fun h => by simpa using congrFun h 0)
    obtain ⟨B', hB'⟩ := pt ![-2, 5, 7] (fun h => by simpa using congrFun h 0)
    obtain ⟨C', hC'⟩ := pt ![6, 5, 3] (fun h => by simpa using congrFun h 0)
    have B'l : B'.submodule ≤ LinearMap.ker (coord ![1, -1, 1]) := by rw [on_ker hB']; norm_num
    refine ⟨_, _, _, L, M, B, C, A, A', O, B', C', ⟨⟨x2, l2, m2⟩, s1, s2, s3, s4, ?_, ⟨?_, B'l⟩, ?_, ?_⟩,
      triangle l2 ?_ A'l B'l ?_, ⟨?_, ?_, ?_, ?_⟩, ?_, ?_⟩
    · exact (hO.le_sup_iff hA hA').2 ⟨4, 1, by ext i; fin_cases i <;> norm_num⟩
    · exact (hB'.le_sup_iff hO hB).2 ⟨-1, 12, by ext i; fin_cases i <;> norm_num⟩
    · exact (hC'.le_sup_iff hO hC).2 ⟨-1, 8, by ext i; fin_cases i <;> norm_num⟩
    · rw [on_ker hC']; norm_num
    · exact (ne_of_ker hB' hA' ![1, 0, -2] (by norm_num) (by norm_num)).symm
    · rw [on_ker hC']; norm_num
    · exact ne_of_ker hO hA ![1, 0, 0] (by norm_num) (by norm_num)
    · exact ne_of_ker hO hA' ![1, 0, -2] (by norm_num) (by norm_num)
    · exact ne_of_ker hO hB' ![1, -1, 1] (by norm_num) (by norm_num)
    · exact ne_of_ker hO hC' ![1, 0, -2] (by norm_num) (by norm_num)
    · rw [on_ker hO]; norm_num
    · rw [← eq_sup LM2 ((on_ker hL _).2 (by norm_num)) ((on_ker hM _).2 (by norm_num)) hLM,
        on_ker hA]
      norm_num
  · obtain ⟨O, hO⟩ := pt ![4, 0, 5] (fun h => by simpa using congrFun h 0)
    obtain ⟨B', hB'⟩ := pt ![-1, 0, 1] (fun h => by simpa using congrFun h 0)
    obtain ⟨C', hC'⟩ := pt ![2, 0, 1] (fun h => by simpa using congrFun h 0)
    have B'l : B'.submodule ≤ LinearMap.ker (coord ![1, -1, 1]) := by rw [on_ker hB']; norm_num
    have hBC' : B' ≠ C' := ne_of_ker hB' hC' ![1, 0, -2] (by norm_num) (by norm_num)
    refine ⟨_, _, _, L, M, B, C, A, A', O, B', C', ⟨⟨x2, l2, m2⟩, s1, s2, s3, s4, ?_, ⟨?_, B'l⟩, ?_, ?_⟩,
      ?_, triangle l2 ?_ A'l B'l ?_, ⟨?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_⟩
    · exact (hO.le_sup_iff hA hA').2 ⟨3, 2, by ext i; fin_cases i <;> norm_num⟩
    · exact (hB'.le_sup_iff hO hB).2 ⟨-1 / 4, 9 / 4, by ext i; fin_cases i <;> norm_num⟩
    · exact (hC'.le_sup_iff hO hC).2 ⟨-1, 6, by ext i; fin_cases i <;> norm_num⟩
    · rw [on_ker hC']; norm_num
    · exact fun ⟨n, hn, h1, h2, h3⟩ => triangle x2 hBC s2.2.1 s2.2.2
        (by rw [on_ker hA]; norm_num) ⟨n, hn, h2, h3, h1⟩
    · exact (ne_of_ker hB' hA' ![1, 0, -2] (by norm_num) (by norm_num)).symm
    · rw [on_ker hC']; norm_num
    · exact ne_of_ker hO hA ![1, 0, 0] (by norm_num) (by norm_num)
    · exact ne_of_ker hO hB ![1, 0, 0] (by norm_num) (by norm_num)
    · exact ne_of_ker hO hC ![1, 0, -1] (by norm_num) (by norm_num)
    · exact ne_of_ker hO hA' ![1, 0, -2] (by norm_num) (by norm_num)
    · exact ne_of_ker hO hB' ![1, 0, 1] (by norm_num) (by norm_num)
    · exact ne_of_ker hO hC' ![1, 0, -2] (by norm_num) (by norm_num)
    · rw [on_ker hO]; norm_num
    · exact (eq_sup x2 ((on_ker hB' _).2 (by norm_num)) ((on_ker hC' _).2 (by norm_num)) hBC').symm

end Example

/-- The claim `m3`. -/
theorem certificate :
    (∀ (K W : Type*) [Field K] [AddCommGroup W] [Module K W], finrank K W = 3 →
      -- the steps can be done. Steps 1 and 2: `BL` and `CM` are lines with exactly one common point,
      -- and it is not on `x`
      (∀ (x : Submodule K W) (L M B C : ℙ K W), finrank K x = 2 → ¬ L.submodule ≤ x →
        ¬ M.submodule ≤ x → B ≠ C → B.submodule ≤ x → C.submodule ≤ x →
        (B ≠ L ∧ C ≠ M) ∧
        (∃! A : ℙ K W, A.submodule ≤ B.submodule ⊔ L.submodule ∧
          A.submodule ≤ C.submodule ⊔ M.submodule) ∧
        ∀ A : ℙ K W, A.submodule ≤ B.submodule ⊔ L.submodule →
          A.submodule ≤ C.submodule ⊔ M.submodule → ¬ A.submodule ≤ x) ∧
      -- step 3: two different lines have exactly one common point `A'`
      (∀ l' m' : Submodule K W, finrank K l' = 2 → finrank K m' = 2 → l' ≠ m' →
        ∃! A' : ℙ K W, A'.submodule ≤ l' ∧ A'.submodule ≤ m') ∧
      -- step 5: if `O ≠ B`, the line `OB` and the other line `l'` through `L` have exactly one common
      -- point `B'`; for `C'` the same with `C`, `M`, `m'`
      (∀ (l' : Submodule K W) (L B O : ℙ K W), finrank K l' = 2 → B ≠ L → L.submodule ≤ l' →
        l' ≠ B.submodule ⊔ L.submodule → O ≠ B →
        ∃! B' : ℙ K W, B'.submodule ≤ O.submodule ⊔ B.submodule ∧ B'.submodule ≤ l') ∧
      ∀ (x l' m' : Submodule K W) (L M B C A A' O B' C' : ℙ K W),
        Steps x l' m' L M B C A A' O B' C' →
        -- step 6: if `O, A, A'` and `O, B, B'` and `O, C, C'` are different and `OA`, `OB`, `OC` are
        -- three different lines, then `B'C'` is a line different from `x`, its only common point with
        -- `x` is a point `P`, and `P` is the only common point of `x` and `LM`
        (Seen A B C A' B' C' O →
          B' ≠ C' ∧ B'.submodule ⊔ C'.submodule ≠ x ∧ L.submodule ⊔ M.submodule ≠ x ∧
          ∃ P : ℙ K W,
            (∀ Y : ℙ K W,
              (Y.submodule ≤ B'.submodule ⊔ C'.submodule ∧ Y.submodule ≤ x) ↔ Y = P) ∧
            (∀ Y : ℙ K W,
              (Y.submodule ≤ L.submodule ⊔ M.submodule ∧ Y.submodule ≤ x) ↔ Y = P)) ∧
        -- these conditions hold if `A'B'C'` is a triangle, `O` is none of `A, A', B', C'` and `O` is
        -- not on `x`; and then `ABC` is a triangle, too
        (¬ OnLine A' B' C' → O ≠ A → O ≠ A' → O ≠ B' → O ≠ C' → ¬ O.submodule ≤ x →
          ¬ OnLine A B C ∧ Seen A B C A' B' C' O)) ∧
    -- over `ℚ` all these conditions can be met, with `A` not on `LM`
    (∃ (x l' m' : Submodule ℚ (Fin 3 → ℚ)) (L M B C A A' O B' C' : ℙ ℚ (Fin 3 → ℚ)),
      Steps x l' m' L M B C A A' O B' C' ∧ ¬ OnLine A B C ∧ ¬ OnLine A' B' C' ∧
        Seen A B C A' B' C' O ∧ ¬ O.submodule ≤ x ∧
        ¬ A.submodule ≤ L.submodule ⊔ M.submodule) ∧
    -- the condition that `O` is not on `x` cannot be left out: here both triangles are triangles and
    -- `O` is none of their corners, but `O` is on `x` and `B'C'` is the line `x` itself
    (∃ (x l' m' : Submodule ℚ (Fin 3 → ℚ)) (L M B C A A' O B' C' : ℙ ℚ (Fin 3 → ℚ)),
      Steps x l' m' L M B C A A' O B' C' ∧ ¬ OnLine A B C ∧ ¬ OnLine A' B' C' ∧
        (O ≠ A ∧ O ≠ B ∧ O ≠ C ∧ O ≠ A' ∧ O ≠ B' ∧ O ≠ C') ∧ O.submodule ≤ x ∧
        B'.submodule ⊔ C'.submodule = x) := by
  refine ⟨?_, ?_, drawings.2⟩
  · intro K W _ _ _ hW
    refine ⟨?_, fun l' m' hl hm h => meet hW hl hm h, ?_, ?_⟩
    · intro x L M B C hx hL hM hBC hB hC
      obtain ⟨h1, h2, h3, h4⟩ := step_two hx hL hM hBC hB hC
      exact ⟨⟨h1, h2⟩, meet hW (finrank_sup h1) (finrank_sup h2) h3, h4⟩
    · intro l' L B O hl hBL hL h hOB
      exact meet hW (finrank_sup hOB) hl fun e => not_on hl hBL hL h (e ▸ le_sup_right)
    · exact fun x l' m' L M B C A A' O B' C' h => ⟨found h, seen_of hW h⟩
  · obtain ⟨x, l', m', L, M, B, C, A, A', O, B', C', h, hT, ⟨h1, h2, h3, h4⟩, h5, h6⟩ := drawings.1
    obtain ⟨t, s⟩ := seen_of (by simp) h hT h1 h2 h3 h4 h5
    exact ⟨x, l', m', L, M, B, C, A, A', O, B', C', h, t, hT, s, h5, h6⟩

end Arche.Developments.OffThePaper.Claim3
