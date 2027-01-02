import Arche.Lessons.Next.N10Table.SharedC

/-!
geo.table.pascal-converse.proof: two products of three sides of the hexagon are cubic forms, and a
combination of them has four zeros on the line `m` through `X`, `Y`, `Z`. What is left after division
by the linear form of `m` has degree two.
-/

namespace Arche.Lessons.Next.N10Table.PascalConverse
open MvPolynomial Matrix
open Arche.Lessons.PlaneCurves
open Basic Lines Conics Rules SharedC
noncomputable section
variable {k : Type*} [Field k]

/-- No line contains three of the points `p 0, …, p 5`. In particular they are different. -/
def NoThree (p : Fin 6 → Plane k) : Prop :=
  ∀ a : Fin 3 → k, a ≠ 0 → ∀ i j l : Fin 6, i ≠ j → j ≠ l → i ≠ l →
    ¬ (On a (p i) ∧ On a (p j) ∧ On a (p l))

section
variable {p : Fin 6 → Plane k} (gen : NoThree p)
include gen

lemma inj : Function.Injective p := by
  intro i j h
  by_contra hij
  obtain ⟨l, hl⟩ : ∃ l, i ≠ l ∧ j ≠ l :=
    (by decide : ∀ i j : Fin 6, ∃ l, i ≠ l ∧ j ≠ l) i j
  by_cases e : p i = p l
  · -- all three are equal, and any line through this point will do
    obtain ⟨a, ha, h0⟩ : ∃ a : Fin 3 → k, a ≠ 0 ∧ On a (p i) := by
      by_cases h2 : (p i).rep 2 = 0
      · exact ⟨![0, 0, 1], fun h => by simpa using congrFun h 2, by
          rw [on_iff]; simp [dotProduct, Fin.sum_univ_three, h2]⟩
      · exact ⟨![(p i).rep 2, 0, -(p i).rep 0], fun h => h2 (by simpa using congrFun h 0), by
          rw [on_iff]; simp [dotProduct, Fin.sum_univ_three]; ring⟩
    exact gen a ha i j l hij hl.2 hl.1 ⟨h0, h ▸ h0, e ▸ h0⟩
  · exact gen _ (side_ne e) i j l hij hl.2 hl.1 ⟨on_left _ _, h ▸ on_left _ _, on_right _ _⟩

lemma s_ne {i j : Fin 6} (h : i ≠ j) : side (p i) (p j) ≠ 0 := side_ne ((inj gen).ne h)

lemma off {i j l : Fin 6} (ij : i ≠ j) (jl : j ≠ l) (il : i ≠ l) : ¬ On (side (p i) (p j)) (p l) :=
  fun h => gen _ (s_ne gen ij) i j l ij jl il ⟨on_left _ _, on_right _ _, h⟩

/-- Two sides with a common corner meet only there. -/
lemma corner {i j l : Fin 6} (ij : i ≠ j) (jl : j ≠ l) (il : i ≠ l) {W : Plane k}
    (h1 : On (side (p i) (p j)) W) (h2 : On (side (p j) (p l)) W) : W = p j := by
  by_contra h
  exact off gen ij jl il
    (On.of_same h (s_ne gen jl) h1 (on_right _ _) h2 (on_left _ _) (on_right _ _))

variable {X Y Z : Plane k}
  (hX : On (side (p 0) (p 1)) X ∧ On (side (p 3) (p 4)) X)
  (hY : On (side (p 1) (p 2)) Y ∧ On (side (p 4) (p 5)) Y)
  (hZ : On (side (p 2) (p 3)) Z ∧ On (side (p 5) (p 0)) Z)
include hX hY

/-- Step 1. The points `X`, `Y`, `Z` are different. -/
lemma step_one (hZ : On (side (p 2) (p 3)) Z ∧ On (side (p 5) (p 0)) Z) :
    X ≠ Y ∧ X ≠ Z ∧ Y ≠ Z := by
  refine ⟨?_, ?_, ?_⟩
  · rintro rfl
    have e := corner gen (by decide) (by decide) (by decide) hX.1 hY.1
    exact off gen (i := 3) (j := 4) (l := 1) (by decide) (by decide) (by decide) (e ▸ hX.2)
  · rintro rfl
    have e := corner gen (by decide) (by decide) (by decide) hZ.2 hX.1
    exact off gen (i := 3) (j := 4) (l := 0) (by decide) (by decide) (by decide) (e ▸ hX.2)
  · rintro rfl
    have e := corner gen (by decide) (by decide) (by decide) hY.1 hZ.1
    exact off gen (i := 4) (j := 5) (l := 2) (by decide) (by decide) (by decide) (e ▸ hY.2)

/-- Step 2. No `p i` lies on the line `m` through `X`, `Y`, `Z`. -/
lemma step_two {m : Fin 3 → k} (hm : m ≠ 0) (mX : On m X) (mY : On m Y) : ∀ i, ¬ On m (p i) := by
  -- first, `m` is none of the lines `p₁p₂`, `p₄p₅`, `p₂p₃`, `p₅p₆`
  have n12 : ¬ On (side (p 0) (p 1)) Y := fun h => by
    have e := corner gen (by decide) (by decide) (by decide) h hY.1
    exact off gen (i := 4) (j := 5) (l := 1) (by decide) (by decide) (by decide) (e ▸ hY.2)
  have n45 : ¬ On (side (p 3) (p 4)) Y := fun h => by
    have e := corner gen (by decide) (by decide) (by decide) h hY.2
    exact off gen (i := 1) (j := 2) (l := 4) (by decide) (by decide) (by decide) (e ▸ hY.1)
  have n23 : ¬ On (side (p 1) (p 2)) X := fun h => by
    have e := corner gen (by decide) (by decide) (by decide) hX.1 h
    exact off gen (i := 3) (j := 4) (l := 1) (by decide) (by decide) (by decide) (e ▸ hX.2)
  have n56 : ¬ On (side (p 4) (p 5)) X := fun h => by
    have e := corner gen (by decide) (by decide) (by decide) hX.2 h
    exact off gen (i := 0) (j := 1) (l := 4) (by decide) (by decide) (by decide) (e ▸ hX.1)
  -- `m` contains two points of a side, so it is equal to it
  have eqX {i j l : Fin 6} (il : On m (p l)) (hl : X ≠ p l) (s1 : On (side (p i) (p j)) X)
      (s2 : On (side (p i) (p j)) (p l)) : On (side (p i) (p j)) Y :=
    On.of_same hl hm s1 s2 mX il mY
  have eqY {i j l : Fin 6} (il : On m (p l)) (hl : Y ≠ p l) (s1 : On (side (p i) (p j)) Y)
      (s2 : On (side (p i) (p j)) (p l)) : On (side (p i) (p j)) X :=
    On.of_same hl hm s1 s2 mY il mX
  intro i hi
  fin_cases i
  · refine n12 (eqX hi ?_ hX.1 (on_left _ _)); rintro rfl
    exact off gen (by decide) (by decide) (by decide) hX.2
  · refine n12 (eqX hi ?_ hX.1 (on_right _ _)); rintro rfl
    exact off gen (by decide) (by decide) (by decide) hX.2
  · refine n23 (eqY hi ?_ hY.1 (on_right _ _)); rintro rfl
    exact off gen (by decide) (by decide) (by decide) hY.2
  · refine n45 (eqX hi ?_ hX.2 (on_left _ _)); rintro rfl
    exact off gen (by decide) (by decide) (by decide) hX.1
  · refine n45 (eqX hi ?_ hX.2 (on_right _ _)); rintro rfl
    exact off gen (by decide) (by decide) (by decide) hX.1
  · refine n56 (eqY hi ?_ hY.2 (on_right _ _)); rintro rfl
    exact off gen (by decide) (by decide) (by decide) hY.1

omit hX hY in
/-- Step 3, the fourth point. The five lines from `p₁` to the other points are different, so they meet
`m` in five points, and one of these is not `X`, `Y` or `Z`. -/
lemma fourth {m : Fin 3 → k} (hm : m ≠ 0) (h0 : ¬ On m (p 0)) (X Y Z : Plane k) :
    ∃ r, On m r ∧ r ≠ X ∧ r ≠ Y ∧ r ≠ Z := by
  classical
  have s0 (j : Fin 5) : side (p 0) (p j.succ) ≠ 0 := s_ne gen (Fin.succ_ne_zero j).symm
  have (j : Fin 5) : ∃ R, On (side (p 0) (p j.succ)) R ∧ On m R := by
    obtain ⟨R, hR, -⟩ := exists_meet (a := side (p 0) (p j.succ)) (b := m) (fun h => h0 (by
      obtain ⟨c, hc⟩ := parallel hm h
      have nc : c ≠ 0 := by rintro rfl; exact s0 j (by rw [hc, zero_smul])
      have := on_iff.1 (on_left (p 0) (p j.succ))
      rw [hc, smul_dotProduct, smul_eq_mul] at this
      exact on_iff.2 ((mul_eq_zero.1 this).resolve_left nc)))
    exact ⟨R, hR⟩
  choose R h1 h2 using this
  have Rinj : Function.Injective R := by
    intro i j h
    by_contra hij
    have n0 : p 0 ≠ R i := fun e => h0 (e ▸ h2 i)
    exact off gen (Fin.succ_ne_zero i).symm (by simpa using hij) (Fin.succ_ne_zero j).symm
      (On.of_same n0 (s0 j) (on_left _ _) (h1 i) (on_left _ _) (h ▸ h1 j) (on_right _ _))
  obtain ⟨r, hr, nr⟩ := Finset.exists_mem_notMem_of_card_lt_card
    (s := {X, Y, Z}) (t := Finset.univ.image R) (by
      rw [Finset.card_image_of_injective _ Rinj]
      exact Finset.card_le_three.trans_lt (by simp))
  obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hr
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at nr
  exact ⟨_, h2 j, nr⟩

end

/-- geo.table.pascal-converse.proof. The points are `p 0, …, p 5`, and `X`, `Y`, `Z` are the common
points of opposite sides. If they lie on the line `m`, then the six points are zeros of a form `Q ≠ 0`
of degree two. -/
theorem pascal_converse (p : Fin 6 → Plane k) (gen : NoThree p) (X Y Z : Plane k)
    (hX : On (side (p 0) (p 1)) X ∧ On (side (p 3) (p 4)) X)
    (hY : On (side (p 1) (p 2)) Y ∧ On (side (p 4) (p 5)) Y)
    (hZ : On (side (p 2) (p 3)) Z ∧ On (side (p 5) (p 0)) Z)
    (line : ∃ m : Fin 3 → k, m ≠ 0 ∧ On m X ∧ On m Y ∧ On m Z) :
    ∃ Q : MvPolynomial (Fin 3) k, Q ≠ 0 ∧ Q.IsHomogeneous 2 ∧ ∀ i, Vanishes Q (p i) := by
  obtain ⟨m, hm, mX, mY, mZ⟩ := line
  obtain ⟨XY, XZ, YZ⟩ := step_one gen hX hY hZ
  have pm := step_two gen hX hY hm mX mY
  obtain ⟨r, mr, rX, rY, rZ⟩ := fourth gen hm (pm 0) X Y Z
  let s (i j : Fin 6) : Hom k := lin (side (p i) (p j))
  have hs (i j : Fin 6) : (s i j).IsHomogeneous 1 := lin_homogeneous _
  let f := s 0 1 * s 2 3 * s 4 5
  let g := s 1 2 * s 3 4 * s 5 0
  -- each side has only one point in common with `m`
  have only {i j : Fin 6} (hij : i ≠ j) {W : Plane k} (h : r ≠ W) (mW : On m W) (sW : On (side (p i) (p j)) W) :
      ¬ On (side (p i) (p j)) r := fun hr =>
    pm i (On.of_same h (s_ne gen hij) mr mW hr sW (on_left _ _))
  have gr : eval r.rep g ≠ 0 := by
    simp only [g, map_mul]
    exact mul_ne_zero (mul_ne_zero (only (by decide) rY mY hY.1) (only (by decide) rX mX hX.2))
      (only (by decide) rZ mZ hZ.2)
  let c := eval r.rep f / eval r.rep g
  let h := f - C c * g
  have hf : f.IsHomogeneous 3 := ((hs _ _).mul (hs _ _)).mul (hs _ _)
  have hg : g.IsHomogeneous 3 := ((hs _ _).mul (hs _ _)).mul (hs _ _)
  have hh : h.IsHomogeneous 3 := hf.sub (by simpa using (isHomogeneous_C _ c).mul hg)
  -- `ℓ₁₂` is not a multiple of a factor of `g`, so `f` is not a multiple of `g`
  have h0 : h ≠ 0 := by
    intro e
    have n12 : side (p 0) (p 1) ≠ 0 := s_ne gen (by decide)
    have d : s 0 1 ∣ C c * g := by
      rw [← sub_eq_zero.1 e]; exact ⟨s 2 3 * s 4 5, mul_assoc _ _ _⟩
    have at_ {i : Fin 6} {F : Hom k} (h : s 0 1 ∣ F) (hi : On (side (p 0) (p 1)) (p i)) :
        Vanishes F (p i) := vanishes_of_dvd h hi
    have l0 := on_left (p 0) (p 1)
    have l1 := on_right (p 0) (p 1)
    rcases lin_prime n12 d with d | d
    · have : c = 0 := by simpa [Vanishes] using at_ d l0
      have f0 : f = 0 := by rw [sub_eq_zero.1 e, this, map_zero, zero_mul]
      exact mul_ne_zero (mul_ne_zero (lin_ne_zero n12) (lin_ne_zero (s_ne gen (by decide))))
        (lin_ne_zero (s_ne gen (by decide))) f0
    · rcases lin_prime n12 d with d | d
      · rcases lin_prime n12 d with d | d
        · exact off gen (by decide) (by decide) (by decide) (at_ d l0)
        · exact off gen (by decide) (by decide) (by decide) (at_ d l0)
      · exact off gen (by decide) (by decide) (by decide) (at_ d l1)
  have comb {W : Plane k} (h1 : Vanishes f W) (h2 : Vanishes g W) : Vanishes h W := by
    simp only [Vanishes, h, map_sub, map_mul] at *
    rw [h1, h2, mul_zero, sub_zero]
  have hv1 (i j : Fin 6) : Vanishes (s i j) (p i) := on_left _ _
  have hv2 (i j : Fin 6) : Vanishes (s i j) (p j) := on_right _ _
  have in1 {F G H : Hom k} {W : Plane k} (h : Vanishes F W) : Vanishes (F * G * H) W :=
    vanishes_mul.2 (.inl (vanishes_mul.2 (.inl h)))
  have in2 {F G H : Hom k} {W : Plane k} (h : Vanishes G W) : Vanishes (F * G * H) W :=
    vanishes_mul.2 (.inl (vanishes_mul.2 (.inr h)))
  have in3 {F G H : Hom k} {W : Plane k} (h : Vanishes H W) : Vanishes (F * G * H) W :=
    vanishes_mul.2 (.inr h)
  have zp (i : Fin 6) : Vanishes h (p i) := by
    fin_cases i
    exacts [comb (in1 (hv1 0 1)) (in3 (hv2 5 0)), comb (in1 (hv2 0 1)) (in1 (hv1 1 2)),
      comb (in2 (hv1 2 3)) (in1 (hv2 1 2)), comb (in2 (hv2 2 3)) (in2 (hv1 3 4)),
      comb (in3 (hv1 4 5)) (in2 (hv2 3 4)), comb (in3 (hv2 4 5)) (in3 (hv1 5 0))]
  -- `h` has the zeros `X, Y, Z, r` on `m`
  have dv : lin m ∣ h := by
    refine line_dvd hh hm (P := ![X, Y, Z, r]) ?_ ?_ ?_
    · intro i j hij
      fin_cases i <;> fin_cases j <;> simp_all [eq_comm]
    · intro i; fin_cases i
      exacts [mX, mY, mZ, mr]
    · intro i; fin_cases i
      · exact comb (in1 hX.1) (in2 hX.2)
      · exact comb (in3 hY.2) (in1 hY.1)
      · exact comb (in2 hZ.1) (in3 hZ.2)
      · change eval r.rep (f - C c * g) = 0
        rw [RingHom.map_sub, (eval r.rep).map_mul (C c) g, eval_C, div_mul_cancel₀ _ gr, sub_self]
  obtain ⟨Q, hQ⟩ := dv
  rw [hQ] at h0 hh
  obtain ⟨a, b, hab, ha, hb⟩ := factor_homogeneous hh h0
  have := ha.inj_right (lin_homogeneous m) (left_ne_zero_of_mul h0)
  obtain rfl : b = 2 := by omega
  exact ⟨Q, right_ne_zero_of_mul h0, hb, fun i =>
    (vanishes_mul.1 (hQ ▸ zp i)).resolve_left (pm i)⟩

end
end Arche.Lessons.Next.N10Table.PascalConverse
