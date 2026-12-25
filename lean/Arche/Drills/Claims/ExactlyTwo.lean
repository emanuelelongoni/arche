import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Data.Set.Card
import Mathlib.Algebra.Field.ZMod
import Mathlib.LinearAlgebra.Projectivization.Constructions
import Mathlib.RingTheory.RootsOfUnity.Complex
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

set_option autoImplicit false

/-! Certificates for what the assignment `exactly-two` in `library/inquiries/projective.yaml`
asserts. -/

namespace Arche.Drills.Claims.ExactlyTwo

/-- A line of the plane `K²`: the points `(x, y)` with `a x + b y + c = 0`, where `a` and `b` are not
both zero. -/
def IsLine {K : Type*} [Field K] (L : Set (K × K)) : Prop :=
  ∃ a b c : K, (a ≠ 0 ∨ b ≠ 0) ∧ L = {P | a * P.1 + b * P.2 + c = 0}

section AnyField

variable {K : Type*} [Field K]

/-- It is zero exactly if `P` is on the line through the different points `A` and `B`. -/
def det (A B P : K × K) : K := (B.1 - A.1) * (P.2 - A.2) - (B.2 - A.2) * (P.1 - A.1)

theorem isLine_det {A B : K × K} (h : A ≠ B) : IsLine {P | det A B P = 0} := by
  refine ⟨-(B.2 - A.2), B.1 - A.1, (B.2 - A.2) * A.1 - (B.1 - A.1) * A.2, ?_, ?_⟩
  · by_contra! hn
    exact h (Prod.ext (by linear_combination -hn.2) (by linear_combination hn.1))
  · ext P
    simp only [Set.mem_ofPred_eq, det]
    constructor <;> intro h <;> linear_combination h

/-- A point of the line through `A` and `B` is `A + x (B - A)`. -/
theorem param {A B P : K × K} (h : A ≠ B) (hP : det A B P = 0) :
    ∃ x : K, P = (A.1 + x * (B.1 - A.1), A.2 + x * (B.2 - A.2)) := by
  unfold det at hP
  by_cases h1 : B.1 - A.1 = 0
  · have h2 : B.2 - A.2 ≠ 0 := fun h2 =>
      h (Prod.ext (by linear_combination -h1) (by linear_combination -h2))
    refine ⟨(P.2 - A.2) / (B.2 - A.2), Prod.ext ?_ ?_⟩
    · rw [h1, zero_mul, zero_sub, neg_eq_zero] at hP
      have := (mul_eq_zero.1 hP).resolve_left h2
      simp only [h1]
      linear_combination this
    · field_simp
      ring
  · refine ⟨(P.1 - A.1) / (B.1 - A.1), Prod.ext ?_ ?_⟩
    · field_simp
      ring
    · field_simp
      linear_combination hP

end AnyField

/-! ### The real plane -/

/-- The square of the distance of two points. -/
def sq (A B : ℝ × ℝ) : ℝ := (A.1 - B.1) ^ 2 + (A.2 - B.2) ^ 2

theorem sq_pos {A B : ℝ × ℝ} (h : A ≠ B) : 0 < sq A B := by
  unfold sq
  by_contra hn
  have h1 : (A.1 - B.1) ^ 2 = 0 := by nlinarith [sq_nonneg (A.1 - B.1), sq_nonneg (A.2 - B.2)]
  have h2 : (A.2 - B.2) ^ 2 = 0 := by nlinarith [sq_nonneg (A.1 - B.1), sq_nonneg (A.2 - B.2)]
  exact h (Prod.ext (sub_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 h1))
    (sub_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 h2)))

/-- The square of the distance of `P` from the line through `A` and `B`. -/
noncomputable def height (A B P : ℝ × ℝ) : ℝ := det A B P ^ 2 / sq A B

/-- Of three numbers two are on the same side of `0`; the one nearer to `0` is not farther from the
other than `0` is. -/
theorem two_of_three (a b c : ℝ) :
    (a - b) ^ 2 ≤ b ^ 2 ∨ (b - a) ^ 2 ≤ a ^ 2 ∨ (a - c) ^ 2 ≤ c ^ 2 ∨ (c - a) ^ 2 ≤ a ^ 2 ∨
      (b - c) ^ 2 ≤ c ^ 2 ∨ (c - b) ^ 2 ≤ b ^ 2 := by
  have key : ∀ x y : ℝ, 0 ≤ x * y → (x - y) ^ 2 ≤ y ^ 2 ∨ (y - x) ^ 2 ≤ x ^ 2 := by
    intro x y h
    rcases le_total (x ^ 2) (y ^ 2) with h1 | h1
    · left
      by_contra hn
      nlinarith [mul_le_mul_of_nonneg_left h1 (sq_nonneg x)]
    · right
      by_contra hn
      nlinarith [mul_le_mul_of_nonneg_left h1 (sq_nonneg y)]
  rcases le_or_gt 0 (a * b) with h | h
  · have := key a b h; tauto
  rcases le_or_gt 0 (a * c) with h' | h'
  · have := key a c h'; tauto
  · have : 0 ≤ b * c := by
      by_contra hn
      nlinarith [mul_pos_of_neg_of_neg h h', sq_nonneg a, mul_nonneg (sq_nonneg a) (sq_nonneg 1)]
    have := key b c this; tauto

/-- The step with the smallest distance: if `X` and `Y` are different points of the line through `A`
and `B`, and `X` is not farther from `Y` than the foot of the perpendicular from `P` is, then `X` is
nearer to the line through `P` and `Y` than `P` is to the line through `A` and `B`. -/
theorem nearer {A B P : ℝ × ℝ} (hAB : A ≠ B) (hP : det A B P ≠ 0) (x y : ℝ) (hxy : x ≠ y)
    (h : (x * sq A B - ((P.1 - A.1) * (B.1 - A.1) + (P.2 - A.2) * (B.2 - A.2)) -
        (y * sq A B - ((P.1 - A.1) * (B.1 - A.1) + (P.2 - A.2) * (B.2 - A.2)))) ^ 2 ≤
      (y * sq A B - ((P.1 - A.1) * (B.1 - A.1) + (P.2 - A.2) * (B.2 - A.2))) ^ 2) :
    let X := (A.1 + x * (B.1 - A.1), A.2 + x * (B.2 - A.2))
    let Y := (A.1 + y * (B.1 - A.1), A.2 + y * (B.2 - A.2))
    P ≠ Y ∧ det P Y X ≠ 0 ∧ height P Y X < height A B P := by
  intro X Y
  have hn := sq_pos hAB
  have e1 : det P Y X = (x - y) * det A B P := by simp only [det, X, Y]; ring
  have h2 : det P Y X ≠ 0 := by
    rw [e1]; exact mul_ne_zero (sub_ne_zero.2 hxy) hP
  have h1 : P ≠ Y := by
    intro h; apply h2; rw [← h]; simp [det]
  refine ⟨h1, h2, ?_⟩
  have hs := sq_pos h1
  have hD : 0 < det A B P ^ 2 := by positivity
  have e2 : sq P Y * sq A B = (y * sq A B -
      ((P.1 - A.1) * (B.1 - A.1) + (P.2 - A.2) * (B.2 - A.2))) ^ 2 + det A B P ^ 2 := by
    simp only [det, sq, Y]; ring
  have h3 : (x - y) ^ 2 * sq A B < sq P Y := by
    refine lt_of_mul_lt_mul_right (a := sq A B) ?_ hn.le
    rw [e2]
    have : (x - y) ^ 2 * sq A B * sq A B = (x * sq A B - ((P.1 - A.1) * (B.1 - A.1) +
        (P.2 - A.2) * (B.2 - A.2)) - (y * sq A B - ((P.1 - A.1) * (B.1 - A.1) +
        (P.2 - A.2) * (B.2 - A.2)))) ^ 2 := by ring
    linarith
  unfold height
  rw [e1, div_lt_div_iff₀ hs hn]
  calc ((x - y) * det A B P) ^ 2 * sq A B = det A B P ^ 2 * ((x - y) ^ 2 * sq A B) := by ring
    _ < _ := mul_lt_mul_of_pos_left h3 hD

/-- Finitely many points of the real plane that are not all on one line: there is a line with exactly
two of them. -/
theorem gallai {S : Set (ℝ × ℝ)} (hS : S.Finite) (hn : ¬ ∃ L, IsLine L ∧ S ⊆ L) :
    ∃ L, IsLine L ∧ (S ∩ L).ncard = 2 := by
  -- all pairs of a line through two points `A`, `B` and a point `P` outside of it
  let T : Set ((ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ)) :=
    {t | t ∈ S ×ˢ S ×ˢ S ∧ t.1 ≠ t.2.1 ∧ det t.1 t.2.1 t.2.2 ≠ 0}
  have hT : T.Finite := (hS.prod (hS.prod hS)).subset fun t ht => ht.1
  have off : ∀ A B : ℝ × ℝ, A ≠ B → ∃ P ∈ S, det A B P ≠ 0 := by
    intro A B h
    by_contra! hc
    exact hn ⟨_, isLine_det h, hc⟩
  have hTn : T.Nonempty := by
    obtain ⟨A, hA, -⟩ := off (0, 0) (1, 0) (by simp)
    obtain ⟨B, hB, h⟩ := off A (A.1 + 1, A.2) (fun h => by simpa using congrArg Prod.fst h)
    have hAB : A ≠ B := by rintro rfl; simp [det] at h
    obtain ⟨P, hP, h⟩ := off A B hAB
    exact ⟨(A, B, P), ⟨hA, hB, hP⟩, hAB, h⟩
  obtain ⟨⟨A, B, P⟩, ⟨⟨hA, hB, hP⟩, hAB, hD⟩, hmin⟩ :=
    Set.exists_min_image T (fun t => height t.1 t.2.1 t.2.2) hT hTn
  simp only at hA hB hP hAB hD hmin
  refine ⟨_, isLine_det hAB, ?_⟩
  suffices h : S ∩ {P | det A B P = 0} = {A, B} by rw [h, Set.ncard_pair hAB]
  ext C
  constructor
  · rintro ⟨hC, hC0⟩
    by_contra hne
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hne
    obtain ⟨z, hz⟩ := param hAB hC0
    have hz0 : z ≠ 0 := by rintro rfl; exact hne.1 (by simpa using hz)
    have hz1 : z ≠ 1 := by rintro rfl; exact hne.2 (by simpa using hz)
    have eA : A = (A.1 + 0 * (B.1 - A.1), A.2 + 0 * (B.2 - A.2)) := by simp
    have eB : B = (A.1 + 1 * (B.1 - A.1), A.2 + 1 * (B.2 - A.2)) := by simp
    -- two of the points on the line contradict the smallest distance
    have no : ∀ x y : ℝ, x ≠ y → (A.1 + x * (B.1 - A.1), A.2 + x * (B.2 - A.2)) ∈ S →
        (A.1 + y * (B.1 - A.1), A.2 + y * (B.2 - A.2)) ∈ S → ¬ _ := fun x y hxy hx hy h => by
      obtain ⟨h1, h2, h3⟩ := nearer hAB hD x y hxy h
      exact absurd (hmin (_, _, _) ⟨⟨hP, hy, hx⟩, h1, h2⟩) (not_le.2 h3)
    have a := eA ▸ hA
    have b := eB ▸ hB
    have c := hz ▸ hC
    rcases two_of_three (0 * sq A B - ((P.1 - A.1) * (B.1 - A.1) + (P.2 - A.2) * (B.2 - A.2)))
      (1 * sq A B - ((P.1 - A.1) * (B.1 - A.1) + (P.2 - A.2) * (B.2 - A.2)))
      (z * sq A B - ((P.1 - A.1) * (B.1 - A.1) + (P.2 - A.2) * (B.2 - A.2)))
      with h | h | h | h | h | h
    · exact no 0 1 zero_ne_one a b h
    · exact no 1 0 one_ne_zero b a h
    · exact no 0 z hz0.symm a c h
    · exact no z 0 hz0 c a h
    · exact no 1 z hz1.symm b c h
    · exact no z 1 hz1 c b h
  · rintro (rfl | rfl)
    · exact ⟨hA, by simp [det]⟩
    · exact ⟨hB, by simp [det]; ring⟩

/-! ### Points and lines change places -/

open Projectivization LinearAlgebra.Projectivization

/-- The real projective plane: the real plane together with its points at infinity. -/
abbrev Plane : Type := ℙ ℝ (Fin 3 → ℝ)

/-- A line of the projective plane: the points whose coordinates satisfy `a x + b y + c z = 0`, where
`a, b, c` are not all zero. (`a, b, c` matter only up to a factor, so they are a point, too.) -/
def IsProjLine (L : Set Plane) : Prop := ∃ a : Plane, L = {P | orthogonal a P}

theorem orth_iff (P : Plane) {v : Fin 3 → ℝ} (hv : v ≠ 0) :
    orthogonal P (.mk ℝ v hv) ↔ P.rep 0 * v 0 + P.rep 1 * v 1 + P.rep 2 * v 2 = 0 := by
  conv_lhs => rw [← P.mk_rep]
  rw [orthogonal_mk, dotProduct, Fin.sum_univ_three]

theorem finite_roots {a b c : ℝ} (h : ¬ (a = 0 ∧ b = 0 ∧ c = 0)) :
    {t : ℝ | a + b * t + c * t ^ 2 = 0}.Finite := by
  have h0 : (Polynomial.C a + Polynomial.C b * Polynomial.X +
      Polynomial.C c * Polynomial.X ^ 2 : Polynomial ℝ) ≠ 0 := by
    intro h0
    have e0 := congrArg (Polynomial.eval 0) h0
    have e1 := congrArg (Polynomial.eval 1) h0
    have e2 := congrArg (Polynomial.eval (-1)) h0
    simp at e0 e1 e2
    exact h ⟨e0, by linarith, by linarith⟩
  refine (Polynomial.finite_setOfPred_isRoot h0).subset fun t ht => ?_
  simpa [Polynomial.IsRoot] using ht

/-- Finitely many lines of the projective plane that do not all pass through one point: there is a
point on exactly two of them. The proof takes the equations of the lines as points, and chooses the
line at infinity so that none of these points is on it. -/
theorem dual {F : Set (Set Plane)} (hF : F.Finite) (hL : ∀ L ∈ F, IsProjLine L)
    (hn : ¬ ∃ P, ∀ L ∈ F, P ∈ L) : ∃ P, {L ∈ F | P ∈ L}.ncard = 2 := by
  classical
  choose! e he using hL
  obtain ⟨t, ht⟩ : ∃ t : ℝ, ∀ L ∈ F, (e L).rep 0 + (e L).rep 1 * t + (e L).rep 2 * t ^ 2 ≠ 0 := by
    have hfin : (⋃ L ∈ F, {t : ℝ | (e L).rep 0 + (e L).rep 1 * t + (e L).rep 2 * t ^ 2 = 0}).Finite := by
      refine hF.biUnion fun L _ => finite_roots fun h => (e L).rep_ne_zero ?_
      funext i
      fin_cases i
      exacts [h.1, h.2.1, h.2.2]
    obtain ⟨t, ht⟩ := hfin.infinite_compl.nonempty
    refine ⟨t, fun L hL h => ht ?_⟩
    simp only [Set.mem_iUnion]
    exact ⟨L, hL, h⟩
  let h : Set Plane → ℝ := fun L => (e L).rep 0 + (e L).rep 1 * t + (e L).rep 2 * t ^ 2
  let f : Set Plane → ℝ × ℝ := fun L => ((e L).rep 1 / h L, (e L).rep 2 / h L)
  have hinj : Set.InjOn f F := by
    intro L hL M hM hLM
    have h1 : h L ≠ 0 := ht L hL
    have h2 : h M ≠ 0 := ht M hM
    have e1 : (e L).rep 1 / h L = (e M).rep 1 / h M := congrArg Prod.fst hLM
    have e2 : (e L).rep 2 / h L = (e M).rep 2 / h M := congrArg Prod.snd hLM
    have e3 : h L / h M * (e M).rep 1 = (e L).rep 1 := by
      rw [div_mul_eq_mul_div, mul_div_assoc, ← e1]; field_simp
    have e4 : h L / h M * (e M).rep 2 = (e L).rep 2 := by
      rw [div_mul_eq_mul_div, mul_div_assoc, ← e2]; field_simp
    have e5 : h L / h M * (e M).rep 0 = (e L).rep 0 := by
      have a1 : h L / h M * h M = h L := div_mul_cancel₀ _ h2
      have a2 : h M = (e M).rep 0 + (e M).rep 1 * t + (e M).rep 2 * t ^ 2 := rfl
      have a3 : h L = (e L).rep 0 + (e L).rep 1 * t + (e L).rep 2 * t ^ 2 := rfl
      generalize h L / h M = r at *
      rw [a2, a3] at a1
      linear_combination a1 - t * e3 - t ^ 2 * e4
    have e6 : e L = e M := by
      rw [← (e L).mk_rep, ← (e M).mk_rep, mk_eq_mk_iff']
      refine ⟨h L / h M, ?_⟩
      funext i
      fin_cases i
      exacts [e5, e3, e4]
    rw [he L hL, he M hM, e6]
  -- a line of the plane of the equations is a point of the given plane
  have key : ∀ l, IsLine l → ∃ P : Plane, ∀ L ∈ F, (P ∈ L ↔ f L ∈ l) := by
    rintro _ ⟨a, b, c, hab, rfl⟩
    have hv : (![c, a + c * t, b + c * t ^ 2] : Fin 3 → ℝ) ≠ 0 := by
      intro h0
      have h1 : c = 0 := congrFun h0 0
      have h2 : a + c * t = 0 := congrFun h0 1
      have h3 : b + c * t ^ 2 = 0 := congrFun h0 2
      rw [h1] at h2 h3
      simp only [zero_mul, add_zero] at h2 h3
      exact hab.elim (· h2) (· h3)
    refine ⟨.mk ℝ _ hv, fun L hL => ?_⟩
    have h1 : h L ≠ 0 := ht L hL
    have a3 : h L = (e L).rep 0 + (e L).rep 1 * t + (e L).rep 2 * t ^ 2 := rfl
    have h2 : (.mk ℝ _ hv ∈ L) ↔ orthogonal (e L) (.mk ℝ _ hv) :=
      Set.ext_iff.1 (he L hL) _
    rw [h2, orth_iff]
    change _ ↔ a * ((e L).rep 1 / h L) + b * ((e L).rep 2 / h L) + c = 0
    have h3 : a * ((e L).rep 1 / h L) + b * ((e L).rep 2 / h L) + c =
        (a * (e L).rep 1 + b * (e L).rep 2 + c * h L) / h L := by field_simp
    rw [h3, div_eq_zero_iff, or_iff_left h1, a3]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    constructor <;> intro h4 <;> linear_combination h4
  obtain ⟨l, hl, h2⟩ := gallai (hF.image f) (by
    rintro ⟨l, hl, hsub⟩
    obtain ⟨P, hP⟩ := key l hl
    exact hn ⟨P, fun L hL => (hP L hL).2 (hsub ⟨L, hL, rfl⟩)⟩)
  obtain ⟨P, hP⟩ := key l hl
  refine ⟨P, ?_⟩
  have h3 : f '' F ∩ l = f '' {L ∈ F | P ∈ L} := by
    ext x
    constructor
    · rintro ⟨⟨L, hL, rfl⟩, hx⟩
      exact ⟨L, ⟨hL, (hP L hL).2 hx⟩, rfl⟩
    · rintro ⟨L, ⟨hL, hx⟩, rfl⟩
      exact ⟨⟨L, hL, rfl⟩, (hP L hL).1 hx⟩
  have h4 : {L ∈ F | P ∈ L} ⊆ F := fun L hL => hL.1
  rwa [h3, Set.InjOn.ncard_image (hinj.mono h4)] at h2

/-! ### Remainders modulo 3 -/

theorem three_on_each {L : Set (ZMod 3 × ZMod 3)} (hL : IsLine L) : L.ncard = 3 := by
  obtain ⟨a, b, c, hab, rfl⟩ := hL
  have h : ∀ a b c : ZMod 3, (a ≠ 0 ∨ b ≠ 0) →
      (Finset.univ.filter fun P : ZMod 3 × ZMod 3 => a * P.1 + b * P.2 + c = 0).card = 3 := by
    decide
  refine Eq.trans ?_ (h a b c hab)
  rw [← Set.ncard_coe_finset]
  simp

/-! ### Nine complex points -/

/-- For each `a` with `a³ = 1` three points of the complex plane. -/
noncomputable def p (a : ℂ) : ℂ × ℂ := (0, 1 / (2 - 4 * a))
@[inherit_doc p] noncomputable def q (a : ℂ) : ℂ × ℂ := (-a / (4 - a), 0)
@[inherit_doc p] noncomputable def r (a : ℂ) : ℂ × ℂ := (1 / (1 - 2 * a), -a / (1 - 2 * a))

/-- The three complex numbers with `a³ = 1`. -/
def Roots : Set ℂ := {a | a ^ 3 = 1}

/-- The nine points. -/
noncomputable def Nine : Set (ℂ × ℂ) := p '' Roots ∪ q '' Roots ∪ r '' Roots

theorem roots_card : Roots.ncard = 3 := by
  have h := (Complex.isPrimitiveRoot_exp 3 (by norm_num)).card_nthRootsFinset
  rw [← h, ← Set.ncard_coe_finset]
  congr 1
  ext a
  simp [Roots]

theorem ne {a : ℂ} (h : a ∈ Roots) : a ≠ 0 ∧ 2 - 4 * a ≠ 0 ∧ 4 - a ≠ 0 ∧ 1 - 2 * a ≠ 0 := by
  have h : a ^ 3 = 1 := h
  refine ⟨?_, fun h1 => ?_, fun h1 => ?_, fun h1 => ?_⟩
  · rintro rfl; norm_num at h
  · rw [show a = 1 / 2 by linear_combination -h1 / 4] at h; norm_num at h
  · rw [show a = 4 by linear_combination -h1] at h; norm_num at h
  · rw [show a = 1 / 2 by linear_combination -h1 / 2] at h; norm_num at h

theorem injp : Set.InjOn p Roots := by
  intro a ha b hb h
  have h2 : 1 / (2 - 4 * a) = 1 / (2 - 4 * b) := congrArg Prod.snd h
  rw [div_eq_div_iff (ne ha).2.1 (ne hb).2.1] at h2
  linear_combination h2 / 4

theorem injq : Set.InjOn q Roots := by
  intro a ha b hb h
  have h2 : -a / (4 - a) = -b / (4 - b) := congrArg Prod.fst h
  rw [div_eq_div_iff (ne ha).2.2.1 (ne hb).2.2.1] at h2
  linear_combination -h2 / 4

theorem injr : Set.InjOn r Roots := by
  intro a ha b hb h
  have h2 : 1 / (1 - 2 * a) = 1 / (1 - 2 * b) := congrArg Prod.fst h
  rw [div_eq_div_iff (ne ha).2.2.2 (ne hb).2.2.2] at h2
  linear_combination h2 / 2

theorem p_ne_q {a b : ℂ} (ha : a ∈ Roots) : p a ≠ q b := fun h =>
  one_div_ne_zero (ne ha).2.1 (congrArg Prod.snd h)

theorem p_ne_r {a b : ℂ} (hb : b ∈ Roots) : p a ≠ r b := fun h =>
  one_div_ne_zero (ne hb).2.2.2 (congrArg Prod.fst h).symm

theorem q_ne_r {a b : ℂ} (hb : b ∈ Roots) : q a ≠ r b := fun h =>
  div_ne_zero (neg_ne_zero.2 (ne hb).1) (ne hb).2.2.2 (congrArg Prod.snd h).symm

theorem fin_roots : Roots.Finite := Set.finite_of_ncard_ne_zero (by rw [roots_card]; norm_num)

theorem nine_card : Nine.ncard = 9 := by
  have hf := fin_roots
  unfold Nine
  rw [Set.ncard_union_eq _ ((hf.image p).union (hf.image q)) (hf.image r),
    Set.ncard_union_eq _ (hf.image p) (hf.image q), Set.InjOn.ncard_image injp,
    Set.InjOn.ncard_image injq, Set.InjOn.ncard_image injr, roots_card]
  · rw [Set.disjoint_left]
    rintro _ ⟨a, ha, rfl⟩ ⟨b, -, h⟩
    exact p_ne_q ha h.symm
  · rw [Set.disjoint_left]
    rintro _ (⟨a, ha, rfl⟩ | ⟨a, ha, rfl⟩) ⟨b, hb, h⟩
    · exact p_ne_r hb h.symm
    · exact q_ne_r hb h.symm

/-- When the nine points are on a line, in the numbers `u = α + γ`, `v = β + 2γ`, `s = 4γ`. -/
theorem on_line {α β γ a : ℂ} (ha : a ∈ Roots) :
    (α * (p a).1 + β * (p a).2 + γ = 0 ↔ β + 2 * γ = a * (4 * γ)) ∧
    (α * (q a).1 + β * (q a).2 + γ = 0 ↔ 4 * γ = a * (α + γ)) ∧
    (α * (r a).1 + β * (r a).2 + γ = 0 ↔ α + γ = a * (β + 2 * γ)) := by
  obtain ⟨-, h1, h2, h3⟩ := ne ha
  refine ⟨?_, ?_, ?_⟩
  · rw [show α * (p a).1 + β * (p a).2 + γ = (β + γ * (2 - 4 * a)) / (2 - 4 * a) by
      simp only [p]; field_simp; ring, div_eq_zero_iff, or_iff_left h1]
    constructor <;> intro h <;> linear_combination h
  · rw [show α * (q a).1 + β * (q a).2 + γ = (-a * α + γ * (4 - a)) / (4 - a) by
      simp only [q]; field_simp; ring, div_eq_zero_iff, or_iff_left h2]
    constructor <;> intro h <;> linear_combination h
  · rw [show α * (r a).1 + β * (r a).2 + γ = (α - a * β + γ * (1 - 2 * a)) / (1 - 2 * a) by
      simp only [r]; field_simp; ring, div_eq_zero_iff, or_iff_left h3]
    constructor <;> intro h <;> linear_combination h

theorem nine_line {L : Set (ℂ × ℂ)} (hL : IsLine L) :
    ¬ Nine ⊆ L ∧ ((Nine ∩ L).Nontrivial → (Nine ∩ L).ncard = 3) := by
  obtain ⟨α, β, γ, hab, rfl⟩ := hL
  have hp : ∀ {a}, a ∈ Roots → (p a ∈ {P : ℂ × ℂ | α * P.1 + β * P.2 + γ = 0} ↔ _) :=
    fun ha => (on_line ha).1
  have hq : ∀ {a}, a ∈ Roots → (q a ∈ {P : ℂ × ℂ | α * P.1 + β * P.2 + γ = 0} ↔ _) :=
    fun ha => (on_line ha).2.1
  have hr : ∀ {a}, a ∈ Roots → (r a ∈ {P : ℂ × ℂ | α * P.1 + β * P.2 + γ = 0} ↔ _) :=
    fun ha => (on_line ha).2.2
  have h0 : ¬ (α + γ = 0 ∧ β + 2 * γ = 0 ∧ 4 * γ = 0) := by
    rintro ⟨h1, h2, h3⟩
    have h4 : γ = 0 := by linear_combination h3 / 4
    rw [h4] at h1 h2
    exact hab.elim (· (by linear_combination h1)) (· (by linear_combination h2))
  generalize {P : ℂ × ℂ | α * P.1 + β * P.2 + γ = 0} = L at *
  generalize α + γ = u at *
  generalize β + 2 * γ = v at *
  generalize 4 * γ = s at *
  clear hab
  have two : ∀ {a b x y : ℂ}, a ≠ b → x = a * y → x = b * y → x = 0 ∧ y = 0 := by
    intro a b x y hne h1 h2
    have : y = 0 := by
      have : (a - b) * y = 0 := by linear_combination h2 - h1
      exact (mul_eq_zero.1 this).resolve_left (sub_ne_zero.2 hne)
    exact ⟨by rw [h1, this, mul_zero], this⟩
  constructor
  · intro hsub
    obtain ⟨a, ha, b, hb, hne⟩ := (Set.one_lt_ncard (fin_roots)).1 (by rw [roots_card]; norm_num)
    have h1 := (hp ha).1 (hsub (.inl (.inl ⟨a, ha, rfl⟩)))
    have h2 := (hp hb).1 (hsub (.inl (.inl ⟨b, hb, rfl⟩)))
    have h3 := (hr ha).1 (hsub (.inr ⟨a, ha, rfl⟩))
    obtain ⟨hv, hs⟩ := two hne h1 h2
    exact h0 ⟨by rw [h3, hv, mul_zero], hv, hs⟩
  -- all three points of one kind
  have casep : v = 0 → s = 0 → (Nine ∩ L).ncard = 3 := by
    intro hv hs
    have hu : u ≠ 0 := fun hu => h0 ⟨hu, hv, hs⟩
    rw [← roots_card, ← Set.InjOn.ncard_image injp]
    congr 1
    ext x
    constructor
    · rintro ⟨(⟨a, ha, rfl⟩ | ⟨a, ha, rfl⟩) | ⟨a, ha, rfl⟩, hx⟩
      · exact ⟨a, ha, rfl⟩
      · rw [hq ha, hs] at hx
        exact absurd hx.symm (mul_ne_zero (ne ha).1 hu)
      · rw [hr ha, hv, mul_zero] at hx
        exact absurd hx hu
    · rintro ⟨a, ha, rfl⟩
      exact ⟨.inl (.inl ⟨a, ha, rfl⟩), (hp ha).2 (by rw [hv, hs, mul_zero])⟩
  have caseq : s = 0 → u = 0 → (Nine ∩ L).ncard = 3 := by
    intro hs hu
    have hv : v ≠ 0 := fun hv => h0 ⟨hu, hv, hs⟩
    rw [← roots_card, ← Set.InjOn.ncard_image injq]
    congr 1
    ext x
    constructor
    · rintro ⟨(⟨a, ha, rfl⟩ | ⟨a, ha, rfl⟩) | ⟨a, ha, rfl⟩, hx⟩
      · rw [hp ha, hs, mul_zero] at hx
        exact absurd hx hv
      · exact ⟨a, ha, rfl⟩
      · rw [hr ha, hu] at hx
        exact absurd hx.symm (mul_ne_zero (ne ha).1 hv)
    · rintro ⟨a, ha, rfl⟩
      exact ⟨.inl (.inr ⟨a, ha, rfl⟩), (hq ha).2 (by rw [hu, hs, mul_zero])⟩
  have caser : u = 0 → v = 0 → (Nine ∩ L).ncard = 3 := by
    intro hu hv
    have hs : s ≠ 0 := fun hs => h0 ⟨hu, hv, hs⟩
    rw [← roots_card, ← Set.InjOn.ncard_image injr]
    congr 1
    ext x
    constructor
    · rintro ⟨(⟨a, ha, rfl⟩ | ⟨a, ha, rfl⟩) | ⟨a, ha, rfl⟩, hx⟩
      · rw [hp ha, hv] at hx
        exact absurd hx.symm (mul_ne_zero (ne ha).1 hs)
      · rw [hq ha, hu, mul_zero] at hx
        exact absurd hx hs
      · exact ⟨a, ha, rfl⟩
    · rintro ⟨a, ha, rfl⟩
      exact ⟨.inr ⟨a, ha, rfl⟩, (hr ha).2 (by rw [hu, hv, mul_zero])⟩
  -- one point of each kind
  have mixed : ∀ a b c, a ∈ Roots → b ∈ Roots → c ∈ Roots → v = a * s → s = b * u → u = c * v →
      (Nine ∩ L).ncard = 3 := by
    intro a b c ha hb hc h1 h2 h3
    have hu : u ≠ 0 := fun hu => h0 ⟨hu, by rw [h1, h2, hu]; simp, by rw [h2, hu, mul_zero]⟩
    have hs : s ≠ 0 := by rw [h2]; exact mul_ne_zero (ne hb).1 hu
    have hv : v ≠ 0 := by rw [h1]; exact mul_ne_zero (ne ha).1 hs
    rw [Set.ncard_eq_three]
    refine ⟨p a, q b, r c, p_ne_q ha, p_ne_r hc, q_ne_r hc, ?_⟩
    ext x
    constructor
    · rintro ⟨(⟨d, hd, rfl⟩ | ⟨d, hd, rfl⟩) | ⟨d, hd, rfl⟩, hx⟩
      · rw [hp hd] at hx
        rw [mul_right_cancel₀ hs (hx.symm.trans h1)]
        simp
      · rw [hq hd] at hx
        rw [mul_right_cancel₀ hu (hx.symm.trans h2)]
        simp
      · rw [hr hd] at hx
        rw [mul_right_cancel₀ hv (hx.symm.trans h3)]
        simp
    · rintro (rfl | rfl | rfl)
      · exact ⟨.inl (.inl ⟨a, ha, rfl⟩), (hp ha).2 h1⟩
      · exact ⟨.inl (.inr ⟨b, hb, rfl⟩), (hq hb).2 h2⟩
      · exact ⟨.inr ⟨c, hc, rfl⟩, (hr hc).2 h3⟩
  -- the third point belongs to the number `1 / (a b)`
  have inv : ∀ {a b : ℂ}, a ∈ Roots → b ∈ Roots → (a * b)⁻¹ ∈ Roots := by
    intro a b ha hb
    have ha : a ^ 3 = 1 := ha
    have hb : b ^ 3 = 1 := hb
    change (a * b)⁻¹ ^ 3 = 1
    rw [inv_pow, mul_pow, ha, hb]; norm_num
  have third : ∀ {a b x y z : ℂ}, a ∈ Roots → b ∈ Roots → x = a * y → y = b * z →
      z = (a * b)⁻¹ * x := by
    intro a b x y z ha hb h1 h2
    have := (ne ha).1
    have := (ne hb).1
    rw [h1, h2]; field_simp
  have pq : ∀ {a b}, a ∈ Roots → b ∈ Roots → p a ∈ L → q b ∈ L → (Nine ∩ L).ncard = 3 :=
    fun ha hb h1 h2 => mixed _ _ _ ha hb (inv ha hb) ((hp ha).1 h1) ((hq hb).1 h2)
      (third ha hb ((hp ha).1 h1) ((hq hb).1 h2))
  have qr : ∀ {b c}, b ∈ Roots → c ∈ Roots → q b ∈ L → r c ∈ L → (Nine ∩ L).ncard = 3 :=
    fun hb hc h1 h2 => mixed _ _ _ (inv hb hc) hb hc
      (third hb hc ((hq hb).1 h1) ((hr hc).1 h2)) ((hq hb).1 h1) ((hr hc).1 h2)
  have rp : ∀ {c a}, c ∈ Roots → a ∈ Roots → r c ∈ L → p a ∈ L → (Nine ∩ L).ncard = 3 :=
    fun hc ha h1 h2 => mixed _ _ _ ha (inv hc ha) hc ((hp ha).1 h2)
      (third hc ha ((hr hc).1 h1) ((hp ha).1 h2)) ((hr hc).1 h1)
  rintro ⟨x, ⟨hx, hxL⟩, y, ⟨hy, hyL⟩, hne⟩
  rcases hx with (⟨a, ha, rfl⟩ | ⟨a, ha, rfl⟩) | ⟨a, ha, rfl⟩ <;>
    rcases hy with (⟨b, hb, rfl⟩ | ⟨b, hb, rfl⟩) | ⟨b, hb, rfl⟩
  · have h := two (fun h => hne (congrArg _ h)) ((hp ha).1 hxL) ((hp hb).1 hyL)
    exact casep h.1 h.2
  · exact pq ha hb hxL hyL
  · exact rp hb ha hyL hxL
  · exact pq hb ha hyL hxL
  · have h := two (fun h => hne (congrArg _ h)) ((hq ha).1 hxL) ((hq hb).1 hyL)
    exact caseq h.1 h.2
  · exact qr ha hb hxL hyL
  · exact rp ha hb hxL hyL
  · exact qr hb ha hyL hxL
  · have h := two (fun h => hne (congrArg _ h)) ((hr ha).1 hxL) ((hr hb).1 hyL)
    exact caser h.1 h.2

/-- Assignment `exactly-two`.
(2) Finitely many points of the real plane that are not all on one line: there is a line that contains
exactly two of them. So it cannot happen that no line does. The proof is the one of the note: it takes
a line through two of the points and a point outside of it with the smallest distance.
(3) Finitely many lines of the real projective plane that do not all pass through one point, which may
be at infinity: there is a point, perhaps at infinity, on exactly two of them.
(4) The plane whose coordinates are the remainders modulo `3` has nine points, they are not all on one
line, and each line contains exactly three of them.
(5) There are nine points of the plane with complex coordinates that are not all on one line and such
that each line that contains two of them contains exactly three. -/
theorem exactly_two :
    (∀ S : Set (ℝ × ℝ), S.Finite → (¬ ∃ L, IsLine L ∧ S ⊆ L) →
      ∃ L, IsLine L ∧ (S ∩ L).ncard = 2) ∧
    (∀ F : Set (Set Plane), F.Finite → (∀ L ∈ F, IsProjLine L) → (¬ ∃ P, ∀ L ∈ F, P ∈ L) →
      ∃ P, {L ∈ F | P ∈ L}.ncard = 2) ∧
    ((Set.univ : Set (ZMod 3 × ZMod 3)).ncard = 9 ∧
      (¬ ∃ L : Set (ZMod 3 × ZMod 3), IsLine L ∧ Set.univ ⊆ L) ∧
      ∀ L : Set (ZMod 3 × ZMod 3), IsLine L → L.ncard = 3) ∧
    ∃ S : Set (ℂ × ℂ), S.ncard = 9 ∧ (¬ ∃ L, IsLine L ∧ S ⊆ L) ∧
      ∀ L, IsLine L → (∃ A ∈ S ∩ L, ∃ B ∈ S ∩ L, A ≠ B) → (S ∩ L).ncard = 3 := by
  have h9 : (Set.univ : Set (ZMod 3 × ZMod 3)).ncard = 9 := by
    rw [Set.ncard_univ, Nat.card_eq_fintype_card]; rfl
  refine ⟨fun S => gallai, fun F => dual, ⟨h9, ?_, fun L => three_on_each⟩, Nine, nine_card, ?_,
    fun L hL => (nine_line hL).2⟩
  · rintro ⟨L, hL, h⟩
    have := three_on_each hL
    rw [Set.univ_subset_iff.1 h, h9] at this
    norm_num at this
  · rintro ⟨L, hL, h⟩
    exact (nine_line hL).1 h

end Arche.Drills.Claims.ExactlyTwo
