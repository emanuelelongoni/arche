import Arche.Developments.HalfOfGlass.Claim5
import Arche.Lessons.ProjectivePlanes.Moulton
import Arche.Lessons.ProjectivePlanes.Completion
import Mathlib.Algebra.Quaternion

set_option autoImplicit false

/-!
Certificate for the claim `m6` of `dev.geo.projective.moulton.half-of-glass`: the entries of the
table in the section "A dictionary".

The theorems of Desargues and of Pappus and the question whether the diagonal points lie on a line
are written down for any relation "the point `p` lies on the line `l`". They are then decided in the
projective planes over division rings and in the projective plane of the glass plane, which is the
completion of `geo.projective.completion` applied to the plane of `geo.projective.moulton`.
-/

namespace Arche.Developments.HalfOfGlass.Claim6

open Module Projectivization Claim5
open scoped Quaternion
open Arche.Lessons.ProjectivePlanes

section Incidence
variable {X L : Type*} (I : X → L → Prop)

/-- `p` is a common point of the lines `ab` and `cd` (used for `a ≠ b` and `c ≠ d`). -/
def Meet (a b c d p : X) : Prop := Col I a b p ∧ Col I c d p

/-- The theorem of Desargues. The triangles `A B C` and `A' B' C'` are seen from `O` along three
different lines `l`, `m`, `n`. -/
def Desargues : Prop :=
  ∀ (l m n : L) (O A A' B B' C C' P Q R : X), l ≠ m → m ≠ n → n ≠ l →
    I O l → I A l → I A' l → I O m → I B m → I B' m → I O n → I C n → I C' n →
    O ≠ A → O ≠ A' → A ≠ A' → O ≠ B → O ≠ B' → B ≠ B' → O ≠ C → O ≠ C' → C ≠ C' →
    ¬ Col I A B C → ¬ Col I A' B' C' →
    Meet I A B A' B' P → Meet I B C B' C' Q → Meet I C A C' A' R → Col I P Q R

/-- The theorem of Pappus for three different points `A, B, C` on a line `l` and three different
points `A', B', C'` on another line `m`, none of the six on both lines. -/
def Pappus : Prop :=
  ∀ (l m : L) (A B C A' B' C' P Q R : X), l ≠ m →
    I A l → I B l → I C l → I A' m → I B' m → I C' m →
    A ≠ B → A ≠ C → B ≠ C → A' ≠ B' → A' ≠ C' → B' ≠ C' →
    ¬ I A m → ¬ I B m → ¬ I C m → ¬ I A' l → ¬ I B' l → ¬ I C' l →
    Meet I A B' A' B P → Meet I B C' B' C Q → Meet I C A' C' A R → Col I P Q R

/-- For all four points, no three on a line, the diagonal points lie on a line. -/
def DiagonalAlways : Prop :=
  ∀ a b c d p q r : X, Quad I a b c d → Diagonal I a b c d p q r → Col I p q r

/-- For no four points, no three on a line, the diagonal points lie on a line. -/
def DiagonalNever : Prop :=
  ∀ a b c d p q r : X, Quad I a b c d → Diagonal I a b c d p q r → ¬ Col I p q r

end Incidence

section DivisionRing
variable {K : Type*} [DivisionRing K]

theorem line_unique {p q : Pt K} (hpq : p ≠ q) {l m : Ln K} (h1 : On p l) (h2 : On q l)
    (h3 : On p m) (h4 : On q m) : l = m := by
  obtain ⟨v, hv⟩ := IsPt.exists p
  obtain ⟨w, hw⟩ := IsPt.exists q
  refine Subtype.ext (Submodule.ext fun x => ?_)
  by_cases hx : x = 0
  · subst hx; exact iff_of_true (zero_mem _) (zero_mem _)
  · rw [← (isPt_mk hx).on_iff l, ← (isPt_mk hx).on_iff m,
      on_line_iff hv hw (isPt_mk hx) hpq h1 h2, on_line_iff hv hw (isPt_mk hx) hpq h3 h4]

/-- Two lines of the projective plane have a common point. -/
theorem exists_common (l m : Ln K) : ∃ p : Pt K, On p l ∧ On p m := by
  have h1 := Submodule.finrank_sup_add_finrank_inf_eq l.1 m.1
  have h2 := (l.1 ⊔ m.1).finrank_le
  rw [l.2, m.2] at h1
  rw [finrank_fin_fun] at h2
  have h3 : l.1 ⊓ m.1 ≠ ⊥ := by
    intro h
    rw [h, finrank_bot] at h1
    omega
  obtain ⟨v, hv, h0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot h3
  exact ⟨mk K v h0, ((isPt_mk h0).on_iff l).2 hv.1, ((isPt_mk h0).on_iff m).2 hv.2⟩

/-- If `O`, `A`, `A'` are different points of a line, `o = a + a'` with vectors of `A` and `A'`. -/
theorem split {l : Ln K} {O A A' : Pt K} (hO : On O l) (hA : On A l) (hA' : On A' l)
    (hOA : O ≠ A) (hOA' : O ≠ A') (hAA' : A ≠ A') {o : Fin 3 → K} (ho : IsPt O o) :
    ∃ a a', IsPt A a ∧ IsPt A' a' ∧ o = a + a' := by
  obtain ⟨u, hu⟩ := IsPt.exists A
  obtain ⟨u', hu'⟩ := IsPt.exists A'
  obtain ⟨s, t, rfl⟩ := (on_line_iff hu hu' ho hAA' hA hA').1 hO
  have hs : s ≠ 0 := by
    rintro rfl
    rw [zero_smul, zero_add] at ho
    exact hOA' (ho.of_smul.eq hu')
  have ht : t ≠ 0 := by
    rintro rfl
    rw [zero_smul, add_zero] at ho
    exact hOA (ho.of_smul.eq hu)
  exact ⟨s • u, t • u', hu.smul hs, hu'.smul ht, rfl⟩

/-- Points on two different lines through `O` give independent vectors. -/
theorem indep_of_lines {l m : Ln K} (hlm : l ≠ m) {O A B : Pt K} (h1 : On O l) (h2 : On A l)
    (h3 : On O m) (h4 : On B m) (hOA : O ≠ A) (hOB : O ≠ B) {o a b : Fin 3 → K} (ho : IsPt O o)
    (ha : IsPt A a) (hb : IsPt B b) : Indep o a b := by
  rw [← not_col_iff ho ha hb]
  rintro ⟨k, h5, h6, h7⟩
  exact hlm ((line_unique hOA h1 h2 h5 h6).trans (line_unique hOB h3 h4 h5 h7).symm)

/-- The common point of `AB` and `A'B'` belongs to `a - b = b' - a'`. -/
theorem side {A A' B B' X : Pt K} {o a a' b b' : Fin 3 → K} (h : Indep o a b)
    (h' : Indep o a' b') (ha : IsPt A a) (ha' : IsPt A' a') (hb : IsPt B b) (hb' : IsPt B' b')
    (ea : o = a + a') (eb : o = b + b') (hX : Meet On A B A' B' X) : IsPt X (a - b) := by
  have ne : ∀ {A B : Pt K} {a b : Fin 3 → K}, Indep o a b → IsPt A a → IsPt B b → A ≠ B := by
    rintro A B a b h ha hb rfl
    obtain ⟨h0, e0⟩ := ha
    obtain ⟨h1, e1⟩ := hb
    obtain ⟨k, hk⟩ := (mk_eq_mk_iff' K _ _ _ _).1 (e0.symm.trans e1)
    exact one_ne_zero (h 0 1 (-k) (by rw [neg_smul, hk, one_smul, zero_smul]; abel)).2.1
  obtain ⟨x, hx⟩ := IsPt.exists X
  obtain ⟨s, t, e⟩ := (col_iff ha hb hx (ne h ha hb)).1 hX.1
  obtain ⟨s', t', e'⟩ := (col_iff ha' hb' hx (ne h' ha' hb')).1 hX.2
  obtain rfl : a' = o - a := by rw [ea]; abel
  obtain rfl : b' = o - b := by rw [eb]; abel
  obtain ⟨h1, h2, h3⟩ := h (-(s' + t')) (s + s') (t + t') (by
    rw [← sub_eq_zero.2 (e.trans e'.symm)]
    simp only [add_smul, neg_smul, smul_sub]; abel)
  have h4 : t = -s := by
    have h5 : t' = -s' := eq_neg_of_add_eq_zero_right (neg_eq_zero.1 h1)
    have h6 : s' = -s := eq_neg_of_add_eq_zero_right h2
    rw [eq_neg_of_add_eq_zero_left h3, h5, h6, neg_neg]
  rw [h4, neg_smul, ← sub_eq_add_neg, ← smul_sub] at e
  exact (e ▸ hx).of_smul

/-- The theorem of Desargues holds in the projective plane over every division ring. -/
theorem desargues : Desargues (On (K := K)) := by
  intro l m n O A A' B B' C C' P Q R hlm hmn hnl h1 h2 h3 h4 h5 h6 h7 h8 h9 n1 n2 n3 n4 n5 n6 n7
    n8 n9 _ _ hP hQ hR
  obtain ⟨o, ho⟩ := IsPt.exists O
  obtain ⟨a, a', ha, ha', ea⟩ := split h1 h2 h3 n1 n2 n3 ho
  obtain ⟨b, b', hb, hb', eb⟩ := split h4 h5 h6 n4 n5 n6 ho
  obtain ⟨c, c', hc, hc', ec⟩ := split h7 h8 h9 n7 n8 n9 ho
  have p := side (indep_of_lines hlm h1 h2 h4 h5 n1 n4 ho ha hb)
    (indep_of_lines hlm h1 h3 h4 h6 n2 n5 ho ha' hb') ha ha' hb hb' ea eb hP
  have q := side (indep_of_lines hmn h4 h5 h7 h8 n4 n7 ho hb hc)
    (indep_of_lines hmn h4 h6 h7 h9 n5 n8 ho hb' hc') hb hb' hc hc' eb ec hQ
  have r := side (indep_of_lines hnl h7 h8 h1 h2 n7 n1 ho hc ha)
    (indep_of_lines hnl h7 h9 h1 h3 n8 n2 ho hc' ha') hc hc' ha ha' ec ea hR
  by_contra h
  exact one_ne_zero ((not_col_iff p q r).1 h 1 1 1 (by simp only [one_smul]; abel)).1

/-- The six points of Pappus in vectors: `A` and `C` on the line `OB`. -/
theorem normal {l : Ln K} {O B X : Pt K} (hO : On O l) (hB : On B l) (hX : On X l) (hOB : O ≠ B)
    (hXB : X ≠ B) {o b : Fin 3 → K} (ho : IsPt O o) (hb : IsPt B b) :
    ∃ t : K, IsPt X (o + t • b) := by
  obtain ⟨x, hx⟩ := IsPt.exists X
  obtain ⟨s, t, rfl⟩ := (on_line_iff ho hb hx hOB hO hB).1 hX
  have hs : s ≠ 0 := by
    rintro rfl
    rw [zero_smul, zero_add] at hx
    exact hXB (hx.of_smul.eq hb)
  refine ⟨s⁻¹ * t, ?_⟩
  have := hx.smul (inv_ne_zero hs)
  rwa [smul_add, smul_smul, smul_smul, inv_mul_cancel₀ hs, one_smul] at this

/-- The theorem of Pappus holds in the projective plane over every field. -/
theorem pappus_field {F : Type*} [Field F] : Pappus (On (K := F)) := by
  intro l m A B C A' B' C' P Q R hlm hA hB hC hA' hB' hC' n1 n2 n3 n4 n5 n6 a1 a2 a3 a4 a5 a6
    hP hQ hR
  obtain ⟨O, hOl, hOm⟩ := exists_common l m
  have nl : ∀ {X}, ¬ On X m → O ≠ X := by rintro X h rfl; exact h hOm
  have nm : ∀ {X}, ¬ On X l → O ≠ X := by rintro X h rfl; exact h hOl
  obtain ⟨o, ho⟩ := IsPt.exists O
  obtain ⟨b₀, hb₀⟩ := IsPt.exists B
  obtain ⟨c₀, hc₀⟩ := IsPt.exists B'
  obtain ⟨t, ha⟩ := normal hOl hB hA (nl a2) n1 ho hb₀
  obtain ⟨t', ha'⟩ := normal hOm hB' hA' (nm a5) n4 ho hc₀
  have ht : t ≠ 0 := by
    rintro rfl
    rw [zero_smul, add_zero] at ha
    exact nl a1 (ho.eq ha)
  have ht' : t' ≠ 0 := by
    rintro rfl
    rw [zero_smul, add_zero] at ha'
    exact nm a4 (ho.eq ha')
  have hb := hb₀.smul ht
  have hb' := hc₀.smul ht'
  obtain ⟨x, hc⟩ := normal hOl hB hC (nl a2) n3.symm ho hb
  obtain ⟨y, hc'⟩ := normal hOm hB' hC' (nm a5) n6.symm ho hb'
  have hi := indep_of_lines hlm hOl hB hOm hB' (nl a2) (nm a5) ho hb hb'
  generalize t • b₀ = b at *
  generalize t' • c₀ = b' at *
  have off : ∀ {X Y : Pt F}, On X l → ¬ On Y l → X ≠ Y := by rintro X Y h h' rfl; exact h' h
  obtain ⟨p, hp⟩ := IsPt.exists P
  obtain ⟨q, hq⟩ := IsPt.exists Q
  obtain ⟨r, hr⟩ := IsPt.exists R
  obtain ⟨s₁, s₂, e₁⟩ := (col_iff ha hb' hp (off hA a5)).1 hP.1
  obtain ⟨s₃, s₄, e₂⟩ := (col_iff ha' hb hp (off hB a4).symm).1 hP.2
  obtain ⟨s₅, s₆, e₃⟩ := (col_iff hb hc' hq (off hB a6)).1 hQ.1
  obtain ⟨s₇, s₈, e₄⟩ := (col_iff hb' hc hq (off hC a5).symm).1 hQ.2
  obtain ⟨u₁, u₂, e₅⟩ := (col_iff hc ha' hr (off hC a4)).1 hR.1
  obtain ⟨u₃, u₄, e₆⟩ := (col_iff hc' ha hr (off hA a6).symm).1 hR.2
  have hp' : IsPt P (o + b + b') := by
    obtain ⟨h1, h2, h3⟩ := hi (s₁ - s₃) (s₁ - s₄) (s₂ - s₃) (by
      rw [← sub_eq_zero.2 (e₁.trans e₂.symm)]; module)
    have : s₁ • (o + b + b') = p := by
      rw [← e₁, sub_eq_zero.1 h3, ← sub_eq_zero.1 h1]; module
    exact (this ▸ hp).of_smul
  have hq' : IsPt Q (o + x • b + y • b') := by
    obtain ⟨h1, h2, h3⟩ := hi (s₆ - s₈) (s₅ - s₈ * x) (s₆ * y - s₇) (by
      rw [← sub_eq_zero.2 (e₃.trans e₄.symm)]; module)
    have : s₆ • (o + x • b + y • b') = q := by
      rw [← e₃, sub_eq_zero.1 h2, ← sub_eq_zero.1 h1]; module
    exact (this ▸ hq).of_smul
  have hy : 1 - y ≠ 0 := by
    intro h
    obtain rfl := (sub_eq_zero.1 h).symm
    exact n5 (ha'.eq (by rwa [one_smul] at hc'))
  obtain ⟨h1, h2, h3⟩ := hi (u₁ + u₂ - u₃ - u₄) (u₁ * x - u₄) (u₂ - u₃ * y) (by
    rw [← sub_eq_zero.2 (e₅.trans e₆.symm)]; module)
  by_contra h
  have h4 := (not_col_iff hp' hq' hr).1 h (u₁ * x * y) (-u₁) (1 - y) (by
    rw [← e₅]
    have h5 : u₂ = u₃ * y := sub_eq_zero.1 h3
    have h6 : u₃ * (1 - y) = u₁ * (1 - x) := by linear_combination -h1 + h2 + h3
    have h7 : (1 - y) * u₂ = u₁ * (1 - x) * y := by rw [h5, ← h6]; ring
    have h8 : (1 - y) • (u₁ • (o + x • b) + u₂ • (o + b')) =
        ((1 - y) * u₁) • (o + x • b) + (u₁ * (1 - x) * y) • (o + b') := by
      rw [smul_add, smul_smul, smul_smul, h7]
    rw [h8]
    module)
  exact hy h4.2.2

/-- If the theorem of Pappus holds in the projective plane over `K`, then `K` is commutative. -/
theorem comm_of_pappus (hK : Pappus (On (K := K))) (l m : K) : l * m = m * l := by
  by_contra hlm
  have hl : l ≠ 0 := by rintro rfl; simp at hlm
  have hm : m ≠ 0 := by rintro rfl; simp at hlm
  have hl1 : l ≠ 1 := by rintro rfl; simp at hlm
  have hm1 : m ≠ 1 := by rintro rfl; simp at hlm
  have h1 : l * m ≠ 1 := fun h => hlm (by rw [h, mul_eq_one_comm.1 h])
  have h2 : m * l ≠ 1 := fun h => hlm (by rw [h, mul_eq_one_comm.1 h])
  have nz : ∀ x y : K, (![x, y, 1] : Fin 3 → K) ≠ 0 := fun x y h => one_ne_zero (congrFun h 2)
  have hab : ∀ {x y x' y' : K}, mk K _ (nz x y) = mk K _ (nz x' y') → x = x' ∧ y = y' := by
    intro x y x' y' h
    obtain ⟨c, hc⟩ := (mk_eq_mk_iff' K _ _ _ _).1 h
    have h0 := congrFun hc 0
    have h1 := congrFun hc 1
    have h2 : c = 1 := by simpa using congrFun hc 2
    subst h2
    exact ⟨by simpa using h0.symm, by simpa using h1.symm⟩
  let A := mk K _ (nz 1 0)
  let B := mk K _ (nz l 0)
  let C := mk K _ (nz (m * l) 0)
  let A' := mk K _ (nz 0 (l * m))
  let B' := mk K _ (nz 0 m)
  let C' := mk K _ (nz 0 1)
  have nP : (![1, -m, 0] : Fin 3 → K) ≠ 0 := fun h => one_ne_zero (congrFun h 0)
  have nQ : (![l, -1, 0] : Fin 3 → K) ≠ 0 := fun h => hl (congrFun h 0)
  have nAB : A ≠ B := fun h => hl1 (hab h).1.symm
  have nAB' : B' ≠ C' := fun h => hm1 (hab h).2
  obtain ⟨k, hA, hB⟩ := exists_line A B
  obtain ⟨k', hB', hC'⟩ := exists_line B' C'
  have on1 : ∀ x y : K, On (mk K _ (nz x y)) k ↔ y = 0 := by
    intro x y
    rw [on_line_iff (isPt_mk (nz 1 0)) (isPt_mk (nz l 0)) (isPt_mk (nz x y)) nAB hA hB]
    constructor
    · rintro ⟨s, t, e⟩
      simpa using (congrFun e 1).symm
    · rintro rfl
      have h3 : l - 1 ≠ 0 := sub_ne_zero.2 hl1
      refine ⟨1 - (x - 1) * (l - 1)⁻¹, (x - 1) * (l - 1)⁻¹, ?_⟩
      have h4 : (x - 1) * (l - 1)⁻¹ * l = (x - 1) + (x - 1) * (l - 1)⁻¹ := by
        have : (x - 1) * (l - 1)⁻¹ * (l - 1) = x - 1 := by
          rw [mul_assoc, inv_mul_cancel₀ h3, mul_one]
        rw [mul_sub, mul_one, sub_eq_iff_eq_add] at this
        exact this
      ext i
      fin_cases i
      · simp [h4]
      · simp
      · simp
  have on2 : ∀ x y : K, On (mk K _ (nz x y)) k' ↔ x = 0 := by
    intro x y
    rw [on_line_iff (isPt_mk (nz 0 m)) (isPt_mk (nz 0 1)) (isPt_mk (nz x y)) nAB' hB' hC']
    constructor
    · rintro ⟨s, t, e⟩
      simpa using (congrFun e 0).symm
    · rintro rfl
      have h3 : m - 1 ≠ 0 := sub_ne_zero.2 hm1
      refine ⟨(y - 1) * (m - 1)⁻¹, 1 - (y - 1) * (m - 1)⁻¹, ?_⟩
      have h4 : (y - 1) * (m - 1)⁻¹ * m = (y - 1) + (y - 1) * (m - 1)⁻¹ := by
        have : (y - 1) * (m - 1)⁻¹ * (m - 1) = y - 1 := by
          rw [mul_assoc, inv_mul_cancel₀ h3, mul_one]
        rw [mul_sub, mul_one, sub_eq_iff_eq_add] at this
        exact this
      ext i
      fin_cases i
      · simp
      · simp [h4]
      · simp
  have hml : m * l ≠ 0 := mul_ne_zero hm hl
  have hlm0 : l * m ≠ 0 := mul_ne_zero hl hm
  -- `R` is the common point of `CA'` and `C'A`
  have nCA : C ≠ A' := fun h => hml (hab h).1
  have nCA' : C' ≠ A := fun h => one_ne_zero (hab h).2
  obtain ⟨g, g1, g2⟩ := exists_line C A'
  obtain ⟨g', g3, g4⟩ := exists_line C' A
  obtain ⟨R, g5, g6⟩ := exists_common g g'
  have hP : Meet On A B' A' B (mk K _ nP) := by
    constructor
    · refine (col_iff (isPt_mk _) (isPt_mk _) (isPt_mk _) fun h => one_ne_zero (hab h).1).2
        ⟨1, -1, ?_⟩
      ext i; fin_cases i <;> simp
    · refine (col_iff (isPt_mk _) (isPt_mk _) (isPt_mk _) fun h => hlm0 (hab h).2).2
        ⟨-l⁻¹, l⁻¹, ?_⟩
      ext i; fin_cases i <;> simp [hl]
  have hQ : Meet On B C' B' C (mk K _ nQ) := by
    constructor
    · refine (col_iff (isPt_mk _) (isPt_mk _) (isPt_mk _) fun h => hl (hab h).1).2 ⟨1, -1, ?_⟩
      ext i; fin_cases i <;> simp
    · refine (col_iff (isPt_mk _) (isPt_mk _) (isPt_mk _) fun h => hm (hab h).2).2
        ⟨-m⁻¹, m⁻¹, ?_⟩
      ext i; fin_cases i <;> simp [hm]
  have key := hK k k' A B C A' B' C' (mk K _ nP) (mk K _ nQ) R
    (by rintro rfl; exact one_ne_zero ((on1 0 1).1 hC'))
    hA hB ((on1 _ _).2 rfl) ((on2 _ _).2 rfl) hB' hC'
    nAB (fun h => h2 (hab h).1.symm) (fun h => hm1 (mul_right_cancel₀ hl ((one_mul l).trans
      (hab h).1).symm)) (fun h => hl1 (mul_right_cancel₀ hm ((hab h).2.trans (one_mul m).symm)))
    (fun h => h1 (hab h).2) nAB'
    (fun h => one_ne_zero ((on2 _ _).1 h)) (fun h => hl ((on2 _ _).1 h))
    (fun h => hml ((on2 _ _).1 h)) (fun h => hlm0 ((on1 _ _).1 h)) (fun h => hm ((on1 _ _).1 h))
    (fun h => one_ne_zero ((on1 _ _).1 h)) hP hQ ⟨⟨g, g1, g2, g5⟩, ⟨g', g3, g4, g6⟩⟩
  have nPQ : mk K _ nP ≠ mk K _ nQ := by
    intro h
    obtain ⟨c, hc⟩ := (mk_eq_mk_iff' K _ _ _ _).1 h
    have e0 : c * l = 1 := by simpa using congrFun hc 0
    have e1 : c = m := by simpa using congrFun hc 1
    exact h2 (e1 ▸ e0)
  obtain ⟨r, hr⟩ := IsPt.exists R
  obtain ⟨s, t, e⟩ := (col_iff (isPt_mk nP) (isPt_mk nQ) hr nPQ).1 key
  have r2 : r 2 = 0 := by simpa using (congrFun e 2).symm
  obtain ⟨s₁, t₁, e₁⟩ := (on_line_iff (isPt_mk _) (isPt_mk _) hr nCA g1 g2).1 g5
  obtain ⟨s₂, t₂, e₂⟩ := (on_line_iff (isPt_mk _) (isPt_mk _) hr nCA' g3 g4).1 g6
  have x0 : s₁ * (m * l) = r 0 := by simpa using congrFun e₁ 0
  have x1 : t₁ * (l * m) = r 1 := by simpa using congrFun e₁ 1
  have x2 : s₁ + t₁ = r 2 := by simpa using congrFun e₁ 2
  have y0 : t₂ = r 0 := by simpa using congrFun e₂ 0
  have y1 : s₂ = r 1 := by simpa using congrFun e₂ 1
  have y2 : s₂ + t₂ = r 2 := by simpa using congrFun e₂ 2
  rw [r2] at x2 y2
  have z1 : t₁ = -s₁ := eq_neg_of_add_eq_zero_right x2
  have z2 : s₁ * (l * m) = s₁ * (m * l) := by
    rw [x0, ← y0, eq_neg_of_add_eq_zero_right y2, y1, ← x1, z1, neg_mul, neg_neg]
  have hs : s₁ ≠ 0 := by
    rintro rfl
    apply hr.1
    rw [← e₁, z1, neg_zero, zero_smul, zero_smul, add_zero]
  exact hlm (mul_left_cancel₀ hs z2)

/-- The theorem of Pappus holds in the projective plane over `K` iff `K` is commutative. -/
theorem pappus_iff : Pappus (On (K := K)) ↔ ∀ l m : K, l * m = m * l := by
  refine ⟨comm_of_pappus, fun h => ?_⟩
  let F : Field K := { ‹DivisionRing K› with mul_comm := h }
  exact @pappus_field K F

theorem diagonalAlways_of (h : (1 : K) + 1 = 0) : DiagonalAlways (On (K := K)) :=
  fun _ _ _ _ p q r hq hD => ((diagonal hq).2 p q r hD).2 h

theorem diagonalNever_of (h : (1 : K) + 1 ≠ 0) : DiagonalNever (On (K := K)) :=
  fun _ _ _ _ p q r hq hD hc => h (((diagonal hq).2 p q r hD).1 hc)

end DivisionRing

section Glass

/-- The parallel axiom of the glass plane, from the certificate of `geo.projective.moulton`. -/
theorem play : Completion.Play Moulton.Inc := fun l p h => Moulton.parallel p l h

/-- A point at infinity of the glass plane: a class of parallel lines. -/
abbrev Dir := Completion.D play

/-- The class of the line `l`. -/
abbrev dir (l : Moulton.Line) : Dir := Completion.dir play l

/-- The projective plane of the glass plane: the points of `ℝ × ℝ` and the classes of parallel lines
lie on the lines of the glass plane and on the line `none` at infinity. -/
abbrev Glass : Moulton.Pt ⊕ Dir → Option Moulton.Line → Prop := Completion.inc play

theorem glass_join : Completion.Join Glass := Completion.joins play Moulton.join

theorem dir_eq_iff {l k : Moulton.Line} : dir l = dir k ↔ l.1 = k.1 := by
  constructor
  · intro h
    rcases (Quotient.exact h : Completion.Par Moulton.Inc l k) with rfl | h
    · rfl
    · exact Moulton.same l k h
  · intro h
    refine Quotient.sound (show Completion.Par Moulton.Inc l k from ?_)
    by_cases e : l = k
    · exact Or.inl e
    · refine Or.inr fun p h1 h2 => e ?_
      obtain ⟨m, b⟩ := l
      obtain ⟨m', b'⟩ := k
      obtain rfl : m = m' := h
      cases m with
      | none => exact Prod.ext rfl (h1.symm.trans h2)
      | some m =>
        have h3 : p.2 = b + Moulton.g m p.1 := h1
        have h4 : p.2 = b' + Moulton.g m p.1 := h2
        exact Prod.ext rfl (by dsimp only; linarith)

/-- In a plane three points are not on a line if one of them misses the line through the others. -/
theorem not_col {P L : Type*} {I : P → L → Prop} (h : Completion.Join I) {p q r : P} (hpq : p ≠ q)
    (l : L) (h1 : I p l) (h2 : I q l) (h3 : ¬ I r l) : ¬ Col I p q r := by
  rintro ⟨k, h4, h5, h6⟩
  exact h3 ((h p q hpq).unique ⟨h4, h5⟩ ⟨h1, h2⟩ ▸ h6)

/-- Three points of the glass plane on one of its lines. -/
theorem col_inl {p q r : Moulton.Pt} (l : Moulton.Line) (h1 : Moulton.Inc p l)
    (h2 : Moulton.Inc q l) (h3 : Moulton.Inc r l) :
    Col Glass (Sum.inl p) (Sum.inl q) (Sum.inl r) := ⟨some l, h1, h2, h3⟩

theorem not_col_inl {p q r : Moulton.Pt} (hpq : p ≠ q) (l : Moulton.Line) (h1 : Moulton.Inc p l)
    (h2 : Moulton.Inc q l) (h3 : ¬ Moulton.Inc r l) :
    ¬ Col Glass (Sum.inl p) (Sum.inl q) (Sum.inl r) :=
  not_col glass_join (fun h => hpq (Sum.inl.inj h)) (some l) h1 h2 h3

/-- The figure of the exercise "Ten points, and one of them in the glass". -/
theorem glass_desargues : ¬ Desargues Glass := by
  intro h
  refine not_col_inl (p := (-5, 6)) (q := (-3, 5)) (r := (1, 3)) (by norm_num)
    (some (-1 / 2), 7 / 2) ?_ ?_ ?_ (h (some (some 0, 0)) (some (some (1 / 2), 9 / 2))
      (some (some (-1 / 2), -9 / 2)) (.inl (-9, 0)) (.inl (-1, 0)) (.inl (-5, 0)) (.inl (-3, 3))
      (.inl (-5, 2)) (.inl (-3, -3)) (.inl (-7, -1)) _ _ _ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
      ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
      (not_col_inl ?_ (some (-3 / 2), -3 / 2) ?_ ?_ ?_) (not_col_inl ?_ (none, -5) ?_ ?_ ?_)
      ⟨col_inl (some (-3 / 2), -3 / 2) ?_ ?_ ?_, col_inl (none, -5) ?_ ?_ ?_⟩
      ⟨col_inl (none, -3) ?_ ?_ ?_, col_inl (some (3 / 2), 19 / 2) ?_ ?_ ?_⟩
      ⟨col_inl (some (3 / 2), 3 / 2) ?_ ?_ ?_, col_inl (some (1 / 2), 5 / 2) ?_ ?_ ?_⟩)
  all_goals norm_num [Completion.inc, Moulton.Inc, Moulton.g, Moulton.bend]

/-- The figure of the problem "Pappus in the glass". -/
theorem glass_pappus : ¬ Pappus Glass := by
  intro h
  refine not_col_inl (p := (-1, 6)) (q := (-3, 8)) (r := (1, 4)) (by norm_num)
    (some (-1), 5) ?_ ?_ ?_ (h (some (some (-1), -5)) (some (some (-1), 0)) (.inl (-5, 0))
      (.inl (-1, -4)) (.inl (-3, -2)) (.inl (-1, 1)) (.inl (-3, 3)) (.inl (-2, 2)) _ _ _
      ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
      ⟨col_inl (some (3 / 2), 15 / 2) ?_ ?_ ?_, col_inl (none, -1) ?_ ?_ ?_⟩
      ⟨col_inl (some (-6), -10) ?_ ?_ ?_, col_inl (none, -3) ?_ ?_ ?_⟩
      ⟨col_inl (some (3 / 2), 5 / 2) ?_ ?_ ?_, col_inl (some (2 / 3), 10 / 3) ?_ ?_ ?_⟩)
  all_goals norm_num [Completion.inc, Moulton.Inc, Moulton.g, Moulton.bend]

/-- A parallelogram to the left of the axis with sides parallel to the axes. Two of its diagonal
points are at infinity, the third is `(-3/2, 1/2)`. -/
theorem glass_parallelogram :
    Quad Glass (.inl (-2, 0)) (.inl (-1, 0)) (.inl (-2, 1)) (.inl (-1, 1)) ∧
    Diagonal Glass (.inl (-2, 0)) (.inl (-1, 0)) (.inl (-2, 1)) (.inl (-1, 1))
      (.inr (dir (some 0, 0))) (.inr (dir (none, 0))) (.inl (-3 / 2, 1 / 2)) ∧
    ¬ Col Glass (.inr (dir (some 0, 0))) (.inr (dir (none, 0))) (.inl (-3 / 2, 1 / 2)) := by
  refine ⟨⟨not_col_inl ?_ (some 0, 0) ?_ ?_ ?_, not_col_inl ?_ (some 0, 0) ?_ ?_ ?_,
    not_col_inl ?_ (none, -2) ?_ ?_ ?_, not_col_inl ?_ (some (-1), -1) ?_ ?_ ?_⟩,
    ⟨⟨⟨some (some 0, 0), ?_, ?_, rfl⟩, ⟨some (some 0, 1), ?_, ?_, dir_eq_iff.2 rfl⟩⟩,
      ⟨⟨some (none, -2), ?_, ?_, dir_eq_iff.2 rfl⟩, ⟨some (none, -1), ?_, ?_, dir_eq_iff.2 rfl⟩⟩,
      col_inl (some 1, 2) ?_ ?_ ?_, col_inl (some (-1), -1) ?_ ?_ ?_⟩,
    not_col glass_join (fun h => Option.some_ne_none _ (dir_eq_iff.1 (Sum.inr.inj h))) none trivial
      trivial id⟩
  all_goals norm_num [Completion.inc, Moulton.Inc, Moulton.g, Moulton.bend]

theorem glass_diagonal : ¬ DiagonalAlways Glass := fun h =>
  glass_parallelogram.2.2 (h _ _ _ _ _ _ _ glass_parallelogram.1 glass_parallelogram.2.1)

end Glass

theorem quaternion_not_comm : ¬ ∀ l m : ℍ[ℝ], l * m = m * l := by
  intro h
  have := congrArg QuaternionAlgebra.imK (h ⟨0, 1, 0, 0⟩ ⟨0, 0, 1, 0⟩)
  norm_num [Quaternion.imK_mul] at this

/-- The claim `m6`: the table, row by row. -/
theorem certificate :
    -- what the three figures say about a division ring `K`
    (∀ (K : Type*) [DivisionRing K], Desargues (On (K := K)) ∧
      (Pappus (On (K := K)) ↔ ∀ l m : K, l * m = m * l) ∧
      ((1 : K) + 1 = 0 → DiagonalAlways (On (K := K))) ∧
      ((1 : K) + 1 ≠ 0 → DiagonalNever (On (K := K)))) ∧
    -- the real plane
    (Desargues (On (K := ℝ)) ∧ Pappus (On (K := ℝ)) ∧ DiagonalNever (On (K := ℝ))) ∧
    -- the quaternions
    (Desargues (On (K := ℍ[ℝ])) ∧ ¬ Pappus (On (K := ℍ[ℝ])) ∧ DiagonalNever (On (K := ℍ[ℝ]))) ∧
    -- the plane with seven points
    (Desargues (On (K := ZMod 2)) ∧ Pappus (On (K := ZMod 2)) ∧
      DiagonalAlways (On (K := ZMod 2))) ∧
    -- the glass plane with its points at infinity
    (¬ Desargues Glass ∧ ¬ Pappus Glass ∧ ¬ DiagonalAlways Glass) ∧
    -- the parallelogram with the corners `(-2,0)`, `(-1,0)`, `(-1,1)`, `(-2,1)`
    (Quad Glass (.inl (-2, 0)) (.inl (-1, 0)) (.inl (-2, 1)) (.inl (-1, 1)) ∧
      Diagonal Glass (.inl (-2, 0)) (.inl (-1, 0)) (.inl (-2, 1)) (.inl (-1, 1))
        (.inr (dir (some 0, 0))) (.inr (dir (none, 0))) (.inl (-3 / 2, 1 / 2)) ∧
      ¬ Col Glass (.inr (dir (some 0, 0))) (.inr (dir (none, 0))) (.inl (-3 / 2, 1 / 2))) := by
  have h2 : (1 : ℍ[ℝ]) + 1 ≠ 0 := by
    intro h
    have := congrArg QuaternionAlgebra.re h
    norm_num at this
  exact ⟨fun K _ => ⟨desargues, pappus_iff, diagonalAlways_of, diagonalNever_of⟩,
    ⟨desargues, pappus_field, diagonalNever_of (by norm_num)⟩,
    ⟨desargues, fun h => quaternion_not_comm (pappus_iff.1 h), diagonalNever_of h2⟩,
    ⟨desargues, pappus_field, diagonalAlways_of (by decide)⟩,
    ⟨glass_desargues, glass_pappus, glass_diagonal⟩, glass_parallelogram⟩

end Arche.Developments.HalfOfGlass.Claim6
