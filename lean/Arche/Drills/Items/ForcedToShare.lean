import Mathlib.LinearAlgebra.Basis.Flag
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.RingTheory.Polynomial.DegreeLT
import Mathlib.Tactic

set_option autoImplicit false

namespace Arche.Drills.Items.ForcedToShare

/-!
Certificates for the drills of
`library/drills/dev.lin.dimension.meeting.forced-to-share.yaml`.

`K` is any field and `V` any vector space over `K` of the dimension that the drill names. The sum of
two subspaces is `U ⊔ W`, the intersection is `U ⊓ W`, and `finrank K U` is the dimension of `U`.
-/

open Module Submodule Set Polynomial

universe u v

section General
variable {K : Type u} {V : Type v} [Field K] [AddCommGroup V] [Module K V]

/-- The span of the vectors of a basis at the places in `s`. -/
noncomputable def spanOf {n : ℕ} (b : Basis (Fin n) K V) (s : Finset (Fin n)) : Submodule K V :=
  span K (b '' s)

/-- The span of `k` vectors of a basis has the dimension `k`. -/
lemma finrank_spanOf {n : ℕ} (b : Basis (Fin n) K V) (s : Finset (Fin n)) :
    finrank K (spanOf b s) = s.card := by
  have h : LinearIndependent K fun i : s => b i := b.linearIndependent.comp _ Subtype.val_injective
  have := finrank_span_eq_card h
  rw [Fintype.card_coe] at this
  rw [← this, spanOf, image_eq_range]
  rfl

/-- The sum of two such spans is the span of all the vectors that occur. -/
lemma spanOf_sup {n : ℕ} (b : Basis (Fin n) K V) (s t : Finset (Fin n)) :
    spanOf b s ⊔ spanOf b t = spanOf b (s ∪ t) := by
  rw [spanOf, spanOf, spanOf, ← span_union, ← image_union, Finset.coe_union]

/-- The intersection of two such spans has as many dimensions as there are common vectors. -/
lemma finrank_spanOf_inf {n : ℕ} (b : Basis (Fin n) K V) (s t : Finset (Fin n)) :
    finrank K ↥(spanOf b s ⊓ spanOf b t) = (s ∩ t).card := by
  have := b.finiteDimensional_of_finite
  have h := finrank_sup_add_finrank_inf_eq (spanOf b s) (spanOf b t)
  rw [spanOf_sup, finrank_spanOf, finrank_spanOf, finrank_spanOf] at h
  have := Finset.card_union_add_card_inter s t
  omega

/-- In a chain of subspaces no dimension occurs twice. -/
lemma chain_injOn [FiniteDimensional K V] {C : Set (Submodule K V)} (hC : IsChain (· ≤ ·) C) :
    InjOn (fun X : Submodule K V => finrank K X) C := by
  intro X hX Y hY h
  rcases hC.total hX hY with hle | hle
  · exact eq_of_le_of_finrank_eq hle h
  · exact (eq_of_le_of_finrank_eq hle h.symm).symm

/-- A chain whose dimensions all lie between `a` and `b` has at most `b + 1 - a` members. -/
lemma chain_encard_le [FiniteDimensional K V] {C : Set (Submodule K V)} (hC : IsChain (· ≤ ·) C)
    {a b : ℕ} (h : ∀ X ∈ C, finrank K X ∈ Icc a b) : C.encard ≤ ((b + 1 - a : ℕ) : ℕ∞) := by
  rw [← (chain_injOn hC).encard_image]
  have hs : (fun X : Submodule K V => finrank K X) '' C ⊆ Icc a b := by
    rintro _ ⟨X, hX, rfl⟩
    exact h X hX
  refine (encard_le_encard hs).trans ?_
  rw [← Finset.coe_Icc, encard_coe_eq_coe_finsetCard, Nat.card_Icc]

/-- Every subspace of dimension `m` in a space of dimension `m + k` is spanned by the first `m`
vectors of a suitable basis. -/
lemma exists_basis_flag {m k : ℕ} [FiniteDimensional K V] (hV : finrank K V = m + k)
    (U : Submodule K V) (hU : finrank K U = m) :
    ∃ b : Basis (Fin (m + k)) K V, U = spanOf b (Finset.univ.filter fun i => (i : ℕ) < m) := by
  obtain ⟨C, hC⟩ := U.exists_isCompl
  have hc : finrank K C = k := by have := finrank_add_eq_of_isCompl hC; omega
  let b := (((finBasisOfFinrankEq K U hU).prod (finBasisOfFinrankEq K C hc)).map
    (prodEquivOfIsCompl U C hC)).reindex finSumFinEquiv
  refine ⟨b, (eq_of_le_of_finrank_eq ?_ ?_).symm⟩
  · rw [spanOf, span_le]
    rintro _ ⟨i, hi, rfl⟩
    have hi' : (i : ℕ) < m := by simpa using hi
    obtain ⟨j, rfl⟩ : ∃ j : Fin m, i = Fin.castAdd k j := ⟨⟨i, hi'⟩, rfl⟩
    simp [b]
  · rw [finrank_spanOf, hU]
    have : (Finset.univ.filter fun i : Fin (m + k) => (i : ℕ) < m) =
        Finset.univ.map (Fin.castAddEmb k) := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map]
      exact ⟨fun h => ⟨⟨i, h⟩, rfl⟩, by rintro ⟨j, rfl⟩; simp⟩
    rw [this, Finset.card_map, Finset.card_univ, Fintype.card_fin]

end General

/-! ### How much is shared? -/

/-- Drill `dev.lin.dimension.meeting.forced-to-share/seven-and-eight`. In every space of dimension `10`
the least dimension of `U ⊓ W` is `5` and the greatest is `7`, for `U` of dimension `7` and `W` of
dimension `8`, and both occur. The last part is the explanation: the dimensions of sum and intersection
add up to `15`, the sum has a dimension from `8` to `10`, and the intersection has dimension `7`
exactly if `U` lies in `W`. -/
theorem seven_and_eight (K : Type u) (V : Type v) [Field K] [AddCommGroup V] [Module K V]
    (hV : finrank K V = 10) :
    IsLeast {d | ∃ U W : Submodule K V, finrank K U = 7 ∧ finrank K W = 8 ∧
      finrank K ↥(U ⊓ W) = d} 5 ∧
    IsGreatest {d | ∃ U W : Submodule K V, finrank K U = 7 ∧ finrank K W = 8 ∧
      finrank K ↥(U ⊓ W) = d} 7 ∧
    ∀ U W : Submodule K V, finrank K U = 7 → finrank K W = 8 →
      finrank K ↥(U ⊓ W) = 15 - finrank K ↥(U ⊔ W) ∧
      8 ≤ finrank K ↥(U ⊔ W) ∧ finrank K ↥(U ⊔ W) ≤ 10 ∧
      (finrank K ↥(U ⊓ W) = 7 ↔ U ≤ W) := by
  have : FiniteDimensional K V := .of_finrank_pos (by omega)
  let b := finBasisOfFinrankEq K V hV
  have key : ∀ U W : Submodule K V, finrank K U = 7 → finrank K W = 8 →
      finrank K ↥(U ⊔ W) + finrank K ↥(U ⊓ W) = 15 ∧ finrank K ↥(U ⊔ W) ≤ 10 ∧
      8 ≤ finrank K ↥(U ⊔ W) := fun U W hU hW => by
    have h := finrank_sup_add_finrank_inf_eq U W
    have h1 := (U ⊔ W).finrank_le
    have h2 := finrank_mono (le_sup_right : W ≤ U ⊔ W)
    omega
  refine ⟨⟨⟨spanOf b {0, 1, 2, 3, 4, 5, 6}, spanOf b {2, 3, 4, 5, 6, 7, 8, 9}, ?_, ?_, ?_⟩, ?_⟩,
    ⟨⟨spanOf b {0, 1, 2, 3, 4, 5, 6}, spanOf b {0, 1, 2, 3, 4, 5, 6, 7}, ?_, ?_, ?_⟩, ?_⟩, ?_⟩
  · rw [finrank_spanOf]; rfl
  · rw [finrank_spanOf]; rfl
  · rw [finrank_spanOf_inf]; rfl
  · rintro d ⟨U, W, hU, hW, rfl⟩
    have := key U W hU hW
    omega
  · rw [finrank_spanOf]; rfl
  · rw [finrank_spanOf]; rfl
  · rw [finrank_spanOf_inf]; rfl
  · rintro d ⟨U, W, hU, hW, rfl⟩
    have := key U W hU hW
    omega
  · intro U W hU hW
    have := key U W hU hW
    refine ⟨by omega, by omega, by omega, fun h => ?_, fun h => by rw [inf_eq_left.2 h, hU]⟩
    exact inf_eq_left.1 (eq_of_le_of_finrank_eq inf_le_left (h.trans hU.symm))

/-- There are subspaces of `V` with the dimensions `a` and `b` whose intersection has the
dimension `c`. -/
def Possible (K : Type u) (V : Type v) [Field K] [AddCommGroup V] [Module K V] (a b c : ℕ) : Prop :=
  ∃ U W : Submodule K V, finrank K U = a ∧ finrank K W = b ∧ finrank K ↥(U ⊓ W) = c

/-- Drill `dev.lin.dimension.meeting.forced-to-share/which-triples`. In every space of dimension `5`
the triples `3, 3, 1` and `2, 3, 0` and `4, 2, 2` occur, and `3, 3, 0` and `4, 4, 2` do not. The other
parts are the explanation: the formula for the sum and its bound `5`, the five numbers
`5, 6, 5, 6, 4`, and that spans of vectors of one basis, whichever it is, give the possible triples. -/
theorem which_triples (K : Type u) (V : Type v) [Field K] [AddCommGroup V] [Module K V]
    (hV : finrank K V = 5) :
    (Possible K V 3 3 1 ∧ ¬ Possible K V 3 3 0 ∧ Possible K V 2 3 0 ∧ ¬ Possible K V 4 4 2 ∧
      Possible K V 4 2 2) ∧
    (∀ U W : Submodule K V,
      finrank K ↥(U ⊔ W) = finrank K U + finrank K W - finrank K ↥(U ⊓ W) ∧
      finrank K U + finrank K W - finrank K ↥(U ⊓ W) ≤ 5) ∧
    (3 + 3 - 1 = 5 ∧ 3 + 3 - 0 = 6 ∧ 2 + 3 - 0 = 5 ∧ 4 + 4 - 2 = 6 ∧ 4 + 2 - 2 = 4) ∧
    ∀ b : Basis (Fin 5) K V,
      (finrank K (spanOf b {0, 1, 2}) = 3 ∧ finrank K (spanOf b {2, 3, 4}) = 3 ∧
        finrank K ↥(spanOf b {0, 1, 2} ⊓ spanOf b {2, 3, 4}) = 1) ∧
      (finrank K (spanOf b {0, 1}) = 2 ∧ finrank K (spanOf b {2, 3, 4}) = 3 ∧
        finrank K ↥(spanOf b {0, 1} ⊓ spanOf b {2, 3, 4}) = 0) ∧
      (finrank K (spanOf b {0, 1, 2, 3}) = 4 ∧ finrank K (spanOf b {0, 1}) = 2 ∧
        finrank K ↥(spanOf b {0, 1, 2, 3} ⊓ spanOf b {0, 1}) = 2) := by
  have : FiniteDimensional K V := .of_finrank_pos (by omega)
  have key : ∀ U W : Submodule K V,
      finrank K ↥(U ⊔ W) = finrank K U + finrank K W - finrank K ↥(U ⊓ W) ∧
      finrank K U + finrank K W - finrank K ↥(U ⊓ W) ≤ 5 := fun U W => by
    have h := finrank_sup_add_finrank_inf_eq U W
    have h1 := (U ⊔ W).finrank_le
    omega
  have ex : ∀ b : Basis (Fin 5) K V,
      (finrank K (spanOf b {0, 1, 2}) = 3 ∧ finrank K (spanOf b {2, 3, 4}) = 3 ∧
        finrank K ↥(spanOf b {0, 1, 2} ⊓ spanOf b {2, 3, 4}) = 1) ∧
      (finrank K (spanOf b {0, 1}) = 2 ∧ finrank K (spanOf b {2, 3, 4}) = 3 ∧
        finrank K ↥(spanOf b {0, 1} ⊓ spanOf b {2, 3, 4}) = 0) ∧
      (finrank K (spanOf b {0, 1, 2, 3}) = 4 ∧ finrank K (spanOf b {0, 1}) = 2 ∧
        finrank K ↥(spanOf b {0, 1, 2, 3} ⊓ spanOf b {0, 1}) = 2) := fun b => by
    simp only [finrank_spanOf, finrank_spanOf_inf]
    decide
  obtain ⟨e1, e2, e3⟩ := ex (finBasisOfFinrankEq K V hV)
  refine ⟨⟨⟨_, _, e1⟩, ?_, ⟨_, _, e2⟩, ?_, ⟨_, _, e3⟩⟩, key, by norm_num, ex⟩
  · rintro ⟨U, W, h1, h2, h3⟩
    have := (key U W).2
    omega
  · rintro ⟨U, W, h1, h2, h3⟩
    have := (key U W).2
    omega

/-! ### What is missing? -/

/-- The rational polynomials of degree at most `6`, with `0` among them. -/
noncomputable abbrev UpToSix : Submodule ℚ ℚ[X] := degreeLE ℚ 6

/-- The subspace of the polynomials of degree at most `6` that are multiples of `x² + 1`. -/
noncomputable def multiples : Submodule ℚ UpToSix where
  carrier := {p | (X ^ 2 + 1 : ℚ[X]) ∣ (p : ℚ[X])}
  zero_mem' := dvd_zero _
  add_mem' := fun h k => dvd_add h k
  smul_mem' := fun c p h => by
    change _ ∣ ((c • p : UpToSix) : ℚ[X])
    rw [coe_smul, smul_eq_C_mul]
    exact Dvd.dvd.mul_left h _

/-- The span of `1` and `x`, inside the polynomials of degree at most `6`. -/
noncomputable def spanOneX : Submodule ℚ UpToSix := (span ℚ {1, X}).comap UpToSix.subtype

lemma monic_sq : (X ^ 2 + 1 : ℚ[X]).Monic := by monicity!

lemma degree_sq : (X ^ 2 + 1 : ℚ[X]).degree = 2 := by compute_degree!

lemma mem_spanOneX {p : UpToSix} : p ∈ spanOneX ↔ ∃ a b : ℚ, (p : ℚ[X]) = C a + C b * X := by
  rw [spanOneX, mem_comap, mem_span_pair]
  simp only [smul_eq_C_mul, mul_one, subtype_apply, eq_comm]

lemma finrank_upToSix : finrank ℚ UpToSix = 7 := by
  have : UpToSix = degreeLT ℚ 7 := by
    ext p
    rw [mem_degreeLE, mem_degreeLT, degree_lt_iff_coeff_zero,
      show (6 : WithBot ℕ) = ((6 : ℕ) : WithBot ℕ) from rfl, degree_le_iff_coeff_zero]
    simp only [Nat.cast_lt]
    rfl
  rw [this, (degreeLTEquiv ℚ 7).finrank_eq, finrank_fin_fun]

/-- The remainder of a division by `x² + 1` is `a + bx`. -/
lemma remainder (p : ℚ[X]) : ∃ a b : ℚ, p %ₘ (X ^ 2 + 1) = C a + C b * X := by
  have h : (p %ₘ (X ^ 2 + 1)).degree ≤ 1 := by
    have := degree_modByMonic_lt p monic_sq
    rw [degree_sq] at this
    exact Order.le_of_lt_succ this
  exact ⟨_, _, (eq_X_add_C_of_degree_le_one h).trans (add_comm _ _)⟩

lemma isCompl_spanOneX : IsCompl multiples spanOneX := by
  constructor
  · rw [Submodule.disjoint_def]
    intro p hp hq
    obtain ⟨a, b, h⟩ := mem_spanOneX.1 hq
    have hd : (p : ℚ[X]).degree < (X ^ 2 + 1 : ℚ[X]).degree := by
      rw [h, degree_sq, add_comm]
      exact degree_linear_lt
    exact Subtype.ext (eq_zero_of_dvd_of_degree_lt hp hd)
  · rw [codisjoint_iff, eq_top_iff]
    intro p _
    obtain ⟨a, b, h⟩ := remainder p
    have hr : (p : ℚ[X]) %ₘ (X ^ 2 + 1) ∈ UpToSix :=
      mem_degreeLE.2 ((degree_modByMonic_le_left).trans (mem_degreeLE.1 p.2))
    refine mem_sup.2 ⟨p - ⟨_, hr⟩, ?_, ⟨_, hr⟩, mem_spanOneX.2 ⟨a, b, h⟩, by simp⟩
    change _ ∣ (p : ℚ[X]) - (p : ℚ[X]) %ₘ (X ^ 2 + 1)
    exact ⟨(p : ℚ[X]) /ₘ (X ^ 2 + 1), by
      rw [sub_eq_iff_eq_add', modByMonic_add_div]⟩

lemma finrank_spanOneX : finrank ℚ spanOneX = 2 := by
  have hle : span ℚ {1, X} ≤ UpToSix := by
    rw [span_le]
    rintro _ (rfl | rfl)
    · exact mem_degreeLE.2 (degree_one_le.trans (by norm_num))
    · exact mem_degreeLE.2 (degree_X_le.trans (by norm_num))
  rw [spanOneX, (comapSubtypeEquivOfLe hle).finrank_eq]
  have h : LinearIndependent ℚ ![(1 : ℚ[X]), X] := by
    rw [LinearIndependent.pair_iff]
    intro s t h
    have h0 := congrArg (fun p : ℚ[X] => p.coeff 0) h
    have h1 := congrArg (fun p : ℚ[X] => p.coeff 1) h
    simp [coeff_one] at h0 h1
    exact ⟨h0, h1⟩
  have := finrank_span_eq_card h
  rwa [Matrix.range_cons_cons_empty, Fintype.card_fin] at this

/-- Drill `dev.lin.dimension.meeting.forced-to-share/multiples-of-a-polynomial`. The multiples of
`x² + 1` have dimension `5`, the quotient has dimension `2`, and every complement has dimension `2`.
The other parts are the explanation: the whole space has dimension `7`, the multiples are the
`(x² + 1)q` with `q` of degree at most `4`, the span of `1` and `x` is a complement, and the remainder
of a division by `x² + 1` is `a + bx`. -/
theorem multiples_of_a_polynomial :
    (finrank ℚ multiples = 5 ∧ finrank ℚ (UpToSix ⧸ multiples) = 2 ∧
      ∀ D : Submodule ℚ UpToSix, IsCompl multiples D → finrank ℚ D = 2) ∧
    finrank ℚ UpToSix = 7 ∧
    (∀ p : UpToSix, p ∈ multiples ↔ ∃ q : ℚ[X], q.degree ≤ 4 ∧ (p : ℚ[X]) = (X ^ 2 + 1) * q) ∧
    (∀ q : ℚ[X], q.degree ≤ 4 → (X ^ 2 + 1) * q ∈ UpToSix) ∧
    IsCompl multiples spanOneX ∧
    ∀ p : ℚ[X], ∃ a b : ℚ, p %ₘ (X ^ 2 + 1) = C a + C b * X := by
  have h7 := finrank_upToSix
  have : FiniteDimensional ℚ UpToSix := .of_finrank_pos (by omega)
  have h5 : finrank ℚ multiples = 5 := by
    have := finrank_add_eq_of_isCompl isCompl_spanOneX
    rw [finrank_spanOneX] at this
    omega
  have deg : ∀ q : ℚ[X], ((X ^ 2 + 1) * q).degree ≤ 6 ↔ q.degree ≤ 4 := fun q => by
    rw [degree_mul, degree_sq]
    rcases eq_or_ne q 0 with rfl | hq
    · simp
    · rw [degree_eq_natDegree hq]
      change ((2 : ℕ) : WithBot ℕ) + _ ≤ ((6 : ℕ) : WithBot ℕ) ↔ _ ≤ ((4 : ℕ) : WithBot ℕ)
      norm_cast
      omega
  refine ⟨⟨h5, ?_, fun D hD => ?_⟩, h7, fun p => ⟨?_, ?_⟩, fun q hq => ?_, isCompl_spanOneX,
    remainder⟩
  · have := finrank_quotient_add_finrank multiples
    omega
  · have := finrank_add_eq_of_isCompl hD
    omega
  · rintro ⟨q, hq⟩
    exact ⟨q, (deg q).1 (hq ▸ mem_degreeLE.1 p.2), hq⟩
  · rintro ⟨q, -, hq⟩
    exact ⟨q, hq⟩
  · exact mem_degreeLE.2 ((deg q).2 hq)

/-! ### A third one -/

/-- Drill `dev.lin.dimension.meeting.forced-to-share/three-lines`. In every space of dimension `3` the
sum of three different lines can have the dimensions `2` and `3` and no other, so in particular not
`1`. The last part is the explanation: any two of the lines meet only in `0`, two of them have a sum of
dimension `2`, and the third lies in this plane, and then the sum stays the same, or it does not, and
then the sum has dimension `3`. -/
theorem three_lines (K : Type u) (V : Type v) [Field K] [AddCommGroup V] [Module K V]
    (hV : finrank K V = 3) :
    {d | ∃ L₁ L₂ L₃ : Submodule K V, finrank K L₁ = 1 ∧ finrank K L₂ = 1 ∧ finrank K L₃ = 1 ∧
      L₁ ≠ L₂ ∧ L₁ ≠ L₃ ∧ L₂ ≠ L₃ ∧ finrank K ↥(L₁ ⊔ L₂ ⊔ L₃) = d} = {2, 3} ∧
    ∀ L₁ L₂ L₃ : Submodule K V, finrank K L₁ = 1 → finrank K L₂ = 1 → finrank K L₃ = 1 →
      L₁ ≠ L₂ → L₁ ≠ L₃ → L₂ ≠ L₃ →
      (L₁ ⊓ L₂ = ⊥ ∧ L₁ ⊓ L₃ = ⊥ ∧ L₂ ⊓ L₃ = ⊥) ∧ finrank K ↥(L₁ ⊔ L₂) = 2 ∧
      (L₃ ≤ L₁ ⊔ L₂ → L₁ ⊔ L₂ ⊔ L₃ = L₁ ⊔ L₂) ∧
      (¬ L₃ ≤ L₁ ⊔ L₂ → finrank K ↥(L₁ ⊔ L₂ ⊔ L₃) = 3) := by
  have : FiniteDimensional K V := .of_finrank_pos (by omega)
  -- a line that does not lie in `X` meets `X` only in `0`
  have meet : ∀ L X : Submodule K V, finrank K L = 1 → ¬ L ≤ X → X ⊓ L = ⊥ := fun L X hL h => by
    have h1 : X ⊓ L < L := lt_of_le_of_ne inf_le_right fun e => h (inf_eq_right.1 e)
    have := finrank_lt_finrank_of_lt h1
    exact finrank_eq_zero.1 (by omega)
  have two : ∀ L M : Submodule K V, finrank K L = 1 → finrank K M = 1 → L ≠ M → L ⊓ M = ⊥ :=
    fun L M hL hM h => meet M L hM fun hle =>
      h (eq_of_le_of_finrank_eq hle (hM.trans hL.symm)).symm
  have add : ∀ X L : Submodule K V, finrank K L = 1 → X ⊓ L = ⊥ →
      finrank K ↥(X ⊔ L) = finrank K X + 1 := fun X L hL h => by
    have := finrank_sup_add_finrank_inf_eq X L
    rw [h, finrank_bot] at this
    omega
  have key : ∀ L₁ L₂ L₃ : Submodule K V, finrank K L₁ = 1 → finrank K L₂ = 1 → finrank K L₃ = 1 →
      L₁ ≠ L₂ → L₁ ≠ L₃ → L₂ ≠ L₃ →
      (L₁ ⊓ L₂ = ⊥ ∧ L₁ ⊓ L₃ = ⊥ ∧ L₂ ⊓ L₃ = ⊥) ∧ finrank K ↥(L₁ ⊔ L₂) = 2 ∧
      (L₃ ≤ L₁ ⊔ L₂ → L₁ ⊔ L₂ ⊔ L₃ = L₁ ⊔ L₂) ∧
      (¬ L₃ ≤ L₁ ⊔ L₂ → finrank K ↥(L₁ ⊔ L₂ ⊔ L₃) = 3) := by
    intro L₁ L₂ L₃ h1 h2 h3 h12 h13 h23
    have h := add L₁ L₂ h2 (two _ _ h1 h2 h12)
    refine ⟨⟨two _ _ h1 h2 h12, two _ _ h1 h3 h13, two _ _ h2 h3 h23⟩, by omega,
      fun hle => sup_eq_left.2 hle, fun hle => ?_⟩
    rw [add _ _ h3 (meet _ _ h3 hle)]
    omega
  refine ⟨?_, key⟩
  let b := finBasisOfFinrankEq K V hV
  have line : ∀ i, finrank K (K ∙ b i) = 1 := fun i => finrank_span_singleton (b.ne_zero i)
  have hne : ∀ i j, i ≠ j → (K ∙ b i) ≠ (K ∙ b j) := fun i j hij e => by
    have : b i ∈ K ∙ b j := e ▸ mem_span_singleton_self _
    obtain ⟨c, hc⟩ := mem_span_singleton.1 this
    have := congrArg (fun x => b.repr x i) hc
    simp [hij.symm] at this
  ext d
  constructor
  · rintro ⟨L₁, L₂, L₃, h1, h2, h3, h12, h13, h23, rfl⟩
    obtain ⟨-, h, hin, hout⟩ := key L₁ L₂ L₃ h1 h2 h3 h12 h13 h23
    by_cases hle : L₃ ≤ L₁ ⊔ L₂
    · left; rw [hin hle, h]
    · right; exact hout hle
  · rintro (rfl | rfl)
    · -- the lines of `b 0`, `b 1` and `b 0 + b 1`
      have r0 : b.repr (b 0 + b 1) 0 = 1 := by simp
      have r1 : b.repr (b 0 + b 1) 1 = 1 := by simp
      have hs : b 0 + b 1 ≠ 0 := fun h => by rw [h] at r0; simp at r0
      have n0 : (K ∙ b 0) ≠ K ∙ (b 0 + b 1) := fun e => by
        obtain ⟨c, hc⟩ := mem_span_singleton.1 (e ▸ mem_span_singleton_self (b 0 + b 1))
        rw [← hc] at r1
        simp at r1
      have n1 : (K ∙ b 1) ≠ K ∙ (b 0 + b 1) := fun e => by
        obtain ⟨c, hc⟩ := mem_span_singleton.1 (e ▸ mem_span_singleton_self (b 0 + b 1))
        rw [← hc] at r0
        simp at r0
      have h01 := hne 0 1 (by decide)
      refine ⟨_, _, _, line 0, line 1, finrank_span_singleton hs, h01, n0, n1, ?_⟩
      obtain ⟨-, h, hin, -⟩ := key _ _ _ (line 0) (line 1) (finrank_span_singleton hs) h01 n0 n1
      rw [hin, h]
      rw [span_singleton_le_iff_mem]
      exact add_mem (mem_sup_left (mem_span_singleton_self _))
        (mem_sup_right (mem_span_singleton_self _))
    · refine ⟨_, _, _, line 0, line 1, line 2, hne 0 1 (by decide), hne 0 2 (by decide),
        hne 1 2 (by decide), ?_⟩
      have : (K ∙ b 0) ⊔ (K ∙ b 1) ⊔ (K ∙ b 2) = ⊤ := by
        rw [← span_union, ← span_union, ← b.span_eq]
        congr 1
        ext x
        simp only [mem_union, mem_singleton_iff, mem_range, Fin.exists_fin_succ]
        simp [eq_comm, or_assoc]
      rw [this, finrank_top, hV]

/-! ### Step by step -/

/-- Drill `dev.lin.dimension.meeting.forced-to-share/how-many-between`. In every space of dimension `6`
the greatest number of subspaces in a chain is `7`, and for every subspace `U` of dimension `2` the
greatest number of members of a chain strictly between `U` and `V` is `3`. (`encard` counts the
members, and it would be `∞` for an infinite chain.) The other parts are the explanation: a chain with
`7` members contains `{0}` and `V` and has the dimensions `0, 1, …, 6`; strictly between `U` and `V`
only the dimensions `3`, `4`, `5` are possible; in a chain no dimension occurs twice; and if the first
two vectors of a basis span `U`, which some basis does, then adding the other vectors one after the
other gives three subspaces strictly between. -/
theorem how_many_between (K : Type u) (V : Type v) [Field K] [AddCommGroup V] [Module K V]
    (hV : finrank K V = 6) :
    IsGreatest {n : ℕ∞ | ∃ C : Set (Submodule K V), IsChain (· ≤ ·) C ∧ C.encard = n} 7 ∧
    (∀ U : Submodule K V, finrank K U = 2 →
      IsGreatest {n : ℕ∞ | ∃ C : Set (Submodule K V), IsChain (· ≤ ·) C ∧ (∀ X ∈ C, U < X ∧ X < ⊤) ∧
        C.encard = n} 3) ∧
    (∀ C : Set (Submodule K V), IsChain (· ≤ ·) C → C.encard = 7 →
      ⊥ ∈ C ∧ ⊤ ∈ C ∧ (fun X : Submodule K V => finrank K X) '' C = {0, 1, 2, 3, 4, 5, 6}) ∧
    (∀ U X : Submodule K V, finrank K U = 2 → U < X → X < ⊤ → finrank K X ∈ ({3, 4, 5} : Set ℕ)) ∧
    (∀ C : Set (Submodule K V), IsChain (· ≤ ·) C →
      ∀ X ∈ C, ∀ Y ∈ C, finrank K X = finrank K Y → X = Y) ∧
    ∀ U : Submodule K V, finrank K U = 2 →
      (∃ b : Basis (Fin 6) K V, U = span K {b 0, b 1}) ∧
      ∀ b : Basis (Fin 6) K V, U = span K {b 0, b 1} →
        U < U ⊔ K ∙ b 2 ∧ U ⊔ K ∙ b 2 < U ⊔ K ∙ b 2 ⊔ K ∙ b 3 ∧
        U ⊔ K ∙ b 2 ⊔ K ∙ b 3 < U ⊔ K ∙ b 2 ⊔ K ∙ b 3 ⊔ K ∙ b 4 ∧
        U ⊔ K ∙ b 2 ⊔ K ∙ b 3 ⊔ K ∙ b 4 < ⊤ := by
  have : FiniteDimensional K V := .of_finrank_pos (by omega)
  have dims : ∀ U X : Submodule K V, finrank K U = 2 → U < X → X < ⊤ → finrank K X ∈ Icc 3 5 := by
    intro U X hU h1 h2
    have a := finrank_lt_finrank_of_lt h1
    have b := finrank_lt h2.ne
    exact ⟨by omega, by omega⟩
  have steps : ∀ (U : Submodule K V) (b : Basis (Fin 6) K V), U = span K {b 0, b 1} →
      U < U ⊔ K ∙ b 2 ∧ U ⊔ K ∙ b 2 < U ⊔ K ∙ b 2 ⊔ K ∙ b 3 ∧
      U ⊔ K ∙ b 2 ⊔ K ∙ b 3 < U ⊔ K ∙ b 2 ⊔ K ∙ b 3 ⊔ K ∙ b 4 ∧
      U ⊔ K ∙ b 2 ⊔ K ∙ b 3 ⊔ K ∙ b 4 < ⊤ := by
    rintro U b rfl
    have e2 : span K {b 0, b 1} = spanOf b {0, 1} := by simp [spanOf, image_insert_eq]
    have s : ∀ i, K ∙ b i = spanOf b {i} := fun i => by simp [spanOf]
    have lt : ∀ X Y : Submodule K V, X ≤ Y → finrank K X < finrank K Y → X < Y :=
      fun X Y h h' => lt_of_le_of_ne h fun e => by rw [e] at h'; exact lt_irrefl _ h'
    rw [e2, s, s, s, spanOf_sup, spanOf_sup, spanOf_sup]
    refine ⟨lt _ _ ?_ ?_, lt _ _ ?_ ?_, lt _ _ ?_ ?_, lt _ _ le_top ?_⟩
    · exact span_mono (image_mono (by simp))
    · rw [finrank_spanOf, finrank_spanOf]; decide
    · exact span_mono (image_mono (by simp))
    · rw [finrank_spanOf, finrank_spanOf]; decide
    · exact span_mono (image_mono (by simp))
    · rw [finrank_spanOf, finrank_spanOf]; decide
    · rw [finrank_spanOf, finrank_top, hV]; decide
  have exb : ∀ U : Submodule K V, finrank K U = 2 →
      ∃ b : Basis (Fin 6) K V, U = span K {b 0, b 1} := fun U hU => by
    obtain ⟨b, hb⟩ := exists_basis_flag (m := 2) (k := 4) hV U hU
    refine ⟨b, hb.trans ?_⟩
    rw [show (Finset.univ.filter fun i : Fin (2 + 4) => (i : ℕ) < 2) = {0, 1} by decide, spanOf]
    simp [image_insert_eq]
  have top6 : ∀ X : Submodule K V, finrank K X ∈ Icc 0 6 := fun X =>
    ⟨Nat.zero_le _, hV ▸ X.finrank_le⟩
  refine ⟨⟨?_, ?_⟩, fun U hU => ⟨?_, ?_⟩, ?_, ?_, fun C hC X hX Y hY h => chain_injOn hC hX hY h,
    fun U hU => ⟨exb U hU, steps U⟩⟩
  · let b := finBasisOfFinrankEq K V hV
    refine ⟨range b.flag, b.flag_mono.isChain_range, ?_⟩
    rw [← image_univ, b.flag_strictMono.injective.encard_image, encard_univ]
    simp
  · rintro n ⟨C, hC, rfl⟩
    exact chain_encard_le hC fun X _ => top6 X
  · obtain ⟨b, hb⟩ := exb U hU
    obtain ⟨h1, h2, h3, h4⟩ := steps U b hb
    refine ⟨{U ⊔ K ∙ b 2, U ⊔ K ∙ b 2 ⊔ K ∙ b 3, U ⊔ K ∙ b 2 ⊔ K ∙ b 3 ⊔ K ∙ b 4}, ?_, ?_, ?_⟩
    · refine ((IsChain.singleton).insert ?_).insert ?_
      · rintro _ rfl -
        exact .inl h3.le
      · rintro _ (rfl | rfl) -
        · exact .inl h2.le
        · exact .inl (h2.trans h3).le
    · rintro _ (rfl | rfl | rfl)
      · exact ⟨h1, h2.trans (h3.trans h4)⟩
      · exact ⟨h1.trans h2, h3.trans h4⟩
      · exact ⟨h1.trans (h2.trans h3), h4⟩
    · exact encard_eq_three.2 ⟨_, _, _, h2.ne, (h2.trans h3).ne, h3.ne, rfl⟩
  · rintro n ⟨C, hC, hb, rfl⟩
    exact chain_encard_le hC fun X hX => dims U X hU (hb X hX).1 (hb X hX).2
  · intro C hC h7
    have e6 : ({0, 1, 2, 3, 4, 5, 6} : Set ℕ) = ((Finset.Icc 0 6 : Finset ℕ) : Set ℕ) := by
      ext x; simp; omega
    have him : (fun X : Submodule K V => finrank K X) '' C = {0, 1, 2, 3, 4, 5, 6} := by
      rw [e6]
      refine (Finset.finite_toSet _).eq_of_subset_of_encard_le' ?_ ?_
      · rintro _ ⟨X, -, rfl⟩
        simpa using top6 X
      · rw [(chain_injOn hC).encard_image, h7, encard_coe_eq_coe_finsetCard]
        rfl
    refine ⟨?_, ?_, him⟩
    · obtain ⟨X, hX, h⟩ : (0 : ℕ) ∈ (fun X : Submodule K V => finrank K X) '' C := by
        rw [him]; simp
      rwa [← finrank_eq_zero.1 h]
    · obtain ⟨X, hX, h⟩ : (6 : ℕ) ∈ (fun X : Submodule K V => finrank K X) '' C := by
        rw [him]; simp
      rwa [← eq_top_of_finrank_eq (h.trans hV.symm)]
  · intro U X hU h1 h2
    have := dims U X hU h1 h2
    simp only [mem_Icc, mem_insert_iff, mem_singleton_iff] at this ⊢
    omega

/-- Drill `dev.lin.dimension.meeting.forced-to-share/nothing-between`. If `U` lies in `W`, is different
from it, and no subspace lies strictly between them, then `W` has one dimension more than `U`. The
second part is the explanation: there is a vector `w` of `W` that is not in `U`, and for each such `w`
the span of `U` and `w` has the dimension `dim U + 1`, is larger than `U`, lies in `W`, and is `W`. The
last part shows that such pairs exist: `{0}` and the whole line. -/
theorem nothing_between :
    (∀ (K : Type u) (V : Type v) [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]
      (U W : Submodule K V), U ≤ W → U ≠ W → (¬ ∃ X : Submodule K V, U < X ∧ X < W) →
      finrank K W = finrank K U + 1 ∧
      (∃ w ∈ W, w ∉ U) ∧
      ∀ w ∈ W, w ∉ U → finrank K ↥(U ⊔ K ∙ w) = finrank K U + 1 ∧ U < U ⊔ K ∙ w ∧
        U ⊔ K ∙ w ≤ W ∧ U ⊔ K ∙ w = W) ∧
    ∀ (K : Type u) [Field K], (⊥ : Submodule K K) ≤ ⊤ ∧ (⊥ : Submodule K K) ≠ ⊤ ∧
      ¬ ∃ X : Submodule K K, ⊥ < X ∧ X < ⊤ := by
  refine ⟨?_, fun K _ => ⟨bot_le, bot_ne_top, ?_⟩⟩
  · intro K V _ _ _ _ U W hle hne hno
    have key : ∀ w ∈ W, w ∉ U → finrank K ↥(U ⊔ K ∙ w) = finrank K U + 1 ∧ U < U ⊔ K ∙ w ∧
        U ⊔ K ∙ w ≤ W ∧ U ⊔ K ∙ w = W := by
      intro w hw hU
      have h1 : U < U ⊔ K ∙ w := lt_of_le_of_ne le_sup_left fun e =>
        hU (e ▸ mem_sup_right (mem_span_singleton_self w))
      have h2 : U ⊔ K ∙ w ≤ W := sup_le hle ((span_singleton_le_iff_mem _ _).2 hw)
      have h3 := finrank_lt_finrank_of_lt h1
      have h4 := finrank_add_le_finrank_add_finrank U (K ∙ w)
      have h5 := finrank_span_singleton (K := K) (v := w) fun h => hU (h ▸ zero_mem U)
      exact ⟨by omega, h1, h2, by_contra fun e => hno ⟨_, h1, lt_of_le_of_ne h2 e⟩⟩
    obtain ⟨w, hw, hU⟩ := exists_mem_notMem_of_lt (lt_of_le_of_ne hle hne)
    obtain ⟨h, -, -, e⟩ := key w hw hU
    exact ⟨by rw [← e, h], ⟨w, hw, hU⟩, key⟩
  · rintro ⟨X, h1, h2⟩
    have a := finrank_lt_finrank_of_lt h1
    have b := finrank_lt h2.ne
    rw [finrank_self] at b
    omega

end Arche.Drills.Items.ForcedToShare
