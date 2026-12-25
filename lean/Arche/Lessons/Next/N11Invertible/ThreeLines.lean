import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.Data.Fintype.CardEmbedding
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

/-! Matrices that carry three lines of the plane to three lines (lane n11-invertible). -/

namespace Arche.Lessons.Next.N11Invertible.ThreeLines

open Module Submodule Matrix

variable {F : Type*} [Field F]

/-- The line through `0` and `v`. -/
abbrev line (v : Fin 2 → F) : Submodule F (Fin 2 → F) := span F {v}

/-- The lines through `0` in the plane `F²`. -/
abbrev Line (F : Type*) [Field F] := {l : Submodule F (Fin 2 → F) // finrank F l = 1}

/-- The matrix `h` carries the line `l` to the line `m`. -/
def Carries (h : Matrix (Fin 2) (Fin 2) F) (l m : Submodule F (Fin 2 → F)) : Prop :=
  l.map h.mulVecLin = m

theorem carries_line (h : Matrix (Fin 2) (Fin 2) F) (v : Fin 2 → F)
    (m : Submodule F (Fin 2 → F)) : Carries h (line v) m ↔ line (h *ᵥ v) = m := by
  rw [Carries, line, map_span, Set.image_singleton, mulVecLin_apply]

/-- Two non-zero vectors span one line exactly if the first is a multiple of the second. -/
theorem line_eq_iff {v w : Fin 2 → F} (hv : v ≠ 0) : line v = line w ↔ ∃ a : F, v = a • w := by
  constructor
  · intro h
    obtain ⟨a, ha⟩ := mem_span_singleton.1 (h.le (mem_span_singleton_self v))
    exact ⟨a, ha.symm⟩
  · rintro ⟨a, rfl⟩
    have ha : a ≠ 0 := by rintro rfl; simp at hv
    exact span_singleton_smul_eq (IsUnit.mk0 a ha) w

/-! ### Part (a) -/

/-- The matrix with the columns `(2, 2)` and `(-1, -2)`. -/
def M : Matrix (Fin 2) (Fin 2) ℝ := !![2, -1; 2, -2]

theorem partA (h : Matrix (Fin 2) (Fin 2) ℝ) :
    (Carries h (line ![1, 0]) (line ![1, 1]) ∧ Carries h (line ![0, 1]) (line ![1, 2]) ∧
      Carries h (line ![1, 1]) (line ![1, 0])) ↔ ∃ t : ℝ, t ≠ 0 ∧ h = t • M := by
  have c1 : h *ᵥ ![1, 0] = ![h 0 0, h 1 0] := by
    ext i; fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  have c2 : h *ᵥ ![0, 1] = ![h 0 1, h 1 1] := by
    ext i; fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  have c3 : h *ᵥ ![1, 1] = ![h 0 0 + h 0 1, h 1 0 + h 1 1] := by
    ext i; fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  rw [carries_line, carries_line, carries_line, c1, c2, c3]
  constructor
  · rintro ⟨h1, h2, h3⟩
    -- The columns are `a(1,1)` and `b(1,2)`, and their sum lies on the line through `(1,0)`.
    obtain ⟨a, ha⟩ := mem_span_singleton.1 (h1.le (mem_span_singleton_self _))
    obtain ⟨b, hb⟩ := mem_span_singleton.1 (h2.le (mem_span_singleton_self _))
    obtain ⟨c, hc⟩ := mem_span_singleton.1 (h3.le (mem_span_singleton_self _))
    have a0 := congrFun ha 0
    have a1 := congrFun ha 1
    have b0 := congrFun hb 0
    have b1 := congrFun hb 1
    have s1 := congrFun hc 1
    simp at a0 a1 b0 b1 s1
    have hab : a = -2 * b := by linarith
    refine ⟨-b, ?_, ?_⟩
    · intro hb0
      have hb' : b = 0 := by linarith
      have z : (![h 0 1, h 1 1] : Fin 2 → ℝ) = 0 := by
        ext i; fin_cases i <;> simp [← b0, ← b1, hb']
      rw [z, line, span_zero_singleton] at h2
      have := h2.ge (mem_span_singleton_self _)
      rw [mem_bot] at this
      simpa using congrFun this 0
    · ext i j
      fin_cases i <;> fin_cases j <;> simp [M] <;> linarith
  · rintro ⟨t, ht, rfl⟩
    refine ⟨(line_eq_iff ?_).2 ⟨2 * t, ?_⟩, (line_eq_iff ?_).2 ⟨-t, ?_⟩,
      (line_eq_iff ?_).2 ⟨t, ?_⟩⟩
    · intro z; simpa [M, ht] using congrFun z 0
    · ext i; fin_cases i <;> simp [M, mul_comm]
    · intro z; simpa [M, ht] using congrFun z 0
    · ext i; fin_cases i <;> simp [M]
    · intro z
      have := congrFun z 0
      simp [M] at this
      exact ht (by linarith)
    · ext i; fin_cases i <;> simp [M]
      ring

theorem partA_invertible {t : ℝ} (ht : t ≠ 0) : IsUnit (t • M) := by
  rw [isUnit_iff_isUnit_det, isUnit_iff_ne_zero, det_fin_two]
  simp [M]
  intro h
  apply ht
  nlinarith

/-! ### Part (b) -/

/-- A line is spanned by each of its non-zero vectors. -/
theorem eq_line (l : Line F) {v : Fin 2 → F} (hv : v ≠ 0) (hl : v ∈ l.1) : l.1 = line v :=
  (eq_of_le_of_finrank_eq ((span_singleton_le_iff_mem _ _).2 hl)
    (by rw [finrank_span_singleton hv, l.2])).symm

theorem exists_ne (l : Line F) : ∃ v ∈ l.1, v ≠ 0 := by
  apply l.1.exists_mem_ne_zero_of_ne_bot
  intro h
  have := l.2
  rw [h, finrank_bot] at this
  exact zero_ne_one this

/-- Vectors on two different lines are independent. -/
theorem indep {l₁ l₂ : Line F} (h : l₁ ≠ l₂) {u₁ u₂ : Fin 2 → F} (h1 : u₁ ∈ l₁.1) (h2 : u₂ ∈ l₂.1)
    (n1 : u₁ ≠ 0) (n2 : u₂ ≠ 0) : LinearIndependent F ![u₁, u₂] := by
  rw [LinearIndependent.pair_iff' n1]
  intro a ha
  exact h (Subtype.ext ((eq_line l₁ n1 h1).trans
    (((eq_line l₂ n2 h2).trans ((line_eq_iff n2).2 ⟨a, ha.symm⟩)).symm)))

/-- For three different lines there are non-zero `u₁ ∈ ℓ₁`, `u₂ ∈ ℓ₂` whose sum spans `ℓ₃`. -/
theorem choose_pair (l : Fin 3 ↪ Line F) : ∃ u : Fin 2 → (Fin 2 → F), LinearIndependent F u ∧
    (l 0).1 = line (u 0) ∧ (l 1).1 = line (u 1) ∧ (l 2).1 = line (u 0 + u 1) := by
  have d01 : l 0 ≠ l 1 := fun h => by simpa using l.injective h
  have d20 : l 2 ≠ l 0 := fun h => by simpa using l.injective h
  have d21 : l 2 ≠ l 1 := fun h => by simpa using l.injective h
  obtain ⟨a, ha, na⟩ := exists_ne (l 0)
  obtain ⟨b, hb, nb⟩ := exists_ne (l 1)
  obtain ⟨w, hw, nw⟩ := exists_ne (l 2)
  have li := indep d01 ha hb na nb
  have sp : span F (Set.range ![a, b]) = ⊤ := li.span_eq_top_of_card_eq_finrank (by simp)
  have hw' : w ∈ span F {a, b} := by
    have : w ∈ span F (Set.range ![a, b]) := sp ▸ mem_top
    simpa [Set.pair_comm] using this
  obtain ⟨s, t, hst⟩ := mem_span_pair.1 hw'
  have h1 : s • a ∈ (l 0).1 := (l 0).1.smul_mem s ha
  have h2 : t • b ∈ (l 1).1 := (l 1).1.smul_mem t hb
  -- Neither summand is `0`, since `ℓ₃` is neither `ℓ₁` nor `ℓ₂`.
  have n1 : s • a ≠ 0 := by
    intro z
    rw [z, zero_add] at hst
    exact d21 (Subtype.ext ((eq_line _ nw hw).trans (eq_line _ nw (hst ▸ h2)).symm))
  have n2 : t • b ≠ 0 := by
    intro z
    rw [z, add_zero] at hst
    exact d20 (Subtype.ext ((eq_line _ nw hw).trans (eq_line _ nw (hst ▸ h1)).symm))
  exact ⟨![s • a, t • b], indep d01 h1 h2 n1 n2, eq_line _ n1 h1, eq_line _ n2 h2,
    by simpa [hst] using eq_line _ nw hw⟩

/-- `h` carries the first triple to the second. -/
def CarriesTriple (h : Matrix (Fin 2) (Fin 2) F) (l m : Fin 3 ↪ Line F) : Prop :=
  ∀ i, Carries h (l i).1 (m i).1

/-- There is an invertible matrix that carries `ℓᵢ` to `mᵢ`. -/
theorem partB_exists (l m : Fin 3 ↪ Line F) : ∃ h : GL (Fin 2) F, CarriesTriple h.1 l m := by
  obtain ⟨u, lu, u0, u1, u2⟩ := choose_pair l
  obtain ⟨w, lw, w0, w1, w2⟩ := choose_pair m
  let bu := basisOfLinearIndependentOfCardEqFinrank lu (by simp)
  let bw := basisOfLinearIndependentOfCardEqFinrank lw (by simp)
  let e := bu.equiv bw (Equiv.refl _)
  have he : ∀ i, e (u i) = w i := fun i => by
    have := bu.equiv_apply (b' := bw) i (Equiv.refl _)
    simpa [bu, bw, e] using this
  have hm : ∀ v, LinearMap.toMatrix' e.toLinearMap *ᵥ v = e v := fun v => by
    rw [← mulVecLin_apply, LinearMap.mulVecLin_toMatrix']; rfl
  have hu : IsUnit (LinearMap.toMatrix' e.toLinearMap) := by
    refine IsUnit.of_mul_eq_one (LinearMap.toMatrix' e.symm.toLinearMap) ?_
    rw [← LinearMap.toMatrix'_comp]
    simp
  refine ⟨hu.unit, fun i => ?_⟩
  change Carries (LinearMap.toMatrix' e.toLinearMap) _ _
  fin_cases i
  · change Carries _ (l 0).1 (m 0).1
    rw [u0, w0, carries_line, hm, he]
  · change Carries _ (l 1).1 (m 1).1
    rw [u1, w1, carries_line, hm, he]
  · change Carries _ (l 2).1 (m 2).1
    rw [u2, w2, carries_line, hm, map_add, he, he]

/-- Two invertible matrices that carry `ℓᵢ` to `mᵢ` differ by a factor. -/
theorem partB_unique (l m : Fin 3 ↪ Line F) (h k : GL (Fin 2) F) (hh : CarriesTriple h.1 l m)
    (hk : CarriesTriple k.1 l m) : ∃ c : Fˣ, k.1 = (c : F) • h.1 := by
  obtain ⟨u, lu, u0, u1, u2⟩ := choose_pair l
  -- The images `w₁, w₂` of `u₁, u₂` under `h` are independent, and `w₁ + w₂` spans `m₃`.
  have inj : Function.Injective h.1.mulVec := mulVec_injective_of_isUnit h.isUnit
  have lw : LinearIndependent F ![h.1 *ᵥ u 0, h.1 *ᵥ u 1] := by
    rw [LinearIndependent.pair_iff]
    intro s t e
    rw [← mulVec_smul, ← mulVec_smul, ← mulVec_add] at e
    have := inj (e.trans (mulVec_zero h.1).symm)
    have lu' : LinearIndependent F ![u 0, u 1] := by
      convert lu using 1; ext i; fin_cases i <;> rfl
    exact LinearIndependent.pair_iff.1 lu' s t this
  have factor : ∀ (i : Fin 3) (v : Fin 2 → F), (l i).1 = line v →
      ∃ a : F, a • (h.1 *ᵥ v) = k.1 *ᵥ v := by
    intro i v hv
    have e1 := hh i
    have e2 := hk i
    rw [hv, carries_line] at e1 e2
    exact mem_span_singleton.1 ((e2.trans e1.symm).le (mem_span_singleton_self _))
  obtain ⟨a, ha⟩ := factor 0 _ u0
  obtain ⟨b, hb⟩ := factor 1 _ u1
  obtain ⟨c, hc⟩ := factor 2 _ u2
  have key : (c - a) • (h.1 *ᵥ u 0) + (c - b) • (h.1 *ᵥ u 1) = 0 := by
    rw [mulVec_add, mulVec_add, ← ha, ← hb, smul_add] at hc
    rw [sub_smul, sub_smul, sub_add_sub_comm, hc, sub_self]
  obtain ⟨ca, cb⟩ := LinearIndependent.pair_iff.1 lw _ _ key
  have ca' : a = c := (sub_eq_zero.1 ca).symm
  have cb' : b = c := (sub_eq_zero.1 cb).symm
  subst ca'
  subst cb'
  let bu := basisOfLinearIndependentOfCardEqFinrank lu (by simp)
  have eq : k.1 = b • h.1 := by
    apply Matrix.toLin'.injective
    apply bu.ext
    intro i
    fin_cases i
    · simpa [bu, smul_mulVec] using ha.symm
    · simpa [bu, smul_mulVec] using hb.symm
  have hb0 : b ≠ 0 := by
    rintro rfl
    rw [zero_smul] at eq
    exact k.ne_zero eq
  exact ⟨Units.mk0 b hb0, eq⟩

/-! ### Part (c) -/

section Count

variable [Fintype F] [DecidableEq F]

noncomputable instance : Fintype (Line F) := Fintype.ofFinite _
noncomputable instance : DecidableEq (Line F) := Classical.decEq _

/-- The line through a non-zero vector. -/
def through (v : {v : Fin 2 → F // v ≠ 0}) : Line F := ⟨line v.1, finrank_span_singleton v.2⟩

/-- Each line has `q - 1` non-zero vectors. -/
theorem card_on_line (l : Line F) :
    (Finset.univ.filter fun v : {v : Fin 2 → F // v ≠ 0} => through v = l).card =
      Fintype.card F - 1 := by
  obtain ⟨w, hw, nw⟩ := exists_ne l
  have hl := eq_line l nw hw
  rw [← Fintype.card_units, ← Finset.card_univ]
  symm
  apply Finset.card_bij (fun (c : Fˣ) _ => ⟨(c : F) • w, smul_ne_zero c.ne_zero nw⟩)
  · intro c _
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ _, Subtype.ext ?_⟩
    rw [hl]
    exact span_singleton_smul_eq c.isUnit w
  · intro c _ d _ h
    exact Units.ext (smul_left_injective F nw (congrArg Subtype.val h))
  · intro v hv
    have hv' : line v.1 = line w := (congrArg Subtype.val (Finset.mem_filter.1 hv).2).trans hl
    obtain ⟨a, ha⟩ := (line_eq_iff v.2).1 hv'
    have na : a ≠ 0 := by rintro rfl; exact v.2 (by rw [ha, zero_smul])
    exact ⟨Units.mk0 a na, Finset.mem_univ _, Subtype.ext ha.symm⟩

/-- There are `q + 1` lines. -/
theorem card_lines : Fintype.card (Line F) = Fintype.card F + 1 := by
  have h : Fintype.card {v : Fin 2 → F // v ≠ 0} =
      Fintype.card (Line F) * (Fintype.card F - 1) := by
    rw [← Finset.card_univ, Finset.card_eq_sum_card_fiberwise (f := through)
      (t := Finset.univ) (fun _ _ => Finset.mem_coe.2 (Finset.mem_univ _)),
      Finset.sum_congr rfl fun l _ => card_on_line l]
    simp
  have hv : Fintype.card {v : Fin 2 → F // v ≠ 0} = Fintype.card F ^ 2 - 1 := by
    rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq]; simp
  have hq : 1 < Fintype.card F := Fintype.one_lt_card
  rw [hv] at h
  have h2 : Fintype.card F ^ 2 - 1 = (Fintype.card F + 1) * (Fintype.card F - 1) := by
    simpa using Nat.sq_sub_sq (Fintype.card F) 1
  exact Nat.eq_of_mul_eq_mul_right (by omega) (h.symm.trans h2)

/-- There are `(q + 1) q (q - 1)` ordered triples of different lines. -/
theorem card_triples : Fintype.card (Fin 3 ↪ Line F) =
    (Fintype.card F + 1) * Fintype.card F * (Fintype.card F - 1) := by
  rw [Fintype.card_embedding_eq, card_lines, Fintype.card_fin]
  simp [Nat.descFactorial]
  ring

/-- The image of a line under an invertible matrix. -/
def imageLine (h : GL (Fin 2) F) (l : Line F) : Line F :=
  ⟨l.1.map h.1.mulVecLin, 
    (l.1.equivMapOfInjective _ (mulVec_injective_of_isUnit h.isUnit)).finrank_eq.symm.trans l.2⟩

/-- The image of a triple of different lines. -/
def imageTriple (l : Fin 3 ↪ Line F) (h : GL (Fin 2) F) : Fin 3 ↪ Line F :=
  ⟨fun i => imageLine h (l i), fun _ _ e => l.injective (Subtype.ext
    (map_injective_of_injective (mulVec_injective_of_isUnit h.isUnit)
      (congrArg Subtype.val e)))⟩

omit [Fintype F] [DecidableEq F] in
theorem imageTriple_eq_iff (l m : Fin 3 ↪ Line F) (h : GL (Fin 2) F) :
    imageTriple l h = m ↔ CarriesTriple h.1 l m :=
  ⟨fun e i => by rw [← e]; rfl, fun e => DFunLike.ext _ _ fun i => Subtype.ext (e i)⟩

/-- Each triple is the image of a fixed one under exactly `q - 1` invertible matrices. -/
theorem card_carrying (l m : Fin 3 ↪ Line F) :
    (Finset.univ.filter fun h : GL (Fin 2) F => imageTriple l h = m).card =
      Fintype.card F - 1 := by
  obtain ⟨h, hh⟩ := partB_exists l m
  rw [← Fintype.card_units, ← Finset.card_univ]
  symm
  have ne : h.1 ≠ 0 := h.ne_zero
  apply Finset.card_bij (fun (c : Fˣ) _ => c • h)
  · intro c _
    rw [Finset.mem_filter, imageTriple_eq_iff]
    refine ⟨Finset.mem_univ _, fun i => ?_⟩
    obtain ⟨v, hv, nv⟩ := exists_ne (l i)
    have e := hh i
    rw [eq_line _ nv hv, carries_line] at e ⊢
    rw [← e]
    change line (((c : F) • h.1) *ᵥ v) = _
    rw [smul_mulVec]
    exact span_singleton_smul_eq c.isUnit _
  · intro c _ d _ e
    exact Units.ext (smul_left_injective F ne (congrArg Units.val e))
  · intro k hk
    rw [Finset.mem_filter, imageTriple_eq_iff] at hk
    obtain ⟨c, hc⟩ := partB_unique l m h k hh hk.2
    exact ⟨c, Finset.mem_univ _, Units.ext hc.symm⟩

theorem partC : Fintype.card (GL (Fin 2) F) =
      (Fintype.card F + 1) * Fintype.card F * (Fintype.card F - 1) * (Fintype.card F - 1) ∧
    Fintype.card (GL (Fin 2) F) =
      (Fintype.card F ^ 2 - 1) * (Fintype.card F ^ 2 - Fintype.card F) := by
  have hq : 1 < Fintype.card F := Fintype.one_lt_card
  -- Fix one triple of different lines; there is one, since the number of triples is not zero.
  have pos : 0 < Fintype.card (Fin 3 ↪ Line F) := by
    rw [card_triples]
    exact Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) (by omega)
  obtain ⟨l⟩ := Fintype.card_pos_iff.1 pos
  have h : Fintype.card (GL (Fin 2) F) =
      (Fintype.card F + 1) * Fintype.card F * (Fintype.card F - 1) * (Fintype.card F - 1) := by
    rw [← Finset.card_univ, Finset.card_eq_sum_card_fiberwise (f := imageTriple l)
      (t := Finset.univ) (fun _ _ => Finset.mem_coe.2 (Finset.mem_univ _)),
      Finset.sum_congr rfl fun m _ => card_carrying l m, Finset.sum_const, Finset.card_univ,
      card_triples, smul_eq_mul]
  refine ⟨h, h.trans ?_⟩
  obtain ⟨r, hr⟩ : ∃ r, Fintype.card F = r + 1 := ⟨Fintype.card F - 1, by omega⟩
  rw [hr]
  have e1 : (r + 1) ^ 2 - 1 = r * (r + 2) := by
    rw [show (r + 1) ^ 2 = r * (r + 2) + 1 by ring]; rfl
  have e2 : (r + 1) ^ 2 - (r + 1) = r * (r + 1) := by
    rw [show (r + 1) ^ 2 = r * (r + 1) + (r + 1) by ring]; exact Nat.add_sub_cancel _ _
  rw [e1, e2, Nat.add_sub_cancel]
  ring

end Count

/-- Certifies `x.grp.invertible.three-lines.solution`: parts (a), (b) and (c). -/
theorem solution :
    ((∀ h : Matrix (Fin 2) (Fin 2) ℝ,
      (Carries h (line ![1, 0]) (line ![1, 1]) ∧ Carries h (line ![0, 1]) (line ![1, 2]) ∧
        Carries h (line ![1, 1]) (line ![1, 0])) ↔ ∃ t : ℝ, t ≠ 0 ∧ h = t • !![2, -1; 2, -2]) ∧
      ∀ t : ℝ, t ≠ 0 → IsUnit (t • !![2, -1; 2, -2] : Matrix (Fin 2) (Fin 2) ℝ)) ∧
    (∀ (F : Type*) [Field F] (l m : Fin 3 ↪ Line F),
      (∃ h : GL (Fin 2) F, CarriesTriple h.1 l m) ∧
      ∀ h k : GL (Fin 2) F, CarriesTriple h.1 l m → CarriesTriple k.1 l m →
        ∃ c : Fˣ, k.1 = (c : F) • h.1) ∧
    ∀ (F : Type*) [Field F] [Fintype F] [DecidableEq F],
      Nat.card (Line F) = Fintype.card F + 1 ∧
      Nat.card (Fin 3 ↪ Line F) =
        (Fintype.card F + 1) * Fintype.card F * (Fintype.card F - 1) ∧
      Fintype.card (GL (Fin 2) F) =
        (Fintype.card F ^ 2 - 1) * (Fintype.card F ^ 2 - Fintype.card F) :=
  ⟨⟨partA, fun _ ht => partA_invertible ht⟩,
    fun _ _ l m => ⟨partB_exists l m, partB_unique l m⟩,
    fun _ _ _ _ => ⟨Nat.card_eq_fintype_card.trans card_lines,
      Nat.card_eq_fintype_card.trans card_triples, partC.2⟩⟩

end Arche.Lessons.Next.N11Invertible.ThreeLines
