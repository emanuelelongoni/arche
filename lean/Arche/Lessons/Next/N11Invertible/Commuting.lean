import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic

/-! # What commutes with a matrix moves its cyclic vectors in exactly one way

Certificate for `grp.invertible.commuting-matrices.proof`. A vector `v` is cyclic for `g` if the
vectors `v, g v, g² v, …` span the space. The steps are those of the prose. -/

namespace Arche.Lessons.Next.N11Invertible.Commuting

open Matrix Module

variable {F : Type*} [Field F] {n : ℕ}

/-- The vectors `v, g v, g² v, …` span the space. -/
def Cyclic (g : Matrix (Fin n) (Fin n) F) (v : Fin n → F) : Prop :=
  Submodule.span F (Set.range fun i : ℕ => (g ^ i) *ᵥ v) = ⊤

/-- The group `C(g)` of the invertible matrices that commute with `g`. -/
def C (g : Matrix (Fin n) (Fin n) F) : Subgroup (GL (Fin n) F) where
  carrier := {h | Commute (h : Matrix (Fin n) (Fin n) F) g}
  mul_mem' {a b} ha hb := by
    simpa using Commute.mul_left (show Commute a.1 g from ha) (show Commute b.1 g from hb)
  one_mem' := by simp
  inv_mem' {a} ha := Commute.units_inv_left (show Commute a.1 g from ha)

theorem mem_C {g : Matrix (Fin n) (Fin n) F} {h : GL (Fin n) F} :
    h ∈ C g ↔ (h : Matrix (Fin n) (Fin n) F) * g = g * h := Iff.rfl

/-- A commuting matrix passes the powers of `g`. -/
theorem pass {g h : Matrix (Fin n) (Fin n) F} (hg : h * g = g * h) (i : ℕ) (v : Fin n → F) :
    h *ᵥ ((g ^ i) *ᵥ v) = (g ^ i) *ᵥ (h *ᵥ v) := by
  rw [mulVec_mulVec, mulVec_mulVec, ((show Commute h g from hg).pow_right i).eq]

/-- Step 1, at most one: two commuting matrices that agree on a cyclic vector are equal. -/
theorem unique {g : Matrix (Fin n) (Fin n) F} {v : Fin n → F} (hv : Cyclic g v)
    {h k : Matrix (Fin n) (Fin n) F} (hg : h * g = g * h) (kg : k * g = g * k)
    (e : h *ᵥ v = k *ᵥ v) : h = k := by
  apply Matrix.mulVecLin_injective
  apply LinearMap.ext_on_range hv
  intro i
  rw [mulVecLin_apply, mulVecLin_apply, pass hg, pass kg, e]

/-- Step 1, there is one: write `w = ∑ aᵢ gⁱ v` and take `h = ∑ aᵢ gⁱ`. -/
theorem sends {g : Matrix (Fin n) (Fin n) F} {v : Fin n → F} (hv : Cyclic g v) (w : Fin n → F) :
    ∃ h : Matrix (Fin n) (Fin n) F, h * g = g * h ∧ h *ᵥ v = w := by
  have hw : w ∈ Submodule.span F (Set.range fun i : ℕ => (g ^ i) *ᵥ v) := by
    rw [show _ = _ from hv]; trivial
  obtain ⟨a, ha⟩ := Finsupp.mem_span_range_iff_exists_finsupp.1 hw
  refine ⟨∑ i ∈ a.support, a i • g ^ i, ?_, ?_⟩
  · rw [Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [smul_mul_assoc, mul_smul_comm, ← pow_succ, ← pow_succ']
  · rw [Matrix.sum_mulVec, ← ha, Finsupp.sum]
    exact Finset.sum_congr rfl fun i _ => smul_mulVec _ _ _

/-- Part (a). -/
theorem partA {g : Matrix (Fin n) (Fin n) F} {v : Fin n → F} (hv : Cyclic g v) (w : Fin n → F) :
    ∃! h : Matrix (Fin n) (Fin n) F, h * g = g * h ∧ h *ᵥ v = w := by
  obtain ⟨h, h1, h2⟩ := sends hv w
  exact ⟨h, ⟨h1, h2⟩, fun k hk => unique hv hk.1 h1 (hk.2.trans h2.symm)⟩

/-- The vectors `gⁱ h v = h gⁱ v` span the image of `h`. -/
theorem span_image {g h : Matrix (Fin n) (Fin n) F} (hg : h * g = g * h) {v : Fin n → F}
    (hv : Cyclic g v) :
    Submodule.span F (Set.range fun i : ℕ => (g ^ i) *ᵥ (h *ᵥ v)) = LinearMap.range h.mulVecLin := by
  rw [LinearMap.range_eq_map, ← show _ = _ from hv, Submodule.map_span, ← Set.range_comp]
  congr 2
  funext i
  exact (pass hg i v).symm

/-- Step 2. -/
theorem cyclic_image {g : Matrix (Fin n) (Fin n) F} {v : Fin n → F} (hv : Cyclic g v)
    {h : GL (Fin n) F} (hh : h ∈ C g) : Cyclic g (h.1 *ᵥ v) := by
  unfold Cyclic
  rw [span_image (mem_C.1 hh) hv, LinearMap.range_eq_top]
  intro w
  exact ⟨(h⁻¹).1 *ᵥ w, by simp [mulVec_mulVec, ← Units.val_mul, -coe_units_inv]⟩

/-- Step 3. The matrix of Step 1 is onto, and so it is invertible. -/
theorem between {g : Matrix (Fin n) (Fin n) F} {v w : Fin n → F} (hv : Cyclic g v)
    (hw : Cyclic g w) : ∃! h : GL (Fin n) F, h ∈ C g ∧ h.1 *ᵥ v = w := by
  obtain ⟨h, h1, h2⟩ := sends hv w
  have onto : Function.Surjective h.mulVecLin := by
    rw [← LinearMap.range_eq_top, ← span_image h1 hv, h2]; exact hw
  have inv : IsUnit h := Matrix.mulVec_surjective_iff_isUnit.1 onto
  obtain ⟨u, rfl⟩ := inv
  exact ⟨u, ⟨h1, h2⟩, fun k hk => Units.ext (unique hv hk.1.eq h1 (hk.2.trans h2.symm))⟩

/-- The map `h ↦ h v` is a bijection from `C(g)` to the cyclic vectors. -/
theorem bijection {g : Matrix (Fin n) (Fin n) F} {v : Fin n → F} (hv : Cyclic g v) :
    Function.Bijective fun h : C g => (⟨h.1.1 *ᵥ v, cyclic_image hv h.2⟩ : {w // Cyclic g w}) := by
  constructor
  · intro h k e
    exact Subtype.ext (Units.ext (unique hv h.2 k.2 (congrArg Subtype.val e)))
  · rintro ⟨w, hw⟩
    obtain ⟨h, hh, -⟩ := between hv hw
    exact ⟨⟨h, hh.1⟩, Subtype.ext hh.2⟩

theorem card_eq {g : Matrix (Fin n) (Fin n) F} {v : Fin n → F} (hv : Cyclic g v) :
    Nat.card (C g) = Nat.card {w // Cyclic g w} := Nat.card_eq_of_bijective _ (bijection hv)

/-! ### The plane -/

/-- The lines through `0` that `g` maps into themselves. -/
def Kept (g : Matrix (Fin 2) (Fin 2) F) : Set (Submodule F (Fin 2 → F)) :=
  {L | finrank F L = 1 ∧ ∀ u ∈ L, g *ᵥ u ∈ L}

/-- In a line every vector is a multiple of a given non-zero one. -/
theorem multiple {L : Submodule F (Fin 2 → F)} (hL : finrank F L = 1) {u w : Fin 2 → F}
    (hu : u ∈ L) (h0 : u ≠ 0) (hw : w ∈ L) : ∃ c : F, c • u = w := by
  obtain ⟨c, hc⟩ := (finrank_eq_one_iff_of_ne_zero' (⟨u, hu⟩ : L)
    (fun h => h0 (congrArg Subtype.val h))).1 hL ⟨w, hw⟩
  exact ⟨c, congrArg Subtype.val hc⟩

/-- A line is spanned by each of its non-zero vectors. -/
theorem line_eq {L : Submodule F (Fin 2 → F)} (hL : finrank F L = 1) {u : Fin 2 → F}
    (hu : u ∈ L) (h0 : u ≠ 0) : L = Submodule.span F {u} := by
  ext w
  rw [Submodule.mem_span_singleton]
  constructor
  · exact multiple hL hu h0
  · rintro ⟨c, rfl⟩; exact L.smul_mem c hu

/-- Two vectors of the plane, the first not `0` and the second no multiple of it, span it. -/
theorem two_span {u w : Fin 2 → F} (h0 : u ≠ 0) (h : ∀ c : F, c • u ≠ w) :
    Submodule.span F (Set.range ![u, w]) = ⊤ := by
  have li : LinearIndependent F ![u, w] := (LinearIndependent.pair_iff' h0).2 h
  exact li.span_eq_top_of_card_eq_finrank (by simp)

/-- Step 4: a non-zero vector is cyclic exactly if its image is no multiple of it. -/
theorem cyclic_iff (g : Matrix (Fin 2) (Fin 2) F) {v : Fin 2 → F} (h0 : v ≠ 0) :
    Cyclic g v ↔ ∀ c : F, c • v ≠ g *ᵥ v := by
  constructor
  · intro hv c hc
    have all : ∀ i : ℕ, (g ^ i) *ᵥ v ∈ Submodule.span F {v} := by
      intro i
      induction i with
      | zero => simp
      | succ i ih =>
        obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.1 ih
        rw [pow_succ', ← mulVec_mulVec, ← ha, mulVec_smul, ← hc]
        exact Submodule.smul_mem _ _ (Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self v))
    have top : (⊤ : Submodule F (Fin 2 → F)) ≤ Submodule.span F {v} := by
      rw [← show _ = _ from hv, Submodule.span_le]
      rintro _ ⟨i, rfl⟩
      exact all i
    have h1 := finrank_span_singleton (K := F) h0
    rw [top_le_iff.1 top, finrank_top] at h1
    simp at h1
  · intro h
    unfold Cyclic
    rw [eq_top_iff, ← two_span h0 h]
    apply Submodule.span_mono
    rintro _ ⟨i, rfl⟩
    fin_cases i
    · exact ⟨0, by simp⟩
    · exact ⟨1, by simp⟩

theorem not_cyclic_zero (g : Matrix (Fin 2) (Fin 2) F) : ¬ Cyclic g 0 := by
  intro h
  have : (Set.range fun i : ℕ => (g ^ i) *ᵥ (0 : Fin 2 → F)) = {0} := by simp
  rw [Cyclic, this, Submodule.span_zero_singleton] at h
  exact bot_ne_top h

/-- Step 4: the vectors that are not cyclic are `0` and those on the lines that `g` keeps. -/
theorem not_cyclic_iff (g : Matrix (Fin 2) (Fin 2) F) {v : Fin 2 → F} (h0 : v ≠ 0) :
    ¬ Cyclic g v ↔ ∃ L ∈ Kept g, v ∈ L := by
  rw [cyclic_iff g h0]
  push Not
  constructor
  · rintro ⟨c, hc⟩
    refine ⟨Submodule.span F {v}, ⟨finrank_span_singleton h0, ?_⟩,
      Submodule.mem_span_singleton_self v⟩
    intro u hu
    obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.1 hu
    rw [mulVec_smul, ← hc]
    exact Submodule.smul_mem _ _ (Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self v))
  · rintro ⟨L, hL, hv⟩
    exact multiple hL.1 hv h0 (hL.2 v hv)

/-- A line has a non-zero vector. -/
theorem nonzero {L : Submodule F (Fin 2 → F)} (hL : finrank F L = 1) : ∃ u ∈ L, u ≠ 0 := by
  apply Submodule.exists_mem_ne_zero_of_ne_bot
  rintro rfl
  simp at hL

/-- Step 4: if `g` keeps three different lines, then it is scalar. -/
theorem three_lines {g : Matrix (Fin 2) (Fin 2) F} {K L M : Submodule F (Fin 2 → F)}
    (hK : K ∈ Kept g) (hL : L ∈ Kept g) (hM : M ∈ Kept g) (h1 : K ≠ L) (h2 : K ≠ M) (h3 : L ≠ M) :
    ∃ c : F, g = Matrix.scalar (Fin 2) c := by
  obtain ⟨x, hx, x0⟩ := nonzero hK.1
  obtain ⟨y, hy, y0⟩ := nonzero hL.1
  obtain ⟨z, hz, z0⟩ := nonzero hM.1
  -- `x` and `y` span the plane
  have xy : ∀ c : F, c • x ≠ y := fun c hc => h1 (by
    rw [line_eq hL.1 (u := y) hy y0, ← line_eq hK.1 (hc ▸ K.smul_mem c hx) y0])
  have hz' : z ∈ Submodule.span F (Set.range ![x, y]) := by rw [two_span x0 xy]; trivial
  rw [Matrix.range_cons_cons_empty, Submodule.mem_span_pair] at hz'
  obtain ⟨a, b, hab⟩ := hz'
  -- `u = a x` and `u' = b y` are not zero, and `u + u'` is on the third line
  have a0 : a ≠ 0 := by
    rintro rfl
    rw [zero_smul, zero_add] at hab
    exact h3 (by rw [line_eq hM.1 hz z0, ← line_eq hL.1 (hab ▸ L.smul_mem b hy) z0])
  have b0 : b ≠ 0 := by
    rintro rfl
    rw [zero_smul, add_zero] at hab
    exact h2 (by rw [line_eq hM.1 hz z0, ← line_eq hK.1 (hab ▸ K.smul_mem a hx) z0])
  have hu : a • x ≠ 0 := smul_ne_zero a0 x0
  have uu : ∀ c : F, c • (a • x) ≠ b • y := by
    intro c hc
    apply xy (b⁻¹ * (c * a))
    rw [mul_smul, mul_smul, hc, smul_smul, inv_mul_cancel₀ b0, one_smul]
  obtain ⟨l, hl⟩ := multiple hK.1 (K.smul_mem a hx) hu (hK.2 _ (K.smul_mem a hx))
  obtain ⟨l', hl'⟩ := multiple hL.1 (L.smul_mem b hy) (smul_ne_zero b0 y0) (hL.2 _ (L.smul_mem b hy))
  obtain ⟨m, hm⟩ := multiple hM.1 hz z0 (hM.2 _ hz)
  generalize a • x = u at *
  generalize b • y = u' at *
  subst hab
  have li : LinearIndependent F ![u, u'] := (LinearIndependent.pair_iff' hu).2 uu
  have rel : (m - l) • u + (m - l') • u' = 0 := by
    rw [mulVec_add, ← hl, ← hl', smul_add] at hm
    rw [sub_smul, sub_smul, sub_add_sub_comm, hm, sub_self]
  obtain ⟨e1, e2⟩ := LinearIndependent.pair_iff.1 li _ _ rel
  have e1 : l = m := (sub_eq_zero.1 e1).symm
  have e2 : l' = m := (sub_eq_zero.1 e2).symm
  refine ⟨m, Matrix.mulVecLin_injective (LinearMap.ext_on_range (two_span hu uu) ?_)⟩
  intro i
  fin_cases i
  · simp [← hl, e1]
  · simp [← hl', e2]

/-- Step 4: at most two lines are kept. -/
theorem at_most_two [Finite F] {g : Matrix (Fin 2) (Fin 2) F}
    (hg : ∀ c : F, g ≠ Matrix.scalar (Fin 2) c) : (Kept g).ncard ≤ 2 := by
  by_contra h
  obtain ⟨K, hK, L, hL, M, hM, h1, h2, h3⟩ := (Set.two_lt_ncard (Set.toFinite _)).1 (not_le.1 h)
  obtain ⟨c, hc⟩ := three_lines hK hL hM h1 h2 h3
  exact hg c hc

/-- Step 5: the non-zero vectors are the cyclic ones and, on each kept line, `q - 1` others. -/
theorem count [Finite F] (g : Matrix (Fin 2) (Fin 2) F) :
    Nat.card {w // Cyclic g w} + (Kept g).ncard * (Nat.card F - 1) = Nat.card F ^ 2 - 1 := by
  classical
  have := Fintype.ofFinite F
  have := Fintype.ofFinite (Submodule F (Fin 2 → F))
  let lines : Finset (Submodule F (Fin 2 → F)) := Finset.univ.filter (· ∈ Kept g)
  let on (L : Submodule F (Fin 2 → F)) : Finset (Fin 2 → F) :=
    Finset.univ.filter fun u => u ∈ L ∧ u ≠ 0
  have hon : ∀ L ∈ lines, (on L).card = Nat.card F - 1 := by
    intro L hL
    have hL : L ∈ Kept g := (Finset.mem_filter.1 hL).2
    have h1 : on L = (Finset.univ.filter (· ∈ L)).erase 0 := by
      ext u; simp [on, and_comm]
    have h2 : (Finset.univ.filter (· ∈ L)).card = Nat.card L := by
      rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
    rw [h1, Finset.card_erase_of_mem (by simp), h2, Module.natCard_eq_pow_finrank (K := F), hL.1,
      pow_one]
  have dis : (lines : Set (Submodule F (Fin 2 → F))).PairwiseDisjoint on := by
    intro K hK L hL hne
    rw [Function.onFun, Finset.disjoint_left]
    intro u hu hu'
    simp only [on, lines, Finset.mem_filter, Finset.mem_univ, true_and, Finset.coe_filter,
      Set.mem_ofPred_eq] at hu hu' hK hL
    exact hne ((line_eq hK.1 hu.1 hu.2).trans (line_eq hL.1 hu'.1 hu'.2).symm)
  have split : (Finset.univ.filter fun v : Fin 2 → F => Cyclic g v) =
      (Finset.univ.erase 0) \ lines.biUnion on := by
    ext v
    by_cases h0 : v = 0
    · subst h0; simp [not_cyclic_zero]
    · have := not_cyclic_iff g h0
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_sdiff, Finset.mem_erase,
        Finset.mem_biUnion, on, lines, h0, ne_eq, not_false_eq_true, and_true]
      rw [← this, not_not]
  have sub : lines.biUnion on ⊆ Finset.univ.erase 0 := by
    intro v hv
    obtain ⟨L, -, hv⟩ := Finset.mem_biUnion.1 hv
    exact Finset.mem_erase.2 ⟨(Finset.mem_filter.1 hv).2.2, Finset.mem_univ _⟩
  have hr : (Kept g).ncard = lines.card := by
    rw [← Set.ncard_coe_finset]; congr 1; ext L; simp [lines]
  have total : (Finset.univ.erase (0 : Fin 2 → F)).card = Nat.card F ^ 2 - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fun,
      Fintype.card_fin, Nat.card_eq_fintype_card]
  have hb : (lines.biUnion on).card = lines.card * (Nat.card F - 1) := by
    rw [Finset.card_biUnion dis, Finset.sum_congr rfl hon, Finset.sum_const, smul_eq_mul]
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype, split, hr, ← hb, ← total]
  exact Finset.card_sdiff_add_card_eq_card sub

/-- Step 4: at most two of the at least three lines are kept, so there is a cyclic vector. -/
theorem exists_cyclic [Finite F] {g : Matrix (Fin 2) (Fin 2) F}
    (hg : ∀ c : F, g ≠ Matrix.scalar (Fin 2) c) : ∃ v, Cyclic g v := by
  by_contra h
  push Not at h
  have : IsEmpty {w // Cyclic g w} := ⟨fun w => h w.1 w.2⟩
  have hc := count g
  have h2 := at_most_two hg
  have hq : 1 < Nat.card F := Finite.one_lt_card
  obtain ⟨p, hp⟩ : ∃ p, Nat.card F = p + 2 := ⟨Nat.card F - 2, by omega⟩
  rw [Nat.card_of_isEmpty, hp] at hc
  have e : (p + 2) ^ 2 - 1 = (p + 3) * (p + 1) := by
    rw [show (p + 2) ^ 2 = (p + 3) * (p + 1) + 1 by ring]; rfl
  rw [e, zero_add] at hc
  have : (Kept g).ncard = p + 3 := Nat.eq_of_mul_eq_mul_right (Nat.succ_pos p) hc
  omega

/-- Part (c). -/
theorem partC [Finite F] {g : Matrix (Fin 2) (Fin 2) F}
    (hg : ∀ c : F, g ≠ Matrix.scalar (Fin 2) c) :
    (∃ v, Cyclic g v) ∧ (Kept g).ncard ≤ 2 ∧
      (Nat.card (C g) : ℤ) = Nat.card F ^ 2 - 1 - (Kept g).ncard * (Nat.card F - 1) := by
  obtain ⟨v, hv⟩ := exists_cyclic hg
  refine ⟨⟨v, hv⟩, at_most_two hg, ?_⟩
  have h := count g
  have hq : 1 ≤ Nat.card F := Finite.card_pos
  have hq2 : 1 ≤ Nat.card F ^ 2 := Nat.one_le_pow _ _ hq
  rw [← card_eq hv] at h
  zify [hq, hq2] at h
  linarith

/-- `grp.invertible.commuting-matrices.proof`: all three parts, and the remark that `C(g)` has as
many elements as `g` has cyclic vectors. -/
theorem commutingMatrices :
    (∀ (n : ℕ) (g : Matrix (Fin n) (Fin n) F) (v : Fin n → F), Cyclic g v →
      (∀ w, ∃! h : Matrix (Fin n) (Fin n) F, h * g = g * h ∧ h *ᵥ v = w) ∧
      (∀ h ∈ C g, Cyclic g (h.1 *ᵥ v)) ∧
      (∀ w, Cyclic g w → ∃! h : GL (Fin n) F, h ∈ C g ∧ h.1 *ᵥ v = w) ∧
      Nat.card (C g) = Nat.card {w // Cyclic g w}) ∧
    (Finite F → ∀ g : Matrix (Fin 2) (Fin 2) F, (∀ c : F, g ≠ Matrix.scalar (Fin 2) c) →
      (∃ v, Cyclic g v) ∧ (Kept g).ncard ≤ 2 ∧
        (Nat.card (C g) : ℤ) = Nat.card F ^ 2 - 1 - (Kept g).ncard * (Nat.card F - 1)) :=
  ⟨fun _ _ _ hv => ⟨partA hv, fun _ hh => cyclic_image hv hh, fun _ hw => between hv hw, card_eq hv⟩,
    fun _ _ hg => partC hg⟩

end Arche.Lessons.Next.N11Invertible.Commuting
