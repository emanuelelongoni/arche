import Mathlib.Basic.Complex.Basic
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.GroupTheory.SpecificGroups.KleinFour
import Mathlib.Tactic
import Arche.Lessons.Forms.Inertia
import Arche.Lessons.Forms.FiniteFields
import Arche.Lessons.MissingAlgebra.Forms.Lines

namespace Arche.Lessons.MissingAlgebra.Forms.SmallFields
open Module Shared Tensor WittRing WittRing.Space Lines Arche.Lessons.Forms.Cancellation
open LinearMap (BilinForm)
open Arche.Lessons.Forms.FiniteFields (model Iso)

noncomputable section
universe u

/-! ### Complex numbers -/
section Complex

/-- Every number is a square, so every form in one variable is `⟨1⟩`. -/
lemma u_complex (a : ℂˣ) : u a = 1 := by
  obtain ⟨c, hc⟩ := IsAlgClosed.exists_pow_nat_eq (a : ℂ) (n := 2) (by norm_num)
  have ne : c ≠ 0 := by rintro rfl; exact a.ne_zero (by rw [← hc]; norm_num)
  have : a = 1 * (Units.mk0 c ne) ^ 2 := by ext; simp [hc]
  rw [this, u_square, u_one]

/-- The class counts the dimension. -/
lemma cls_complex (X : Space ℂ) : cls X = (finrank ℂ X.V : W ℂ) := by
  obtain ⟨a, h⟩ := exists_diag X
  rw [cls_iso h, cls_diag, Finset.sum_congr rfl fun i _ => u_complex (a i)]
  simp

/-- `⟨1, 1⟩ ≅ ⟨1, -1⟩` is a hyperbolic plane. -/
lemma two_complex : (2 : W ℂ) = 0 := by
  have := u_neg (1 : ℂˣ)
  rwa [u_complex, u_complex, one_add_one_eq_two] at this

lemma aniso_complex (X : Space ℂ) : Aniso X.b ↔ X.Iso Space.zero ∨ X.Iso (ln 1) := by
  constructor
  · intro h
    rcases Nat.even_or_odd' (finrank ℂ X.V) with ⟨k, hk | hk⟩
    · refine .inl (aniso_iso h zero_aniso ?_)
      rw [cls_complex, hk]
      push_cast
      rw [two_complex, zero_mul]
      rfl
    · refine .inr (aniso_iso h (ln_aniso 1) ?_)
      rw [cls_complex, hk]
      push_cast
      rw [two_complex, zero_mul, zero_add]
      exact u_one.symm
  · rintro (h | h)
    · exact (Isom.symm h).aniso zero_aniso
    · exact (Isom.symm h).aniso (ln_aniso 1)

lemma one_ne_zero_complex : (1 : W ℂ) ≠ 0 := fun h => by
  have i : (ln (1 : ℂˣ)).Iso Space.zero := aniso_iso (ln_aniso 1) zero_aniso (u_one.trans h)
  have := i.finrank
  rw [ln_dim, zero_dim] at this
  omega

/-- `W(ℂ) ≅ ℤ/2`, and the class tells whether the dimension is odd. -/
theorem complex : ∃ e : W ℂ ≃+* ZMod 2, ∀ X : Space ℂ, e (cls X) = (finrank ℂ X.V : ZMod 2) := by
  have : CharP (W ℂ) 2 := CharTwo.of_one_ne_zero_of_two_eq_zero one_ne_zero_complex two_complex
  let f : ZMod 2 →+* W ℂ := ZMod.castHom dvd_rfl (W ℂ)
  have bij : Function.Bijective f := by
    refine ⟨ZMod.castHom_injective _, fun x => ?_⟩
    induction x using cls_induction with
    | h X => exact ⟨(finrank ℂ X.V : ZMod 2), by rw [map_natCast, cls_complex]⟩
  refine ⟨(RingEquiv.ofBijective f bij).symm, fun X => ?_⟩
  rw [RingEquiv.symm_apply_eq, cls_complex]
  exact (map_natCast f _).symm

end Complex

/-! ### Real numbers -/
section Real

/-- The coefficients can be made `1` and `-1`. -/
lemma u_real (a : ℝˣ) : u a = if 0 < (a : ℝ) then 1 else -1 := by
  have pos (a : ℝˣ) (h : 0 < (a : ℝ)) : u a = 1 := by
    have : a = 1 * (Units.mk0 _ (Real.sqrt_pos.mpr h).ne') ^ 2 := by
      ext; simp [Real.sq_sqrt h.le]
    rw [this, u_square, u_one]
  split_ifs with h
  · exact pos a h
  · have : 0 < ((-a : ℝˣ) : ℝ) := by
      push_cast
      exact neg_pos.mpr (lt_of_le_of_ne (not_lt.mp h) a.ne_zero)
    rw [eq_neg_iff_add_eq_zero, ← pos _ this, u_neg]

/-- `r - s`, with the numbers `r` and `s` of positive and negative coefficients. -/
def signature {n : ℕ} (d : Fin n → ℝ) : ℤ :=
  (Arche.Lessons.Forms.Inertia.pos d).card - (Arche.Lessons.Forms.Inertia.negs d).card

/-- Pairs `⟨1, -1⟩` are removed, so the class is determined by `r - s`. -/
lemma cls_real (X : Space ℝ) {n : ℕ} (e : Basis (Fin n) ℝ X.V)
    (off : ∀ i j, i ≠ j → X.b (e i) (e j) = 0) :
    cls X = (signature fun i => X.b (e i) (e i) : W ℝ) := by
  have on (i) : X.b (e i) (e i) ≠ 0 := fun zero => e.ne_zero i (X.nondeg.1 _ fun y => by
    rw [← e.sum_repr y, map_sum]
    refine Finset.sum_eq_zero fun j _ => ?_
    rw [map_smul]
    by_cases h : i = j
    · rw [← h, zero, smul_zero]
    · rw [off i j h, smul_zero])
  rw [cls_iso (iso_diag X e off (fun i => Units.mk0 _ (on i)) fun _ => rfl), cls_diag,
    Finset.sum_congr rfl fun i _ => show _ = if 0 < X.b (e i) (e i) then (1 : W ℝ) else -1 from
      u_real (Units.mk0 _ (on i))]
  have same : Finset.univ.filter (fun i => ¬ 0 < X.b (e i) (e i)) =
      Arche.Lessons.Forms.Inertia.negs fun i => X.b (e i) (e i) := by
    ext i
    simpa [Arche.Lessons.Forms.Inertia.negs] using ⟨fun h => lt_of_le_of_ne h (on i), le_of_lt⟩
  rw [Finset.sum_ite, same]
  simp [signature, Arche.Lessons.Forms.Inertia.pos, sub_eq_add_neg]

/-- The signature does not depend on the basis, by the law of inertia. -/
lemma signature_unique (X : Space ℝ) {n : ℕ} (e e' : Basis (Fin n) ℝ X.V)
    (off : ∀ i j, i ≠ j → X.b (e i) (e j) = 0) (off' : ∀ i j, i ≠ j → X.b (e' i) (e' j) = 0) :
    (signature fun i => X.b (e i) (e i)) = signature fun i => X.b (e' i) (e' i) := by
  have val (e : Basis (Fin n) ℝ X.V) (off : ∀ i j, i ≠ j → X.b (e i) (e j) = 0) (x : X.V) :
      X.b x x = ∑ i, X.b (e i) (e i) * (e.repr x i) ^ 2 := by
    conv_lhs => rw [← e.sum_repr x]
    simp only [map_sum, LinearMap.sum_apply, map_smul, LinearMap.smul_apply, smul_eq_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_eq_single i]
    · ring
    · intro j _ ne; simp [off j i ne]
    · simp
  have h := Arche.Lessons.Forms.Inertia.inertia e (fun x => X.b x x) _ (val e off) e' _ (val e' off')
  rw [signature, signature, h.2.1, h.2.2.1]

/-- The anisotropic forms are the definite ones. -/
lemma aniso_real (X : Space ℝ) :
    Aniso X.b ↔ (∀ v, v ≠ 0 → 0 < X.b v v) ∨ ∀ v, v ≠ 0 → X.b v v < 0 := by
  constructor
  · intro an
    by_contra! no
    obtain ⟨⟨w, hw, hw'⟩, v, hv, hv'⟩ := no
    have qw := lt_of_le_of_ne hw' (an w hw)
    have qv := lt_of_le_of_ne hv' (an v hv).symm
    -- A null vector on the line through `v` in the direction `w`.
    let B := X.b v w
    let D := Real.sqrt (B ^ 2 - X.b v v * X.b w w)
    have hD : D ^ 2 = B ^ 2 - X.b v v * X.b w w := Real.sq_sqrt (by nlinarith [mul_pos_of_neg_of_neg (neg_neg_of_pos qv) qw, sq_nonneg B])
    let t := (-B + D) / X.b w w
    have ht : t * X.b w w = -B + D := div_mul_cancel₀ _ qw.ne
    have expand (t : ℝ) : X.b (v + t • w) (v + t • w) = X.b v v + 2 * t * B + t ^ 2 * X.b w w := by
      simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul,
        show X.b w v = B from X.symm.eq w v, show X.b v w = B from rfl]
      ring
    have null : X.b (v + t • w) (v + t • w) = 0 := by
      rw [expand]
      apply mul_right_cancel₀ qw.ne
      linear_combination (2 * B + t * X.b w w + (-B + D)) * ht + hD
    refine an _ (fun z => ?_) null
    have hvw : v = (-t) • w := by rw [neg_smul]; exact eq_neg_of_add_eq_zero_left z
    have : X.b v v = t ^ 2 * X.b w w := by
      rw [hvw]
      simp only [map_smul, LinearMap.smul_apply, smul_eq_mul]
      ring
    nlinarith [sq_nonneg t]
  · rintro (h | h) v hv
    · exact (h v hv).ne'
    · exact (h v hv).ne

/-- Different integers give different classes, since `n` times `⟨1⟩` is definite. -/
lemma int_injective : Function.Injective (Int.castRingHom (W ℝ)) := by
  have pos (n : ℕ) (h : (n : W ℝ) = 0) : n = 0 := by
    let X := diag fun _ : Fin n => (1 : ℝˣ)
    have an : Aniso X.b := (aniso_real X).mpr (.inl fun (v : Fin n → ℝ) hv => by
      change 0 < diagForm _ v v
      rw [diagForm_apply]
      obtain ⟨i, hi⟩ := Function.ne_iff.mp hv
      refine Finset.sum_pos' (fun j _ => ?_) ⟨i, Finset.mem_univ _, ?_⟩
      · simpa using mul_self_nonneg (v j)
      · simpa using mul_self_pos.mpr hi)
    have c : cls X = cls Space.zero := by
      rw [cls_diag, Finset.sum_congr rfl fun _ _ => u_one]
      change _ = (0 : W ℝ)
      simpa using h
    have := (aniso_iso an zero_aniso c).finrank
    rwa [diag_dim, zero_dim] at this
  rw [injective_iff_map_eq_zero]
  intro k hk
  rw [eq_intCast] at hk
  obtain ⟨n, rfl | rfl⟩ := k.eq_nat_or_neg
  · rw [pos n (by simpa using hk)]; rfl
  · rw [pos n (by simpa using hk)]; rfl

/-- `W(ℝ) ≅ ℤ` by the signature. -/
theorem real : ∃ e : W ℝ ≃+* ℤ, ∀ (X : Space ℝ) (n : ℕ) (a : Basis (Fin n) ℝ X.V),
    (∀ i j, i ≠ j → X.b (a i) (a j) = 0) → e (cls X) = signature fun i => X.b (a i) (a i) := by
  have bij : Function.Bijective (Int.castRingHom (W ℝ)) := by
    refine ⟨int_injective, fun x => ?_⟩
    induction x using cls_induction with
    | h X =>
      obtain ⟨e, off, _⟩ := diagonal two_ne_zero X.symm X.nondeg
      exact ⟨_, (cls_real X e off).symm⟩
  refine ⟨(RingEquiv.ofBijective _ bij).symm, fun X n a off => ?_⟩
  rw [RingEquiv.symm_apply_eq]
  exact cls_real X a off

end Real

/-! ### Finite fields -/
section Finite
variable {K : Type u} [Field K] [Fintype K]

omit [Fintype K] in
lemma ringChar_ne [two : NeZero (2 : K)] : ringChar K ≠ 2 := fun h => by
  have e := ringChar.Nat.cast_ringChar (R := K)
  rw [h] at e
  exact NeZero.ne (2 : K) (by exact_mod_cast e)

variable [two : NeZero (2 : K)]

/-- Up to squares there are two numbers, `1` and `d`. -/
lemma dichotomy {d : Kˣ} (hd : ¬ IsSquare (d : K)) (a : Kˣ) :
    (∃ c : Kˣ, a = 1 * c ^ 2) ∨ ∃ c : Kˣ, a = d * c ^ 2 := by
  let := invertibleOfNonzero two.ne
  obtain ⟨r, hr, _, _, _, all⟩ := Arche.Lessons.Forms.FiniteFields.classes (K := K) ringChar_ne 0
  have crit {x y : K} (hx : x ≠ 0) (hy : y ≠ 0) := Arche.Lessons.Forms.FiniteFields.criterion 0 hx hy
  have sq {x y : Kˣ} (h : IsSquare ((y : K) / x)) : ∃ c : Kˣ, y = x * c ^ 2 := by
    obtain ⟨c, hc⟩ := h
    have ne : c ≠ 0 := by
      rintro rfl
      exact div_ne_zero y.ne_zero x.ne_zero (by rw [hc, mul_zero])
    refine ⟨Units.mk0 c ne, Units.ext ?_⟩
    push_cast
    rw [Units.val_mk0, pow_two, ← hc, mul_div_cancel₀ _ x.ne_zero]
  have hdr : IsSquare ((d : K) / r) := by
    rcases all d d.ne_zero with h | h
    · exact (hd (by simpa using (crit one_ne_zero d.ne_zero).mp h)).elim
    · exact (crit hr d.ne_zero).mp h
  rcases all a a.ne_zero with h | h
  · exact .inl (sq (by simpa using (crit one_ne_zero a.ne_zero).mp h))
  · refine .inr (sq ?_)
    have h := (crit hr a.ne_zero).mp h
    have e : (a : K) / d = (a / r) / (d / r) := by field_simp
    exact e ▸ h.div hdr

/-- In three or more variables there is a null vector. -/
lemma three (X : Space K) (h : 3 ≤ finrank K X.V) : ¬ Aniso X.b := by
  intro an
  obtain ⟨e, _, _, _⟩ := diagonal two.ne X.symm X.nondeg
  let x := e ⟨0, by omega⟩
  have hx : x ≠ 0 := e.ne_zero _
  -- The form is `⟨a⟩ ⊥ φ` with `a = q(x)`.
  let P := K ∙ x
  have nP : (X.b.restrict P).Nondegenerate := nondegenerate_of (symRes X.symm P) fun y hy => by
    by_contra ne
    exact an y (fun z => ne (Subtype.ext z)) (hy y)
  obtain ⟨Q, c, nQ, T, hT⟩ := Decomposition.split X.symm X.nondeg P nP
  have dims := Submodule.finrank_add_eq_of_isCompl c
  rw [finrank_span_singleton hx] at dims
  -- `φ` takes the value `-a`.
  obtain ⟨y, hy⟩ := Arche.Lessons.Forms.FiniteFields.values ringChar_ne (symRes X.symm Q) nQ
    (by omega) (-X.b x x)
  let x' : P := ⟨x, Submodule.mem_span_singleton_self x⟩
  refine an (T (x', y)) (T.map_ne_zero_iff.mpr fun z => hx ?_) ?_
  · exact congrArg Subtype.val (congrArg Prod.fst z)
  · rw [hT, orth_apply, hy]
    exact add_neg_cancel _

omit [Fintype K] two in
/-- The form `⟨1, -d⟩` is anisotropic, since `x² = d y²` has only the solution `0`. -/
lemma pair_aniso {d : Kˣ} (hd : ¬ IsSquare (d : K)) : Aniso ((ln 1).sum (ln (-d))).b := by
  rintro (⟨x, y⟩ : K × K) ne h
  change ((1 : Kˣ) : K) * (x * x) + ((-d : Kˣ) : K) * (y * y) = 0 at h
  push_cast at h
  by_cases hy : y = 0
  · subst hy
    have : x = 0 := by simpa using h
    exact ne (by rw [this]; rfl)
  · refine hd ⟨x / y, ?_⟩
    field_simp
    linear_combination -h

/-- A form in one variable is `⟨1⟩` or `⟨d⟩`. -/
lemma u_two {d : Kˣ} (hd : ¬ IsSquare (d : K)) (a : Kˣ) : u a = u 1 ∨ u a = u d := by
  rcases dichotomy hd a with ⟨c, rfl⟩ | ⟨c, rfl⟩
  · exact .inl (u_square _ _)
  · exact .inr (u_square _ _)

/-- An anisotropic form has one of four classes. -/
lemma four {d : Kˣ} (hd : ¬ IsSquare (d : K)) {X : Space K} (an : Aniso X.b) :
    cls X = 0 ∨ cls X = u 1 ∨ cls X = u d ∨ cls X = u 1 + u (-d) := by
  have le : finrank K X.V ≤ 2 := by
    by_contra h
    exact three X (by omega) an
  rcases h : finrank K X.V with _ | _ | _ | k
  · exact .inl (cls_iso (iso_zero h))
  · obtain ⟨a, i⟩ := exists_diag X
    have : Fin (finrank K X.V) := ⟨0, by omega⟩
    have e : cls X = u (a ⟨0, by omega⟩) := by
      rw [cls_iso i, cls_diag]
      exact Finset.sum_eq_single_of_mem _ (Finset.mem_univ _) fun j _ ne =>
        (ne (Fin.ext (by have := j.2; simp only; omega))).elim
    rw [e]
    rcases u_two hd (a ⟨0, by omega⟩) with h | h
    · exact .inr (.inl h)
    · exact .inr (.inr (.inl h))
  · -- In two variables the form is `⟨1, a⟩`.
    obtain ⟨a, ha, T, hT⟩ := Arche.Lessons.Forms.FiniteFields.normal ringChar_ne X.symm X.nondeg 1 h
    have i : X.Iso (diag ![1, Units.mk0 a ha]) := Isom.symm ⟨T, fun (x : Fin 2 → K) => by
      refine (hT x).trans ?_
      rw [Arche.Lessons.Forms.FiniteFields.eval]
      change _ = diagForm _ x x
      rw [diagForm_apply, Fin.sum_univ_two, Fin.sum_univ_two]
      simp [Arche.Lessons.Forms.FiniteFields.wt, Fin.last]
      ring⟩
    have e : cls X = u 1 + u (Units.mk0 a ha) := by
      rw [cls_iso i, cls_diag, Fin.sum_univ_two]; rfl
    -- One of the two forms is `H`, the other one is `⟨1, -d⟩`.
    rcases dichotomy hd (-Units.mk0 a ha) with ⟨c, hc⟩ | ⟨c, hc⟩
    · left
      rw [e, show Units.mk0 a ha = -1 * c ^ 2 by rw [neg_mul, ← hc, neg_neg], u_square, u_neg]
    · right; right; right
      rw [e, show Units.mk0 a ha = -d * c ^ 2 by rw [neg_mul, ← hc, neg_neg], u_square]
  · omega

omit [Fintype K] two in
/-- `⟨1⟩` and `⟨d⟩` are not isometric. -/
lemma lines_ne {d : Kˣ} (hd : ¬ IsSquare (d : K)) : ¬ (ln (1 : Kˣ)).Iso (ln d) := by
  rintro ⟨T, hT⟩
  let c : K := T (1 : K)
  have t : (d : K) * (c * c) = ((1 : Kˣ) : K) * ((1 : K) * 1) := hT (1 : K)
  have ne : c ≠ 0 := by
    intro z
    rw [z] at t
    simp at t
  refine hd ⟨c⁻¹, ?_⟩
  field_simp
  simpa [pow_two] using t

omit [Fintype K] in
/-- The four classes are different. -/
lemma distinct {d : Kˣ} (hd : ¬ IsSquare (d : K)) :
    [(0 : W K), u 1, u d, u 1 + u (-d)].Nodup := by
  have pair : cls ((ln 1).sum (ln (-d))) = u 1 + u (-d) := rfl
  have dp : finrank K ((ln (1 : Kˣ)).sum (ln (-d))).V = 2 := by
    change finrank K (K × K) = 2
    simp
  have pa := pair_aniso hd
  have z : cls (Space.zero (K := K)) = 0 := rfl
  have l (a : Kˣ) : cls (ln a) = u a := rfl
  have no {X Y : Space K} (hX : Aniso X.b) (hY : Aniso Y.b) (ne : finrank K X.V ≠ finrank K Y.V) :
      cls X ≠ cls Y := fun h => ne (aniso_iso hX hY h).finrank
  have one_d : u (1 : Kˣ) ≠ u d := fun h => lines_ne hd (aniso_iso (ln_aniso 1) (ln_aniso d) h)
  have a1 := no zero_aniso (ln_aniso (1 : Kˣ)) (by rw [zero_dim, ln_dim]; omega)
  have a2 := no zero_aniso (ln_aniso d) (by rw [zero_dim, ln_dim]; omega)
  have a3 := no zero_aniso pa (by rw [zero_dim, dp]; omega)
  have a4 := no (ln_aniso (1 : Kˣ)) pa (by rw [dp, ln_dim]; omega)
  have a5 := no (ln_aniso d) pa (by rw [dp, ln_dim]; omega)
  rw [z, l] at a1 a2
  rw [z, pair] at a3
  rw [l, pair] at a4 a5
  simp [a1, a2, a3, a4, a5, one_d]

/-- The Witt ring has four elements. -/
lemma card_four {d : Kˣ} (hd : ¬ IsSquare (d : K)) : Nat.card (W K) = 4 := by
  classical
  let s : Finset (W K) := ⟨(↑[(0 : W K), u 1, u d, u 1 + u (-d)] : Multiset (W K)), distinct hd⟩
  have all (x : W K) : x ∈ s := by
    obtain ⟨P, hP, rfl⟩ := exists_aniso x
    change cls P ∈ [(0 : W K), u 1, u d, u 1 + u (-d)]
    simpa using four hd hP
  let : Fintype (W K) := ⟨s, all⟩
  rw [Nat.card_eq_fintype_card]
  rfl

omit [Fintype K] in
/-- If `-1` is a square, then `⟨a, a⟩ ≅ ⟨a, -a⟩ ≅ H`, and every element satisfies `2 x = 0`. -/
lemma doubles (h : IsSquare (-1 : K)) : (∀ a : Kˣ, ((ln a).sum (ln a)).Iso (planes K 1)) ∧
    ∀ x : W K, x + x = 0 := by
  obtain ⟨c, hc⟩ := h
  have ne : c ≠ 0 := by rintro rfl; simp at hc
  have e (a : Kˣ) : -a = a * (Units.mk0 c ne) ^ 2 := by
    ext
    push_cast
    rw [Units.val_mk0, pow_two, ← hc]
    ring
  have dbl (a : Kˣ) : u a + u a = 0 := by
    have := u_neg a
    rwa [e, u_square] at this
  constructor
  · intro a
    refine (iso_iff _ _).mpr ⟨?_, (dbl a).trans (cls_planes 1).symm⟩
    change finrank K (K × K) = finrank K (Fin 1 → K × K)
    rw [Module.finrank_pi_fintype]
    simp
  · intro x
    induction x using cls_induction with
    | h X =>
      obtain ⟨a, i⟩ := exists_diag X
      rw [cls_iso i, cls_diag, ← Finset.sum_add_distrib]
      exact Finset.sum_eq_zero fun i _ => dbl _

omit [Fintype K] in
/-- If `-1` is not a square, then `⟨1, 1⟩` is anisotropic and `2 [⟨1⟩] ≠ 0`. -/
lemma not_double (h : ¬ IsSquare (-1 : K)) :
    Aniso ((ln (1 : Kˣ)).sum (ln 1)).b ∧ (1 : W K) + 1 ≠ 0 := by
  have an : Aniso ((ln (1 : Kˣ)).sum (ln 1)).b := by
    have := pair_aniso (d := (-1 : Kˣ)) (by simpa using h)
    rwa [neg_neg] at this
  refine ⟨an, fun z => ?_⟩
  have := (aniso_iso an zero_aniso (by
    rw [← cls_add]
    change u 1 + u 1 = 0
    rw [u_one, z])).finrank
  rw [zero_dim] at this
  change finrank K (K × K) = 0 at this
  simp at this

/-- The Witt ring of a finite field with an odd number of elements. -/
theorem finite {d : Kˣ} (hd : ¬ IsSquare (d : K)) :
    (∀ X : Space K, Aniso X.b → finrank K X.V ≤ 2) ∧
    (∀ X : Space K, Aniso X.b ↔ X.Iso Space.zero ∨ X.Iso (ln 1) ∨ X.Iso (ln d) ∨
      X.Iso ((ln 1).sum (ln (-d)))) ∧
    [(0 : W K), u 1, u d, u 1 + u (-d)].Nodup ∧ Nat.card (W K) = 4 ∧
    (Fintype.card K % 4 = 1 → (∀ a : Kˣ, ((ln a).sum (ln a)).Iso (planes K 1)) ∧
      (∀ x : W K, x + x = 0) ∧ Nonempty (W K ≃+ ZMod 2 × ZMod 2)) ∧
    (Fintype.card K % 4 = 3 → Aniso ((ln (1 : Kˣ)).sum (ln 1)).b ∧ (1 : W K) + 1 ≠ 0 ∧
      Nonempty (W K ≃+ ZMod 4)) := by
  have card := card_four hd
  have fin : Finite (W K) := Nat.finite_of_card_ne_zero (by omega)
  refine ⟨fun X an => ?_, fun X => ⟨fun an => ?_, ?_⟩, distinct hd, card, fun h => ?_, fun h => ?_⟩
  · by_contra h
    exact three X (by omega) an
  · rcases four hd an with h | h | h | h
    · exact .inl (aniso_iso an zero_aniso h)
    · exact .inr (.inl (aniso_iso an (ln_aniso 1) h))
    · exact .inr (.inr (.inl (aniso_iso an (ln_aniso d) h)))
    · exact .inr (.inr (.inr (aniso_iso an (pair_aniso hd) h)))
  · rintro (h | h | h | h)
    · exact (Isom.symm h).aniso zero_aniso
    · exact (Isom.symm h).aniso (ln_aniso 1)
    · exact (Isom.symm h).aniso (ln_aniso d)
    · exact (Isom.symm h).aniso (pair_aniso hd)
  · obtain ⟨a, b⟩ := doubles (FiniteField.isSquare_neg_one_iff.mpr (by omega) : IsSquare (-1 : K))
    refine ⟨a, b, ?_⟩
    have ntriv : Nontrivial (W K) := Finite.one_lt_card_iff_nontrivial.mp (by omega)
    have : IsAddKleinFour (W K) :=
      ⟨card, Nat.dvd_antisymm (AddMonoid.exponent_dvd_of_forall_nsmul_eq_zero fun x => by
          rw [two_nsmul, b]) (by
        have : AddMonoid.exponent (W K) ≠ 1 := fun h => by
          have := AddMonoid.exp_eq_one_iff.mp h
          exact not_subsingleton (W K) this
        have dv : AddMonoid.exponent (W K) ∣ 2 :=
          AddMonoid.exponent_dvd_of_forall_nsmul_eq_zero fun x => by rw [two_nsmul, b]
        rcases (Nat.dvd_prime Nat.prime_two).mp dv with h | h
        · exact (this h).elim
        · rw [h])⟩
    have : IsAddKleinFour (ZMod 2 × ZMod 2) := inferInstance
    exact IsAddKleinFour.nonempty_addEquiv
  · obtain ⟨a, b⟩ := not_double (K := K) (fun s => FiniteField.isSquare_neg_one_iff.mp s h)
    refine ⟨a, b, ?_⟩
    -- The order of `[⟨1⟩]` divides `4` and does not divide `2`.
    have dv : addOrderOf (1 : W K) ∣ 2 ^ 2 := by
      have := addOrderOf_dvd_natCard (1 : W K)
      rwa [card] at this
    have o : addOrderOf (1 : W K) = 4 := by
      refine addOrderOf_eq_prime_pow (p := 2) (n := 1) (fun z => b ?_) (addOrderOf_dvd_iff_nsmul_eq_zero.mp dv)
      rwa [pow_one, two_nsmul] at z
    have cyc : IsAddCyclic (W K) := isAddCyclic_of_addOrderOf_eq_card 1 (by rw [o, card])
    exact ⟨((zmodAddCyclicAddEquiv cyc).symm.trans (ZMod.ringEquivCongr card).toAddEquiv)⟩

end Finite

/-- lin.witt.eg-small-fields. The Witt rings of the complex numbers, the real numbers and the finite
fields with an odd number of elements, with the anisotropic forms of each. -/
theorem egSmallFields :
    ((∃ e : W ℂ ≃+* ZMod 2, ∀ X : Space ℂ, e (cls X) = (finrank ℂ X.V : ZMod 2)) ∧
      ∀ X : Space ℂ, Aniso X.b ↔ X.Iso Space.zero ∨ X.Iso (ln 1)) ∧
    ((∃ e : W ℝ ≃+* ℤ, ∀ (X : Space ℝ) (n : ℕ) (a : Basis (Fin n) ℝ X.V),
        (∀ i j, i ≠ j → X.b (a i) (a j) = 0) →
          e (cls X) = signature fun i => X.b (a i) (a i)) ∧
      ∀ X : Space ℝ, Aniso X.b ↔ (∀ v, v ≠ 0 → 0 < X.b v v) ∨ ∀ v, v ≠ 0 → X.b v v < 0) ∧
    (∀ (K : Type u) [Field K] [Fintype K] [NeZero (2 : K)], ∃ d : Kˣ, ¬ IsSquare (d : K)) ∧
    ∀ (K : Type u) [Field K] [Fintype K] [NeZero (2 : K)] (d : Kˣ), ¬ IsSquare (d : K) →
      (∀ X : Space K, Aniso X.b ↔ X.Iso Space.zero ∨ X.Iso (ln 1) ∨ X.Iso (ln d) ∨
        X.Iso ((ln 1).sum (ln (-d)))) ∧ Nat.card (W K) = 4 ∧
      (Fintype.card K % 4 = 1 → (∀ x : W K, x + x = 0) ∧ Nonempty (W K ≃+ ZMod 2 × ZMod 2)) ∧
      (Fintype.card K % 4 = 3 → Aniso ((ln (1 : Kˣ)).sum (ln 1)).b ∧ (1 : W K) + 1 ≠ 0 ∧
        Nonempty (W K ≃+ ZMod 4)) := by
  refine ⟨⟨complex, aniso_complex⟩, ⟨real, aniso_real⟩, fun K _ _ _ => ?_, fun K _ _ _ d hd => ?_⟩
  · obtain ⟨d, hd⟩ := FiniteField.exists_nonsquare (F := K) ringChar_ne
    exact ⟨Units.mk0 d (by rintro rfl; exact hd (IsSquare.zero)), hd⟩
  obtain ⟨_, a, _, b, c, e⟩ := finite hd
  exact ⟨a, b, fun h => (c h).2, e⟩

end
end Arche.Lessons.MissingAlgebra.Forms.SmallFields
