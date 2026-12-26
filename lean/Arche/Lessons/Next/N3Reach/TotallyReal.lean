import Arche.Lessons.Next.N3Reach.Stick
import Arche.Lessons.First.W7Embeddings.Extend
import Arche.Lessons.Straightedge

/-! # What a stick cannot replace

Certifies `fld.reach.totally-real.proof`: the conjugates of a number are its images under the
homomorphisms to `ℂ`; totally real numbers form a field that contains `√(a² + b²)` with `a` and
`b`; the moves of ruler and stick stay in it; and `√(2√2 - 2)` is not in it.
-/

noncomputable section
namespace Arche.Lessons.Next.N3Reach.TotallyReal
open Polynomial IntermediateField Arche.Lessons.Constructions Ruler Stick
open Arche.Lessons.First.W7Embeddings

/-- `x` is totally real: algebraic over `ℚ`, and all complex roots of its minimal polynomial over
`ℚ` are real. -/
def TotReal (x : ℝ) : Prop :=
  IsAlgebraic ℚ x ∧ ∀ z : ℂ, aeval z (minpoly ℚ x) = 0 → ∃ t : ℝ, z = t

/-! ### Step 1: conjugates are images -/

/-- `ℚ(c) → ℂ` with `c ↦ c'`, extended to `L` by `fld.embeddings.extend`. -/
theorem image_of_root {L : Type*} [Field L] [Algebra ℚ L] [FiniteDimensional ℚ L] (c : L) {c' : ℂ}
    (h : aeval c' (minpoly ℚ c) = 0) : ∃ σ : L →+* ℂ, σ c = c' := by
  have int (x : L) : IsIntegral ℚ x := Algebra.IsIntegral.isIntegral x
  obtain ⟨⟨τ, hτ⟩, hc⟩ := OneRoot.occurs (σ := algebraMap ℚ ℂ) (Algebra.IsAlgebraic.isAlgebraic c)
    (b := c') (by rwa [eval_map_algebraMap])
  let b := Module.finBasis ℚ L
  obtain ⟨σ, hσ⟩ := Extend.middle (σ := algebraMap ℚ ℂ) (a := b) (f := fun i => minpoly ℚ (b i))
    (by
      rw [eq_top_iff]
      intro x _
      rw [← b.sum_repr x]
      exact sum_mem fun i _ => IntermediateField.smul_mem _
        (subset_adjoin ℚ _ (Set.mem_range_self i)))
    (fun i => minpoly.natDegree_pos (int _)) (fun i => minpoly.aeval _ _)
    (fun i => IsAlgClosed.splits _) ℚ⟮c⟯ τ hτ
  exact ⟨σ, (hσ _).trans hc⟩

/-- A homomorphism sends a number to a root of its minimal polynomial. -/
theorem root_of_image {K : IntermediateField ℚ ℝ} (σ : K →+* ℂ) (c : K) :
    aeval (σ c) (minpoly ℚ (c : ℝ)) = 0 := by
  have h : aeval c (minpoly ℚ (c : ℝ)) = 0 := by
    rw [← minpoly_eq]; exact minpoly.aeval ℚ c
  have := congrArg σ h
  rwa [map_zero, aeval_def, hom_eval₂, RingHom.ext_rat (σ.comp (algebraMap ℚ K)) (algebraMap ℚ ℂ),
    ← aeval_def] at this

/-- First half: if all homomorphisms `K → ℂ` have real values, all elements of `K` are totally
real. -/
theorem of_images {K : IntermediateField ℚ ℝ} [FiniteDimensional ℚ K]
    (h : ∀ σ : K →+* ℂ, ∀ x, ∃ t : ℝ, σ x = t) {c : ℝ} (hc : c ∈ K) : TotReal c := by
  refine ⟨?_, fun c' hc' => ?_⟩
  · exact (isAlgebraic_algebraMap_iff (A := ℝ) (algebraMap K ℝ).injective (a := (⟨c, hc⟩ : K))).2
      (Algebra.IsAlgebraic.isAlgebraic _)
  · obtain ⟨σ, rfl⟩ := image_of_root (⟨c, hc⟩ : K) (c' := c') (by rwa [minpoly_eq])
    exact h σ _

/-- A homomorphism that has real values at generators has real values. -/
theorem real_values {s : Set ℝ} (σ : adjoin ℚ s →+* ℂ)
    (h : ∀ a, (ha : a ∈ s) → ∃ t : ℝ, σ ⟨a, subset_adjoin ℚ s ha⟩ = t) (x : adjoin ℚ s) :
    ∃ t : ℝ, σ x = t := by
  obtain ⟨x, hx⟩ := x
  induction hx using adjoin_induction with
  | mem a ha => exact h a ha
  | algebraMap q => exact ⟨q, by rw [Complex.ofReal_ratCast]; exact map_ratCast σ q⟩
  | add x y hx hy h1 h2 =>
    obtain ⟨t, ht⟩ := h1
    obtain ⟨u, hu⟩ := h2
    exact ⟨t + u, by rw [Complex.ofReal_add, ← ht, ← hu, ← map_add]; rfl⟩
  | inv x hx h1 =>
    obtain ⟨t, ht⟩ := h1
    exact ⟨t⁻¹, by rw [Complex.ofReal_inv, ← ht, ← map_inv₀]; rfl⟩
  | mul x y hx hy h1 h2 =>
    obtain ⟨t, ht⟩ := h1
    obtain ⟨u, hu⟩ := h2
    exact ⟨t * u, by rw [Complex.ofReal_mul, ← ht, ← hu, ← map_mul]; rfl⟩

/-- Second half: if totally real numbers generate `K`, all homomorphisms `K → ℂ` have real
values. -/
theorem images {s : Set ℝ} (h : ∀ a ∈ s, TotReal a) (σ : adjoin ℚ s →+* ℂ) (x : adjoin ℚ s) :
    ∃ t : ℝ, σ x = t :=
  real_values σ (fun a ha => (h a ha).2 _ (root_of_image σ ⟨a, subset_adjoin ℚ s ha⟩)) x

/-! ### Step 2: part (a) -/

theorem finite_pair {s : Set ℝ} (fin : s.Finite) (h : ∀ a ∈ s, IsAlgebraic ℚ a) :
    FiniteDimensional ℚ (adjoin ℚ s) :=
  have := fin.to_subtype
  finiteDimensional_adjoin fun a ha => (h a ha).isIntegral

/-- All elements of `ℚ(a, b)` are totally real. -/
theorem of_mem_pair {a b c : ℝ} (ha : TotReal a) (hb : TotReal b) (hc : c ∈ adjoin ℚ {a, b}) :
    TotReal c := by
  have h : ∀ x ∈ ({a, b} : Set ℝ), TotReal x := by rintro x (rfl | rfl) <;> assumption
  have := finite_pair (Set.toFinite {a, b}) fun x hx => (h x hx).1
  exact of_images (images h) hc

theorem rational (q : ℚ) : TotReal q := by
  refine ⟨isAlgebraic_algebraMap q, fun z hz => ⟨q, ?_⟩⟩
  have : minpoly ℚ (q : ℝ) = X - C q := minpoly.eq_X_sub_C ℝ q
  rw [this] at hz
  simpa [sub_eq_zero] using hz

/-- The field of the totally real numbers. -/
def field : Subfield ℝ where
  carrier := {x | TotReal x}
  zero_mem' := by simpa using rational 0
  one_mem' := by simpa using rational 1
  add_mem' := fun {a b} ha hb => of_mem_pair ha hb
    (add_mem (subset_adjoin ℚ _ (.inl rfl)) (subset_adjoin ℚ _ (.inr rfl)))
  mul_mem' := fun {a b} ha hb => of_mem_pair ha hb
    (mul_mem (subset_adjoin ℚ _ (.inl rfl)) (subset_adjoin ℚ _ (.inr rfl)))
  neg_mem' := fun {a} ha => of_mem_pair ha ha (neg_mem (subset_adjoin ℚ _ (.inl rfl)))
  inv_mem' := fun a ha => of_mem_pair ha ha (inv_mem (subset_adjoin ℚ _ (.inl rfl)))

/-- A complex number whose square is real and not negative is real. -/
theorem real_of_sq {z : ℂ} {t : ℝ} (h0 : 0 ≤ t) (h : z ^ 2 = t) : ∃ u : ℝ, z = u := by
  have : z ^ 2 = ((√t : ℝ) : ℂ) ^ 2 := by rw [h, ← Complex.ofReal_pow, Real.sq_sqrt h0]
  rcases sq_eq_sq_iff_eq_or_eq_neg.1 this with k | k
  · exact ⟨_, k⟩
  · exact ⟨-√t, by rw [k, Complex.ofReal_neg]⟩

theorem sqrt_mem {a b : ℝ} (ha : TotReal a) (hb : TotReal b) : TotReal √(a ^ 2 + b ^ 2) := by
  set r := √(a ^ 2 + b ^ 2) with hr
  have sq : r ^ 2 = a ^ 2 + b ^ 2 := Real.sq_sqrt (by positivity)
  have hrr : IsAlgebraic ℚ r := by
    refine IsAlgebraic.of_pow (n := 2) (by norm_num) ?_
    rw [sq]; exact (ha.1.pow 2).add (hb.1.pow 2)
  -- the field `K(r) = ℚ(a, b, r)`
  have := finite_pair (Set.toFinite {a, b, r}) (by rintro x (rfl | rfl | rfl); exacts [ha.1, hb.1, hrr])
  have ma : a ∈ adjoin ℚ {a, b, r} := subset_adjoin ℚ _ (by simp)
  have mb : b ∈ adjoin ℚ {a, b, r} := subset_adjoin ℚ _ (by simp)
  have mr : r ∈ adjoin ℚ {a, b, r} := subset_adjoin ℚ _ (by simp)
  refine of_images (fun σ => ?_) mr
  obtain ⟨t, ht⟩ := ha.2 _ (root_of_image σ ⟨a, ma⟩)
  obtain ⟨u, hu⟩ := hb.2 _ (root_of_image σ ⟨b, mb⟩)
  have key : σ ⟨r, mr⟩ ^ 2 = ((t ^ 2 + u ^ 2 : ℝ) : ℂ) := by
    rw [Complex.ofReal_add, Complex.ofReal_pow, Complex.ofReal_pow, ← ht, ← hu, ← map_pow,
      ← map_pow, ← map_pow, ← map_add]
    exact congrArg σ (Subtype.ext sq)
  refine real_values σ ?_
  rintro x (rfl | rfl | rfl)
  exacts [⟨t, ht⟩, ⟨u, hu⟩, real_of_sq (by positivity) key]

/-! ### Step 3: part (b) -/

/-- The common point of two lines is calculated from the coordinates of the marks. -/
theorem cross_mem (T : Subfield ℝ) {A B C D q : Pt} (hA : A.1 ∈ T ∧ A.2 ∈ T) (hB : B.1 ∈ T ∧ B.2 ∈ T)
    (hC : C.1 ∈ T ∧ C.2 ∈ T) (hD : D.1 ∈ T ∧ D.2 ∈ T) (ab : A ≠ B) (cd : C ≠ D)
    (ne : Line A B ≠ Line C D) (h1 : q ∈ Line A B) (h2 : q ∈ Line C D) : q.1 ∈ T ∧ q.2 ∈ T := by
  have det : (B.1 - A.1) * (D.2 - C.2) - (B.2 - A.2) * (D.1 - C.1) ≠ 0 :=
    fun h => ne (line_eq ab cd h1 h2 (sub_eq_zero.1 h))
  obtain ⟨t, rfl⟩ := param ab h1
  have ht : t = ((D.2 - C.2) * (C.1 - A.1) - (D.1 - C.1) * (C.2 - A.2)) /
      ((B.1 - A.1) * (D.2 - C.2) - (B.2 - A.2) * (D.1 - C.1)) := by
    rw [eq_div_iff det]
    simp only [Line, Set.mem_ofPred_eq, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
      Prod.fst_sub, Prod.snd_sub, smul_eq_mul] at h2
    linear_combination -h2
  have mt : t ∈ T := by
    rw [ht]
    exact T.div_mem
      (T.sub_mem (T.mul_mem (T.sub_mem hD.2 hC.2) (T.sub_mem hC.1 hA.1))
        (T.mul_mem (T.sub_mem hD.1 hC.1) (T.sub_mem hC.2 hA.2)))
      (T.sub_mem (T.mul_mem (T.sub_mem hB.1 hA.1) (T.sub_mem hD.2 hC.2))
        (T.mul_mem (T.sub_mem hB.2 hA.2) (T.sub_mem hD.1 hC.1)))
  exact ⟨T.add_mem hA.1 (T.mul_mem mt (T.sub_mem hB.1 hA.1)),
    T.add_mem hA.2 (T.mul_mem mt (T.sub_mem hB.2 hA.2))⟩

theorem marks {M : Set Pt} (h : Marks M) : ∀ p ∈ M, p.1 ∈ field ∧ p.2 ∈ field := by
  induction h with
  | start => rintro _ ⟨a, b, rfl⟩; exact ⟨rational a, rational b⟩
  | ruler _ a b c d ab cd ne h1 h2 ih =>
    exact Set.forall_mem_insert.2
      ⟨cross_mem field (ih _ a) (ih _ b) (ih _ c) (ih _ d) ab cd ne h1 h2, ih⟩
  | @stick M A B _ a b ab ih =>
    rintro p (hp | hp)
    · exact ih p hp
    have da := field.sub_mem (ih _ b).1 (ih _ a).1
    have db := field.sub_mem (ih _ b).2 (ih _ a).2
    have hr := field.inv_mem (sqrt_mem da db)
    rw [stick_points ab] at hp
    rcases hp with rfl | rfl
    · exact ⟨field.add_mem (ih _ a).1 (field.mul_mem hr da),
        field.add_mem (ih _ a).2 (field.mul_mem hr db)⟩
    · exact ⟨field.sub_mem (ih _ a).1 (field.mul_mem hr da),
        field.sub_mem (ih _ a).2 (field.mul_mem hr db)⟩

theorem found {p : Pt} (h : Found p) : TotReal p.1 ∧ TotReal p.2 := by
  obtain ⟨M, m, hp⟩ := h
  exact marks m p hp

/-! ### Step 4: part (c) -/

theorem sq2 : √2 ^ 2 = (2 : ℝ) := Real.sq_sqrt (by norm_num)

/-- The stick marks `(1/√2, 1/√2)`, and the ruler calculates `√2 = 2 · 1/√2` and `√2 - 1`. -/
theorem drawn : Found (√2 - 1, 0) ∧ Found (√2 - 1, 1) := by
  have h : Found (1 / √2, 1 / √2) := by
    refine Found.stick (A := (0, 0)) (B := (1, 1)) (by simpa using found_rational 0 0)
      (by simpa using found_rational 1 1) (by simp) (by simp [Line]) ?_
    simp only [Circ, Set.mem_ofPred_eq, sub_zero, div_pow, sq2]; norm_num
  obtain ⟨⟨K, hK⟩, pt⟩ := calculate
  have m : 1 / √2 ∈ K := by rw [← SetLike.mem_coe, hK]; exact ((pt _ _).1 h).1
  have m2 : √2 ∈ K := by
    convert K.mul_mem (ofNat_mem K 2) m using 1
    have : √2 ≠ 0 := by positivity
    field_simp; exact sq2
  have m3 : √2 - 1 ∈ F := hK ▸ K.sub_mem m2 K.one_mem
  exact ⟨m3, (pt _ _).2 ⟨m3, hK ▸ K.one_mem⟩⟩

theorem minpoly_sqrt_two : minpoly ℚ √2 = X ^ 2 - C 2 := by
  have root : aeval √2 (X ^ 2 - C 2 : ℚ[X]) = 0 := by simp
  have mon : (X ^ 2 - C 2 : ℚ[X]).Monic := monic_X_pow_sub_C 2 (by decide)
  refine (minpoly.eq_of_irreducible_of_monic ?_ root mon).symm
  refine irreducible_of_degree_le_three_of_not_isRoot ?_ ?_
  · rw [natDegree_X_pow_sub_C]; decide
  · intro q hq
    have h : q ^ 2 = 2 := by simpa [sub_eq_zero] using hq
    have h' : ((|q| : ℚ) : ℝ) = √2 := by
      rw [eq_comm, Real.sqrt_eq_iff_mul_self_eq (by norm_num) (by positivity)]
      have : |q| * |q| = 2 := by rw [abs_mul_abs_self, ← sq, h]
      exact_mod_cast this.symm
    exact irrational_sqrt_two ⟨|q|, h'⟩

/-- There is `σ : ℚ(y) → ℂ` with `σ(√2) = -√2`, and `σ(y)² = -2√2 - 2 < 0`. -/
theorem not_totReal {y : ℝ} (hy : y ^ 2 = 2 * √2 - 2) : ¬ TotReal y := by
  intro h
  have := adjoin.finiteDimensional h.1.isIntegral
  have my : y ∈ ℚ⟮y⟯ := mem_adjoin_simple_self ℚ y
  have m2 : √2 ∈ ℚ⟮y⟯ := by
    have e : √2 = (y ^ 2 + 2) / 2 := by rw [hy]; ring
    rw [e]
    exact div_mem (add_mem (pow_mem my 2) (ofNat_mem _ 2)) (ofNat_mem _ 2)
  obtain ⟨σ, hσ⟩ := image_of_root (⟨√2, m2⟩ : ℚ⟮y⟯) (c' := -((√2 : ℝ) : ℂ)) (by
    rw [minpoly_eq, minpoly_sqrt_two]
    simp only [map_sub, map_pow, aeval_X, aeval_C, neg_sq, ← Complex.ofReal_pow, sq2]
    simp)
  obtain ⟨t, ht⟩ := h.2 _ (root_of_image σ ⟨y, my⟩)
  have e : (⟨y, my⟩ : ℚ⟮y⟯) ^ 2 = 2 * ⟨√2, m2⟩ - 2 := Subtype.ext hy
  have e' := congrArg σ e
  rw [map_pow, ht, map_sub, map_mul, hσ, map_ofNat] at e'
  have e2 : t ^ 2 = 2 * -√2 - 2 := by exact_mod_cast e'
  nlinarith [sq_nonneg t, Real.sqrt_nonneg 2]

open Arche.Straightedge in
/-- Ruler and compass draw the line and the circle, and mark their common points. -/
theorem compass {x y : ℝ} (hx : x = √2 - 1) (hc : x ^ 2 + y ^ 2 = 1) :
    Marked (.point x y) := by
  have two : Xmark √2 := squareOrder.2.1
  have m : Xmark (2 * (√2 - 1)) := times (by simpa using arithmetic.1 2) (subtract two .unit)
  have line : Marked (.line 1 0 (-((0 + 2 * (√2 - 1)) / 2))) :=
    bisect .origin m (by nlinarith [sq2, Real.sqrt_nonneg 2])
  have circle : Marked (.circle 0 0 (-1)) :=
    roundPoint .origin .unit (by unfold Cc; norm_num) (by norm_num) (by norm_num)
  exact .lc line circle (by unfold L; rw [hx]; ring) (by unfold Cc; linear_combination hc)

/-- `fld.reach.totally-real.proof`. (a) The totally real numbers form a field, and `√(a² + b²)` is
totally real with `a` and `b`. (b) Points found with ruler and stick have totally real coordinates.
(c) The line `x = √2 - 1` passes through two points that can be found with ruler and stick; it meets
the unit circle, in the two points `(√2 - 1, ±√(2√2 - 2))`; no common point can be found with ruler
and stick, and each can be found with ruler and compass (`fld.draw.rules`). -/
theorem totally_real :
    ((∃ T : Subfield ℝ, (T : Set ℝ) = {x | TotReal x}) ∧
      ∀ a b, TotReal a → TotReal b → TotReal √(a ^ 2 + b ^ 2)) ∧
    (∀ x y, Found (x, y) → TotReal x ∧ TotReal y) ∧
    ((∃ A B, Found A ∧ Found B ∧ A ≠ B ∧ Line A B = {p | p.1 = √2 - 1}) ∧
      {p : Pt | p.1 = √2 - 1} ∩ Circ (0, 0) 1 =
        {(√2 - 1, √(2 * √2 - 2)), (√2 - 1, -√(2 * √2 - 2))} ∧ 0 < √(2 * √2 - 2) ∧
      ∀ p ∈ {p : Pt | p.1 = √2 - 1} ∩ Circ (0, 0) 1,
        ¬ Found p ∧ Arche.Straightedge.Marked (.point p.1 p.2)) := by
  have pos : 0 < 2 * √2 - 2 := by nlinarith [sq2, Real.sqrt_nonneg 2]
  have second : ∀ p ∈ {p : Pt | p.1 = √2 - 1} ∩ Circ (0, 0) 1, p.2 ^ 2 = 2 * √2 - 2 := by
    rintro ⟨x, y⟩ ⟨rfl : x = √2 - 1, h⟩
    simp only [Circ, Set.mem_ofPred_eq, sub_zero] at h
    linear_combination h - sq2
  refine ⟨⟨⟨field, rfl⟩, fun a b => sqrt_mem⟩, fun x y h => found h, ⟨_, _, drawn.1, drawn.2,
    by simp, ?_⟩, ?_, Real.sqrt_pos.2 pos, fun p hp => ⟨fun h => ?_, ?_⟩⟩
  · ext p
    simp only [Line, Set.mem_ofPred_eq]
    constructor <;> intro h <;> linarith
  · have sq := Real.sq_sqrt pos.le
    ext ⟨x, y⟩
    constructor
    · intro hp
      have h := second _ hp
      obtain ⟨rfl : x = √2 - 1, -⟩ := hp
      rcases sq_eq_sq_iff_eq_or_eq_neg.1 (h.trans sq.symm) with k | k
      · left; exact Prod.ext rfl k
      · right; exact Prod.ext rfl k
    · rintro (h | h) <;> obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 h <;> refine ⟨rfl, ?_⟩ <;>
        simp only [Circ, Set.mem_ofPred_eq, sub_zero] <;> linear_combination sq + sq2
  · exact not_totReal (second p hp) (found h).2
  · refine compass hp.1 ?_
    simpa [Circ] using hp.2

end Arche.Lessons.Next.N3Reach.TotallyReal
