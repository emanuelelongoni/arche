import Arche.Drills.Items.NoPreferredRoot
import Arche.Lessons.First.W7Embeddings.NormalBetween
import Arche.Lessons.First.W7Embeddings.NormalClosure
import Arche.Lessons.First.W7Embeddings.NormalLattice
import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.FieldTheory.LinearDisjoint

set_option autoImplicit false

/-!
Certificates for the drills of `library/drills/dev.fld.embeddings.normal.all-or-none.yaml`.

`IsNormal K L` is the definition of the reading: `L/K` is algebraic, and every irreducible polynomial
over `K` with a root in `L` splits over `L`. `K⟮a⟯` is the smallest field that contains `K` and `a`,
`adjoin ℚ S` the one that contains `ℚ` and `S`, and `ω` is `e^{2πi/3}`. `finrank K L` is `[L : K]`; in
Mathlib it is `0` for an infinite dimension.
-/

namespace Arche.Drills.Items.AllOrNone

open Module IntermediateField Polynomial
open Arche.Lessons.First
open Arche.Lessons.First.W7Embeddings
open Arche.Lessons.First.W7Embeddings.Normal (IsNormal)
open Arche.Lessons.First.W7Embeddings.NormalLattice (ω ω_eq ω_cube ω_degree ω_primitive)
open Arche.Drills.Items.RoomToDivide (cbrt cbrt_cube)
open Arche.Drills.Items.NoPreferredRoot (s2 s3 s2_sq s3_sq int_s2 int_s3 real_of_mem fin_of root_int
  rootSet_eq inside same_degree irr3 ne_zero_of deg2)
open Complex (I)

universe u v w

noncomputable section

/-! ### Tools -/

/-- The number `z` is real. -/
def IsReal (z : ℂ) : Prop := ∃ r : ℝ, (r : ℂ) = z

/-- A root `w` of `X² + X + 1` has the degree 2 over `ℚ`, in every field. -/
theorem omega_degree {E : Type u} [Field E] [Algebra ℚ E] {w : E} (hw : w ^ 2 + w + 1 = 0) :
    IsIntegral ℚ w ∧ minpoly ℚ w = X ^ 2 + X + 1 ∧ finrank ℚ ℚ⟮w⟯ = 2 := by
  have hm : (X ^ 2 + X + 1 : ℚ[X]).Monic := by monicity!
  have hd : (X ^ 2 + X + 1 : ℚ[X]).natDegree = 2 := by compute_degree!
  have h0 : aeval w (X ^ 2 + X + 1 : ℚ[X]) = 0 := by simpa using hw
  have e := minpoly.eq_of_irreducible_of_monic irr3 h0 hm
  exact ⟨⟨_, hm, h0⟩, e.symm, by rw [adjoin.finrank ⟨_, hm, h0⟩, ← e, hd]⟩

/-- An element with the cube `p`, a prime number, has the degree 3. -/
theorem cube_degree {E : Type u} [Field E] [Algebra ℚ E] {p : ℕ} (hp : p.Prime) {x : E}
    (hx : x ^ 3 = p) : finrank ℚ ℚ⟮x⟯ = 3 :=
  (W7Extensions.FalseFinite.finrank_root hp three_ne_zero hx).2

/-- A field of degree 3 over `ℚ` contains no root of `X² + X + 1`. -/
theorem no_omega {E : Type u} [Field E] [Algebra ℚ E] {F : IntermediateField ℚ E}
    (hF : finrank ℚ F = 3) {w : E} (hw : w ^ 2 + w + 1 = 0) : w ∉ F := by
  intro h
  have := finrank_dvd_of_le_right (adjoin_simple_le_iff.2 h)
  rw [(omega_degree hw).2.2, hF] at this
  omega

/-- The quotient of two different cube roots is a root of `X² + X + 1`. -/
theorem quotient {E : Type u} [Field E] {x y : E} (h : y ^ 3 = x ^ 3) (hx : x ≠ 0) (hn : y ≠ x) :
    (y / x) ^ 2 + y / x + 1 = 0 := by
  have h1 : (y - x) * (y ^ 2 + x * y + x ^ 2) = 0 := by linear_combination h
  have h2 := (mul_eq_zero.1 h1).resolve_left (sub_ne_zero.2 hn)
  field_simp
  linear_combination h2

/-- The field of one cube root of a prime contains no other cube root of it. -/
theorem one_cube_root {E : Type u} [Field E] [Algebra ℚ E] {p : ℕ} (hp : p.Prime) {x y : E}
    (hx : x ^ 3 = p) (hy : y ^ 3 = p) (hn : y ≠ x) : y ∉ ℚ⟮x⟯ := by
  have := algebraRat.charZero E
  have x0 : x ≠ 0 := by
    rintro rfl
    exact hp.ne_zero (by exact_mod_cast (hx.symm.trans (zero_pow three_ne_zero)))
  exact fun h => no_omega (cube_degree hp hx) (quotient (hy.trans hx.symm) x0 hn)
    (div_mem h (mem_adjoin_simple_self ℚ x))

/-- The field of one cube root of a prime is not normal. -/
theorem cube_not_normal {E : Type u} [Field E] [Algebra ℚ E] {p : ℕ} (hp : p.Prime) {x : E}
    (hx : x ^ 3 = p) : ¬ IsNormal ℚ ℚ⟮x⟯ := by
  intro h
  have := algebraRat.charZero E
  let g : ℚ⟮x⟯ := ⟨x, mem_adjoin_simple_self ℚ x⟩
  have hg : g ^ 3 = p := Subtype.ext (by simpa [g] using hx)
  have g0 : g ≠ 0 := by
    intro h0
    rw [h0] at hg
    exact hp.ne_zero (by exact_mod_cast (hg.symm.trans (zero_pow three_ne_zero)))
  have irr := W7Extensions.FalseFinite.irreducible_X_pow_sub hp three_ne_zero
  have hs := h.2 _ irr ⟨g, by simp [hg]⟩
  have hs' : (X ^ 2 + C g * X + C (g ^ 2) : ℚ⟮x⟯[X]).Splits := by
    refine hs.of_dvd (Polynomial.map_ne_zero irr.ne_zero) ⟨X - C g, ?_⟩
    have e : (X ^ 3 - C (p : ℚ)).map (algebraMap ℚ ℚ⟮x⟯) = X ^ 3 - C (g ^ 3) := by simp [hg]
    rw [e, C_pow, C_pow]
    ring
  obtain ⟨y, hy⟩ := hs'.exists_eval_eq_zero (by
    rw [show (X ^ 2 + C g * X + C (g ^ 2) : ℚ⟮x⟯[X]).degree = 2 by compute_degree!]
    norm_num)
  have hy : y ^ 2 + g * y + g ^ 2 = 0 := by simpa using hy
  have hw : (y / g) ^ 2 + y / g + 1 = 0 := by
    field_simp
    linear_combination hy
  refine no_omega (E := E) (cube_degree hp hx) (w := ((y / g : ℚ⟮x⟯) : E)) ?_ (y / g).2
  exact_mod_cast congrArg Subtype.val hw

/-- In a normal field inside `ℂ` all roots of an irreducible polynomial lie, or none. -/
theorem all_in {F : IntermediateField ℚ ℂ} (h : IsNormal ℚ F) {g : ℚ[X]} (hg : Irreducible g)
    {a b : ℂ} (ha : a ∈ F) (h0 : aeval a g = 0) (hb : aeval b g = 0) : b ∈ F := by
  have hroot : aeval (⟨a, ha⟩ : F) g = 0 := by
    apply F.val.toRingHom.injective
    change F.val (aeval _ g) = F.val 0
    rw [← aeval_algHom_apply, map_zero]
    exact h0
  exact (splits_iff_mem (IsAlgClosed.splits _)).1 (h.2 g hg ⟨_, hroot⟩) b
    (mem_rootSet.2 ⟨hg.ne_zero, hb⟩)

/-- For odd `n > 2` the field of a real `n`-th root of a prime is not normal. -/
theorem real_not_normal {n p : ℕ} (hp : p.Prime) (hn : 2 < n) (odd : Odd n) {x : ℝ}
    (hx : x ^ n = p) :
    ¬ IsNormal ℚ ℚ⟮(x : ℂ)⟯ ∧ ∃ z : ℂ, z ^ n = p ∧ ¬ IsReal z := by
  have hζ := Complex.isPrimitiveRoot_exp n (by omega)
  set ζ := Complex.exp (2 * Real.pi * I / n)
  have hx' : (x : ℂ) ^ n = p := by exact_mod_cast hx
  have x0 : x ≠ 0 := by
    rintro rfl
    rw [zero_pow (by omega)] at hx
    exact hp.ne_zero (by exact_mod_cast hx.symm)
  have hz : (ζ * x) ^ n = p := by rw [mul_pow, hζ.pow_eq_one, one_mul, hx']
  have nr : ¬ IsReal (ζ * x) := by
    rintro ⟨r, hr⟩
    have h1 : ((r / x : ℝ) : ℂ) = ζ := by
      rw [Complex.ofReal_div, hr, mul_div_cancel_right₀ _ (Complex.ofReal_ne_zero.2 x0)]
    have h2 : (r / x) ^ n = 1 ^ n := by
      rw [one_pow]
      apply Complex.ofReal_injective
      rw [Complex.ofReal_pow, h1, hζ.pow_eq_one, Complex.ofReal_one]
    refine hζ.ne_one (by omega) ?_
    rw [← h1, odd.strictMono_pow.injective h2, Complex.ofReal_one]
  refine ⟨fun h => nr ?_, _, hz, nr⟩
  exact real_of_mem (S := {(x : ℂ)}) (by rintro s rfl; exact ⟨x, rfl⟩)
    (all_in h (W7Extensions.FalseFinite.irreducible_X_pow_sub (n := n) hp (by omega))
      (mem_adjoin_simple_self ℚ _) (by simp [hx']) (by simp [hz]))

/-- The square roots of a rational non-square have the degree 2. -/
theorem square_degree {E : Type u} [Field E] [Algebra ℚ E] {d : ℚ} (hd : ¬ IsSquare d) {s : E}
    (hs : s ^ 2 = algebraMap ℚ E d) : finrank ℚ ℚ⟮s⟯ = 2 :=
  (OneRoot.square hd hs).2.2

/-- The two roots of `X² + X + 1` in `ℂ`. -/
theorem omega_iff (z : ℂ) : z ^ 2 + z + 1 = 0 ↔ z = ω ∨ z = ω ^ 2 := by
  rw [← sub_eq_zero (a := z) (b := ω), ← sub_eq_zero (a := z) (b := ω ^ 2), ← mul_eq_zero]
  rw [show (z - ω) * (z - ω ^ 2) = z ^ 2 + z + 1 by linear_combination ω_cube - z * ω_eq]

theorem omega_value : ω = (-1 + I * s3) / 2 := by
  have h : 2 * Real.pi * I / 3 = ((Real.pi - Real.pi / 3 : ℝ) : ℂ) * I := by
    push_cast; ring
  rw [NormalLattice.ω, h, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
    Real.cos_pi_sub, Real.sin_pi_sub, Real.cos_pi_div_three, Real.sin_pi_div_three]
  push_cast
  ring

theorem omega_not_real {z : ℂ} (hz : z ^ 2 + z + 1 = 0) : ¬ IsReal z := by
  rintro ⟨r, rfl⟩
  have : r ^ 2 + r + 1 = 0 := by exact_mod_cast hz
  nlinarith [sq_nonneg (2 * r + 1)]

theorem I_not_real : ¬ IsReal I := by
  rintro ⟨r, hr⟩
  simpa using congrArg Complex.im hr

theorem coe_cube {c : ℝ} {d : ℂ} (hc : ((c ^ 3 : ℝ) : ℂ) = d) : (c : ℂ) ^ 3 = d := by
  rw [← hc, Complex.ofReal_pow]

/-- The field generated by all cube roots of `d` is generated by one of them and `ω`. -/
theorem cube_field {x d : ℂ} (hx : x ^ 3 = d) (hd : d ≠ 0) :
    adjoin ℚ {z : ℂ | z ^ 3 = d} = adjoin ℚ {x, ω} := by
  have x0 : x ≠ 0 := by
    rintro rfl
    exact hd (by rw [← hx]; norm_num)
  have mx : x ∈ adjoin ℚ {x, ω} := subset_adjoin ℚ _ (by simp)
  have mω : ω ∈ adjoin ℚ {x, ω} := subset_adjoin ℚ _ (by simp)
  have nx : x ∈ adjoin ℚ {z : ℂ | z ^ 3 = d} := subset_adjoin ℚ _ hx
  have ny : ω * x ∈ adjoin ℚ {z : ℂ | z ^ 3 = d} :=
    subset_adjoin ℚ _ (show (ω * x) ^ 3 = d by rw [mul_pow, ω_cube, one_mul, hx])
  apply le_antisymm <;> rw [adjoin_le_iff]
  · intro z hz
    have hz : z ^ 3 = d := hz
    by_cases h : z = x
    · exact h ▸ mx
    · have : z = z / x * x := (div_mul_cancel₀ _ x0).symm
      rw [this]
      rcases (omega_iff _).1 (quotient (hz.trans hx.symm) x0 h) with e | e <;> rw [e]
      exacts [mul_mem mω mx, mul_mem (pow_mem mω 2) mx]
  · rintro z (rfl | rfl)
    · exact nx
    · simpa [x0] using div_mem ny nx

theorem cube_split (q : ℚ) {d : ℂ} (h : (q : ℂ) = d) :
    IsSplittingField ℚ (adjoin ℚ {z : ℂ | z ^ 3 = d}) (X ^ 3 - C q : ℚ[X]) := by
  subst h
  rw [inside]
  congr 1
  ext z
  rw [mem_rootSet_of_ne (X_pow_sub_C_ne_zero three_pos q)]
  simp [sub_eq_zero]

theorem finite_of_splitting {F : IntermediateField ℚ ℂ} {f : ℚ[X]} (h : IsSplittingField ℚ F f) :
    FiniteDimensional ℚ F :=
  IsSplittingField.finiteDimensional F f

/-- The field of a square root of `a` and one of `b` is a splitting field of `(X² - a)(X² - b)`. -/
theorem squares_split {x y : ℂ} {a b : ℚ} (hx : x ^ 2 = a) (hy : y ^ 2 = b) :
    IsSplittingField ℚ (adjoin ℚ {x, y}) ((X ^ 2 - C a) * (X ^ 2 - C b) : ℚ[X]) := by
  have roots (z : ℂ) : z ∈ ((X ^ 2 - C a) * (X ^ 2 - C b) : ℚ[X]).rootSet ℂ ↔
      z ^ 2 = x ^ 2 ∨ z ^ 2 = y ^ 2 := by
    rw [mem_rootSet_of_ne (mul_ne_zero (X_pow_sub_C_ne_zero two_pos a)
      (X_pow_sub_C_ne_zero two_pos b)), map_mul, mul_eq_zero, hx, hy]
    simp [sub_eq_zero]
  have mx : x ∈ adjoin ℚ {x, y} := subset_adjoin ℚ _ (by simp)
  have my : y ∈ adjoin ℚ {x, y} := subset_adjoin ℚ _ (by simp)
  rw [inside]
  refine le_antisymm (adjoin_le_iff.2 fun z hz => ?_) (adjoin_le_iff.2 ?_)
  · rcases (roots z).1 hz with h | h <;> rcases sq_eq_sq_iff_eq_or_eq_neg.1 h with rfl | rfl
    exacts [mx, neg_mem mx, my, neg_mem my]
  · rintro z (rfl | rfl)
    exacts [subset_adjoin ℚ _ ((roots _).2 (.inl rfl)), subset_adjoin ℚ _ ((roots _).2 (.inr rfl))]

/-- If all numbers in `S` are real and `w` is a root of a quadratic polynomial over `ℚ` and not
real, then `w` gives one more step of degree 2. -/
theorem double {S : Set ℂ} (hS : ∀ s ∈ S, IsReal s) {w : ℂ} (hw : ¬ IsReal w) (b c : ℚ)
    (h : w ^ 2 + b * w + c = 0) :
    finrank ℚ (adjoin ℚ (insert w S)) = 2 * finrank ℚ (adjoin ℚ S) := by
  let M := adjoin ℚ S
  have hm : (X ^ 2 + C (b : M) * X + C (c : M) : M[X]).Monic := by monicity!
  have hd : (X ^ 2 + C (b : M) * X + C (c : M) : M[X]).natDegree = 2 := by compute_degree!
  have h0 : aeval w (X ^ 2 + C (b : M) * X + C (c : M) : M[X]) = 0 := by simpa using h
  have int : IsIntegral M w := ⟨_, hm, h0⟩
  have two : finrank M M⟮w⟯ = 2 := by
    rw [adjoin.finrank int]
    have le := natDegree_le_of_dvd (minpoly.dvd M w h0) hm.ne_zero
    have pos := minpoly.natDegree_pos int
    have ne : (minpoly M w).natDegree ≠ 1 := fun h1 => by
      obtain ⟨y, hy⟩ := minpoly.natDegree_eq_one_iff.1 h1
      exact hw (hy ▸ real_of_mem hS y.2)
    omega
  have e : M⟮w⟯.restrictScalars ℚ = adjoin ℚ (insert w S) := by
    rw [adjoin_adjoin_left, Set.union_singleton]
  have t := finrank_mul_finrank ℚ M M⟮w⟯
  rw [two] at t
  rw [← e]
  exact t.symm.trans (mul_comm _ _)

/-- A field of degree 2 and one of degree 3 generate one of degree 6. -/
theorem six {x y : ℂ} (hx : finrank ℚ ℚ⟮x⟯ = 2) (hy : finrank ℚ ℚ⟮y⟯ = 3) :
    finrank ℚ (adjoin ℚ {x, y}) = 6 := by
  have h : ℚ⟮x⟯.LinearDisjoint ℚ⟮y⟯ := .of_finrank_coprime (by rw [hx, hy]; norm_num)
  rw [Set.insert_eq, adjoin_union, h.finrank_sup, hx, hy]

/-- The images of the generator are the roots of the minimal polynomial. -/
theorem go {a : ℂ} (ha : IsIntegral ℚ a) (z : ℂ) :
    (∃ τ : ℚ⟮a⟯ →+* ℂ, τ ⟨a, mem_adjoin_simple_self ℚ a⟩ = z) ↔ aeval z (minpoly ℚ a) = 0 := by
  constructor
  · rintro ⟨τ, rfl⟩
    have h := OneRoot.image_root (σ := algebraMap ℚ ℂ) ha.isAlgebraic ⟨τ, fun c => by simp⟩
    rwa [eval_map_algebraMap] at h
  · intro h
    obtain ⟨ρ, hρ⟩ := Normal.send ha h
    exact ⟨ρ.toRingHom, hρ⟩

/-- The image of `ℚ(a)` is generated by the image of `a`. -/
theorem image {a : ℂ} (τ : ℚ⟮a⟯ →+* ℂ) :
    τ.fieldRange = ℚ⟮τ ⟨a, mem_adjoin_simple_self ℚ a⟩⟯.toSubfield := by
  have top : adjoin ℚ {(⟨a, mem_adjoin_simple_self ℚ a⟩ : ℚ⟮a⟯)} = ⊤ :=
    SharedCount.adjoin_top _ (by simp)
  have h : (RingHom.toRatAlgHom τ).fieldRange =
      ℚ⟮τ ⟨a, mem_adjoin_simple_self ℚ a⟩⟯ := by
    rw [AlgHom.fieldRange_eq_map, ← top, adjoin_map, Set.image_singleton]
    rfl
  exact congrArg IntermediateField.toSubfield h

/-! ### How many places? -/

/-- The subfields of `ℂ` that are images of an embedding of the field `F`. -/
def Places (F : IntermediateField ℚ ℂ) : Set (Subfield ℂ) := {E | ∃ τ : F →+* ℂ, τ.fieldRange = E}

/-- A splitting field has one place, itself. -/
theorem places_splitting {F : IntermediateField ℚ ℂ} {f : ℚ[X]} (h : IsSplittingField ℚ F f) :
    Places F = {F.toSubfield} := by
  have e : F.val.toRingHom.fieldRange = F.toSubfield := by
    ext x
    exact ⟨by rintro ⟨y, rfl⟩; exact y.2, fun hx => ⟨⟨x, hx⟩, rfl⟩⟩
  ext E
  constructor
  · rintro ⟨τ, rfl⟩
    exact (Normal.step2 h τ F.val.toRingHom fun x => by simp).trans e
  · rintro rfl
    exact ⟨_, e⟩

theorem card_cubes {d : ℂ} (hd : d ≠ 0) : {z : ℂ | z ^ 3 = d}.ncard = 3 := by
  classical
  have hs : {z : ℂ | z ^ 3 = d} = ((nthRoots 3 d).toFinset : Set ℂ) := by
    ext z
    simp [mem_nthRoots]
  rw [hs, Set.ncard_coe_finset, Multiset.toFinset_card_of_nodup (ω_primitive.nthRoots_nodup hd),
    ω_primitive.card_nthRoots, ite_eq_left (IsAlgClosed.exists_pow_nat_eq d three_pos)]

/-- Of the cube roots of a real number only one is real. -/
theorem real_cube {c : ℝ} {z : ℂ} (h : z ^ 3 = (c : ℂ) ^ 3) (hz : IsReal z) : z = c := by
  obtain ⟨r, rfl⟩ := hz
  have : r ^ 3 = c ^ 3 := by exact_mod_cast h
  rw [(Odd.strictMono_pow (by decide : Odd 3)).injective this]

theorem real_field {z : ℂ} (hz : IsReal z) : ∀ x ∈ ℚ⟮z⟯, IsReal x := fun _ hx =>
  real_of_mem (S := {z}) (by rintro s rfl; exact hz) hx

theorem minpoly_cube {p : ℕ} (hp : p.Prime) {x : ℂ} (hx : x ^ 3 = p) :
    IsIntegral ℚ x ∧ minpoly ℚ x = X ^ 3 - C (p : ℚ) := by
  have h0 : aeval x (X ^ 3 - C (p : ℚ) : ℚ[X]) = 0 := by simp [hx]
  have hm : (X ^ 3 - C (p : ℚ) : ℚ[X]).Monic := monic_X_pow_sub_C _ three_ne_zero
  exact ⟨⟨_, hm, h0⟩, (minpoly.eq_of_irreducible_of_monic
    (W7Extensions.FalseFinite.irreducible_X_pow_sub hp three_ne_zero) h0 hm).symm⟩

/-- Drill `dev.fld.embeddings.normal.all-or-none/places-in-the-complex-numbers`, for the real `c` with
`c³ = 5`; there is such a number. The numbers of images are `1, 3, 1, 1`. Then the explanation: where
the generators can go; `-i` generates the same field as `i`, and `ω²` the same as `ω`; there are three
cube roots of `5`, only the field of `c` consists of real numbers, and two different cube roots
generate different fields, since a field with both contains `ω`, of degree `2`, while each of the
fields has the degree `3`; and all square roots of `2` and `3` generate the same field as `√2` and
`√3`. -/
theorem places_in_the_complex_numbers :
    (∀ c : ℝ, c ^ 3 = 5 →
      ((Places ℚ⟮I⟯).ncard = 1 ∧ (Places ℚ⟮(c : ℂ)⟯).ncard = 3 ∧
        (Places (adjoin ℚ {s2, s3})).ncard = 1 ∧ (Places ℚ⟮ω⟯).ncard = 1) ∧
      (∀ z : ℂ, (∃ τ : ℚ⟮(c : ℂ)⟯ →+* ℂ, τ ⟨c, mem_adjoin_simple_self ℚ _⟩ = z) ↔ z ^ 3 = 5) ∧
      ∀ z : ℂ, z ^ 3 = 5 → ((∀ x ∈ ℚ⟮z⟯, IsReal x) ↔ z = c)) ∧
    (∃ c : ℝ, c ^ 3 = 5) ∧
    ((∀ z : ℂ, (∃ τ : ℚ⟮I⟯ →+* ℂ, τ ⟨I, mem_adjoin_simple_self ℚ I⟩ = z) ↔ z = I ∨ z = -I) ∧
      ℚ⟮-I⟯ = ℚ⟮I⟯) ∧
    ({z : ℂ | z ^ 3 = 5}.ncard = 3 ∧
      (∀ a b : ℂ, a ^ 3 = 5 → b ^ 3 = 5 → a ≠ b → ℚ⟮a⟯ ≠ ℚ⟮b⟯ ∧
        ∀ F : IntermediateField ℚ ℂ, a ∈ F → b ∈ F → ω ∈ F) ∧
      (∀ a : ℂ, a ^ 3 = 5 → finrank ℚ ℚ⟮a⟯ = 3) ∧ finrank ℚ ℚ⟮ω⟯ = 2 ∧ ¬ 2 ∣ 3) ∧
    (∀ x y : ℂ, x ^ 2 = 2 → y ^ 2 = 3 → adjoin ℚ {x, y} = adjoin ℚ {s2, s3}) ∧
    (∀ z : ℂ, (∃ τ : ℚ⟮ω⟯ →+* ℂ, τ ⟨ω, mem_adjoin_simple_self ℚ ω⟩ = z) ↔ z = ω ∨ z = ω ^ 2) ∧
    ℚ⟮ω ^ 2⟯ = ℚ⟮ω⟯ := by
  have p5 : Nat.Prime 5 := by norm_num
  have cast {z : ℂ} (h : z ^ 3 = 5) : z ^ 3 = (5 : ℕ) := by simpa using h
  have five : (5 : ℂ) ≠ 0 := by norm_num
  have mI := mem_adjoin_simple_self ℚ I
  have mω := mem_adjoin_simple_self ℚ ω
  have goI (z : ℂ) : (∃ τ : ℚ⟮I⟯ →+* ℂ, τ ⟨I, mI⟩ = z) ↔ z = I ∨ z = -I := by
    rw [go NoPreferredRoot.minpoly_I.1, NoPreferredRoot.minpoly_I.2, ← sq_eq_sq_iff_eq_or_eq_neg,
      Complex.I_sq, eq_neg_iff_add_eq_zero]
    simp
  have goω (z : ℂ) : (∃ τ : ℚ⟮ω⟯ →+* ℂ, τ ⟨ω, mω⟩ = z) ↔ z = ω ∨ z = ω ^ 2 := by
    rw [go (omega_degree ω_eq).1, (omega_degree ω_eq).2.1, ← omega_iff]
    simp
  have goc {c : ℂ} (hc : c ^ 3 = 5) (z : ℂ) :
      (∃ τ : ℚ⟮c⟯ →+* ℂ, τ ⟨c, mem_adjoin_simple_self ℚ _⟩ = z) ↔ z ^ 3 = 5 := by
    rw [go (minpoly_cube p5 (cast hc)).1, (minpoly_cube p5 (cast hc)).2]
    simp [sub_eq_zero]
  have eI : ℚ⟮-I⟯ = ℚ⟮I⟯ := le_antisymm (adjoin_simple_le_iff.2 (neg_mem mI))
    (adjoin_simple_le_iff.2 (by simpa using neg_mem (mem_adjoin_simple_self ℚ (-I))))
  have eω : ℚ⟮ω ^ 2⟯ = ℚ⟮ω⟯ := le_antisymm (adjoin_simple_le_iff.2 (pow_mem mω 2))
    (adjoin_simple_le_iff.2 (by
      have := pow_mem (mem_adjoin_simple_self ℚ (ω ^ 2)) 2
      rwa [show (ω ^ 2) ^ 2 = ω by linear_combination ω * ω_cube] at this))
  have differ (a b : ℂ) (ha : a ^ 3 = 5) (hb : b ^ 3 = 5) (h : a ≠ b) : ℚ⟮a⟯ ≠ ℚ⟮b⟯ := fun e =>
    one_cube_root p5 (cast hb) (cast ha) h (e ▸ mem_adjoin_simple_self ℚ a)
  have squares (x y : ℂ) (hx : x ^ 2 = 2) (hy : y ^ 2 = 3) :
      adjoin ℚ {x, y} = adjoin ℚ {s2, s3} := by
    have h1 := (inside _).1 (squares_split (x := x) (y := y) (a := 2) (b := 3)
      (by simpa using hx) (by simpa using hy))
    have h2 := (inside _).1 (squares_split (x := s2) (y := s3) (a := 2) (b := 3)
      (by simpa using s2_sq) (by simpa using s3_sq))
    exact h1.symm.trans h2
  -- a field of one generator, all of whose images generate the same field
  have single {a : ℂ} (h : ∀ τ : ℚ⟮a⟯ →+* ℂ, ℚ⟮τ ⟨a, mem_adjoin_simple_self ℚ a⟩⟯ = ℚ⟮a⟯) :
      (Places ℚ⟮a⟯).ncard = 1 := by
    refine Set.ncard_eq_one.2 ⟨ℚ⟮a⟯.toSubfield, Set.ext fun E => ⟨?_, ?_⟩⟩
    · rintro ⟨τ, rfl⟩
      rw [image, h τ]
      rfl
    · rintro rfl
      exact ⟨ℚ⟮a⟯.val.toRingHom, by rw [image]; rfl⟩
  refine ⟨fun c hc => ?_, ?_, ⟨goI, eI⟩, ⟨card_cubes five, fun a b ha hb h =>
    ⟨differ a b ha hb h, fun F mF mF' => ?_⟩, fun a ha => cube_degree p5 (cast ha), ω_degree,
    by norm_num⟩, squares, goω, eω⟩
  · have hc' : (c : ℂ) ^ 3 = 5 := by exact_mod_cast hc
    refine ⟨⟨single fun τ => ?_, ?_, ?_, single fun τ => ?_⟩, goc hc', fun z hz => ⟨fun h => ?_, ?_⟩⟩
    · rcases (goI _).1 ⟨τ, rfl⟩ with h | h <;> rw [h]
      exact eI
    · have e : Places ℚ⟮(c : ℂ)⟯ = (fun b : ℂ => ℚ⟮b⟯.toSubfield) '' {z : ℂ | z ^ 3 = 5} := by
        ext E
        constructor
        · rintro ⟨τ, rfl⟩
          exact ⟨_, (goc hc' _).1 ⟨τ, rfl⟩, (image τ).symm⟩
        · rintro ⟨b, hb, rfl⟩
          obtain ⟨τ, hτ⟩ := (goc hc' b).2 hb
          exact ⟨τ, by rw [image, hτ]⟩
      rw [e, Set.InjOn.ncard_image, card_cubes five]
      intro a ha b hb h
      by_contra hn
      exact differ a b ha hb hn (toSubfield_injective h)
    · rw [places_splitting (squares_split (a := 2) (b := 3) (by simpa using s2_sq)
        (by simpa using s3_sq)), Set.ncard_singleton]
    · rcases (goω _).1 ⟨τ, rfl⟩ with h | h <;> rw [h]
      exact eω
    · exact real_cube (hz.trans hc'.symm) (h z (mem_adjoin_simple_self ℚ z))
    · rintro rfl
      exact real_field ⟨c, rfl⟩
  · refine ⟨(5 : ℝ) ^ (1 / 3 : ℝ), ?_⟩
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
    norm_num
  · have b0 : b ≠ 0 := by
      rintro rfl
      norm_num at hb
    have m := div_mem mF mF'
    rcases (omega_iff _).1 (quotient (ha.trans hb.symm) b0 h) with e | e <;> rw [e] at m
    · exact m
    · have := pow_mem m 2
      rwa [show (ω ^ 2) ^ 2 = ω by linear_combination ω * ω_cube] at this

/-- Drill `dev.fld.embeddings.normal.all-or-none/two-places-that-meet`, for the positive real `c` with
`c⁴ = 2`; there is such a number. Some number that is not rational lies in both fields. Then the
question and the explanation: only the first field consists of real numbers, so they are different;
`c² = √2` and `(ic)² = -√2`, so `√2` lies in both; the common numbers form a field `E` whose degree
divides `4`; it is not `4`, it is `2`, and `E = ℚ(√2)`. -/
theorem two_places_that_meet :
    (∀ c : ℝ, 0 < c → c ^ 4 = 2 →
      (∃ z : ℂ, z ∈ ℚ⟮(c : ℂ)⟯ ∧ z ∈ ℚ⟮I * (c : ℂ)⟯ ∧ ¬ ∃ q : ℚ, (q : ℂ) = z) ∧
      ((∀ x ∈ ℚ⟮(c : ℂ)⟯, IsReal x) ∧ (¬ ∀ x ∈ ℚ⟮I * (c : ℂ)⟯, IsReal x) ∧
        ℚ⟮(c : ℂ)⟯ ≠ ℚ⟮I * (c : ℂ)⟯) ∧
      ((c : ℂ) ^ 2 = s2 ∧ (I * c) ^ 2 = -s2 ∧ s2 ∈ ℚ⟮(c : ℂ)⟯ ∧ s2 ∈ ℚ⟮I * (c : ℂ)⟯) ∧
      (finrank ℚ ℚ⟮(c : ℂ)⟯ = 4 ∧ finrank ℚ ℚ⟮I * (c : ℂ)⟯ = 4) ∧
      ∃ E : IntermediateField ℚ ℂ, (∀ z, z ∈ E ↔ z ∈ ℚ⟮(c : ℂ)⟯ ∧ z ∈ ℚ⟮I * (c : ℂ)⟯) ∧
        finrank ℚ E ∣ 4 ∧ finrank ℚ E ≠ 4 ∧ finrank ℚ E = 2 ∧ E = ℚ⟮s2⟯) ∧
    (∃ c : ℝ, 0 < c ∧ c ^ 4 = 2) ∧ ¬ ∃ q : ℚ, (q : ℂ) = s2 := by
  have irr : ¬ ∃ q : ℚ, (q : ℂ) = s2 := fun ⟨q, hq⟩ =>
    W7Extensions.Quadratic.not_mem FalseExtend.ns2 (s := s2) (by rw [s2_sq, map_ofNat])
      ⟨q, by simpa using hq⟩
  refine ⟨fun c h0 hc => ?_, ⟨(2 : ℝ) ^ (1 / 4 : ℝ), by positivity, ?_⟩, irr⟩
  · have hc' : (c : ℂ) ^ 4 = 2 := by exact_mod_cast hc
    have hi : (I * c) ^ 4 = 2 := by rw [mul_pow, Complex.I_pow_four, one_mul, hc']
    have c2 : (c : ℂ) ^ 2 = s2 := by
      have : c ^ 2 = √2 := by
        rw [eq_comm, Real.sqrt_eq_iff_mul_self_eq_of_pos (by positivity)]
        linear_combination hc
      exact_mod_cast this
    have i2 : (I * c) ^ 2 = -s2 := by rw [mul_pow, Complex.I_sq, c2, neg_one_mul]
    have m1 : s2 ∈ ℚ⟮(c : ℂ)⟯ := c2 ▸ pow_mem (mem_adjoin_simple_self ℚ _) 2
    have m2 : s2 ∈ ℚ⟮I * (c : ℂ)⟯ := by
      have := neg_mem (pow_mem (mem_adjoin_simple_self ℚ (I * (c : ℂ))) 2)
      rwa [i2, neg_neg] at this
    have d1 : finrank ℚ ℚ⟮(c : ℂ)⟯ = 4 :=
      (W7Extensions.FalseFinite.finrank_root Nat.prime_two four_ne_zero (by simpa using hc')).2
    have d2 : finrank ℚ ℚ⟮I * (c : ℂ)⟯ = 4 :=
      (W7Extensions.FalseFinite.finrank_root Nat.prime_two four_ne_zero (by simpa using hi)).2
    have r1 := real_field ⟨c, rfl⟩
    have r2 : ¬ IsReal (I * c) := by
      rintro ⟨r, hr⟩
      have := congrArg Complex.im hr
      simp at this
      exact h0.ne this
    have mi := mem_adjoin_simple_self ℚ (I * (c : ℂ))
    have ne : ℚ⟮(c : ℂ)⟯ ≠ ℚ⟮I * (c : ℂ)⟯ := fun h => r2 (r1 _ (h ▸ mi))
    have : FiniteDimensional ℚ ℚ⟮(c : ℂ)⟯ := .of_finrank_pos (by omega)
    have : FiniteDimensional ℚ ℚ⟮I * (c : ℂ)⟯ := .of_finrank_pos (by omega)
    let E := ℚ⟮(c : ℂ)⟯ ⊓ ℚ⟮I * (c : ℂ)⟯
    have dvd : finrank ℚ E ∣ 4 := d1 ▸ finrank_dvd_of_le_right inf_le_left
    have ne4 : finrank ℚ E ≠ 4 := fun h =>
      ne ((eq_of_le_of_finrank_eq inf_le_left (h.trans d1.symm)).symm.trans
        (eq_of_le_of_finrank_eq inf_le_right (h.trans d2.symm)))
    have le : ℚ⟮s2⟯ ≤ E := adjoin_simple_le_iff.2 (mem_inf.2 ⟨m1, m2⟩)
    have two : 2 ∣ finrank ℚ E := deg2 ▸ finrank_dvd_of_le_right le
    have e2 : finrank ℚ E = 2 := by
      have := Nat.le_of_dvd four_pos dvd
      interval_cases h : finrank ℚ E <;> omega
    have : FiniteDimensional ℚ E := .of_finrank_pos (by omega)
    exact ⟨⟨s2, m1, m2, irr⟩, ⟨r1, fun h => r2 (h _ mi), ne⟩, ⟨c2, i2, m1, m2⟩, ⟨d1, d2⟩,
      E, fun z => mem_inf, dvd, ne4, e2, (eq_of_le_of_finrank_eq le (deg2.trans e2.symm)).symm⟩
  · rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
    norm_num

/-! ### Is it normal? -/

theorem sqrt_sq (n : ℕ) : ((√(n : ℝ) : ℝ) : ℂ) ^ 2 = n := by
  rw [← Complex.ofReal_pow, Real.sq_sqrt (Nat.cast_nonneg n), Complex.ofReal_natCast]

/-- Drill `dev.fld.embeddings.normal.all-or-none/which-are-normal`, for the real `c` with `c³ = 7` and the
real `f` with `f⁵ = 2`; there are such numbers. The first and the third field are normal over `ℚ` and
the others are not. Then the explanation: the first has the degree `2`; the third is a splitting
field of `(X² - 2)(X² - 5)`; the second and the fourth consist of real numbers, and the irreducible
polynomials `X³ - 7` and `X⁵ - 2` have roots that are not real; the last has the degree `3`, and a
field with two roots of `X³ - 7` contains `ω` or `ω²`, both of degree `2`. -/
theorem which_are_normal :
    (∀ c f : ℝ, c ^ 3 = 7 → f ^ 5 = 2 →
      (IsNormal ℚ ℚ⟮((√7 : ℝ) : ℂ)⟯ ∧ ¬ IsNormal ℚ ℚ⟮(c : ℂ)⟯ ∧
        IsNormal ℚ (adjoin ℚ {((√2 : ℝ) : ℂ), ((√5 : ℝ) : ℂ)}) ∧ ¬ IsNormal ℚ ℚ⟮(f : ℂ)⟯ ∧
        ¬ IsNormal ℚ ℚ⟮ω * c⟯) ∧
      (∀ x ∈ ℚ⟮(c : ℂ)⟯, IsReal x) ∧ (∀ x ∈ ℚ⟮(f : ℂ)⟯, IsReal x) ∧
      (ω * c) ^ 3 = 7 ∧ finrank ℚ ℚ⟮ω * c⟯ = 3) ∧
    ((∃ c : ℝ, 0 < c ∧ c ^ 3 = 7) ∧ ∃ f : ℝ, 0 < f ∧ f ^ 5 = 2) ∧
    finrank ℚ ℚ⟮((√7 : ℝ) : ℂ)⟯ = 2 ∧
    IsSplittingField ℚ (adjoin ℚ {((√2 : ℝ) : ℂ), ((√5 : ℝ) : ℂ)})
      ((X ^ 2 - C 2) * (X ^ 2 - C 5) : ℚ[X]) ∧
    (Irreducible (X ^ 3 - C 7 : ℚ[X]) ∧ Irreducible (X ^ 5 - C 2 : ℚ[X]) ∧
      (∃ z : ℂ, z ^ 3 = 7 ∧ ¬ IsReal z) ∧ ∃ z : ℂ, z ^ 5 = 2 ∧ ¬ IsReal z) ∧
    (∀ x y : ℂ, x ^ 3 = 7 → y ^ 3 = 7 → x ≠ y → x / y = ω ∨ x / y = ω ^ 2) ∧
    finrank ℚ ℚ⟮ω⟯ = 2 ∧ finrank ℚ ℚ⟮ω ^ 2⟯ = 2 := by
  have p7 : Nat.Prime 7 := by norm_num
  have d7 : finrank ℚ ℚ⟮((√7 : ℝ) : ℂ)⟯ = 2 :=
    square_degree (d := 7) (by norm_num) (by simpa using sqrt_sq 7)
  have sp : IsSplittingField ℚ (adjoin ℚ {((√2 : ℝ) : ℂ), ((√5 : ℝ) : ℂ)})
      ((X ^ 2 - C 2) * (X ^ 2 - C 5) : ℚ[X]) :=
    squares_split (by simpa using sqrt_sq 2) (by simpa using sqrt_sq 5)
  have r (n k : ℕ) (hn : n ≠ 0) (hk : 0 < k) : ∃ x : ℝ, 0 < x ∧ x ^ n = k := by
    have hk : (0 : ℝ) < k := by exact_mod_cast hk
    refine ⟨(k : ℝ) ^ (1 / n : ℝ), Real.rpow_pos_of_pos hk _, ?_⟩
    rw [← Real.rpow_natCast, ← Real.rpow_mul hk.le, one_div_mul_cancel (by exact_mod_cast hn),
      Real.rpow_one]
  have three {c : ℝ} (hc : c ^ 3 = 7) := real_not_normal (n := 3) p7 (by norm_num) (by decide)
    (x := c) (by simpa using hc)
  have fifth {f : ℝ} (hf : f ^ 5 = 2) := real_not_normal (n := 5) Nat.prime_two (by norm_num)
    (by decide) (x := f) (by simpa using hf)
  have ex3 : ∃ c : ℝ, 0 < c ∧ c ^ 3 = 7 := by simpa using r 3 7 (by norm_num) (by norm_num)
  have ex5 : ∃ f : ℝ, 0 < f ∧ f ^ 5 = 2 := by simpa using r 5 2 (by norm_num) (by norm_num)
  refine ⟨fun c f hc hf => ?_, ⟨ex3, ex5⟩, d7, sp, ⟨?_, ?_, ?_, ?_⟩, fun x y hx hy h => ?_,
    ω_degree, ?_⟩
  · have hωc : (ω * c) ^ 3 = 7 := by
      rw [mul_pow, ω_cube, one_mul]; exact_mod_cast hc
    have cast : (ω * c) ^ 3 = (7 : ℕ) := by simpa using hωc
    exact ⟨⟨Normal.degree_two d7, (three hc).1, Normal.of_splitting sp, (fifth hf).1,
      cube_not_normal p7 cast⟩, real_field ⟨c, rfl⟩, real_field ⟨f, rfl⟩, hωc,
      cube_degree p7 cast⟩
  · exact W7Extensions.FalseFinite.irreducible_X_pow_sub p7 three_ne_zero
  · exact W7Extensions.FalseFinite.irreducible_X_pow_sub Nat.prime_two (by norm_num)
  · obtain ⟨c, -, hc⟩ := ex3
    simpa using (three hc).2
  · obtain ⟨f, -, hf⟩ := ex5
    simpa using (fifth hf).2
  · refine (omega_iff _).1 (quotient (hx.trans hy.symm) ?_ h)
    rintro rfl
    norm_num at hy
  · exact (omega_degree ((omega_iff _).2 (.inr rfl))).2.2

/-- Drill `dev.fld.embeddings.normal.all-or-none/all-roots-without-a-polynomial`, for the field `L`
generated by all complex roots of `X⁵ - X - 1` and every `a` in `L`. The answer is yes. Then the
explanation: `L` is a splitting field of `X⁵ - X - 1`, it is normal, and every irreducible polynomial
over `ℚ` with one root in `L` splits over `L`; the minimal polynomial of `a` is one of these. -/
theorem all_roots_without_a_polynomial :
    ∀ L : IntermediateField ℚ ℂ, L = adjoin ℚ {z : ℂ | z ^ 5 - z - 1 = 0} →
      (∀ a ∈ L, ∀ b : ℂ, aeval b (minpoly ℚ a) = 0 → b ∈ L) ∧
      IsSplittingField ℚ L (X ^ 5 - X - 1 : ℚ[X]) ∧ IsNormal ℚ L ∧
      (∀ g : ℚ[X], Irreducible g → (∃ a : L, aeval a g = 0) →
        (g.map (algebraMap ℚ L)).Splits) ∧
      ∀ a ∈ L, Irreducible (minpoly ℚ a) ∧ aeval a (minpoly ℚ a) = 0 := by
  rintro L rfl
  have sp : IsSplittingField ℚ (adjoin ℚ {z : ℂ | z ^ 5 - z - 1 = 0})
      (X ^ 5 - X - 1 : ℚ[X]) := by
    rw [inside, rootSet_eq (ne_zero_of (n := 4) (by compute_degree!)) fun z => ?_]
    simp
  have hn := Normal.of_splitting sp
  have irr (a : ℂ) (ha : a ∈ adjoin ℚ {z : ℂ | z ^ 5 - z - 1 = 0}) :
      Irreducible (minpoly ℚ a) ∧ aeval a (minpoly ℚ a) = 0 := by
    have := hn.1
    have h : IsIntegral ℚ (⟨a, ha⟩ : adjoin ℚ {z : ℂ | z ^ 5 - z - 1 = 0}) :=
      Algebra.IsIntegral.isIntegral _
    exact ⟨minpoly.irreducible (h.map (IntermediateField.val _)), minpoly.aeval ℚ a⟩
  exact ⟨fun a ha b hb => all_in hn (irr a ha).1 ha (irr a ha).2 hb, sp, hn, hn.2, irr⟩

/-- Line 1 of the proof in `degree_three_fault`. -/
theorem line_one (K : Type u) (L : Type v) [Field K] [Field L] [Algebra K L] (d : finrank K L = 3)
    (a : L) (ha : a ∉ Set.range (algebraMap K L)) :
    (minpoly K a).natDegree = 3 ∧ K⟮a⟯ = ⊤ := by
  have : FiniteDimensional K L := .of_finrank_pos (by omega)
  have dvd : finrank K K⟮a⟯ ∣ 3 := d ▸ ⟨_, (finrank_mul_finrank K K⟮a⟯ L).symm⟩
  have h3 : finrank K K⟮a⟯ = 3 :=
    ((Nat.dvd_prime Nat.prime_three).1 dvd).resolve_left fun h =>
      ha (mem_bot.1 (finrank_adjoin_simple_eq_one_iff.1 h))
  exact ⟨(adjoin.finrank (Algebra.IsIntegral.isIntegral a)).symm.trans h3,
    eq_of_le_of_finrank_eq le_top (by rw [h3, finrank_top', d])⟩

/-- The degree of `h` in line 2. -/
theorem line_two (K : Type u) (L : Type v) [Field K] [Field L] [Algebra K L] (a : L)
    (d : (minpoly K a).natDegree = 3) (h : L[X])
    (e : (minpoly K a).map (algebraMap K L) = (X - C a) * h) : h.natDegree = 2 := by
  have h0 : h ≠ 0 := by
    rintro rfl
    rw [mul_zero, Polynomial.map_eq_zero] at e
    simp [e] at d
  have := congrArg natDegree e
  rw [natDegree_map, d, natDegree_mul (X_sub_C_ne_zero a) h0, natDegree_X_sub_C] at this
  omega

/-- Drill `dev.fld.embeddings.normal.all-or-none/degree-three-fault`. For every extension of degree `3` the
lines 1 and 2 are true, and line 4 follows if `h` splits over `L`. Line 3 does not follow: extensions
of degree `2` are normal, but for the real `c` with `c³ = 2` and `L = ℚ(c)`, of degree `3`, and for
each `a` in `L` that is not rational, no root of `h` is real, so `h` does not split over `L`, a field
of real numbers; and `L/ℚ` is not normal. Then the rest of the explanation: `h` splits in an extension
of `L` of degree at most `2`, and an extension of `L` with one root of `h` contains both. -/
theorem degree_three_fault :
    (∀ (K : Type u) (L : Type v) [Field K] [Field L] [Algebra K L], finrank K L = 3 →
      ∀ a : L, a ∉ Set.range (algebraMap K L) →
      ((minpoly K a).natDegree = 3 ∧ K⟮a⟯ = ⊤) ∧
      (∃ h : L[X], (minpoly K a).map (algebraMap K L) = (X - C a) * h) ∧
      ∀ h : L[X], (minpoly K a).map (algebraMap K L) = (X - C a) * h → h.natDegree = 2 ∧
        (h.Splits → IsSplittingField K L (minpoly K a) ∧ IsNormal K L) ∧
        (∃ (E : Type v) (_ : Field E) (_ : Algebra L E), FiniteDimensional L E ∧
          finrank L E ≤ 2 ∧ (h.map (algebraMap L E)).Splits) ∧
        ∀ (E : Type w) [Field E] [Algebra L E], (∃ x : E, aeval x h = 0) →
          (h.map (algebraMap L E)).Splits) ∧
    (∀ (K : Type u) (L : Type v) [Field K] [Field L] [Algebra K L], finrank K L = 2 →
      IsNormal K L) ∧
    ∃ c : ℝ, c ^ 3 = 2 ∧ finrank ℚ ℚ⟮(c : ℂ)⟯ = 3 ∧ (∀ x ∈ ℚ⟮(c : ℂ)⟯, IsReal x) ∧
      ¬ IsNormal ℚ ℚ⟮(c : ℂ)⟯ ∧
      ∀ a : ℚ⟮(c : ℂ)⟯, a ∉ Set.range (algebraMap ℚ ℚ⟮(c : ℂ)⟯) → ∀ h : ℚ⟮(c : ℂ)⟯[X],
        (minpoly ℚ a).map (algebraMap ℚ ℚ⟮(c : ℂ)⟯) = (X - C a) * h →
        ¬ h.Splits ∧ ∀ z : ℂ, aeval z h = 0 → ¬ IsReal z := by
  refine ⟨fun K L _ _ _ d a ha => ?_, fun K L _ _ _ d => Normal.degree_two d, ?_⟩
  · obtain ⟨d3, top⟩ := line_one K L d a ha
    refine ⟨⟨d3, top⟩, ?_, fun h e => ?_⟩
    · exact dvd_iff_isRoot.2 (by rw [IsRoot, eval_map_algebraMap, minpoly.aeval])
    · have d2 := line_two K L a d3 h e
      refine ⟨d2, fun hs => ?_, ?_, fun E _ _ ⟨x, hx⟩ => ?_⟩
      · have sp : IsSplittingField K L (minpoly K a) := by
          refine isSplittingField_iff_intermediateField.2 ⟨e ▸ (Splits.X_sub_C a).mul hs, ?_⟩
          rw [eq_top_iff, ← top]
          refine adjoin_simple_le_iff.2 (subset_adjoin K _ (mem_rootSet.2 ⟨?_, minpoly.aeval K a⟩))
          intro h0
          simp [h0] at d3
        exact ⟨sp, Normal.of_splitting sp⟩
      · have sp := IsSplittingField.splittingField h
        obtain ⟨fin, dvd⟩ := Factorial.degree_dvd (by omega)
          (isSplittingField_iff_intermediateField.1 sp)
        rw [d2] at dvd
        exact ⟨h.SplittingField, inferInstance, inferInstance, fin, Nat.le_of_dvd two_pos dvd,
          SplittingField.splits h⟩
      · exact Splits.of_natDegree_eq_two ((natDegree_map _).trans d2)
          (by rwa [eval_map_algebraMap])
  · have hc : (cbrt : ℂ) ^ 3 = 2 := by exact_mod_cast cbrt_cube
    have hc' : (cbrt : ℂ) ^ 3 = (2 : ℕ) := by simpa using hc
    have d := cube_degree Nat.prime_two hc'
    have real := real_field ⟨cbrt, rfl⟩
    refine ⟨cbrt, cbrt_cube, d, real, cube_not_normal Nat.prime_two hc', fun a ha h e => ?_⟩
    let F := ℚ⟮(cbrt : ℂ)⟯
    have : FiniteDimensional ℚ F := .of_finrank_pos (d ▸ three_pos)
    obtain ⟨d3, top⟩ := line_one ℚ F d a ha
    -- a real root of `h` would be `a` itself, but `a` is a simple root of its minimal polynomial
    have nr (z : ℂ) (hz : aeval z h = 0) : ¬ IsReal z := by
      intro rz
      have hz' : aeval z (minpoly ℚ a) = 0 := by
        rw [← aeval_map_algebraMap F, e, map_mul, hz, mul_zero]
      obtain ⟨ρ, hρ⟩ := Normal.send (Algebra.IsIntegral.isIntegral a) hz'
      have mem (x : F) : x ∈ ℚ⟮a⟯ := top ▸ mem_top
      let τ : F →ₐ[ℚ] ℂ := ρ.comp ((AlgHom.id ℚ F).codRestrict ℚ⟮a⟯.toSubalgebra mem)
      have ta : τ a = z := hρ
      have range : τ.fieldRange = ℚ⟮z⟯ := by
        rw [AlgHom.fieldRange_eq_map, ← top, adjoin_map, Set.image_singleton, ta]
      let g : F := ⟨cbrt, mem_adjoin_simple_self ℚ _⟩
      have g3 : g ^ 3 = 2 := Subtype.ext hc
      have tg : τ g = F.val g := by
        refine real_cube ?_ (real_field rz _ (range ▸ ⟨g, rfl⟩))
        rw [← map_pow, g3, map_ofNat, hc]
      have same : τ = F.val := algHom_ext_of_eq_adjoin ℚ (s := {(cbrt : ℂ)}) rfl fun x hx => by
        obtain rfl : x = cbrt := hx
        exact tg
      have az : (a : ℂ) = z := by
        rw [← ta, same]
        rfl
      have h0 : aeval a h = 0 := by
        apply (algebraMap F ℂ).injective
        rw [map_zero, ← aeval_algebraMap_apply]
        exact (congrArg (fun y => aeval y h) az).trans hz
      have h1 := (Algebra.IsSeparable.isSeparable ℚ a).aeval_derivative_ne_zero (minpoly.aeval ℚ a)
      apply h1
      rw [← aeval_map_algebraMap F, ← derivative_map, e, derivative_mul]
      simpa using h0
    refine ⟨fun hs => ?_, nr⟩
    have d2 := line_two ℚ F a d3 h e
    obtain ⟨x, hx⟩ := hs.exists_eval_eq_zero (by
      intro h0
      rw [natDegree_eq_zero_iff_degree_le_zero.2 h0.le] at d2
      norm_num at d2)
    refine nr x ?_ (real x x.2)
    have : aeval (algebraMap F ℂ x) h = 0 := by
      rw [aeval_algebraMap_apply, coe_aeval_eq_eval, hx, map_zero]
    exact this

/-- The set of the subfields with nine elements. -/
def Nine (Ω : Type u) [Field Ω] : Set (Subfield Ω) := {E | Nat.card E = 9}

/-- `X⁹ - X` has at most nine roots. -/
theorem nine_bound (Ω : Type u) [Field Ω] : {x : Ω | aeval x (X ^ 9 - X : ℤ[X]) = 0}.encard ≤ 9 := by
  classical
  have hd : (X ^ 9 - X : Polynomial Ω).natDegree = 9 := by compute_degree!
  have h0 : (X ^ 9 - X : Polynomial Ω) ≠ 0 := by
    intro h
    simp [h] at hd
  have hs : {x : Ω | aeval x (X ^ 9 - X : ℤ[X]) = 0} =
      ((X ^ 9 - X : Polynomial Ω).roots.toFinset : Set Ω) := by
    ext x
    simp [mem_roots h0]
  rw [hs, Set.encard_coe_eq_coe_finsetCard]
  exact_mod_cast (Multiset.toFinset_card_le _).trans ((card_roots' _).trans hd.le)

/-- The nonzero elements form a group with eight elements. -/
theorem nine_power (Ω : Type u) [Field Ω] (E : Subfield Ω) (hE : E ∈ Nine Ω) (a : Ω) (ha : a ∈ E)
    (h0 : a ≠ 0) : a ^ 8 = 1 := by
  have hE : Nat.card E = 9 := hE
  let b : E := ⟨a, ha⟩
  have b0 : b ≠ 0 := fun h => h0 (congrArg Subtype.val h)
  have hu : Nat.card Eˣ = 8 := by rw [Nat.card_units, hE]
  have h := pow_card_eq_one' (x := Units.mk0 b b0)
  rw [hu] at h
  exact congrArg (fun u : Eˣ => ((u : E) : Ω)) h

/-- A subfield with nine elements consists of all roots of `X⁹ - X`. -/
theorem nine_all (Ω : Type u) [Field Ω] (E : Subfield Ω) (hE : E ∈ Nine Ω) :
    (E : Set Ω) = {x | aeval x (X ^ 9 - X : ℤ[X]) = 0} := by
  have hE' : (E : Set Ω).ncard = 9 := hE
  refine Set.eq_of_subset_of_ncard_le (fun x hx => ?_) ?_
    (Set.finite_of_encard_le_coe (k := 9) (nine_bound Ω))
  · change aeval x (X ^ 9 - X : ℤ[X]) = 0
    rw [show aeval x (X ^ 9 - X : ℤ[X]) = x ^ 9 - x by simp]
    rcases eq_or_ne x 0 with rfl | h0
    · norm_num
    · linear_combination x * nine_power Ω E hE x hx h0
  · rw [hE']
    exact ENat.toNat_le_of_le_natCast (nine_bound Ω)

/-- So there is at most one. -/
theorem nine_few (Ω : Type u) [Field Ω] : (Nine Ω).encard = 0 ∨ (Nine Ω).encard = 1 := by
  have sub : (Nine Ω).Subsingleton := fun E hE E' hE' =>
    SetLike.coe_injective ((nine_all Ω E hE).trans (nine_all Ω E' hE').symm)
  rcases sub.eq_empty_or_singleton with h | ⟨E, h⟩
  · exact .inl (by rw [h, Set.encard_empty])
  · exact .inr (by rw [h, Set.encard_singleton])

/-- Drill `dev.fld.embeddings.normal.all-or-none/finite-fields-once`, for every field `Ω`. The number of
subfields with nine elements is `0` or `1`, so not `2` and not `9`, and both occur. Then the
explanation: for `a ≠ 0` in such a field `a⁸ = 1`, the field is the set of all roots of `X⁹ - X` in
`Ω`, and there are at most nine; `ℚ` has no finite subfield; and a field with nine elements has
exactly one subfield with nine elements. -/
theorem finite_fields_once :
    (∀ (Ω : Type u) [Field Ω], (Nine Ω).encard = 0 ∨ (Nine Ω).encard = 1) ∧
    (∀ n : ℕ∞, (∃ (Ω : Type) (_ : Field Ω), (Nine Ω).encard = n) ↔ n = 0 ∨ n = 1) ∧
    (∀ (Ω : Type u) [Field Ω], ∀ E ∈ Nine Ω, (∀ a ∈ E, a ≠ 0 → a ^ 8 = 1) ∧
      (E : Set Ω) = {x | aeval x (X ^ 9 - X : ℤ[X]) = 0}) ∧
    (∀ (Ω : Type u) [Field Ω], {x : Ω | aeval x (X ^ 9 - X : ℤ[X]) = 0}.encard ≤ 9) ∧
    (∀ E : Subfield ℚ, Infinite E) ∧ (Nine ℚ).encard = 0 ∧
    (∀ (Ω : Type u) [Field Ω], Nat.card Ω = 9 → (Nine Ω).encard = 1) ∧
    ∃ (Ω : Type) (_ : Field Ω), Nat.card Ω = 9 := by
  have none (E : Subfield ℚ) : Infinite E :=
    Infinite.of_injective (fun n : ℕ => (n : E)) Nat.cast_injective
  have zero : (Nine ℚ).encard = 0 := by
    rw [Set.encard_eq_zero, Set.eq_empty_iff_forall_notMem]
    intro E hE
    have := none E
    have hE : Nat.card E = 9 := hE
    rw [Nat.card_eq_zero_of_infinite] at hE
    omega
  have one (Ω : Type u) [Field Ω] (h : Nat.card Ω = 9) : (Nine Ω).encard = 1 :=
    (nine_few Ω).resolve_left fun h0 => by
      rw [Set.encard_eq_zero, Set.eq_empty_iff_forall_notMem] at h0
      exact h0 ⊤ ((Nat.card_congr Subfield.topEquiv.toEquiv).trans h)
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have c9 : Nat.card (GaloisField 3 2) = 9 := by rw [GaloisField.card 3 2 two_ne_zero]; norm_num
  refine ⟨fun Ω _ => nine_few Ω, fun n => ⟨?_, ?_⟩, fun Ω _ E hE =>
    ⟨nine_power Ω E hE, nine_all Ω E hE⟩, fun Ω _ => nine_bound Ω, none, zero, one,
    ⟨GaloisField 3 2, inferInstance, c9⟩⟩
  · rintro ⟨Ω, _, rfl⟩
    exact nine_few Ω
  · rintro (rfl | rfl)
    · exact ⟨ℚ, inferInstance, zero⟩
    · refine ⟨GaloisField 3 2, inferInstance, (nine_few _).resolve_left fun h0 => ?_⟩
      rw [Set.encard_eq_zero, Set.eq_empty_iff_forall_notMem] at h0
      exact h0 ⊤ ((Nat.card_congr Subfield.topEquiv.toEquiv).trans c9)

/-! ### The smallest normal field -/

section Closure

variable {S : Set ℂ} {N : Type u} [Field N] [Algebra ℚ N] [Algebra (adjoin ℚ S) N]
  [IsScalarTower ℚ (adjoin ℚ S) N]

/-- In a normal extension of `ℚ(S)` the irreducible polynomials with a root in `S` split. -/
theorem closure_splits (hN : IsNormal ℚ N) {g : ℚ[X]} (hg : Irreducible g) {s : ℂ} (hs : s ∈ S)
    (h : aeval s g = 0) : (g.map (algebraMap ℚ N)).Splits := by
  refine hN.2 g hg ⟨algebraMap (adjoin ℚ S) N ⟨s, subset_adjoin ℚ S hs⟩, ?_⟩
  have h0 : aeval (⟨s, subset_adjoin ℚ S hs⟩ : adjoin ℚ S) g = 0 := by
    apply (algebraMap (adjoin ℚ S) ℂ).injective
    rw [← aeval_algebraMap_apply, map_zero]
    exact h
  rw [aeval_algebraMap_apply, h0, map_zero]

/-- If the generators are roots of `f`, and `f` splits over the normal closure, this is a splitting
field of `f`. -/
theorem closure_splitting [FiniteDimensional ℚ (adjoin ℚ S)]
    (hN : NormalClosure.IsNormalClosure ℚ (adjoin ℚ S) N) {f : ℚ[X]} (hf : f ≠ 0)
    (hr : ∀ s ∈ S, aeval s f = 0) (hs : (f.map (algebraMap ℚ N)).Splits) :
    IsSplittingField ℚ N f := by
  refine isSplittingField_iff_intermediateField.2 ⟨hs, ?_⟩
  have gen := (NormalClosure.normal_closure.{0, 0, u, u} (K := ℚ) (L := adjoin ℚ S)).2.2 N hN
  rw [eq_top_iff, ← gen]
  refine iSup_le fun σ => ?_
  have top : adjoin ℚ ((Subtype.val : adjoin ℚ S → ℂ) ⁻¹' S) = ⊤ :=
    SharedCount.adjoin_top _ (Set.image_preimage_eq_of_subset fun s h =>
      ⟨⟨s, subset_adjoin ℚ S h⟩, rfl⟩)
  rw [AlgHom.fieldRange_eq_map, ← top, adjoin_map, adjoin_le_iff]
  rintro _ ⟨y, hy, rfl⟩
  refine subset_adjoin ℚ _ (mem_rootSet.2 ⟨hf, ?_⟩)
  have h0 : aeval y f = 0 := by
    apply (algebraMap (adjoin ℚ S) ℂ).injective
    rw [← aeval_algebraMap_apply, map_zero]
    exact hr _ hy
  rw [aeval_algHom_apply, h0, map_zero]

end Closure

theorem int_cube {p : ℕ} (hp : p.Prime) {x : ℂ} (hx : x ^ 3 = p) : IsIntegral ℚ x :=
  (minpoly_cube hp hx).1

/-- The degree of the field generated by all cube roots of a prime. -/
theorem cube_six {p : ℕ} (hp : p.Prime) {c : ℝ} (hc : (c : ℂ) ^ 3 = p) :
    finrank ℚ (adjoin ℚ {z : ℂ | z ^ 3 = p}) = 6 := by
  rw [cube_field hc (by exact_mod_cast hp.ne_zero), Set.pair_comm,
    double (S := {(c : ℂ)}) (by rintro s rfl; exact ⟨c, rfl⟩) (omega_not_real ω_eq) 1 1
      (by simpa using ω_eq), cube_degree hp hc]

/-- Drill `dev.fld.embeddings.normal.all-or-none/degrees-of-closures`, for the real `c` with `c³ = 5`; there
is such a number. Every normal closure over `ℚ` of the three fields has the degree `2`, `6` and `12`
over `ℚ`, and every finite extension of `ℚ` inside `ℂ` has a normal closure. Then the explanation:
`ℚ(√2)` is normal; the two other cube roots of `5` are not real, and the field of all cube roots of
`5` has the degree `2 · 3`; `√2` and `c` generate a field of real numbers of degree `6`; `ω` is not
real; and `√2`, `c`, `ω` generate the field of all square roots of `2` and cube roots of `5`, of
degree `2 · 6`. -/
theorem degrees_of_closures :
    (∀ c : ℝ, c ^ 3 = 5 → ∀ (N : Type u) [Field N] [Algebra ℚ N],
      (∀ [Algebra ℚ⟮s2⟯ N] [IsScalarTower ℚ ℚ⟮s2⟯ N], NormalClosure.IsNormalClosure ℚ ℚ⟮s2⟯ N →
        finrank ℚ N = 2) ∧
      (∀ [Algebra ℚ⟮(c : ℂ)⟯ N] [IsScalarTower ℚ ℚ⟮(c : ℂ)⟯ N], NormalClosure.IsNormalClosure ℚ ℚ⟮(c : ℂ)⟯ N →
        finrank ℚ N = 6) ∧
      ∀ [Algebra (adjoin ℚ {s2, (c : ℂ)}) N] [IsScalarTower ℚ (adjoin ℚ {s2, (c : ℂ)}) N],
        NormalClosure.IsNormalClosure ℚ (adjoin ℚ {s2, (c : ℂ)}) N → finrank ℚ N = 12) ∧
    (∃ c : ℝ, c ^ 3 = 5) ∧
    (∀ F : IntermediateField ℚ ℂ, FiniteDimensional ℚ F → ∃ (N : Type) (_ : Field N)
      (_ : Algebra ℚ N) (_ : Algebra F N) (_ : IsScalarTower ℚ F N), NormalClosure.IsNormalClosure ℚ F N) ∧
    IsNormal ℚ ℚ⟮s2⟯ ∧ ¬ IsReal ω ∧
    ∀ c : ℝ, c ^ 3 = 5 → (∀ z : ℂ, z ^ 3 = 5 → z ≠ c → ¬ IsReal z) ∧
      finrank ℚ ℚ⟮(c : ℂ)⟯ = 3 ∧ finrank ℚ (adjoin ℚ {z : ℂ | z ^ 3 = 5}) = 6 ∧
      finrank ℚ (adjoin ℚ {s2, (c : ℂ)}) = 6 ∧ (∀ x ∈ adjoin ℚ {s2, (c : ℂ)}, IsReal x) ∧
      adjoin ℚ {s2, (c : ℂ), ω} = adjoin ℚ {z : ℂ | z ^ 2 = 2 ∨ z ^ 3 = 5} ∧
      finrank ℚ (adjoin ℚ {s2, (c : ℂ), ω}) = 12 := by
  have p5 : Nat.Prime 5 := by norm_num
  have up {c : ℝ} (hc : c ^ 3 = 5) : (c : ℂ) ^ 3 = (5 : ℕ) := by exact_mod_cast hc
  have i2 : Irreducible (X ^ 2 - C 2 : ℚ[X]) :=
    W7Extensions.FalseFinite.irreducible_X_pow_sub Nat.prime_two two_ne_zero
  have i5 : Irreducible (X ^ 3 - C 5 : ℚ[X]) :=
    W7Extensions.FalseFinite.irreducible_X_pow_sub p5 three_ne_zero
  have r2 : aeval s2 (X ^ 2 - C 2 : ℚ[X]) = 0 := by
    rw [map_sub, map_pow, aeval_X, aeval_C, map_ofNat, s2_sq, sub_self]
  have r5 {c : ℝ} (hc : c ^ 3 = 5) : aeval (c : ℂ) (X ^ 3 - C 5 : ℚ[X]) = 0 := by
    rw [map_sub, map_pow, aeval_X, aeval_C, map_ofNat, up hc]
    norm_num
  have all6 {c : ℝ} (hc : c ^ 3 = 5) : finrank ℚ (adjoin ℚ {z : ℂ | z ^ 3 = 5}) = 6 := by
    simpa using cube_six p5 (up hc)
  have real {c : ℝ} : ∀ s ∈ ({s2, (c : ℂ)} : Set ℂ), IsReal s := by
    rintro s (rfl | rfl) <;> exact ⟨_, rfl⟩
  have pair {c : ℝ} (hc : c ^ 3 = 5) : finrank ℚ (adjoin ℚ {s2, (c : ℂ)}) = 6 :=
    six deg2 (cube_degree p5 (up hc))
  have twelve {c : ℝ} (hc : c ^ 3 = 5) : finrank ℚ (adjoin ℚ {s2, (c : ℂ), ω}) = 12 := by
    have e : ({s2, (c : ℂ), ω} : Set ℂ) = insert ω {s2, (c : ℂ)} := by
      ext z; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto
    rw [e, double real (omega_not_real ω_eq) 1 1 (by simpa using ω_eq), pair hc]
  have gen {c : ℝ} (hc : c ^ 3 = 5) :
      adjoin ℚ {s2, (c : ℂ), ω} = adjoin ℚ {z : ℂ | z ^ 2 = 2 ∨ z ^ 3 = 5} := by
    have e : {z : ℂ | z ^ 2 = 2} = {s2, -s2} := by
      ext z
      rw [Set.mem_ofPred_eq, ← s2_sq, sq_eq_sq_iff_eq_or_eq_neg]
      rfl
    have e' : adjoin ℚ ({s2, -s2} : Set ℂ) = ℚ⟮s2⟯ :=
      le_antisymm (adjoin_le_iff.2 (by
        rintro x (rfl | rfl)
        exacts [mem_adjoin_simple_self ℚ _, neg_mem (mem_adjoin_simple_self ℚ _)]))
        (adjoin_simple_le_iff.2 (subset_adjoin ℚ _ (by simp)))
    rw [Set.ofPred_or, adjoin_union, e, e',
      cube_field (x := (c : ℂ)) (by simpa using up hc) (by norm_num), ← adjoin_union,
      Set.singleton_union]
  have split {c : ℝ} (hc : c ^ 3 = 5) : IsSplittingField ℚ (adjoin ℚ {s2, (c : ℂ), ω})
      ((X ^ 2 - C 2) * (X ^ 3 - C 5) : ℚ[X]) := by
    rw [inside, gen hc]
    congr 1
    ext z
    rw [mem_rootSet_of_ne (mul_ne_zero i2.ne_zero i5.ne_zero), map_mul, mul_eq_zero]
    simp only [map_sub, map_pow, aeval_X, map_ofNat, sub_eq_zero]
    rfl
  have h2 := Normal.degree_two (K := ℚ) (L := ℚ⟮s2⟯) deg2
  refine ⟨fun c hc N _ _ => ⟨fun {_ _} hN => ?_, fun {_ _} hN => ?_, fun {_ _} hN => ?_⟩, ?_,
    fun F hF => ?_, h2, omega_not_real ω_eq, fun c hc => ⟨fun z hz hn h => hn ?_,
    cube_degree p5 (up hc), all6 hc, pair hc, fun x hx => real_of_mem real hx, gen hc, twelve hc⟩⟩
  · have fin : FiniteDimensional ℚ ℚ⟮s2⟯ := .of_finrank_pos (by rw [deg2]; norm_num)
    have sp := closure_splitting hN i2.ne_zero (by rintro s rfl; exact r2)
      (closure_splits (S := {s2}) hN.2.1 i2 rfl r2)
    have model : IsSplittingField ℚ ℚ⟮s2⟯ (X ^ 2 - C 2 : ℚ[X]) := by
      rw [show (C 2 : ℚ[X]) = 2 from map_ofNat C 2]
      exact NoPreferredRoot.split2
    rw [same_degree _ model N sp, deg2]
  · have fin : FiniteDimensional ℚ ℚ⟮(c : ℂ)⟯ := adjoin.finiteDimensional (int_cube p5 (up hc))
    have sp := closure_splitting hN i5.ne_zero (by rintro s rfl; exact r5 hc)
      (closure_splits (S := {(c : ℂ)}) hN.2.1 i5 rfl (r5 hc))
    rw [same_degree _ (cube_split 5 (d := 5) (by norm_num)) N sp, all6 hc]
  · have fin := fin_of {s2, (c : ℂ)} (by simp) (by
      rintro x (rfl | rfl)
      exacts [int_s2, int_cube p5 (up hc)])
    have sp := closure_splitting hN (mul_ne_zero i2.ne_zero i5.ne_zero) (by
      rintro s (rfl | rfl)
      · rw [map_mul, r2, zero_mul]
      · rw [map_mul, r5 hc, mul_zero]) (by
      rw [Polynomial.map_mul]
      exact (closure_splits (S := {s2, (c : ℂ)}) hN.2.1 i2 (by simp) r2).mul
        (closure_splits (S := {s2, (c : ℂ)}) hN.2.1 i5 (by simp) (r5 hc)))
    rw [same_degree _ (split hc) N sp, twelve hc]
  · refine ⟨(5 : ℝ) ^ (1 / 3 : ℝ), ?_⟩
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
    norm_num
  · exact NormalClosure.normal_closure.{0, 0, 0, 0}.1
  · exact real_cube (hz.trans (by simpa using (up hc).symm)) h

/-- Drill `dev.fld.embeddings.normal.all-or-none/what-lies-in-the-closure`, for the real `c` with `c³ = 2`;
there is such a number. The field `N` generated by all cube roots of `2` contains the first, the
second and the fourth number and not `i`. Then the explanation: `ω = (-1 + i√3)/2`, it is a quotient
of two cube roots of `2`, and `(1 + i√3)c = -2ω²c`; if `i` were in `N`, so would be `√3`, and `N` would
contain `ℚ(c, √3, i)`; this has the degree `12`, and `N` has the degree `6`. -/
theorem what_lies_in_the_closure :
    (∀ c : ℝ, c ^ 3 = 2 →
      (Complex.exp (2 * Real.pi * I / 3) ∈ adjoin ℚ {z : ℂ | z ^ 3 = 2} ∧
        I * s3 ∈ adjoin ℚ {z : ℂ | z ^ 3 = 2} ∧ I ∉ adjoin ℚ {z : ℂ | z ^ 3 = 2} ∧
        (1 + I * s3) * c ∈ adjoin ℚ {z : ℂ | z ^ 3 = 2}) ∧
      (1 + I * s3) * c = -2 * ω ^ 2 * c ∧
      (I ∈ adjoin ℚ {z : ℂ | z ^ 3 = 2} → s3 ∈ adjoin ℚ {z : ℂ | z ^ 3 = 2} ∧
        adjoin ℚ {(c : ℂ), s3, I} ≤ adjoin ℚ {z : ℂ | z ^ 3 = 2}) ∧
      finrank ℚ (adjoin ℚ {(c : ℂ), s3, I}) = 12) ∧
    (∃ c : ℝ, c ^ 3 = 2) ∧ ω = Complex.exp (2 * Real.pi * I / 3) ∧ ω = (-1 + I * s3) / 2 ∧
    (∃ x y : ℂ, x ^ 3 = 2 ∧ y ^ 3 = 2 ∧ ω = x / y) ∧
    finrank ℚ (adjoin ℚ {z : ℂ | z ^ 3 = 2}) = 6 := by
  have hb : (cbrt : ℂ) ^ 3 = 2 := by exact_mod_cast cbrt_cube
  have b0 : (cbrt : ℂ) ≠ 0 := by
    intro h
    rw [h] at hb
    norm_num at hb
  have hωb : (ω * cbrt) ^ 3 = 2 := by rw [mul_pow, ω_cube, one_mul, hb]
  have six' : finrank ℚ (adjoin ℚ {z : ℂ | z ^ 3 = 2}) = 6 := by
    simpa using cube_six Nat.prime_two (c := cbrt) (by simpa using hb)
  have quot : ω = ω * cbrt / cbrt := (mul_div_cancel_right₀ _ b0).symm
  have mω : ω ∈ adjoin ℚ {z : ℂ | z ^ 3 = 2} := by
    rw [quot]
    exact div_mem (subset_adjoin ℚ _ hωb) (subset_adjoin ℚ _ hb)
  have two : (2 : ℂ) ∈ adjoin ℚ {z : ℂ | z ^ 3 = 2} := by simp
  have e3 : I * s3 = 2 * ω + 1 := by rw [omega_value]; ring
  have m3 : I * s3 ∈ adjoin ℚ {z : ℂ | z ^ 3 = 2} := e3 ▸ add_mem (mul_mem two mω) (one_mem _)
  refine ⟨fun c hc => ?_, ⟨cbrt, cbrt_cube⟩, rfl, omega_value, ⟨_, _, hωb, hb, quot⟩, six'⟩
  have hc' : (c : ℂ) ^ 3 = 2 := by exact_mod_cast hc
  have mc : (c : ℂ) ∈ adjoin ℚ {z : ℂ | z ^ 3 = 2} := subset_adjoin ℚ _ hc'
  have twelve : finrank ℚ (adjoin ℚ {(c : ℂ), s3, I}) = 12 := by
    have e : ({(c : ℂ), s3, I} : Set ℂ) = insert I {s3, (c : ℂ)} := by
      ext z; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto
    rw [e, double (by rintro s (rfl | rfl) <;> exact ⟨_, rfl⟩) I_not_real 0 1 (by simp),
      six (square_degree (d := 3) (by norm_num) (by rw [s3_sq, map_ofNat]))
        (cube_degree Nat.prime_two (by simpa using hc'))]
  have sub (h : I ∈ adjoin ℚ {z : ℂ | z ^ 3 = 2}) : s3 ∈ adjoin ℚ {z : ℂ | z ^ 3 = 2} ∧
      adjoin ℚ {(c : ℂ), s3, I} ≤ adjoin ℚ {z : ℂ | z ^ 3 = 2} := by
    have hs : s3 ∈ adjoin ℚ {z : ℂ | z ^ 3 = 2} := by
      have : s3 = -(I * (I * s3)) := by linear_combination s3 * Complex.I_sq
      rw [this]
      exact neg_mem (mul_mem h m3)
    refine ⟨hs, adjoin_le_iff.2 ?_⟩
    rintro z (rfl | rfl | rfl)
    exacts [mc, hs, h]
  refine ⟨⟨mω, m3, fun h => ?_, mul_mem (add_mem (one_mem _) m3) mc⟩, ?_, sub, twelve⟩
  · have := finrank_dvd_of_le_right (sub h).2
    rw [twelve, six'] at this
    omega
  · rw [e3]
    linear_combination 2 * c * ω_eq

/-! ### Fields on the way -/

/-- If `M` is not larger than `K`, an extension normal over `M` is normal over `K`. -/
theorem normal_down {K : Type u} {M : Type v} {E : Type w} [Field K] [Field M] [Field E]
    [Algebra K M] [Algebra M E] [Algebra K E] [IsScalarTower K M E]
    (hb : Function.Bijective (algebraMap K M)) (h : IsNormal M E) : IsNormal K E := by
  have : Algebra.IsAlgebraic K M := ⟨fun x => by
    obtain ⟨y, rfl⟩ := hb.2 x
    exact isAlgebraic_algebraMap y⟩
  have := h.1
  refine ⟨Algebra.IsAlgebraic.trans K M E, fun g hg ⟨a, ha⟩ => ?_⟩
  have irr : Irreducible (g.map (algebraMap K M)) :=
    (MulEquiv.irreducible_iff (Polynomial.mapEquiv (RingEquiv.ofBijective _ hb))).2 hg
  have := h.2 _ irr ⟨a, by rwa [aeval_map_algebraMap]⟩
  rwa [Polynomial.map_map, ← IsScalarTower.algebraMap_eq] at this

/-- Drill `dev.fld.embeddings.normal.all-or-none/chain-of-two`. For every finite normal extension `L/K` and
all fields `M ⊆ M'` in between, `L/M` and `L/M'` are normal. The two others need not be: for
`K = M = ℚ`, `M' = ℚ(∛2)` and `L` generated by all cube roots of `2` neither `M'/M` nor `M'/K` is
normal. Then the explanation: `L` is a splitting field over `K` of a polynomial, and each such polynomial
has `L` as a splitting field over `M` and over `M'` too. `extendScalars h` is `M'` as an extension
of `M`, and `⊥` is `ℚ` as a subfield of `L`. -/
theorem chain_of_two :
    (∀ (K : Type u) (L : Type v) [Field K] [Field L] [Algebra K L], FiniteDimensional K L →
      IsNormal K L → ∀ M M' : IntermediateField K L, M ≤ M' →
      (IsNormal M L ∧ IsNormal M' L) ∧ (∃ f : K[X], IsSplittingField K L f) ∧
      ∀ f : K[X], IsSplittingField K L f → IsSplittingField M L (f.map (algebraMap K M)) ∧
        IsSplittingField M' L (f.map (algebraMap K M'))) ∧
    ∃ L : IntermediateField ℚ ℂ, L = adjoin ℚ {z : ℂ | z ^ 3 = 2} ∧ FiniteDimensional ℚ L ∧
      IsNormal ℚ L ∧ ∃ c : L, (c : ℂ) = cbrt ∧ cbrt ^ 3 = 2 ∧
        ∃ h : (⊥ : IntermediateField ℚ L) ≤ ℚ⟮c⟯,
          ¬ IsNormal (⊥ : IntermediateField ℚ L) (extendScalars h) ∧ ¬ IsNormal ℚ ℚ⟮c⟯ := by
  have sp := cube_split 2 (d := 2) (by norm_num)
  refine ⟨fun K L _ _ _ _ hL M M' _ => ?_, _, rfl, finite_of_splitting sp,
    Normal.of_splitting sp, ?_⟩
  · obtain ⟨f, -, hf⟩ := Normal.step1 hL
    have up (M : IntermediateField K L) (g : K[X]) (hg : IsSplittingField K L g) :
        IsSplittingField M L (g.map (algebraMap K M)) := by
      have hg := isSplittingField_iff_intermediateField.1 hg
      refine isSplittingField_iff_intermediateField.2 (Factorial.generated_over hg M ?_ fun x hx =>
        .inr (by rwa [rootSet_map]))
      rw [Polynomial.map_map, ← IsScalarTower.algebraMap_eq]
      exact hg.1
    exact ⟨⟨Normal.of_splitting (up M f hf), Normal.of_splitting (up M' f hf)⟩, ⟨f, hf⟩,
      fun g hg => ⟨up M g hg, up M' g hg⟩⟩
  · have hb : (cbrt : ℂ) ^ 3 = 2 := by exact_mod_cast cbrt_cube
    let c : adjoin ℚ {z : ℂ | z ^ 3 = 2} := ⟨cbrt, subset_adjoin ℚ _ hb⟩
    have hc : c ^ 3 = 2 := Subtype.ext hb
    have hc : c ^ 3 = (2 : ℕ) := by exact_mod_cast hc
    have nn := cube_not_normal Nat.prime_two hc
    refine ⟨c, rfl, cbrt_cube, bot_le, fun h => nn ?_, nn⟩
    change IsNormal ℚ (extendScalars (bot_le : (⊥ : IntermediateField ℚ _) ≤ ℚ⟮c⟯))
    have : IsScalarTower ℚ (⊥ : IntermediateField ℚ (adjoin ℚ {z : ℂ | z ^ 3 = 2}))
      (extendScalars (bot_le : (⊥ : IntermediateField ℚ _) ≤ ℚ⟮c⟯)) := .of_algebraMap_eq fun _ => rfl
    exact normal_down (botEquiv ℚ _).symm.bijective h

/-- Drill `dev.fld.embeddings.normal.all-or-none/which-fields-stay`, for the positive real `c` with `c⁴ = 3`
and `L = ℚ(c, i)`; `x`, `j`, `r`, `t` are the numbers `c`, `i`, `√3`, `i√3` as elements of `L`. The field
`L` is generated by all complex roots of `X⁴ - 3`. Every automorphism of `L` maps `ℚ(i)`, `ℚ(√3)` and
`ℚ(i√3)` onto themselves, and this fails for `ℚ(c)`. Then the explanation: these three fields have the
degree `2` and are normal over `ℚ`; `X⁴ - 3` is irreducible, `ℚ(c)` consists of real numbers and does not
contain the root `ic`; and some automorphism of `L` sends `c` to `ic`. -/
theorem which_fields_stay :
    (∀ c : ℝ, 0 < c → c ^ 4 = 3 → ∀ L : IntermediateField ℚ ℂ, L = adjoin ℚ {(c : ℂ), I} →
      L = adjoin ℚ {z : ℂ | z ^ 4 = 3} ∧
      (∃ x j r t : L, (x : ℂ) = c ∧ (j : ℂ) = I ∧ (r : ℂ) = s3 ∧ (t : ℂ) = I * s3) ∧
      ∀ x j r t : L, (x : ℂ) = c → (j : ℂ) = I → (r : ℂ) = s3 → (t : ℂ) = I * s3 →
        ((∀ σ : L ≃ₐ[ℚ] L, ℚ⟮j⟯.map σ.toAlgHom = ℚ⟮j⟯) ∧
          (∀ σ : L ≃ₐ[ℚ] L, ℚ⟮r⟯.map σ.toAlgHom = ℚ⟮r⟯) ∧
          (¬ ∀ σ : L ≃ₐ[ℚ] L, ℚ⟮x⟯.map σ.toAlgHom = ℚ⟮x⟯) ∧
          ∀ σ : L ≃ₐ[ℚ] L, ℚ⟮t⟯.map σ.toAlgHom = ℚ⟮t⟯) ∧
        (finrank ℚ ℚ⟮j⟯ = 2 ∧ finrank ℚ ℚ⟮r⟯ = 2 ∧ finrank ℚ ℚ⟮t⟯ = 2) ∧
        (IsNormal ℚ ℚ⟮j⟯ ∧ IsNormal ℚ ℚ⟮r⟯ ∧ IsNormal ℚ ℚ⟮t⟯) ∧
        (x ^ 4 = 3 ∧ (j * x) ^ 4 = 3 ∧ (∀ y ∈ ℚ⟮x⟯, IsReal y) ∧ j * x ∉ ℚ⟮x⟯) ∧
        ∃ σ : L ≃ₐ[ℚ] L, σ x = j * x) ∧
    (∃ c : ℝ, 0 < c ∧ c ^ 4 = 3) ∧ Irreducible (X ^ 4 - C 3 : ℚ[X]) := by
  have irr : Irreducible (X ^ 4 - C 3 : ℚ[X]) :=
    W7Extensions.FalseFinite.irreducible_X_pow_sub Nat.prime_three four_ne_zero
  refine ⟨?_, ⟨(3 : ℝ) ^ (1 / 4 : ℝ), by positivity, ?_⟩, irr⟩
  swap
  · rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
    norm_num
  intro c h0 hc L hL
  have hc' : (c : ℂ) ^ 4 = 3 := by exact_mod_cast hc
  have c0 : (c : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 h0.ne'
  have mc : (c : ℂ) ∈ L := hL ▸ subset_adjoin ℚ _ (by simp)
  have mI : I ∈ L := hL ▸ subset_adjoin ℚ _ (by simp)
  have hi : (I * c) ^ 4 = 3 := by rw [mul_pow, Complex.I_pow_four, one_mul, hc']
  have all : L = adjoin ℚ {z : ℂ | z ^ 4 = 3} := by
    refine le_antisymm (hL.le.trans (adjoin_le_iff.2 ?_)) (adjoin_le_iff.2 fun z hz => ?_)
    · have n1 : (c : ℂ) ∈ adjoin ℚ {z : ℂ | z ^ 4 = 3} := subset_adjoin ℚ _ hc'
      have n2 : I * c ∈ adjoin ℚ {z : ℂ | z ^ 4 = 3} := subset_adjoin ℚ _ hi
      rintro z (rfl | rfl)
      · exact n1
      · simpa [c0] using div_mem n2 n1
    · have hz : z ^ 4 = 3 := hz
      have h : (z ^ 2 - c ^ 2) * (z ^ 2 - (I * c) ^ 2) = 0 := by
        rw [mul_pow, Complex.I_sq]
        linear_combination hz - hc'
      rcases mul_eq_zero.1 h with h | h <;>
        rcases sq_eq_sq_iff_eq_or_eq_neg.1 (sub_eq_zero.1 h) with rfl | rfl
      exacts [mc, neg_mem mc, mul_mem mI mc, neg_mem (mul_mem mI mc)]
  have sp : IsSplittingField ℚ L (X ^ 4 - C 3 : ℚ[X]) := by
    rw [inside, rootSet_eq irr.ne_zero (S := {z : ℂ | z ^ 4 = 3}) fun z => by simp [sub_eq_zero],
      all]
  have fin := finite_of_splitting sp
  have hn := Normal.of_splitting sp
  have c2 : (c : ℂ) ^ 2 = s3 := by
    have : c ^ 2 = √3 := by
      rw [eq_comm, Real.sqrt_eq_iff_mul_self_eq_of_pos (by positivity)]
      linear_combination hc
    exact_mod_cast this
  have m3 : s3 ∈ L := c2 ▸ pow_mem mc 2
  refine ⟨all, ⟨⟨c, mc⟩, ⟨I, mI⟩, ⟨s3, m3⟩, ⟨I * s3, mul_mem mI m3⟩, rfl, rfl, rfl, rfl⟩,
    fun x j r t hx hj hr ht => ?_⟩
  have stay (M : IntermediateField ℚ L) := (NormalBetween.normal_between hn M).2.2
  have dj : finrank ℚ ℚ⟮j⟯ = 2 := square_degree NoPreferredRoot.ns_neg_one
    (Subtype.ext (show (j : ℂ) ^ 2 = _ by rw [hj]; simp))
  have r2 : r ^ 2 = 3 := Subtype.ext (show (r : ℂ) ^ 2 = 3 by rw [hr, s3_sq])
  have t2 : t ^ 2 = -3 := Subtype.ext
    (show (t : ℂ) ^ 2 = -3 by rw [ht, mul_pow, s3_sq, Complex.I_sq, neg_one_mul])
  have dr : finrank ℚ ℚ⟮r⟯ = 2 := square_degree (d := 3) (by norm_num) (by rw [r2, map_ofNat])
  have dt : finrank ℚ ℚ⟮t⟯ = 2 := square_degree (d := -3)
    (by rintro ⟨q, hq⟩; nlinarith [mul_self_nonneg q])
    (by rw [t2, map_neg, map_ofNat])
  have x4 : x ^ 4 = 3 := Subtype.ext (show (x : ℂ) ^ 4 = 3 by rw [hx, hc'])
  have jx4 : (j * x) ^ 4 = 3 :=
    Subtype.ext (show ((j : ℂ) * x) ^ 4 = 3 by rw [hj, hx, hi])
  have real (y : L) (hy : y ∈ ℚ⟮x⟯) : IsReal y := by
    refine real_field (z := (x : ℂ)) ⟨c, hx.symm⟩ y ?_
    rw [← lift_adjoin_simple]
    exact (mem_lift y).2 hy
  have out : j * x ∉ ℚ⟮x⟯ := by
    intro h
    obtain ⟨q, hq⟩ := real _ h
    have hq : (q : ℂ) = I * c := by rw [hq, ← hj, ← hx]; rfl
    have := congrArg Complex.im hq
    simp at this
    exact h0.ne this
  have e : minpoly ℚ x = X ^ 4 - C 3 := (minpoly.eq_of_irreducible_of_monic irr
    (by simp [x4]) (monic_X_pow_sub_C _ four_ne_zero)).symm
  obtain ⟨ρ, hρ⟩ := Normal.send (K := ℚ) (a := x) (b := j * x) (Algebra.IsIntegral.isIntegral x)
    (by rw [e]; simp [jx4])
  obtain ⟨σ, hσ⟩ := (NormalBetween.normal_between hn ℚ⟮x⟯).2.1 ρ
  have hσ : σ x = j * x := (hσ (AdjoinSimple.gen ℚ x)).trans hρ
  have nj := Normal.degree_two dj
  have nr := Normal.degree_two dr
  have nt := Normal.degree_two dt
  refine ⟨⟨(stay _).1 nj, (stay _).1 nr, fun h => out ?_, (stay _).1 nt⟩, ⟨dj, dr, dt⟩,
    ⟨nj, nr, nt⟩, ⟨x4, jx4, real, out⟩, σ, hσ⟩
  rw [← h σ]
  exact ⟨x, mem_adjoin_simple_self ℚ x, hσ⟩

end

end Arche.Drills.Items.AllOrNone
