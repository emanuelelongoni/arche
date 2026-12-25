import Arche.Drills.Items.RootsCoincide
import Arche.Drills.Items.WhichPermutations
import Arche.Lessons.First.W7Symmetry.BaseChange
import Arche.Lessons.First.W7Symmetry.EqualDegrees
import Arche.Lessons.First.W7Symmetry.FalseSymmetric
import Arche.Lessons.InverseGalois.Symmetric

set_option autoImplicit false

/-!
Certificates for the drills of `library/drills/dev.fld.symmetry.torsor.as-many-as-the-degree.yaml`.

`L ≃ₐ[K] L` is the group of the automorphisms of `L` over `K`, and `L →ₐ[K] Ω` is the set of the
embeddings of `L` into `Ω` over `K`. `ℚ⟮c⟯` is the field that `c` generates over `ℚ`. `IsGal K L` says, as
in the atom `fld.galois.group`, that only the elements of `K` are fixed by all automorphisms of `L` over
`K`, and `fixed K L` is the field of the elements that all of them fix. `s2`, `s3`, `s5` are the numbers
`√2`, `√3`, `√5`, regarded as complex numbers.
-/

namespace Arche.Drills.Items.AsManyAsDegree

open Module IntermediateField Polynomial
open Arche.Lessons.First
open Arche.Lessons.First.W7Embeddings
open Arche.Lessons.First.W7Embeddings.Normal (IsNormal)
open Arche.Lessons.First.W7Embeddings.SharedCount (SepElt SepExt sepElt_iff)
open Arche.Lessons.First.W7Symmetry
open Arche.Lessons.First.W7Symmetry.Torsor (IsGal fixed mem_fixed gal_iff)
open Arche.Drills.Items.NoPreferredRoot (s2 s3 s2_sq s3_sq)
open Arche.Drills.Items.WhichPermutations (Spl spl s5 s5_sq)
open Complex (I)

universe u v w

noncomputable section

/-! ### Tools: the field of a real root -/

/-- The minimal polynomial of an `n`-th root of a prime number `p` is `Xⁿ - p`. -/
theorem minpoly_root {E : Type u} [Field E] [Algebra ℚ E] {n p : ℕ} (hp : p.Prime) (hn : n ≠ 0) {x : E}
    (hx : x ^ n = p) : IsIntegral ℚ x ∧ minpoly ℚ x = X ^ n - C (p : ℚ) ∧ finrank ℚ ℚ⟮x⟯ = n := by
  obtain ⟨hi, hd⟩ := W7Extensions.FalseFinite.finrank_root hp hn hx
  exact ⟨hi, (minpoly.eq_of_irreducible_of_monic (W7Extensions.FalseFinite.irreducible_X_pow_sub hp hn)
    (by simp [hx]) (monic_X_pow_sub_C _ hn)).symm, hd⟩

/-- The automorphisms of the field of an `n`-th root of `p` are as many as the `n`-th roots of `p` in
it. -/
theorem card_aut_root {n p : ℕ} (hp : p.Prime) (hn : n ≠ 0) {x : ℝ}
    (hx : x ^ n = p) : Nat.card (ℚ⟮x⟯ ≃ₐ[ℚ] ℚ⟮x⟯) = {y : ℚ⟮x⟯ | y ^ n = p}.ncard := by
  obtain ⟨hi, hm, -⟩ := minpoly_root hp hn hx
  rw [HowMany.card_roots ℚ hi, hm]
  refine Nat.card_congr (Equiv.subtypeEquivRight fun y => ?_)
  simp [sub_eq_zero]

/-- For an even `n > 0` two real numbers have the same `n`-th power exactly if they are equal up to the
sign. -/
theorem even_roots {n : ℕ} (hn : n ≠ 0) (he : Even n) (x c : ℝ) : x ^ n = c ^ n ↔ x = c ∨ x = -c := by
  rw [← he.pow_abs x, ← he.pow_abs c, pow_left_inj₀ (abs_nonneg _) (abs_nonneg _) hn, abs_eq_abs]

theorem root_ne_zero {n p : ℕ} (hp : p.Prime) (hn : n ≠ 0) {c : ℝ} (hc : c ^ n = p) : c ≠ 0 := by
  rintro rfl
  rw [zero_pow hn] at hc
  exact hp.ne_zero (by exact_mod_cast hc.symm)

/-- For an even `n > 0` the field of a real `n`-th root of `p` has two automorphisms. -/
theorem card_even {n p : ℕ} (hp : p.Prime) (hn : n ≠ 0) (he : Even n) {c : ℝ} (hc : c ^ n = p) :
    Nat.card (ℚ⟮c⟯ ≃ₐ[ℚ] ℚ⟮c⟯) = 2 := by
  let g := AdjoinSimple.gen ℚ c
  have hne : g ≠ -g := fun h => by
    have h : c = -c := congrArg Subtype.val h
    exact root_ne_zero hp hn hc (by linarith)
  rw [card_aut_root hp hn hc, ← Set.ncard_pair hne]
  congr 1
  ext y
  have h1 : y ^ n = p ↔ (y : ℝ) ^ n = c ^ n := by
    rw [hc, Subtype.ext_iff]
    simp
  rw [Set.mem_ofPred_eq, h1, even_roots hn he, Set.mem_insert_iff, Set.mem_singleton_iff,
    Subtype.ext_iff, Subtype.ext_iff]
  rfl

/-- For an odd `n` the field of a real `n`-th root of `p` has only the identity. -/
theorem card_odd {n p : ℕ} (hp : p.Prime) (ho : Odd n) {c : ℝ} (hc : c ^ n = p) :
    Nat.card (ℚ⟮c⟯ ≃ₐ[ℚ] ℚ⟮c⟯) = 1 := by
  rw [card_aut_root hp ho.pos.ne' hc, Set.ncard_eq_one]
  refine ⟨AdjoinSimple.gen ℚ c, Set.ext fun y => ?_⟩
  have h1 : y ^ n = p ↔ (y : ℝ) ^ n = c ^ n := by
    rw [hc, Subtype.ext_iff]
    simp
  rw [Set.mem_ofPred_eq, h1, ho.strictMono_pow.injective.eq_iff, Set.mem_singleton_iff, Subtype.ext_iff]
  rfl

/-- There is a positive real `n`-th root of each natural number `p > 0`. -/
theorem exists_root {n p : ℕ} (hn : n ≠ 0) (hp : 0 < p) : ∃ c : ℝ, 0 < c ∧ c ^ n = p :=
  ⟨(p : ℝ) ^ (n : ℝ)⁻¹, by positivity, Real.rpow_inv_natCast_pow (by positivity) hn⟩

/-- There are `n` complex `n`-th roots of `p`. -/
theorem complex_roots {n p : ℕ} (hp : p.Prime) (hn : n ≠ 0) : {z : ℂ | z ^ n = p}.ncard = n := by
  obtain ⟨c, -, hc⟩ := exists_root hn hp.pos
  obtain ⟨hi, hm, hd⟩ := minpoly_root hp hn hc
  have : FiniteDimensional ℚ ℚ⟮c⟯ := adjoin.finiteDimensional hi
  have h := NoPreferredRoot.card_embeddings hi ℂ
  rw [← Nat.card_congr (RingHom.equivRatAlgHom _ _), Count.complex, hd, hm] at h
  refine Eq.trans ?_ h.symm
  congr 1
  ext z
  simp [sub_eq_zero]

/-! ### Find the hidden movements -/

/-- Drill `dev.fld.symmetry.torsor.as-many-as-the-degree/count-the-automorphisms`, for the field of `√2` and
`√5`, and for all real numbers `c` and `f` with `c⁴ = 3` and `f⁵ = 2`; there are such numbers. The fields have
`4`, `2` and `1` automorphisms. Then the explanation: `√5` is not in `ℚ(√2)`, and for each choice of the
two signs there is exactly one automorphism; `X⁴ - 3` is irreducible, it has four complex roots, and only
`c` and `-c` are real; and `f` is the only real fifth root of `2`. The degrees are `4`, `4` and `5`. -/
theorem count_the_automorphisms :
    (∀ c f : ℝ, c ^ 4 = 3 → f ^ 5 = 2 →
      (Nat.card (adjoin ℚ {s2, s5} ≃ₐ[ℚ] adjoin ℚ {s2, s5}) = 4 ∧
        Nat.card (ℚ⟮c⟯ ≃ₐ[ℚ] ℚ⟮c⟯) = 2 ∧ Nat.card (ℚ⟮f⟯ ≃ₐ[ℚ] ℚ⟮f⟯) = 1) ∧
      (∀ x : ℝ, x ^ 4 = 3 ↔ x = c ∨ x = -c) ∧ (∀ x : ℝ, x ^ 5 = 2 ↔ x = f) ∧
      finrank ℚ (adjoin ℚ {s2, s5}) = 4 ∧ finrank ℚ ℚ⟮c⟯ = 4 ∧ finrank ℚ ℚ⟮f⟯ = 5) ∧
    (∃ c f : ℝ, c ^ 4 = 3 ∧ f ^ 5 = 2) ∧
    s5 ∉ ℚ⟮s2⟯ ∧
    (∀ a b a' b' : adjoin ℚ {s2, s5}, a ^ 2 = 2 → b ^ 2 = 5 → a' ^ 2 = 2 → b' ^ 2 = 5 →
      ∃! σ : adjoin ℚ {s2, s5} ≃ₐ[ℚ] adjoin ℚ {s2, s5}, σ a = a' ∧ σ b = b') ∧
    Irreducible (X ^ 4 - C 3 : ℚ[X]) ∧ {z : ℂ | z ^ 4 = 3}.ncard = 4 := by
  obtain ⟨e, deg⟩ := WhichPermutations.two_squares_finrank
  refine ⟨fun c f hc hf => ⟨⟨?_, card_even Nat.prime_three four_ne_zero (by decide) (by exact_mod_cast hc),
    card_odd Nat.prime_two (by decide : Odd 5) (by exact_mod_cast hf)⟩, fun x => ?_, fun x => ?_, deg,
    (minpoly_root Nat.prime_three four_ne_zero (by exact_mod_cast hc)).2.2,
    (minpoly_root Nat.prime_two (by norm_num) (by exact_mod_cast hf)).2.2⟩, ?_, fun h => ?_,
    e ▸ WhichPermutations.how_many_permutations.2.2.1, ?_, ?_⟩
  · have h := (WhichPermutations.card_aut ((X ^ 2 - 2) * (X ^ 2 - 5))).2
    rw [e, deg] at h
    exact h
  · rw [← hc, even_roots four_ne_zero (by decide)]
  · rw [← hf, (Odd.strictMono_pow (by decide : Odd 5)).injective.eq_iff]
  · obtain ⟨c, -, hc⟩ := exists_root (n := 4) (p := 3) (by norm_num) (by norm_num)
    obtain ⟨f, -, hf⟩ := exists_root (n := 5) (p := 2) (by norm_num) (by norm_num)
    exact ⟨c, f, by exact_mod_cast hc, by exact_mod_cast hf⟩
  · have h1 : adjoin ℚ {s2, s5} = ℚ⟮s2⟯ := le_antisymm
      (adjoin_le_iff.2 (by rintro x (rfl | rfl); exacts [mem_adjoin_simple_self ℚ _, h]))
      (adjoin.mono ℚ _ _ (by simp))
    rw [h1, NoPreferredRoot.deg2] at deg
    omega
  · exact_mod_cast W7Extensions.FalseFinite.irreducible_X_pow_sub Nat.prime_three four_ne_zero
  · exact_mod_cast complex_roots Nat.prime_three four_ne_zero

/-- The number `(1 + √5) / 2`. -/
def golden : ℝ := (1 + √5) / 2

theorem golden_eq : golden ^ 2 - golden - 1 = 0 := by
  have h : √(5 : ℝ) ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  unfold golden
  linear_combination h / 4

theorem golden_minpoly : IsIntegral ℚ golden ∧ minpoly ℚ golden = X ^ 2 - X - 1 := by
  have hm : (X ^ 2 - X - 1 : ℚ[X]).Monic := by monicity!
  have hd : (X ^ 2 - X - 1 : ℚ[X]).natDegree = 2 := by compute_degree!
  have h0 : aeval golden (X ^ 2 - X - 1 : ℚ[X]) = 0 := by simpa using golden_eq
  refine ⟨⟨_, hm, h0⟩, (minpoly.eq_of_irreducible_of_monic ?_ h0 hm).symm⟩
  refine irreducible_of_degree_le_three_of_not_isRoot (by rw [hd]; decide) fun q hq => ?_
  have hq : q ^ 2 - q - 1 = 0 := by simpa using hq
  have : IsSquare ((5 : ℤ) : ℚ) := ⟨2 * q - 1, by push_cast; linear_combination -4 * hq⟩
  exact absurd (Rat.isSquare_intCast_iff.1 this) (by decide +kernel)

/-- Drill `dev.fld.symmetry.torsor.as-many-as-the-degree/images-of-the-golden-number`. `g` is `a = (1 + √5)/2`
as an element of `ℚ(a)`. An automorphism can send it to `1 - a` and to `-1/a`, and none sends it to `-a` or to
`a - 1`. Then the explanation: the images are exactly the roots of `X² - X - 1`, which is irreducible; the
roots are `a` and `1 - a`, with the sum `1` and the product `-1`; `1 - a = -1/a`; and `-a` and `a - 1` are
roots of `X² + X - 1`, and not of `X² - X - 1`. -/
theorem images_of_the_golden_number (g : ℚ⟮golden⟯) (hg : (g : ℝ) = golden) :
    ((¬ ∃ σ : ℚ⟮golden⟯ ≃ₐ[ℚ] ℚ⟮golden⟯, σ g = -g) ∧ (∃ σ : ℚ⟮golden⟯ ≃ₐ[ℚ] ℚ⟮golden⟯, σ g = 1 - g) ∧
      (¬ ∃ σ : ℚ⟮golden⟯ ≃ₐ[ℚ] ℚ⟮golden⟯, σ g = g - 1) ∧
      ∃ σ : ℚ⟮golden⟯ ≃ₐ[ℚ] ℚ⟮golden⟯, σ g = -(1 / g)) ∧
    (∀ y : ℚ⟮golden⟯, (∃ σ : ℚ⟮golden⟯ ≃ₐ[ℚ] ℚ⟮golden⟯, σ g = y) ↔ y ^ 2 - y - 1 = 0) ∧
    Irreducible (X ^ 2 - X - 1 : ℚ[X]) ∧
    (∀ x : ℝ, x ^ 2 - x - 1 = 0 ↔ x = golden ∨ x = 1 - golden) ∧
    (golden + (1 - golden) = 1 ∧ golden * (1 - golden) = -1 ∧ 1 - golden = -(1 / golden)) ∧
    ((-golden) ^ 2 + -golden - 1 = 0 ∧ (golden - 1) ^ 2 + (golden - 1) - 1 = 0) ∧
    (-golden) ^ 2 - -golden - 1 ≠ 0 ∧ (golden - 1) ^ 2 - (golden - 1) - 1 ≠ 0 := by
  obtain ⟨hi, hm⟩ := golden_minpoly
  have pos : 0 < golden := by unfold golden; positivity
  have h1 : 1 < golden := by nlinarith [golden_eq]
  have gg : g = AdjoinSimple.gen ℚ golden := Subtype.ext hg
  have hg0 : g ^ 2 - g - 1 = 0 := Subtype.ext (by simpa [hg] using golden_eq)
  have g0 : g ≠ 0 := by rintro rfl; norm_num at hg0
  have : FiniteDimensional ℚ ℚ⟮golden⟯ := adjoin.finiteDimensional hi
  have im (y : ℚ⟮golden⟯) : (∃ σ : ℚ⟮golden⟯ ≃ₐ[ℚ] ℚ⟮golden⟯, σ g = y) ↔ y ^ 2 - y - 1 = 0 := by
    constructor
    · rintro ⟨σ, rfl⟩
      simpa using congrArg σ hg0
    · intro hy
      obtain ⟨ρ, hρ⟩ := Normal.send hi (b := y) (by rw [hm]; simpa using hy)
      exact ⟨AlgEquiv.ofBijective ρ (Algebra.IsAlgebraic.algHom_bijective ρ), gg ▸ hρ⟩
  have n1 : (-golden) ^ 2 - -golden - 1 ≠ 0 := by nlinarith [golden_eq]
  have n2 : (golden - 1) ^ 2 - (golden - 1) - 1 ≠ 0 := by nlinarith [golden_eq]
  have inv : 1 - golden = -(1 / golden) := by
    field_simp
    linear_combination -golden_eq
  refine ⟨⟨fun h => n1 ?_, (im _).2 (by linear_combination hg0), fun h => n2 ?_, (im _).2 ?_⟩, im,
    hm ▸ minpoly.irreducible hi, fun x => ?_, ⟨by ring, by linear_combination -golden_eq, inv⟩,
    ⟨by linear_combination golden_eq, by linear_combination golden_eq⟩, n1, n2⟩
  · simpa [hg] using congrArg (Subtype.val) ((im _).1 h)
  · simpa [hg] using congrArg (Subtype.val) ((im _).1 h)
  · field_simp
    linear_combination -hg0
  · rw [← sub_eq_zero (b := golden), ← sub_eq_zero (b := 1 - golden), ← mul_eq_zero]
    rw [show (x - golden) * (x - (1 - golden)) = x ^ 2 - x - 1 by linear_combination -golden_eq]

/-! ### Symmetries and places -/

/-- The embeddings fall into groups, one for each image, and each group has as many elements as there
are automorphisms. This holds for every extension; for an infinite number read `Nat.card` as `0`. -/
theorem places {K : Type u} {L : Type v} {Ω : Type w} [Field K] [Field L] [Field Ω] [Algebra K L]
    [Algebra K Ω] :
    Nat.card (L →ₐ[K] Ω) =
      (Set.range fun τ : L →ₐ[K] Ω => τ.fieldRange).ncard * Nat.card (L ≃ₐ[K] L) := by
  let E := Torsor.Emb K L Ω
  let f : Quotient (MulAction.orbitRel (L ≃ₐ[K] L) E) →
      Set.range (fun τ : L →ₐ[K] Ω => τ.fieldRange) :=
    Quotient.lift (fun x : E => ⟨AlgHom.fieldRange (x : L →ₐ[K] Ω), x, rfl⟩) fun x y h =>
      Subtype.ext ((Torsor.same_image y x).1 h).symm
  have hf : Function.Bijective f := by
    constructor
    · intro p q
      refine Quotient.inductionOn₂ p q fun x y h => Quotient.sound ?_
      exact (Torsor.same_image y x).2 (congrArg Subtype.val h).symm
    · rintro ⟨_, τ, rfl⟩
      exact ⟨Quotient.mk _ (τ : E), rfl⟩
  have st (x : E) : MulAction.stabilizer (L ≃ₐ[K] L) x = ⊥ :=
    (Subgroup.eq_bot_iff_forall _).2 fun g hg => Torsor.free g x hg
  exact (Nat.card_congr (MulAction.selfEquivOrbitsQuotientProd st)).trans
    ((Nat.card_prod _ _).trans (congrArg (· * _) (Nat.card_congr (Equiv.ofBijective f hf))))

/-- Each group: the embeddings with the image of `τ` are as many as the automorphisms. -/
theorem one_place {K : Type u} {L : Type v} {Ω : Type w} [Field K] [Field L] [Field Ω] [Algebra K L]
    [Algebra K Ω] (τ : L →ₐ[K] Ω) :
    {τ' : L →ₐ[K] Ω | τ'.fieldRange = τ.fieldRange}.ncard = Nat.card (L ≃ₐ[K] L) := by
  let x : Torsor.Emb K L Ω := τ
  refine (Nat.card_congr (Equiv.ofBijective
    (fun g : L ≃ₐ[K] L => (⟨g • x, ((Torsor.same_image x (g • x)).1 ⟨g, rfl⟩).symm⟩ :
        {τ' : L →ₐ[K] Ω | τ'.fieldRange = τ.fieldRange})) ⟨fun g h e => ?_, fun y => ?_⟩)).symm
  · exact Torsor.orbit_injective x (congrArg Subtype.val e)
  · obtain ⟨g, hg⟩ := (Torsor.same_image x (y.1 : L →ₐ[K] Ω)).2 y.2.symm
    exact ⟨g, Subtype.ext hg⟩

/-- The image of an embedding of `K(a)` is generated by the image of `a`. -/
theorem image_simple {K : Type u} {E : Type v} {Ω : Type w} [Field K] [Field E] [Field Ω] [Algebra K E]
    [Algebra K Ω] {a : E} (τ : K⟮a⟯ →ₐ[K] Ω) : τ.fieldRange = K⟮τ (AdjoinSimple.gen K a)⟯ := by
  rw [AlgHom.fieldRange_eq_map, ← BaseChange.gen_top K a, adjoin_map, Set.image_singleton]

/-- Drill `dev.fld.symmetry.torsor.as-many-as-the-degree/embeddings-symmetries-places`, for every real `c` with
`c⁶ = 2`; there is such a number. The three numbers are `6`, `2` and `3`. Then the explanation: `X⁶ - 2` is
irreducible, it has six complex roots, and only `c` and `-c` are real; the images are the fields `ℚ(r)`
for the complex roots `r`; and two roots generate the same field exactly if they are equal up to the
sign. At last, for every extension the number of embeddings is the number of images times the number of
automorphisms. -/
theorem embeddings_symmetries_places :
    (∀ c : ℝ, c ^ 6 = 2 →
      (Nat.card (ℚ⟮c⟯ →ₐ[ℚ] ℂ) = 6 ∧ Nat.card (ℚ⟮c⟯ ≃ₐ[ℚ] ℚ⟮c⟯) = 2 ∧
        (Set.range fun τ : ℚ⟮c⟯ →ₐ[ℚ] ℂ => τ.fieldRange).ncard = 3) ∧
      (∀ x : ℝ, x ^ 6 = 2 ↔ x = c ∨ x = -c) ∧
      (Set.range fun τ : ℚ⟮c⟯ →ₐ[ℚ] ℂ => τ.fieldRange) = (fun r : ℂ => ℚ⟮r⟯) '' {r : ℂ | r ^ 6 = 2}) ∧
    (∃ c : ℝ, 0 < c ∧ c ^ 6 = 2) ∧
    Irreducible (X ^ 6 - C 2 : ℚ[X]) ∧ {z : ℂ | z ^ 6 = 2}.ncard = 6 ∧
    (∀ r r' : ℂ, r ^ 6 = 2 → r' ^ 6 = 2 → (ℚ⟮r⟯ = ℚ⟮r'⟯ ↔ r' = r ∨ r' = -r)) ∧
    ∀ (K : Type u) (L : Type v) (Ω : Type w) [Field K] [Field L] [Field Ω] [Algebra K L] [Algebra K Ω],
      Nat.card (L →ₐ[K] Ω) =
        (Set.range fun τ : L →ₐ[K] Ω => τ.fieldRange).ncard * Nat.card (L ≃ₐ[K] L) := by
  have h6 : (6 : ℕ) ≠ 0 := by norm_num
  obtain ⟨c, c0, hc⟩ := exists_root (n := 6) (p := 2) h6 (by norm_num)
  have hroot {c : ℝ} (hc : c ^ 6 = 2) (r : ℂ) (hr : r ^ 6 = 2) :
      ∃ τ : ℚ⟮c⟯ →ₐ[ℚ] ℂ, τ (AdjoinSimple.gen ℚ c) = r := by
    obtain ⟨hi, hm, -⟩ := minpoly_root Nat.prime_two h6 (x := c) (by exact_mod_cast hc)
    exact Normal.send hi (by rw [hm]; simp [hr])
  have hgen {c : ℝ} (hc : c ^ 6 = 2) (τ : ℚ⟮c⟯ →ₐ[ℚ] ℂ) : τ (AdjoinSimple.gen ℚ c) ^ 6 = 2 := by
    rw [← map_pow, show AdjoinSimple.gen ℚ c ^ 6 = 2 from Subtype.ext hc, map_ofNat]
  refine ⟨fun c hc => ?_, ⟨c, c0, by exact_mod_cast hc⟩,
    by exact_mod_cast W7Extensions.FalseFinite.irreducible_X_pow_sub Nat.prime_two h6,
    by exact_mod_cast complex_roots Nat.prime_two h6, fun r r' hr hr' => ⟨fun h => ?_, ?_⟩,
    fun K L Ω _ _ _ _ _ => places⟩
  · have hc' : c ^ 6 = (2 : ℕ) := by exact_mod_cast hc
    obtain ⟨hi, hm, hd⟩ := minpoly_root Nat.prime_two h6 hc'
    have : FiniteDimensional ℚ ℚ⟮c⟯ := adjoin.finiteDimensional hi
    have h1 : Nat.card (ℚ⟮c⟯ →ₐ[ℚ] ℂ) = 6 := by
      rw [← Nat.card_congr (RingHom.equivRatAlgHom _ _), Count.complex, hd]
    have h2 := card_even Nat.prime_two h6 (by decide) hc'
    have h3 := places (K := ℚ) (L := ℚ⟮c⟯) (Ω := ℂ)
    rw [h1, h2] at h3
    refine ⟨⟨h1, h2, by omega⟩, fun x => by rw [← hc, even_roots h6 (by decide)], ?_⟩
    ext F
    constructor
    · rintro ⟨τ, rfl⟩
      exact ⟨_, hgen hc τ, (image_simple τ).symm⟩
    · rintro ⟨r, hr, rfl⟩
      obtain ⟨τ, rfl⟩ := hroot hc r hr
      exact ⟨τ, image_simple τ⟩
  · have hc : c ^ 6 = 2 := by exact_mod_cast hc
    obtain ⟨τ, rfl⟩ := hroot hc r hr
    have m : r' ∈ τ.fieldRange := by
      rw [image_simple, h]
      exact mem_adjoin_simple_self ℚ r'
    obtain ⟨y, hy⟩ := m
    have hy : τ y = r' := hy
    have y6 : y ^ 6 = 2 := τ.toRingHom.injective (by
      change τ (y ^ 6) = τ 2
      rw [map_pow, hy, hr', map_ofNat])
    have y6 : (y : ℝ) ^ 6 = 2 := congrArg Subtype.val y6
    rw [← hc, even_roots h6 (by decide)] at y6
    rcases y6 with e | e
    · exact .inl (by rw [← hy, show y = AdjoinSimple.gen ℚ c from Subtype.ext e])
    · exact .inr (by rw [← hy, show y = -AdjoinSimple.gen ℚ c from Subtype.ext e, map_neg])
  · rintro (rfl | rfl)
    · rfl
    · exact le_antisymm (adjoin_simple_le_iff.2 (neg_mem_iff.1 (mem_adjoin_simple_self ℚ (-r))))
        (adjoin_simple_le_iff.2 (neg_mem (mem_adjoin_simple_self ℚ r)))

/-- If `z` lies in the field of a root `w` of `X² + X + 1`, then `|z|²` is rational. -/
theorem normSq_rat {w : ℂ} (hw : w ^ 2 + w + 1 = 0) {z : ℂ} (hz : z ∈ ℚ⟮w⟯) :
    ∃ q : ℚ, Complex.normSq z = q := by
  have ns : ¬ IsSquare (-3 : ℚ) := fun h => by have := h.nonneg; norm_num at this
  have hs : (2 * w + 1) ^ 2 = algebraMap ℚ ℂ (-3) := by
    rw [map_neg, map_ofNat]
    linear_combination 4 * hw
  have hle : ℚ⟮w⟯ ≤ ℚ⟮2 * w + 1⟯ := adjoin_simple_le_iff.2 (by
    have h : (2 * w + 1 - 1) / 2 ∈ ℚ⟮2 * w + 1⟯ :=
      div_mem (sub_mem (mem_adjoin_simple_self ℚ _) (one_mem _)) (ofNat_mem _ 2)
    have e : (2 * w + 1 - 1) / 2 = w := by ring
    rwa [e] at h)
  obtain ⟨x, y, e⟩ := (W7Extensions.Quadratic.mem_iff ns hs z).1 (hle hz)
  set s := 2 * w + 1
  have h1 : s.re * s.re - s.im * s.im = -3 := by
    have := congrArg Complex.re hs
    simpa [sq] using this
  have h2 : s.re * s.im = 0 := by
    have := congrArg Complex.im hs
    simp only [sq, Complex.mul_im, map_neg, map_ofNat, Complex.neg_im, Complex.im_ofNat] at this
    linarith
  have h3 : s.re = 0 := by
    rcases mul_eq_zero.1 h2 with h | h
    · exact h
    · rw [h] at h1
      nlinarith [mul_self_nonneg s.re]
  refine ⟨x ^ 2 + 3 * y ^ 2, ?_⟩
  have e : z = (x : ℂ) + (y : ℂ) * s := by simpa using e
  have hr : z.re = x := by rw [e]; simp [h3]
  have hi : z.im = y * s.im := by rw [e]; simp
  rw [Complex.normSq_apply, hr, hi]
  push_cast
  rw [h3] at h1
  linear_combination -(y : ℝ) ^ 2 * h1

/-- In the field of a root `w` of `X² + X + 1` none of `2w`, `2w²`, `w`, `1/2` has a cube root. -/
theorem no_cube_root {w : ℂ} (hw : w ^ 2 + w + 1 = 0) {z : ℂ} (hz : z ∈ ℚ⟮w⟯) :
    z ^ 3 ≠ 2 * w ∧ z ^ 3 ≠ 2 * w ^ 2 ∧ z ^ 3 ≠ w ∧ z ^ 3 ≠ 1 / 2 := by
  have w3 : w ^ 3 = 1 := by linear_combination (w - 1) * hw
  have nw : Complex.normSq w = 1 := by
    have h := congrArg Complex.normSq w3
    rw [map_pow, map_one] at h
    exact (pow_eq_one_iff_of_nonneg (Complex.normSq_nonneg w) three_ne_zero).1 h
  obtain ⟨q, hq⟩ := normSq_rat hw hz
  have key {u : ℂ} {n : ℚ} (h : z ^ 3 = u) (hu : Complex.normSq u = n) : q ^ 3 = n := by
    have h := congrArg Complex.normSq h
    rw [map_pow, hq, hu] at h
    exact_mod_cast h
  have n2 : Complex.normSq 2 = 4 := by
    rw [Complex.normSq_ofNat]; norm_num
  have four : q ^ 3 ≠ 4 := fun h =>
    W7Extensions.SamePolynomial.no_root (q ^ 2 / 2) (by linear_combination (q ^ 3 + 4) / 8 * h)
  refine ⟨fun h => four (key h ?_), fun h => four (key h ?_), fun h => ?_, fun h => ?_⟩
  · rw [map_mul, nw, n2]; norm_num
  · rw [map_mul, map_pow, nw, n2]; norm_num
  · -- `z` would be a ninth root of unity, of degree `6`
    have hp : IsPrimitiveRoot z 9 := by
      have p3 : IsPrimitiveRoot (z ^ 3) 3 := by
        rw [h]
        have w1 : w ≠ 1 := by rintro rfl; norm_num at hw
        have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
        exact orderOf_eq_prime w3 w1 ▸ IsPrimitiveRoot.orderOf w
      rw [show 9 = 3 * 3 by norm_num]
      refine IsPrimitiveRoot.iff_def _ _ |>.2 ⟨by rw [pow_mul, h, w3], fun l hl => ?_⟩
      have h3 : 3 ∣ l := p3.dvd_of_pow_eq_one l (by rw [← pow_mul, mul_comm, pow_mul, hl, one_pow])
      obtain ⟨m, rfl⟩ := h3
      exact mul_dvd_mul_left 3 (p3.dvd_of_pow_eq_one m (by rw [← pow_mul, hl]))
    have hi : IsIntegral ℚ z := (hp.isIntegral (by norm_num)).tower_top
    have d6 : finrank ℚ ℚ⟮z⟯ = 6 := by
      rw [adjoin.finrank hi, ← cyclotomic_eq_minpoly_rat hp (by norm_num), natDegree_cyclotomic]
      decide
    have := finrank_dvd_of_le_right (adjoin_simple_le_iff.2 hz)
    rw [d6, (AllOrNone.omega_degree hw).2.2] at this
    omega
  · have h4 : q ^ 3 = 1 / 4 := key h (by
      rw [map_div₀, map_one, n2]; norm_num)
    exact W7Extensions.SamePolynomial.no_root (2 * q) (by linear_combination 8 * h4)

/-- For every complex root `c` of `X⁶ + 2X³ + 4` the field `ℚ(c)` has the degree `6` and exactly three
automorphisms. With `w = c³/2` one has `w² + w + 1 = 0`, and the roots in `ℚ(c)` are `c`, `wc`, `w²c`. -/
theorem three_symmetries {c : ℂ} (h : c ^ 6 + 2 * c ^ 3 + 4 = 0) :
    finrank ℚ ℚ⟮c⟯ = 6 ∧ Nat.card (ℚ⟮c⟯ ≃ₐ[ℚ] ℚ⟮c⟯) = 3 := by
  obtain ⟨w, hc⟩ : ∃ w : ℂ, c ^ 3 = 2 * w := ⟨c ^ 3 / 2, by ring⟩
  have hw : w ^ 2 + w + 1 = 0 := by
    linear_combination h / 4 - (c ^ 3 + 2 * w + 2) / 4 * hc
  have w3 : w ^ 3 = 1 := by linear_combination (w - 1) * hw
  have w0 : w ≠ 0 := by rintro rfl; norm_num at hw
  have w1 : w ≠ 1 := by rintro rfl; norm_num at hw
  have c0 : c ≠ 0 := by rintro rfl; norm_num at h
  let W : ℚ⟮w⟯ := ⟨w, mem_adjoin_simple_self ℚ w⟩
  have mc : c ∈ ℚ⟮c⟯ := mem_adjoin_simple_self ℚ c
  have mw : w ∈ ℚ⟮c⟯ := by
    have h := div_mem (pow_mem mc 3) (ofNat_mem ℚ⟮c⟯ 2)
    rw [show w = c ^ 3 / 2 by rw [hc]; ring]
    convert h using 2
  -- the step of degree 3
  have irr : Irreducible (X ^ 3 - C (2 * W) : ℚ⟮w⟯[X]) :=
    irreducible_X_pow_sub_C_of_prime Nat.prime_three fun z hz =>
      (no_cube_root hw z.2).1 (congrArg Subtype.val hz)
  have hm3 : (X ^ 3 - C (2 * W) : ℚ⟮w⟯[X]).Monic := monic_X_pow_sub_C _ three_ne_zero
  have alg (x : ℚ⟮w⟯) : algebraMap ℚ⟮w⟯ ℂ x = x := rfl
  have h0 : aeval c (X ^ 3 - C (2 * W) : ℚ⟮w⟯[X]) = 0 := by
    rw [map_sub, map_pow, aeval_X, aeval_C, alg, hc]
    exact sub_self _
  have hi3 : IsIntegral ℚ⟮w⟯ c := ⟨_, hm3, h0⟩
  have hmin : minpoly ℚ⟮w⟯ c = X ^ 3 - C (2 * W) := (minpoly.eq_of_irreducible_of_monic irr h0 hm3).symm
  have d3 : finrank ℚ⟮w⟯ ℚ⟮w⟯⟮c⟯ = 3 := by
    rw [adjoin.finrank hi3, hmin, natDegree_X_pow_sub_C]
  have top : ℚ⟮w⟯⟮c⟯.restrictScalars ℚ = ℚ⟮c⟯ := by
    rw [adjoin_adjoin_left]
    refine le_antisymm (adjoin_le_iff.2 ?_) (adjoin.mono ℚ _ _ (by simp))
    rintro x (rfl | rfl)
    exacts [mw, mc]
  have d6 : finrank ℚ ℚ⟮c⟯ = 6 := by
    have h := finrank_mul_finrank ℚ ℚ⟮w⟯ ℚ⟮w⟯⟮c⟯
    rw [(AllOrNone.omega_degree hw).2.2, d3] at h
    rw [← top]
    exact h.symm
  -- no cube root of `2w²` in the field
  have none (b : ℂ) (hb : b ∈ ℚ⟮c⟯) (e : b ^ 3 = 2 * w ^ 2) : False := by
    have fin : FiniteDimensional ℚ⟮w⟯ ℚ⟮w⟯⟮c⟯ := adjoin.finiteDimensional hi3
    let g := AdjoinSimple.gen ℚ⟮w⟯ c
    obtain ⟨ρ, hρ⟩ := Normal.send hi3 (b := (algebraMap ℚ⟮w⟯ ℚ⟮w⟯⟮c⟯ W) * g) (by
      rw [hmin, map_sub, map_pow, aeval_X, aeval_C, sub_eq_zero]
      refine Subtype.ext ?_
      change (w * c) ^ 3 = 2 * w
      rw [mul_pow, w3, one_mul, hc])
    have fixes (z : ℚ⟮w⟯⟮c⟯) (hz : ρ z = z) : (z : ℂ) ∈ ℚ⟮w⟯ := by
      by_contra hn
      have gen := (AllOrNone.line_one ℚ⟮w⟯ ℚ⟮w⟯⟮c⟯ d3 z (by
        rintro ⟨x, rfl⟩
        exact hn x.2)).2
      have : ρ = AlgHom.id _ _ := Generator.step1 gen hz
      rw [this] at hρ
      have : c = w * c := congrArg Subtype.val hρ
      exact w1 (mul_right_cancel₀ c0 (by rw [← this, one_mul]))
    let B : ℚ⟮w⟯⟮c⟯ := ⟨b, by rw [← top] at hb; exact hb⟩
    have hB : B ^ 3 = algebraMap ℚ⟮w⟯ _ (2 * W ^ 2) := Subtype.ext e
    have hρB : (ρ B : ℂ) ^ 3 = b ^ 3 := by
      have : ρ B ^ 3 = B ^ 3 := by rw [← map_pow, hB, AlgHom.commutes]
      exact congrArg Subtype.val this
    have b0 : b ≠ 0 := by
      rintro rfl
      exact mul_ne_zero two_ne_zero (pow_ne_zero 2 w0) (by rw [← e]; norm_num)
    have g0 : g ≠ 0 := fun h => c0 (congrArg Subtype.val h)
    have cases : (ρ B : ℂ) = b ∨ (ρ B : ℂ) = w * b ∨ (ρ B : ℂ) = w ^ 2 * b := by
      by_cases hn : (ρ B : ℂ) = b
      · exact .inl hn
      · have hq := AllOrNone.quotient hρB b0 hn
        have hq : ((ρ B : ℂ) / b - w) * ((ρ B : ℂ) / b - w ^ 2) = 0 := by
          linear_combination hq - (ρ B : ℂ) / b * hw + w3
        rcases mul_eq_zero.1 hq with h | h
        · exact .inr (.inl ((div_eq_iff b0).1 (sub_eq_zero.1 h)))
        · exact .inr (.inr ((div_eq_iff b0).1 (sub_eq_zero.1 h)))
    have hρg : (ρ g : ℂ) = w * c := congrArg Subtype.val hρ
    rcases cases with h | h | h
    · exact (no_cube_root hw (fixes B (Subtype.ext h))).2.1 e
    · refine (no_cube_root hw (fixes (B / g) (Subtype.ext ?_))).2.2.1 ?_
      · rw [map_div₀]
        change (ρ B : ℂ) / (ρ g : ℂ) = b / c
        rw [h, hρg, mul_div_mul_left _ _ w0]
      · change (b / c) ^ 3 = w
        rw [div_pow, e, hc]
        field_simp
    · refine (no_cube_root hw (fixes (B / g ^ 2) (Subtype.ext ?_))).2.2.2 ?_
      · rw [map_div₀, map_pow]
        change (ρ B : ℂ) / (ρ g : ℂ) ^ 2 = b / c ^ 2
        rw [h, hρg, mul_pow, mul_div_mul_left _ _ (pow_ne_zero 2 w0)]
      · change (b / c ^ 2) ^ 3 = 1 / 2
        rw [div_pow, e, ← pow_mul, mul_comm 2 3, pow_mul, hc]
        field_simp
  -- the count
  have hP : (X ^ 6 + C 2 * X ^ 3 + C 4 : ℚ[X]).Monic := by monicity!
  have dP : (X ^ 6 + C 2 * X ^ 3 + C 4 : ℚ[X]).natDegree = 6 := by compute_degree!
  have rP : aeval c (X ^ 6 + C 2 * X ^ 3 + C 4 : ℚ[X]) = 0 := by simpa using h
  have hi : IsIntegral ℚ c := ⟨_, hP, rP⟩
  have hm : X ^ 6 + C 2 * X ^ 3 + C 4 = minpoly ℚ c :=
    eq_of_monic_of_dvd_of_natDegree_le (minpoly.monic hi) hP (minpoly.dvd ℚ c rP) (by
      rw [← adjoin.finrank hi, d6, dP])
  refine ⟨d6, ?_⟩
  rw [HowMany.card_roots ℚ hi, ← hm]
  let g := AdjoinSimple.gen ℚ c
  let v : ℚ⟮c⟯ := ⟨w, mw⟩
  have g0 : g ≠ 0 := fun h => c0 (congrArg Subtype.val h)
  have hv : v ^ 2 + v + 1 = 0 := Subtype.ext hw
  have v0 : v ≠ 0 := fun h => w0 (congrArg Subtype.val h)
  have v1 : v ≠ 1 := fun h => w1 (congrArg Subtype.val h)
  have v3 : v ^ 3 = 1 := Subtype.ext w3
  have hg : g ^ 3 = 2 * v := Subtype.ext hc
  have hset : {x : ℚ⟮c⟯ | aeval x (X ^ 6 + C 2 * X ^ 3 + C 4 : ℚ[X]) = 0} = {g, v * g, v ^ 2 * g} := by
    ext x
    have e : aeval x (X ^ 6 + C 2 * X ^ 3 + C 4 : ℚ[X]) = (x ^ 3 - 2 * v) * (x ^ 3 - 2 * v ^ 2) := by
      have : aeval x (X ^ 6 + C 2 * X ^ 3 + C 4 : ℚ[X]) = x ^ 6 + 2 * x ^ 3 + 4 := by simp
      rw [this]
      linear_combination 2 * x ^ 3 * hv - 4 * v3
    have hn : x ^ 3 - 2 * v ^ 2 ≠ 0 := fun h =>
      none x x.2 (congrArg Subtype.val (sub_eq_zero.1 h))
    have e2 : x ^ 3 - 2 * v = (x - g) * ((x - v * g) * (x - v ^ 2 * g)) := by
      linear_combination (x ^ 2 * g - x * g ^ 2 * v) * hv + g ^ 3 * v3 + hg
    rw [Set.mem_ofPred_eq, e, mul_eq_zero, or_iff_left hn, e2, mul_eq_zero, mul_eq_zero, sub_eq_zero,
      sub_eq_zero, sub_eq_zero]
    rfl
  change Set.ncard {x : ℚ⟮c⟯ | aeval x (X ^ 6 + C 2 * X ^ 3 + C 4 : ℚ[X]) = 0} = 3
  rw [hset, Set.ncard_eq_three]
  refine ⟨g, v * g, v ^ 2 * g, fun h => v1 ?_, fun h => ?_, fun h => v1 ?_, rfl⟩
  · exact mul_right_cancel₀ g0 (by rw [← h, one_mul])
  · have h2 : v ^ 2 = 1 := mul_right_cancel₀ g0 (by rw [← h, one_mul])
    exact v1 (by linear_combination v3 - v * h2)
  · exact mul_left_cancel₀ v0 (by
      rw [mul_one, ← sq]
      exact (mul_right_cancel₀ g0 h).symm)

/-- If `f` is irreducible of degree at least `3` and every permutation of its roots comes from an
automorphism of a splitting field, the field generated by one root has only the identity. -/
theorem all_permutations {K : Type u} [Field K] [CharZero K] {f : K[X]}
    (hf : Irreducible f) (h3 : 3 ≤ f.natDegree) {E : Type v} [Field E]
    [Algebra K E] (hE : IsSplittingField K E f)
    (hp : ∀ π : Equiv.Perm (f.rootSet E), ∃ σ : E ≃ₐ[K] E, ∀ a : f.rootSet E, σ a = π a) {a : E}
    (ha : a ∈ f.rootSet E) :
    finrank K K⟮a⟯ = f.natDegree ∧ ∀ σ : K⟮a⟯ ≃ₐ[K] K⟮a⟯, σ = 1 := by
  classical
  have ra : aeval a f = 0 := (mem_rootSet.1 ha).2
  have hi : IsIntegral K a := IsAlgebraic.isIntegral ⟨f, hf.ne_zero, ra⟩
  have hm := minpoly.eq_of_irreducible hf ra
  have hdeg : (minpoly K a).natDegree = f.natDegree := by
    rw [← hm, natDegree_mul_C (inv_ne_zero (leadingCoeff_ne_zero.2 hf.ne_zero))]
  refine ⟨by rw [adjoin.finrank hi, hdeg], fun σ => ?_⟩
  let g := AdjoinSimple.gen K a
  have rb : ((σ g : K⟮a⟯) : E) ∈ f.rootSet E := by
    refine mem_rootSet.2 ⟨hf.ne_zero, ?_⟩
    have h1 : aeval g f = 0 := Subtype.ext (by
      rw [show ((aeval g f : K⟮a⟯) : E) = aeval (g : E) f from (aeval_algHom_apply K⟮a⟯.val g f).symm]
      exact ra)
    have h2 : aeval (σ g) f = 0 := Roots.step1 σ h1
    rw [show (aeval ((σ g : K⟮a⟯) : E) f) = ((aeval (σ g) f : K⟮a⟯) : E) from
      aeval_algHom_apply K⟮a⟯.val (σ g) f, h2]
    rfl
  have key : ((σ g : K⟮a⟯) : E) = a := by
    by_contra hne
    set b := ((σ g : K⟮a⟯) : E)
    have card : (f.rootSet E).ncard = f.natDegree := by
      rw [← Nat.card_coe_set_eq, Nat.card_eq_fintype_card]
      exact card_rootSet_eq_natDegree hf.separable hE.splits
    obtain ⟨c, hc, hn⟩ := Set.exists_mem_notMem_of_ncard_lt_ncard (s := {a, b}) (t := f.rootSet E)
      ((Set.ncard_insert_le _ _).trans_lt (by rw [Set.ncard_singleton, card]; omega)) (Set.toFinite _)
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hn
    obtain ⟨τ, hτ⟩ := hp (Equiv.swap ⟨b, rb⟩ ⟨c, hc⟩)
    have h1 : τ a = a := by
      have := hτ ⟨a, ha⟩
      rwa [Equiv.swap_apply_of_ne_of_ne (fun h => hne (congrArg Subtype.val h).symm)
        fun h => hn.1 (congrArg Subtype.val h).symm] at this
    have h2 : τ b = c := by
      have := hτ ⟨b, rb⟩
      rwa [Equiv.swap_apply_left] at this
    have hle : K⟮a⟯ ≤ Roots.fixed τ := adjoin_simple_le_iff.2 h1
    have h3 : τ b = b := hle (σ g).2
    exact hn.2 (h2.symm.trans h3)
  have h' : σ.toAlgHom = AlgHom.id K K⟮a⟯ := by
    refine adjoin_algHom_ext K fun x hx => ?_
    obtain rfl : x = a := hx
    exact Subtype.ext key
  exact AlgEquiv.ext fun x => DFunLike.congr_fun h' x

/-- So this field has the degree of `f` and one automorphism. -/
theorem only_one (K : Type u) [Field K] [CharZero K] (f : K[X]) (hf : Irreducible f)
    (hd : f.natDegree = 6) (E : Type v) [Field E] [Algebra K E] (hE : IsSplittingField K E f)
    (hp : ∀ π : Equiv.Perm (f.rootSet E), ∃ σ : E ≃ₐ[K] E, ∀ a : f.rootSet E, σ a = π a)
    (a : E) (ha : a ∈ f.rootSet E) :
    finrank K K⟮a⟯ = 6 ∧ Nat.card (K⟮a⟯ ≃ₐ[K] K⟮a⟯) = 1 := by
  obtain ⟨h1, h2⟩ := all_permutations hf (by omega) hE hp ha
  exact ⟨h1.trans hd, Nat.card_eq_one_iff_unique.2 ⟨⟨fun σ τ => (h2 σ).trans (h2 τ).symm⟩, ⟨1⟩⟩⟩

theorem exists_only_one (K : Type u) [Field K] [CharZero K] (f : K[X]) (hf : Irreducible f)
    (hd : f.natDegree = 6) (E : Type v) [Field E] [Algebra K E] (hE : IsSplittingField K E f)
    (hp : ∀ π : Equiv.Perm (f.rootSet E), ∃ σ : E ≃ₐ[K] E, ∀ a : f.rootSet E, σ a = π a) :
    ∃ (L : Type v) (_ : Field L) (_ : Algebra K L), finrank K L = 6 ∧ Nat.card (L ≃ₐ[K] L) = 1 := by
  obtain ⟨x, hx⟩ := hE.splits.exists_eval_eq_zero (by
    rw [degree_map]
    intro h
    have := natDegree_eq_zero_iff_degree_le_zero.2 h.le
    omega)
  have ha : x ∈ f.rootSet E := mem_rootSet.2 ⟨hf.ne_zero, by rwa [eval_map_algebraMap] at hx⟩
  exact ⟨K⟮x⟯, inferInstance, inferInstance, only_one K f hf hd E hE hp x ha⟩

/-- There is an irreducible polynomial over `ℚ` of the degree `6` all of whose permutations of the roots
come from automorphisms of the splitting field. -/
theorem exists_all_permutations : ∃ f : ℚ[X], Irreducible f ∧ f.natDegree = 6 ∧
    ∃ (E : Type) (_ : Field E) (_ : Algebra ℚ E), IsSplittingField ℚ E f ∧
      ∀ π : Equiv.Perm (f.rootSet E), ∃ σ : E ≃ₐ[ℚ] E, ∀ a : f.rootSet E, σ a = π a := by
  classical
  obtain ⟨p, mon, deg, sep, top⟩ := Arche.Lessons.InverseGalois.Symmetric.realise 6 (by norm_num)
  let f := Arche.Lessons.InverseGalois.FrobeniusCycles.overQ p
  have dP : f.natDegree = 6 := by rw [← deg]; exact mon.natDegree_map _
  have hE : IsSplittingField ℚ f.SplittingField f := inferInstance
  have hp (π : Equiv.Perm (f.rootSet f.SplittingField)) :
      ∃ σ : f.SplittingField ≃ₐ[ℚ] f.SplittingField, ∀ a : f.rootSet f.SplittingField, σ a = π a := by
    have : π ∈ Arche.Lessons.InverseGalois.Symmetric.Γ p := top ▸ Subgroup.mem_top π
    obtain ⟨σ, rfl⟩ := this
    exact ⟨σ, fun a => rfl⟩
  refine ⟨f, ?_, dP, f.SplittingField, inferInstance, inferInstance, hE, hp⟩
  refine (Roots.step4 (by omega) hE (nodup_roots (sep.map))).1 fun a ha b hb => ?_
  obtain ⟨σ, hσ⟩ := hp (Equiv.swap ⟨a, ha⟩ ⟨b, hb⟩)
  exact ⟨σ, by rw [hσ ⟨a, ha⟩, Equiv.swap_apply_left]⟩

/-- A finite extension of a field of characteristic `0` is separable. -/
theorem sep_zero {K : Type u} {L : Type v} [Field K] [CharZero K] [Field L] [Algebra K L]
    [FiniteDimensional K L] : SepExt K L := fun a =>
  sepElt_iff.2 ⟨Algebra.IsAlgebraic.isAlgebraic a,
    (minpoly.irreducible (Algebra.IsIntegral.isIntegral a)).separable⟩

/-- Drill `dev.fld.symmetry.torsor.as-many-as-the-degree/numbers-of-symmetries-that-cannot-be`. Let `L` be
any field of degree `6` over `ℚ`. The number of its automorphisms is not `4` and not `5`; there are `6`
embeddings into `ℂ`; for each image the embeddings with this image are as many as the automorphisms; and
so this number divides `6`. The numbers `1`, `2`, `3` and `6` occur. Then the witnesses: `1` for the field
of one root of any irreducible polynomial of degree `6`, over any field of characteristic `0`, for which each permutation of the roots comes from
an automorphism of the splitting field, and there is such a polynomial; `2` for `ℚ(c)` with a real `c` such
that `c⁶ = 2`; `3` for `ℚ(c)` with any root `c` of `X⁶ + 2X³ + 4`; and `6` for the splitting field of
`X³ - 2`. -/
theorem numbers_of_symmetries_that_cannot_be :
    (∀ (L : Type u) [Field L] [Algebra ℚ L], finrank ℚ L = 6 →
      (Nat.card (L ≃ₐ[ℚ] L) ≠ 4 ∧ Nat.card (L ≃ₐ[ℚ] L) ≠ 5) ∧
      Nat.card (L →ₐ[ℚ] ℂ) = 6 ∧
      (∀ τ : L →ₐ[ℚ] ℂ,
        {τ' : L →ₐ[ℚ] ℂ | τ'.fieldRange = τ.fieldRange}.ncard = Nat.card (L ≃ₐ[ℚ] L)) ∧
      Nat.card (L ≃ₐ[ℚ] L) ∣ 6) ∧
    (∀ k ∈ ({1, 2, 3, 6} : Set ℕ), ∃ (L : Type) (_ : Field L) (_ : Algebra ℚ L), finrank ℚ L = 6 ∧
      Nat.card (L ≃ₐ[ℚ] L) = k) ∧
    ((∀ (K : Type u) [Field K] [CharZero K] (f : K[X]), Irreducible f → f.natDegree = 6 →
        ∀ (E : Type v) [Field E] [Algebra K E], IsSplittingField K E f →
        (∀ π : Equiv.Perm (f.rootSet E), ∃ σ : E ≃ₐ[K] E, ∀ a : f.rootSet E, σ a = π a) →
        ∀ a ∈ f.rootSet E, finrank K K⟮a⟯ = 6 ∧ Nat.card (K⟮a⟯ ≃ₐ[K] K⟮a⟯) = 1) ∧
      ∃ f : ℚ[X], Irreducible f ∧ f.natDegree = 6 ∧
        ∃ (E : Type) (_ : Field E) (_ : Algebra ℚ E), IsSplittingField ℚ E f ∧
          ∀ π : Equiv.Perm (f.rootSet E), ∃ σ : E ≃ₐ[ℚ] E, ∀ a : f.rootSet E, σ a = π a) ∧
    (∀ c : ℝ, c ^ 6 = 2 → finrank ℚ ℚ⟮c⟯ = 6 ∧ Nat.card (ℚ⟮c⟯ ≃ₐ[ℚ] ℚ⟮c⟯) = 2) ∧
    (∀ c : ℂ, c ^ 6 + 2 * c ^ 3 + 4 = 0 → finrank ℚ ℚ⟮c⟯ = 6 ∧ Nat.card (ℚ⟮c⟯ ≃ₐ[ℚ] ℚ⟮c⟯) = 3) ∧
    finrank ℚ (Spl (X ^ 3 - C 2)) = 6 ∧
      Nat.card (Spl (X ^ 3 - C 2) ≃ₐ[ℚ] Spl (X ^ 3 - C 2)) = 6 := by
  have h6 : (6 : ℕ) ≠ 0 := by norm_num
  have two (c : ℝ) (hc : c ^ 6 = 2) : finrank ℚ ℚ⟮c⟯ = 6 ∧ Nat.card (ℚ⟮c⟯ ≃ₐ[ℚ] ℚ⟮c⟯) = 2 :=
    ⟨(minpoly_root Nat.prime_two h6 (by exact_mod_cast hc)).2.2,
      card_even Nat.prime_two h6 (by decide) (by exact_mod_cast hc)⟩
  have six : finrank ℚ (Spl (X ^ 3 - C 2)) = 6 := by
    obtain ⟨c, -, hc⟩ := exists_root (n := 3) (p := 2) three_ne_zero (by norm_num)
    have h := AllOrNone.cube_six Nat.prime_two (c := c) (by exact_mod_cast hc)
    have e : (X ^ 3 - C 2 : ℚ[X]).rootSet ℂ = {z : ℂ | z ^ 3 = (2 : ℕ)} := by
      ext z
      rw [mem_rootSet_of_ne (X_pow_sub_C_ne_zero three_pos _)]
      simp [sub_eq_zero]
    rw [Spl, e]
    exact h
  have six' := (WhichPermutations.card_aut (X ^ 3 - C 2)).2.trans six
  refine ⟨fun L _ _ hL => ?_, fun k hk => ?_, ⟨only_one, exists_all_permutations⟩, two,
    fun c hc => three_symmetries hc, six, six'⟩
  · have : FiniteDimensional ℚ L := .of_finrank_pos (by omega)
    obtain ⟨-, -, -, dvd⟩ := HowMany.step1 ℚ L
    rw [hL] at dvd
    obtain ⟨r, a, hgen, -⟩ := Normal.generators (K := ℚ) (L := L)
    have h := (Torsor.step3 (Ω := ℂ) hgen fun i => IsAlgClosed.splits _).2 sep_zero
    rw [hL] at h
    exact ⟨⟨fun h => by rw [h] at dvd; omega, fun h => by rw [h] at dvd; omega⟩, h, one_place, dvd⟩
  · rcases hk with rfl | rfl | rfl | rfl
    · obtain ⟨f, hf, hd, E, _, _, hE, hp⟩ := exists_all_permutations
      exact exists_only_one ℚ f hf hd E hE hp
    · obtain ⟨c, -, hc⟩ := exists_root (n := 6) (p := 2) h6 (by norm_num)
      exact ⟨ℚ⟮c⟯, inferInstance, inferInstance, two c (by exact_mod_cast hc)⟩
    · obtain ⟨c, hc⟩ := IsAlgClosed.exists_pow_nat_eq (2 * NormalLattice.ω) three_pos
      exact ⟨ℚ⟮c⟯, inferInstance, inferInstance, three_symmetries (by
        linear_combination (c ^ 3 + 2 * NormalLattice.ω + 2) * hc + 4 * NormalLattice.ω_eq)⟩
    · exact ⟨Spl (X ^ 3 - C 2), inferInstance, inferInstance, six, six'⟩

/-! ### Is it Galois? -/

/-- In characteristic `0` a splitting field is a Galois extension. -/
theorem gal_split {K : Type u} {L : Type v} [Field K] [CharZero K] [Field L] [Algebra K L] {f : K[X]}
    (h : IsSplittingField K L f) : IsGal K L := by
  have : FiniteDimensional K L := IsSplittingField.finiteDimensional L f
  have : Normal K L := Normal.of_isSplittingField f
  have : IsGalois K L := ⟨⟩
  exact gal_iff.2.2 (IsGalois.card_aut_eq_finrank K L)

/-- If `b² = t` with `t` in `K`, then `K(b)` is a splitting field of `X² - t`. -/
theorem square_split {K : Type u} {E : Type v} [Field K] [Field E] [Algebra K E] {b : E} {t : K}
    (hb : b ^ 2 = algebraMap K E t) : IsSplittingField K K⟮b⟯ (X ^ 2 - C t) := by
  let g := AdjoinSimple.gen K b
  have hg : g ^ 2 = algebraMap K K⟮b⟯ t := Subtype.ext hb
  rw [isSplittingField_iff_intermediateField]
  constructor
  · have e : (X ^ 2 - C t : K[X]).map (algebraMap K K⟮b⟯) = (X - C g) * (X - C (-g)) := by
      rw [Polynomial.map_sub, Polynomial.map_pow, map_X, map_C, ← hg, C_pow, C_neg]
      ring
    rw [e]
    exact (Splits.X_sub_C _).mul (Splits.X_sub_C _)
  · refine top_le_iff.1 (BaseChange.gen_top K b ▸ adjoin.mono _ _ _ ?_)
    rintro x rfl
    exact mem_rootSet.2 ⟨X_pow_sub_C_ne_zero two_pos _, by simp [g, hg]⟩

/-- The number `√2` as an element of `ℚ(√2)`. -/
def t2 : ℚ⟮√(2 : ℝ)⟯ := ⟨√2, mem_adjoin_simple_self ℚ _⟩

/-- A real fourth root of `2` has the square `√2`. -/
theorem fourth_sq {c : ℝ} (hc : c ^ 4 = 2) : c ^ 2 = √2 := by
  rw [eq_comm, Real.sqrt_eq_iff_mul_self_eq (by norm_num) (sq_nonneg c)]
  linear_combination -hc

/-- `ℚ(√2)(c)` is a splitting field of `X² - √2` over `ℚ(√2)`, if `c² = √2`. -/
theorem second_step {c : ℝ} (hc : c ^ 2 = √2) :
    IsSplittingField ℚ⟮√(2 : ℝ)⟯ ℚ⟮√(2 : ℝ)⟯⟮c⟯ (X ^ 2 - C t2) :=
  square_split hc

/-- For a real fourth root `c` of `2` the field `ℚ(√2)(c)` is `ℚ(c)`. -/
theorem second_field {c : ℝ} (hc : c ^ 4 = 2) :
    ℚ⟮√(2 : ℝ)⟯⟮c⟯.restrictScalars ℚ = ℚ⟮c⟯ := by
  rw [adjoin_adjoin_left]
  refine le_antisymm (adjoin_le_iff.2 ?_) (adjoin.mono ℚ _ _ (by simp))
  rintro x (rfl | rfl)
  · exact fourth_sq hc ▸ pow_mem (mem_adjoin_simple_self ℚ c) 2
  · exact mem_adjoin_simple_self ℚ _

/-- The field of a real fourth root of `2` is not Galois over `ℚ`. -/
theorem fourth_not_gal {c : ℝ} (hc : c ^ 4 = 2) : ¬ IsGal ℚ ℚ⟮c⟯ := fun h => by
  obtain ⟨hd, hn⟩ := HowMany.step3 hc
  have : FiniteDimensional ℚ ℚ⟮c⟯ := .of_finrank_pos (by omega)
  have := gal_iff.2.1 h
  omega

/-- Drill `dev.fld.symmetry.torsor.as-many-as-the-degree/which-are-galois`, for every real `c` with `c⁴ = 2`.
The first, the second and the fourth extension are Galois, the third and the fifth are not. For the fourth
this is shown for every field with `8` elements over every field with `2` elements that it contains, and
there is one; for the fifth, for every such `K` and every such `b` in any larger field, and there are
such. Then the explanation: the first extension is a splitting field of `(X² - 2)(X² + 1)`, the second of
`X² - √2`, and `ℚ(√2)(c)` is the field `ℚ(c)`; every extension of finite fields is Galois, and the `q`
elements of a finite field are the roots of `X^q - X`, each of them once; `ic` is a root of `X⁴ - 2` that is
missing in `ℚ(c)`; and `b` is the only root of its minimal polynomial `X² - b²`, and the only automorphism is
the identity, though `K(b)` is a splitting field of this polynomial. -/
theorem which_are_galois :
    (∀ c : ℝ, c ^ 4 = 2 → IsGal ℚ (adjoin ℚ {s2, I}) ∧ IsGal ℚ⟮√(2 : ℝ)⟯ ℚ⟮√(2 : ℝ)⟯⟮c⟯ ∧
      ¬ IsGal ℚ ℚ⟮c⟯ ∧
      (∀ (K : Type u) (L : Type v) [Field K] [Field L] [Algebra K L], Nat.card K = 2 → Nat.card L = 8 →
        IsGal K L) ∧
      ∀ (K : Type u) (E : Type v) [Field K] [Field E] [Algebra K E] [CharP K 2] (b : E) (t : K),
        b ^ 2 = algebraMap K E t → (¬ ∃ x : K, x ^ 2 = t) → ¬ IsGal K K⟮b⟯) ∧
    ((∃ c : ℝ, 0 < c ∧ c ^ 4 = 2) ∧
      (∃ (K L : Type) (_ : Field K) (_ : Field L) (_ : Algebra K L), Nat.card K = 2 ∧ Nat.card L = 8) ∧
      ∃ (K E : Type) (_ : Field K) (_ : Field E) (_ : Algebra K E) (b : E) (t : K), CharP K 2 ∧
        b ^ 2 = algebraMap K E t ∧ ¬ ∃ x : K, x ^ 2 = t) ∧
    IsSplittingField ℚ (adjoin ℚ {s2, I}) ((X ^ 2 - 2) * (X ^ 2 + 1) : ℚ[X]) ∧
    (∀ c : ℝ, c ^ 4 = 2 → IsSplittingField ℚ⟮√(2 : ℝ)⟯ ℚ⟮√(2 : ℝ)⟯⟮c⟯ (X ^ 2 - C t2) ∧
      ℚ⟮√(2 : ℝ)⟯⟮c⟯.restrictScalars ℚ = ℚ⟮c⟯) ∧
    ((∀ (K : Type u) (L : Type v) [Field K] [Field L] [Algebra K L] [Finite L], IsGal K L) ∧
      ∀ (L : Type v) [Field L] [Fintype L],
        (X ^ Fintype.card L - X : L[X]).roots = Finset.univ.val) ∧
    (∀ c : ℝ, c ^ 4 = 2 → (I * c) ^ 4 = 2 ∧ I * c ∉ ℚ⟮(c : ℂ)⟯) ∧
    ∀ (K : Type u) (E : Type v) [Field K] [Field E] [Algebra K E] [CharP K 2] (b : E) (t : K),
      b ^ 2 = algebraMap K E t → (¬ ∃ x : K, x ^ 2 = t) →
      minpoly K b = X ^ 2 - C t ∧ (∀ y : E, aeval y (minpoly K b) = 0 ↔ y = b) ∧
      (∀ σ : K⟮b⟯ ≃ₐ[K] K⟮b⟯, σ = 1) ∧ IsSplittingField K K⟮b⟯ (X ^ 2 - C t) := by
  have p2 : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have fin (K : Type u) (L : Type v) [Field K] [Field L] [Algebra K L] [Finite L] : IsGal K L := by
    have : Finite K := Finite.of_injective _ (algebraMap K L).injective
    have : IsGalois K L := inferInstance
    exact gal_iff.2.2 (IsGalois.card_aut_eq_finrank K L)
  have first : IsSplittingField ℚ (adjoin ℚ {s2, I}) ((X ^ 2 - 2) * (X ^ 2 + 1) : ℚ[X]) := by
    have h := AllOrNone.squares_split (x := s2) (y := I) (a := 2) (b := -1) (by simpa using s2_sq)
      (by simp)
    have e : ((X ^ 2 - C 2) * (X ^ 2 - C (-1)) : ℚ[X]) = (X ^ 2 - 2) * (X ^ 2 + 1) := by
      rw [C_neg, C_1, sub_neg_eq_add]
      rfl
    rwa [e] at h
  have last (K : Type u) (E : Type v) [Field K] [Field E] [Algebra K E] [CharP K 2] (b : E) (t : K)
      (hb : b ^ 2 = algebraMap K E t) (ht : ¬ ∃ x : K, x ^ 2 = t) :
      minpoly K b = X ^ 2 - C t ∧ (∀ y : E, aeval y (minpoly K b) = 0 ↔ y = b) ∧
      (∀ σ : K⟮b⟯ ≃ₐ[K] K⟮b⟯, σ = 1) ∧ IsSplittingField K K⟮b⟯ (X ^ 2 - C t) := by
    have ht : ∀ s : K, s ^ 2 ≠ t := fun s hs => ht ⟨s, hs⟩
    obtain ⟨hi, hm, -, -⟩ := ConsistentChoices.pure (p := 2) hb ht
    let g := AdjoinSimple.gen K b
    have hg : g ^ 2 = algebraMap K K⟮b⟯ t := Subtype.ext hb
    have rg : aeval g (X ^ 2 - C t : K[X]) = 0 := by simp [hg]
    refine ⟨hm, fun y => ⟨fun h => ?_, by rintro rfl; exact minpoly.aeval K _⟩, fun σ => ?_, ?_⟩
    · exact ConsistentChoices.pure_root (hm ▸ h) (hm ▸ minpoly.aeval K b)
    · have h1 : σ g = g := ConsistentChoices.pure_root (Roots.step1 σ rg) rg
      have h2 : σ.toAlgHom = AlgHom.id K K⟮b⟯ := Generator.step1 (BaseChange.gen_top K b) h1
      exact AlgEquiv.ext fun x => DFunLike.congr_fun h2 x
    · exact square_split hb
  refine ⟨fun c hc => ⟨gal_split first, gal_split (second_step (fourth_sq hc)), fourth_not_gal hc,
      fun K L _ _ _ _ hL => ?_, fun K E _ _ _ _ b t hb ht h => ?_⟩, ⟨?_, ?_, ?_⟩, first,
    fun c hc => ⟨second_step (fourth_sq hc), second_field hc⟩, ⟨fin, fun L _ _ => FiniteField.roots_X_pow_card_sub_X L⟩,
    fun c hc => ⟨?_, fun h => ?_⟩, last⟩
  · have : Finite L := (Nat.card_pos_iff.1 (by omega)).2
    exact fin K L
  · obtain ⟨x, hx⟩ := h (AdjoinSimple.gen K b) fun σ => by rw [(last K E b t hb ht).2.2.1 σ]; rfl
    have hx : algebraMap K E x = b := congrArg Subtype.val hx
    exact ht ⟨x, (algebraMap K E).injective (by rw [map_pow, hx, hb])⟩
  · obtain ⟨c, c0, hc⟩ := exists_root (n := 4) (p := 2) (by norm_num) (by norm_num)
    exact ⟨c, c0, by exact_mod_cast hc⟩
  · exact ⟨ZMod 2, GaloisField 2 3, inferInstance, inferInstance, inferInstance, by simp, by
      rw [GaloisField.card 2 3 (by norm_num)]; norm_num⟩
  · have ht : ∀ x : RatFunc (ZMod 2), x ^ 2 ≠ RatFunc.X := SharedCount.no_root 2
    have irr : Irreducible (X ^ 2 - C RatFunc.X : (RatFunc (ZMod 2))[X]) :=
      irreducible_X_pow_sub_C_of_prime Nat.prime_two ht
    have := Fact.mk irr
    refine ⟨RatFunc (ZMod 2), AdjoinRoot (X ^ 2 - C RatFunc.X : (RatFunc (ZMod 2))[X]), inferInstance,
      inferInstance, inferInstance, AdjoinRoot.root _, RatFunc.X, inferInstance, ?_,
      fun ⟨x, hx⟩ => ht x hx⟩
    have h := AdjoinRoot.eval₂_root (X ^ 2 - C RatFunc.X : (RatFunc (ZMod 2))[X])
    rw [eval₂_sub, eval₂_pow, eval₂_X, eval₂_C, sub_eq_zero] at h
    exact h
  · rw [mul_pow, Complex.I_pow_four, one_mul]
    exact_mod_cast hc
  · have c0 : c ≠ 0 := by rintro rfl; norm_num at hc
    obtain ⟨r, hr⟩ := NoPreferredRoot.real_of_mem (S := {(c : ℂ)})
      (by rintro _ rfl; exact ⟨c, rfl⟩) h
    have := congrArg Complex.im hr
    simp at this
    exact c0 this.symm

/-- Drill `dev.fld.symmetry.torsor.as-many-as-the-degree/what-does-not-move`, for every real `c` with `c⁴ = 2`
and every complex `d` with `d³ = 2`; the field `EgCount.L` is `ℚ(√2, √3)`. The field of the elements that
every automorphism fixes has the degree `2`, `3` and `1` over `ℚ`. Then the explanation: `ℚ(c)` has the
automorphisms `c ↦ c` and `c ↦ -c` and no other, they fix `c² = √2`, one of them moves `c`, and the fixed field
is `ℚ(c²)`; `ℚ(d)` has only the identity, and everything is fixed; `ℚ(√2, √3)` has exactly one automorphism
for each choice of the two signs, and the extension is Galois. -/
theorem what_does_not_move :
    (∀ (c : ℝ) (d : ℂ), c ^ 4 = 2 → d ^ 3 = 2 →
      finrank ℚ (fixed ℚ ℚ⟮c⟯) = 2 ∧ finrank ℚ (fixed ℚ ℚ⟮d⟯) = 3 ∧ finrank ℚ (fixed ℚ EgCount.L) = 1) ∧
    ((∃ c : ℝ, 0 < c ∧ c ^ 4 = 2) ∧ ∃ d : ℝ, 0 < d ∧ d ^ 3 = 2) ∧
    (∀ (K : Type u) (L : Type v) [Field K] [Field L] [Algebra K L] (a : L),
      a ∈ fixed K L ↔ ∀ σ : L ≃ₐ[K] L, σ a = a) ∧
    (∀ c : ℝ, c ^ 4 = 2 → c ^ 2 = √2 ∧ ∀ g : ℚ⟮c⟯, (g : ℝ) = c →
      (∀ σ : ℚ⟮c⟯ ≃ₐ[ℚ] ℚ⟮c⟯, σ g = g ∨ σ g = -g) ∧ (∃! σ : ℚ⟮c⟯ ≃ₐ[ℚ] ℚ⟮c⟯, σ g = g) ∧
      (∃! σ : ℚ⟮c⟯ ≃ₐ[ℚ] ℚ⟮c⟯, σ g = -g) ∧ g ≠ -g ∧ fixed ℚ ℚ⟮c⟯ = ℚ⟮g ^ 2⟯) ∧
    (∀ d : ℂ, d ^ 3 = 2 → (∀ σ : ℚ⟮d⟯ ≃ₐ[ℚ] ℚ⟮d⟯, σ = 1) ∧ fixed ℚ ℚ⟮d⟯ = ⊤) ∧
    (∀ ε δ : ℤˣ, ∃! σ : EgCount.L ≃ₐ[ℚ] EgCount.L, σ EgCount.s2 = ((ε : ℤ) : EgCount.L) * EgCount.s2 ∧
      σ EgCount.s3 = ((δ : ℤ) : EgCount.L) * EgCount.s3) ∧
    (∀ σ : EgCount.L ≃ₐ[ℚ] EgCount.L, ∃ ε δ : ℤˣ, σ EgCount.s2 = ((ε : ℤ) : EgCount.L) * EgCount.s2 ∧
      σ EgCount.s3 = ((δ : ℤ) : EgCount.L) * EgCount.s3) ∧
    IsGal ℚ EgCount.L := by
  have cube (d : ℂ) (hd : d ^ 3 = 2) :
      (∀ σ : ℚ⟮d⟯ ≃ₐ[ℚ] ℚ⟮d⟯, σ = 1) ∧ fixed ℚ ℚ⟮d⟯ = ⊤ := by
    have h1 (σ : ℚ⟮d⟯ ≃ₐ[ℚ] ℚ⟮d⟯) : σ = 1 := by
      let g := AdjoinSimple.gen ℚ d
      have hg : g ^ 3 = 2 := Subtype.ext hd
      have h3 : σ g ^ 3 = 2 := by rw [← map_pow, hg, map_ofNat]
      have key : ((σ g : ℚ⟮d⟯) : ℂ) = d := by
        by_contra hn
        exact AllOrNone.one_cube_root Nat.prime_two (x := d) (by exact_mod_cast hd)
          ((congrArg Subtype.val h3).trans (show (2 : ℂ) = ((2 : ℕ) : ℂ) by norm_num)) hn (σ g).2
      have h2 : σ.toAlgHom = AlgHom.id ℚ ℚ⟮d⟯ :=
        Generator.step1 (BaseChange.gen_top ℚ d) (Subtype.ext key)
      exact AlgEquiv.ext fun x => DFunLike.congr_fun h2 x
    exact ⟨h1, eq_top_iff.2 fun x _ σ => by rw [h1 σ]; rfl⟩
  refine ⟨fun c d hc hd => ⟨?_, ?_, ?_⟩, ⟨?_, ?_⟩, fun K L _ _ _ a => Iff.rfl,
    fun c hc => ⟨fourth_sq hc, fun g hg => ?_⟩, cube, SharedSigns.all_signs, SharedSigns.signs, ?_⟩
  · obtain ⟨h1, h2⟩ := HowMany.step3 hc
    have : FiniteDimensional ℚ ℚ⟮c⟯ := .of_finrank_pos (by omega)
    have h := (HowMany.step1 ℚ ℚ⟮c⟯).2.2.1
    rw [h1, h2] at h
    omega
  · rw [(cube d hd).2, finrank_top']
    exact AllOrNone.cube_degree Nat.prime_two (by exact_mod_cast hd)
  · have h := (HowMany.step1 ℚ EgCount.L).2.2.1
    rw [EgCount.degree_L, SharedSigns.card] at h
    omega
  · obtain ⟨c, c0, hc⟩ := exists_root (n := 4) (p := 2) (by norm_num) (by norm_num)
    exact ⟨c, c0, by exact_mod_cast hc⟩
  · obtain ⟨c, c0, hc⟩ := exists_root (n := 3) (p := 2) (by norm_num) (by norm_num)
    exact ⟨c, c0, by exact_mod_cast hc⟩
  · obtain rfl : g = AdjoinSimple.gen ℚ c := Subtype.ext hg
    set g := AdjoinSimple.gen ℚ c
    obtain ⟨h1, h2⟩ := HowMany.step3 hc
    have fd : FiniteDimensional ℚ ℚ⟮c⟯ := .of_finrank_pos (by omega)
    have c0 : c ≠ 0 := by rintro rfl; norm_num at hc
    have hg4 : g ^ 4 = 2 := Subtype.ext hc
    have hne : g ≠ -g := fun h => by
      have h : c = -c := congrArg Subtype.val h
      exact c0 (by linarith)
    have im (σ : ℚ⟮c⟯ ≃ₐ[ℚ] ℚ⟮c⟯) : σ g = g ∨ σ g = -g := by
      have h : ((σ g : ℚ⟮c⟯) : ℝ) ^ 4 = c ^ 4 := by
        rw [hc]
        exact congrArg Subtype.val (show σ g ^ 4 = 2 by rw [← map_pow, hg4, map_ofNat])
      rcases (even_roots four_ne_zero (by decide) _ _).1 h with e | e
      exacts [.inl (Subtype.ext e), .inr (Subtype.ext e)]
    have det {σ τ : ℚ⟮c⟯ ≃ₐ[ℚ] ℚ⟮c⟯} (h : σ g = τ g) : σ = τ := by
      have h2 : σ.toAlgHom = τ.toAlgHom := Generator.step1 (BaseChange.gen_top ℚ c) h
      exact AlgEquiv.ext fun x => DFunLike.congr_fun h2 x
    have ex : ∃ σ : ℚ⟮c⟯ ≃ₐ[ℚ] ℚ⟮c⟯, σ g = -g := by
      by_contra hn
      have : Subsingleton (ℚ⟮c⟯ ≃ₐ[ℚ] ℚ⟮c⟯) := ⟨fun σ τ => det
        (((im σ).resolve_right fun h => hn ⟨σ, h⟩).trans
          ((im τ).resolve_right fun h => hn ⟨τ, h⟩).symm)⟩
      have := Nat.card_eq_one_iff_unique.2 ⟨this, ⟨(1 : ℚ⟮c⟯ ≃ₐ[ℚ] ℚ⟮c⟯)⟩⟩
      omega
    refine ⟨im, ⟨1, rfl, fun τ h => det h⟩, ?_, hne, ?_⟩
    · obtain ⟨σ, hσ⟩ := ex
      exact ⟨σ, hσ, fun τ h => det (h.trans hσ.symm)⟩
    · have hle : ℚ⟮g ^ 2⟯ ≤ fixed ℚ ℚ⟮c⟯ := adjoin_simple_le_iff.2 fun σ => by
        change σ (g ^ 2) = g ^ 2
        rw [map_pow]
        rcases im σ with e | e <;> rw [e]
        exact neg_sq g
      have h := (HowMany.step1 ℚ ℚ⟮c⟯).2.2.1
      rw [h1, h2] at h
      have d2 : finrank ℚ ℚ⟮g ^ 2⟯ = 2 :=
        (OneRoot.square (K := ℚ) FalseExtend.ns2 (s := g ^ 2) (by
          rw [← pow_mul, map_ofNat]; exact hg4)).2.2
      exact (eq_of_le_of_finrank_eq hle (by omega)).symm
  · exact gal_iff.2.2 (by rw [SharedSigns.card, EgCount.degree_L])

/-! ### Use all images -/

/-- Drill `dev.fld.symmetry.torsor.as-many-as-the-degree/polynomial-from-the-images`. The field `EgCount.L` is
`ℚ(√2, √3)`, and `B` is the set of the images of `√2 + √3` under its automorphisms. There are four images,
and the product of the factors `X - b` is `X⁴ + uX² + v` exactly for `u = -10` and `v = 1`. Then the
explanation: the images are the numbers `±√2 ± √3`, and the steps of the calculation. -/
theorem polynomial_from_the_images :
    (∀ B : Finset EgCount.L,
      (∀ b, b ∈ B ↔ ∃ σ : EgCount.L ≃ₐ[ℚ] EgCount.L, σ (EgCount.s2 + EgCount.s3) = b) →
      B.card = 4 ∧ ∀ u v : ℚ, (∏ b ∈ B, (X - C b) : EgCount.L[X]) =
        (X ^ 4 + C u * X ^ 2 + C v : ℚ[X]).map (algebraMap ℚ EgCount.L) ↔ u = -10 ∧ v = 1) ∧
    (∃ B : Finset EgCount.L,
      ∀ b, b ∈ B ↔ ∃ σ : EgCount.L ≃ₐ[ℚ] EgCount.L, σ (EgCount.s2 + EgCount.s3) = b) ∧
    (∀ b : EgCount.L, (∃ σ : EgCount.L ≃ₐ[ℚ] EgCount.L, σ (EgCount.s2 + EgCount.s3) = b) ↔
      ((b : ℝ) = √2 + √3 ∨ (b : ℝ) = √2 - √3 ∨ (b : ℝ) = -√2 + √3 ∨ (b : ℝ) = -√2 - √3)) ∧
    ((X - C √2 - C √3) * (X - C √2 + C √3) = ((X - C √2) ^ 2 - 3 : ℝ[X]) ∧
      ((X - C √2) ^ 2 - 3 : ℝ[X]) = X ^ 2 - 2 * C √2 * X - 1 ∧
      (X + C √2 - C √3) * (X + C √2 + C √3) = (X ^ 2 + 2 * C √2 * X - 1 : ℝ[X])) ∧
    (X ^ 2 - 2 * C √2 * X - 1) * (X ^ 2 + 2 * C √2 * X - 1) = ((X ^ 2 - 1) ^ 2 - 8 * X ^ 2 : ℝ[X]) ∧
    ((X ^ 2 - 1) ^ 2 - 8 * X ^ 2 : ℝ[X]) = X ^ 4 - 10 * X ^ 2 + 1 := by
  classical
  have q2 : (C √2 : ℝ[X]) ^ 2 = 2 := by rw [← C_pow, Real.sq_sqrt (by norm_num)]; rfl
  have q3 : (C √3 : ℝ[X]) ^ 2 = 3 := by rw [← C_pow, Real.sq_sqrt (by norm_num)]; rfl
  have im (b : EgCount.L) : (∃ σ : EgCount.L ≃ₐ[ℚ] EgCount.L, σ (EgCount.s2 + EgCount.s3) = b) ↔
      b ∈ Finset.univ.image FalseSymmetric.number := by
    simp only [Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨σ, rfl⟩
      obtain ⟨ε, δ, h2, h3⟩ := SharedSigns.signs σ
      exact ⟨(ε, δ), by rw [map_add, h2, h3]; rfl⟩
    · rintro ⟨⟨ε, δ⟩, rfl⟩
      obtain ⟨σ, ⟨h2, h3⟩, -⟩ := SharedSigns.all_signs ε δ
      exact ⟨σ, by rw [map_add, h2, h3]; rfl⟩
  have prod : (∏ b ∈ Finset.univ.image FalseSymmetric.number, (X - C b) : EgCount.L[X]) =
      X ^ 4 - 10 * X ^ 2 + 1 := by
    rw [Finset.prod_image FalseSymmetric.number_injective.injOn, Fintype.prod_prod_type]
    have h2 : (C EgCount.s2 : EgCount.L[X]) ^ 2 = 2 := by rw [← C_pow, EgCount.sq_s2]; rfl
    have h3 : (C EgCount.s3 : EgCount.L[X]) ^ 2 = 3 := by rw [← C_pow, EgCount.sq_s3]; rfl
    simp only [FalseSymmetric.number, UnitsInt.univ, Finset.prod_insert (show (1 : ℤˣ) ∉ ({-1} : Finset ℤˣ) by decide),
      Finset.prod_singleton, Units.val_one, Units.val_neg, Int.cast_one, Int.cast_neg, one_mul, neg_mul,
      C_add, C_neg]
    generalize (C EgCount.s2 : EgCount.L[X]) = x at *
    generalize (C EgCount.s3 : EgCount.L[X]) = y at *
    linear_combination (x ^ 2 + 2 - 2 * y ^ 2 - 2 * X ^ 2) * h2 + (y ^ 2 + 3 - 4 - 2 * X ^ 2) * h3
  refine ⟨fun B hB => ?_, ⟨_, fun b => (im b).symm⟩, fun b => ?_, ⟨?_, ?_, ?_⟩, ?_, by ring⟩
  · obtain rfl : B = Finset.univ.image FalseSymmetric.number := Finset.ext fun b => (hB b).trans (im b)
    refine ⟨by rw [Finset.card_image_of_injective _ FalseSymmetric.number_injective]; decide,
      fun u v => ?_⟩
    have e : (X ^ 4 - 10 * X ^ 2 + 1 : EgCount.L[X]) =
        (X ^ 4 + C (-10) * X ^ 2 + C 1 : ℚ[X]).map (algebraMap ℚ EgCount.L) := by
      simp [sub_eq_add_neg]
      rfl
    rw [prod, e, (Polynomial.map_injective _ (algebraMap ℚ EgCount.L).injective).eq_iff]
    refine ⟨fun h => ?_, by rintro ⟨rfl, rfl⟩; rfl⟩
    have h2 := congrArg (fun p : ℚ[X] => p.coeff 2) h
    have h0 := congrArg (fun p : ℚ[X] => p.coeff 0) h
    simp [coeff_X_pow, coeff_one] at h2 h0
    exact ⟨h2.symm, h0.symm⟩
  · rw [im]
    simp only [Finset.mem_image, Finset.mem_univ, true_and, Prod.exists]
    constructor
    · rintro ⟨ε, δ, rfl⟩
      rcases Int.units_eq_one_or ε with rfl | rfl <;> rcases Int.units_eq_one_or δ with rfl | rfl <;>
        simp [FalseSymmetric.number, sub_eq_add_neg]
    · rintro (h | h | h | h)
      · exact ⟨1, 1, Subtype.ext (by rw [h]; simp [FalseSymmetric.number])⟩
      · exact ⟨1, -1, Subtype.ext (by rw [h]; simp [FalseSymmetric.number, sub_eq_add_neg])⟩
      · exact ⟨-1, 1, Subtype.ext (by rw [h]; simp [FalseSymmetric.number])⟩
      · exact ⟨-1, -1, Subtype.ext (by rw [h]; simp [FalseSymmetric.number, sub_eq_add_neg])⟩
  · linear_combination -q3
  · linear_combination q2
  · linear_combination q2 - q3
  · linear_combination -4 * X ^ 2 * q2

/-- Drill `dev.fld.symmetry.torsor.as-many-as-the-degree/nobody-fixes-it`. If `L/K` is a finite Galois
extension and only the identity fixes `a`, then `a` generates `L` over `K`. Then the explanation:
different automorphisms send `a` to different elements, so there are `[L : K]` images; all of them are
roots of the minimal polynomial of `a`, and this has at least the degree `[L : K]`. -/
theorem nobody_fixes_it (K : Type u) (L : Type v) [Field K] [Field L] [Algebra K L]
    [FiniteDimensional K L] (gal : IsGal K L) (a : L) (ha : ∀ σ : L ≃ₐ[K] L, σ a = a → σ = 1) :
    K⟮a⟯ = ⊤ ∧
    (∀ g h : L ≃ₐ[K] L, g a = h a → (h⁻¹ * g) a = a ∧ g = h) ∧
    (Set.range fun σ : L ≃ₐ[K] L => σ a).ncard = finrank K L ∧
    (∀ σ : L ≃ₐ[K] L, aeval (σ a) (minpoly K a) = 0) ∧
    finrank K L ≤ (minpoly K a).natDegree := by
  have hi : IsIntegral K a := Algebra.IsIntegral.isIntegral a
  have inj (g h : L ≃ₐ[K] L) (e : g a = h a) : (h⁻¹ * g) a = a ∧ g = h := by
    have h1 : (h⁻¹ * g) a = a := by
      change h.symm (g a) = a
      rw [e, h.symm_apply_apply]
    exact ⟨h1, (inv_mul_eq_one.1 (ha _ h1)).symm⟩
  have card : (Set.range fun σ : L ≃ₐ[K] L => σ a).ncard = finrank K L := by
    rw [← gal_iff.2.1 gal]
    exact Nat.card_range_of_injective fun g h e => (inj g h e).2
  have root (σ : L ≃ₐ[K] L) : aeval (σ a) (minpoly K a) = 0 := Roots.step1 σ (minpoly.aeval K a)
  have le : finrank K L ≤ (minpoly K a).natDegree := by
    rw [← card]
    have sub : (Set.range fun σ : L ≃ₐ[K] L => σ a) ⊆ (minpoly K a).rootSet L := by
      rintro _ ⟨σ, rfl⟩
      exact mem_rootSet.2 ⟨minpoly.ne_zero hi, root σ⟩
    refine (Set.ncard_le_ncard sub (rootSet_finite _ L)).trans ?_
    classical
    rw [rootSet_def, Set.ncard_coe_finset, aroots_def]
    exact (Multiset.toFinset_card_le _).trans ((card_roots' _).trans natDegree_map_le)
  refine ⟨?_, inj, card, root, le⟩
  refine eq_of_le_of_finrank_le le_top ?_
  rw [finrank_top', adjoin.finrank hi]
  exact le

/-- Drill `dev.fld.symmetry.torsor.as-many-as-the-degree/two-steps-fault`. For all finite Galois extensions
`M/K` and `L/M` the lines 1, 2 and 4 are true. Line 3 does not follow and the claim is false:
`ℚ ⊆ ℚ(√2) ⊆ ℚ(√2)(c)` with a real `c` such that `c⁴ = 2` satisfies the lines 1 and 2, with `f = X² - 2` and
`g = X² - √2`, and `L/K` is neither normal nor Galois. Here `g` is not a polynomial over `ℚ`. If the
polynomial `g` has its coefficients in `K`, line 3 is true. -/
theorem two_steps_fault :
    (∀ (K : Type u) (M : Type v) (L : Type w) [Field K] [Field M] [Field L] [Algebra K M] [Algebra M L]
        [Algebra K L] [IsScalarTower K M L] [FiniteDimensional K M] [FiniteDimensional M L],
      IsGal K M → IsGal M L →
      ((∃ f : K[X], f ≠ 0 ∧ IsSplittingField K M f) ∧ ∃ g : M[X], g ≠ 0 ∧ IsSplittingField M L g) ∧
      (∀ (f : K[X]) (g : M[X]), f ≠ 0 → g ≠ 0 → IsSplittingField K M f → IsSplittingField M L g →
        adjoin K (f.rootSet L ∪ g.rootSet L) = ⊤) ∧
      (∀ f h : K[X], f ≠ 0 → h ≠ 0 → IsSplittingField K M f →
        IsSplittingField M L (h.map (algebraMap K M)) → IsSplittingField K L (f * h) ∧ IsNormal K L) ∧
      SepExt M L ∧ SepExt K M ∧ SepExt K L) ∧
    ∀ c : ℝ, c ^ 4 = 2 →
      (IsGal ℚ ℚ⟮√(2 : ℝ)⟯ ∧ IsGal ℚ⟮√(2 : ℝ)⟯ ℚ⟮√(2 : ℝ)⟯⟮c⟯) ∧
      (IsSplittingField ℚ ℚ⟮√(2 : ℝ)⟯ (X ^ 2 - C 2) ∧
        IsSplittingField ℚ⟮√(2 : ℝ)⟯ ℚ⟮√(2 : ℝ)⟯⟮c⟯ (X ^ 2 - C t2)) ∧
      ¬ IsNormal ℚ ℚ⟮√(2 : ℝ)⟯⟮c⟯ ∧ ¬ IsGal ℚ ℚ⟮√(2 : ℝ)⟯⟮c⟯ ∧
      (¬ ∃ h : ℚ[X], h.map (algebraMap ℚ ℚ⟮√(2 : ℝ)⟯) = X ^ 2 - C t2) ∧
      ℚ⟮√(2 : ℝ)⟯⟮c⟯.restrictScalars ℚ = ℚ⟮c⟯ := by
  refine ⟨fun K M L _ _ _ _ _ _ _ _ _ hM hL => ?_, fun c hc => ?_⟩
  · have fd : FiniteDimensional K L := FiniteDimensional.trans K M L
    obtain ⟨nM, sM⟩ := gal_iff.1.1 hM
    obtain ⟨nL, sL⟩ := gal_iff.1.1 hL
    obtain ⟨f, f0, hf⟩ := Normal.step1 nM
    obtain ⟨g, g0, hg⟩ := Normal.step1 nL
    refine ⟨⟨⟨f, ne_zero_of_natDegree_gt f0, hf⟩, g, ne_zero_of_natDegree_gt g0, hg⟩,
      fun f g f0 g0 hf hg => ?_, fun f h f0 h0 hf hh => ?_, sL, sM,
      RootsCoincide.separable_in_steps.1.2.2.1 K M L sM sL⟩
    · let T := adjoin K (f.rootSet L ∪ g.rootSet L)
      have tM : adjoin K (f.rootSet M) = ⊤ := (isSplittingField_iff_intermediateField.1 hf).2
      have tL : adjoin M (g.rootSet L) = ⊤ := (isSplittingField_iff_intermediateField.1 hg).2
      have hT (m : M) : algebraMap M L m ∈ T := by
        have : (⊤ : IntermediateField K M) ≤ T.comap (IsScalarTower.toAlgHom K M L) := by
          rw [← tM, adjoin_le_iff]
          intro x hx
          refine subset_adjoin K _ (.inl (mem_rootSet.2 ⟨f0, ?_⟩))
          change aeval (algebraMap M L x) f = 0
          rw [aeval_algebraMap_apply, (mem_rootSet.1 hx).2, map_zero]
        exact this (mem_top (x := m))
      let T' : IntermediateField M L := { T.toSubfield with algebraMap_mem' := hT }
      have h2 : (⊤ : IntermediateField M L) ≤ T' := by
        rw [← tL, adjoin_le_iff]
        exact fun x hx => subset_adjoin K (f.rootSet L ∪ g.rootSet L) (.inr hx)
      exact eq_top_iff.2 fun x _ => h2 (mem_top (x := x))
    · have hs := EqualDegrees.splitting h0 f0 hf hh
      rw [mul_comm] at hs
      have : Normal K L := Normal.of_isSplittingField (f * h)
      refine ⟨hs, inferInstance, fun p hp ⟨a, ha⟩ => ?_⟩
      exact (this.splits a).of_dvd
        (Polynomial.map_ne_zero (minpoly.ne_zero (Algebra.IsIntegral.isIntegral a)))
        (Polynomial.map_dvd _ (minpoly.eq_of_irreducible hp ha ▸ dvd_mul_right _ _))
  · have c2 := fourth_sq hc
    have hs := second_step c2
    have hG : IsSplittingField ℚ ℚ⟮√(2 : ℝ)⟯ (X ^ 2 - C 2) :=
      square_split (by rw [Real.sq_sqrt (by norm_num), map_ofNat])
    have res : ℚ⟮√(2 : ℝ)⟯⟮c⟯.restrictScalars ℚ = ℚ⟮c⟯ := second_field hc
    have ng : ¬ IsGal ℚ ℚ⟮√(2 : ℝ)⟯⟮c⟯ := by
      have h := fourth_not_gal hc
      rw [← res] at h
      exact h
    have : FiniteDimensional ℚ ℚ⟮√(2 : ℝ)⟯⟮c⟯ := by
      have : FiniteDimensional ℚ ℚ⟮c⟯ := .of_finrank_pos (by rw [(HowMany.step3 hc).1]; norm_num)
      rw [← res] at this
      exact this
    refine ⟨⟨gal_split hG, gal_split hs⟩, ⟨hG, hs⟩, fun h => ng (gal_iff.1.2 ⟨h, sep_zero⟩), ng, ?_, res⟩
    rintro ⟨h, hh⟩
    have h0 := congrArg (fun p : ℚ⟮√(2 : ℝ)⟯[X] => p.coeff 0) hh
    simp only [coeff_map, coeff_sub, coeff_X_pow, coeff_C_zero] at h0
    have h1 : ((h.coeff 0 : ℚ) : ℝ) = -√2 := by
      have := congrArg Subtype.val h0
      simpa [t2] using this
    exact irrational_sqrt_two ⟨-h.coeff 0, by push_cast; linarith⟩

end

end Arche.Drills.Items.AsManyAsDegree
