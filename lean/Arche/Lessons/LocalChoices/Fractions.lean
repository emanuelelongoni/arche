import Arche.Lessons.Sheaves.Spec
import Arche.Lessons.Sheaves.Cech

/-! # top.choices.fractions.proof: fractions on a spectrum leave nothing behind

The rings `R_f`, the restrictions `res` and the sheaf of fractions (`Model`) are those of the
certificate of `top.sheaves.spec`, and the cohomology of a cover is that of `top.sheaves.cech`. -/

open PrimeSpectrum TopologicalSpace
namespace Arche.Lessons.LocalChoices.Fractions
open Arche.Lessons.Sheaves Arche.Lessons.Sheaves.Spec

variable {R : Type} [CommRing R] {m : ℕ}

/-- An element of `R_{hf} = (R_f)_h` is an element of `R_f` divided by a power of `h`. -/
lemma clear {f h : R} (z : Localization.Away (h * f)) :
    ∃ (n : ℕ) (a : Localization.Away f),
      algebraMap R _ h ^ n * z = res (mul_right_le h f) a := by
  let := (res (mul_right_le h f)).toRingHom.toAlgebra
  have := away_over (mul_right_le h f)
  obtain ⟨n, a, ha⟩ := IsLocalization.Away.surj (algebraMap R (Localization.Away f) (h * f)) z
  have ha' : z * algebraMap R _ (h * f) ^ n = res (mul_right_le h f) a := by
    rw [← (res (mul_right_le h f)).commutes]; exact ha
  obtain ⟨u, hu⟩ := IsLocalization.Away.algebraMap_isUnit (S := Localization.Away f) f
  have e : res (mul_right_le h f) (↑u⁻¹ : Localization.Away f) * algebraMap R _ f = 1 := by
    rw [← (res (mul_right_le h f)).commutes, ← map_mul, ← hu, Units.inv_mul, map_one]
  refine ⟨n, a * (↑u⁻¹) ^ n, ?_⟩
  rw [map_mul, ← ha', map_pow, map_mul, mul_pow]
  linear_combination (-algebraMap R _ h ^ n * z) * congrArg (· ^ n) e +
    (algebraMap R _ h ^ n * z) * (mul_pow (res (mul_right_le h f) (↑u⁻¹ : Localization.Away f))
      (algebraMap R _ f) n)

/-- If the image of `x ∈ R_f` in `R_{fh} = (R_f)_h` is `0`, a power of `h` kills `x`. -/
lemma kill {f h : R} (x : Localization.Away f) (hx : res (mul_left_le f h) x = 0) :
    ∃ n : ℕ, algebraMap R _ h ^ n * x = 0 := by
  let := (res (mul_left_le f h)).toRingHom.toAlgebra
  have := away_over (mul_left_le f h)
  obtain ⟨n, hn⟩ := IsLocalization.Away.exists_of_eq
    (S := Localization.Away (f * h)) (algebraMap R (Localization.Away f) (f * h))
    (hx.trans (map_zero (res (mul_left_le f h))).symm)
  refine ⟨n, ((IsLocalization.Away.algebraMap_isUnit (S := Localization.Away f) f).pow n
    ).mul_left_cancel ?_⟩
  rw [mul_zero] at hn ⊢
  rw [← hn, map_mul, mul_pow, mul_assoc]

/-- The three inclusions of the triple intersection. -/
lemma le₁ (f g h : R) : basicOpen (f * g * h) ≤ basicOpen (f * g) := mul_left_le _ _
lemma le₂ (f g h : R) : basicOpen (f * g * h) ≤ basicOpen (g * h) := by
  rw [mul_assoc]; exact mul_right_le _ _
lemma le₃ (f g h : R) : basicOpen (f * g * h) ≤ basicOpen (f * h) := by
  rw [mul_right_comm]; exact mul_left_le _ _

/-- The cocycle rule `s_{ij} + s_{jk} = s_{ik}` in `R_{f_i f_j f_k}`. -/
def Cocycle (f : Fin m → R) (s : ∀ i j, Localization.Away (f i * f j)) : Prop :=
  ∀ i j k, res (le₁ (f i) (f j) (f k)) (s i j) + res (le₂ (f i) (f j) (f k)) (s j k) =
    res (le₃ (f i) (f j) (f k)) (s i k)

/-- Step 1. Clear one denominator, with one exponent for all indices. -/
lemma step1 (f : Fin m → R) (s : ∀ i j, Localization.Away (f i * f j)) (hs : Cocycle f s) :
    ∃ (N : ℕ) (a : ∀ _ i : Fin m, Localization.Away (f i)),
      (∀ k i, algebraMap R _ (f k) ^ N * s k i = res (mul_right_le (f k) (f i)) (a k i)) ∧
      ∀ i j k, algebraMap R _ (f k) ^ N * (algebraMap R _ (f k) ^ N * s i j
        - res (mul_right_le (f i) (f j)) (a k j) + res (mul_left_le (f i) (f j)) (a k i)) = 0 := by
  choose n₁ a₁ h₁ using fun k i => clear (s k i)
  let n := Finset.univ.sup fun x : Fin m × Fin m => n₁ x.1 x.2
  have hn (k i) : n₁ k i ≤ n := Finset.le_sup (f := fun x : Fin m × Fin m => n₁ x.1 x.2)
    (Finset.mem_univ (k, i))
  let a' (k i : Fin m) : Localization.Away (f i) := algebraMap R _ (f k) ^ (n - n₁ k i) * a₁ k i
  have h' (k i) : algebraMap R _ (f k) ^ n * s k i = res (mul_right_le (f k) (f i)) (a' k i) := by
    rw [map_mul, map_pow, AlgHom.commutes, ← h₁, ← mul_assoc, ← pow_add, Nat.sub_add_cancel (hn k i)]
  -- In the triple ring the difference is `f_k ^ n (s_{ij} - s_{kj} + s_{ki}) = 0`.
  have zero (i j k) : res (mul_left_le (f i * f j) (f k)) (algebraMap R _ (f k) ^ n * s i j
      - res (mul_right_le (f i) (f j)) (a' k j) + res (mul_left_le (f i) (f j)) (a' k i)) = 0 := by
    have p : basicOpen (f i * f j * f k) ≤ basicOpen (f k * f i * f j) := by
      rw [mul_assoc, mul_comm (f k * f i), mul_comm (f k), mul_left_comm]
    have rule := congrArg (res p) (hs k i j)
    rw [map_add, res_res, res_res, res_res] at rule
    have e₁ := congrArg (res ((le₂ (f i) (f j) (f k)).trans
      (by rw [mul_comm] : basicOpen (f j * f k) ≤ basicOpen (f k * f j)))) (h' k j)
    have e₂ := congrArg (res ((le₃ (f i) (f j) (f k)).trans
      (by rw [mul_comm] : basicOpen (f i * f k) ≤ basicOpen (f k * f i)))) (h' k i)
    rw [map_mul, map_pow, AlgHom.commutes, res_res] at e₁ e₂
    rw [map_add, map_sub, map_mul, map_pow, AlgHom.commutes, res_res, res_res]
    linear_combination algebraMap R _ (f k) ^ n * rule + e₁ - e₂
  choose n₂ h₂ using fun i j k => kill _ (zero i j k)
  let n' := Finset.univ.sup fun x : Fin m × Fin m × Fin m => n₂ x.1 x.2.1 x.2.2
  have hn' (i j k) : n₂ i j k ≤ n' := Finset.le_sup
    (f := fun x : Fin m × Fin m × Fin m => n₂ x.1 x.2.1 x.2.2) (Finset.mem_univ (i, j, k))
  refine ⟨max n n', fun k i => algebraMap R _ (f k) ^ (max n n' - n) * a' k i, fun k i => ?_,
    fun i j k => ?_⟩
  · rw [map_mul, map_pow, AlgHom.commutes, ← h', ← mul_assoc, ← pow_add,
      Nat.sub_add_cancel (le_max_left _ _)]
  · obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le ((hn' i j k).trans (le_max_right n n'))
    obtain ⟨e, he⟩ := Nat.exists_eq_add_of_le (le_max_left n n')
    have he' : max n n' - n = e := by omega
    simp only [map_mul, map_pow, AlgHom.commutes, he']
    have q : algebraMap R (Localization.Away (f i * f j)) (f k) ^ max n n' =
      algebraMap R _ (f k) ^ n₂ i j k * algebraMap R _ (f k) ^ d := by rw [hd, pow_add]
    have q' : algebraMap R (Localization.Away (f i * f j)) (f k) ^ max n n' =
      algebraMap R _ (f k) ^ n * algebraMap R _ (f k) ^ e := by rw [he, pow_add]
    calc _ = algebraMap R (Localization.Away (f i * f j)) (f k) ^ max n n' *
          (algebraMap R _ (f k) ^ e * (algebraMap R _ (f k) ^ n * s i j
          - res (mul_right_le (f i) (f j)) (a' k j) + res (mul_left_le (f i) (f j)) (a' k i))) := by
            congr 1; rw [q']; ring
      _ = 0 := by
            rw [q]
            linear_combination (algebraMap R _ (f k) ^ d * algebraMap R _ (f k) ^ e) * h₂ i j k

/-- Step 2. Weights with the sum one: no prime ideal contains all `f_k`. -/
lemma step2 (f : Fin m → R) (hf : ⨆ i, basicOpen (f i) = ⊤) (N : ℕ) :
    ∃ b : Fin m → R, ∑ k, b k * f k ^ (2 * N) = 1 := by
  have top : Ideal.span (Set.range fun k => f k ^ (2 * N)) = ⊤ := by
    by_contra hne
    obtain ⟨M, hM, le⟩ := Ideal.exists_le_maximal _ hne
    have prime := hM.isPrime
    have hP : (⟨M, prime⟩ : PrimeSpectrum R) ∈ ⨆ i, basicOpen (f i) := hf ▸ trivial
    obtain ⟨i, hi⟩ := Opens.mem_iSup.1 hP
    exact hi (prime.mem_of_pow_mem _ (le (Ideal.subset_span ⟨i, rfl⟩)))
  have : (1 : R) ∈ Ideal.span (Set.range fun k => f k ^ (2 * N)) := by rw [top]; trivial
  simpa [Ideal.mem_span_range_iff_exists_fun] using this

/-- Step 3. The average `g_i = ∑ b_k f_k ^ N a_{ki}`. -/
theorem split (f : Fin m → R) (hf : ⨆ i, basicOpen (f i) = ⊤)
    (s : ∀ i j, Localization.Away (f i * f j)) (hs : Cocycle f s) :
    ∃ g : ∀ i, Localization.Away (f i), ∀ i j,
      s i j = res (mul_right_le (f i) (f j)) (g j) - res (mul_left_le (f i) (f j)) (g i) := by
  obtain ⟨N, a, -, h⟩ := step1 f s hs
  obtain ⟨b, hb⟩ := step2 f hf N
  refine ⟨fun i => ∑ k, algebraMap R _ (b k * f k ^ N) * a k i, fun i j => ?_⟩
  have one := congrArg (algebraMap R (Localization.Away (f i * f j))) hb
  rw [map_sum, map_one] at one
  rw [map_sum, map_sum, ← Finset.sum_sub_distrib, ← one_mul (s i j), ← one, Finset.sum_mul]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp only [map_mul, map_pow, AlgHom.commutes]
  linear_combination algebraMap R _ (b k) * h i j k

/-- Certifies `top.choices.fractions.proof`: `Ȟ¹(𝒰, 𝒪) = 0` for the cover `𝒰` of `Spec R` by the sets
`D(f_i)` and every sheaf `𝒪` with `𝒪(D(f)) = R_f`; and in terms of fractions, every family with the
cocycle rule consists of differences. -/
theorem fractions (f : Fin m → R) (hf : ⨆ i, basicOpen (f i) = ⊤) :
    (∀ (O : Model R) (c : H O.sheaf.toPresheaf (fun i => basicOpen (f i)) 1), c = 0) ∧
    ∀ s : ∀ i j, Localization.Away (f i * f j), Cocycle f s →
      ∃ g : ∀ i, Localization.Away (f i), ∀ i j,
        s i j = res (mul_right_le (f i) (f j)) (g j) - res (mul_left_le (f i) (f j)) (g i) := by
  refine ⟨fun O c => ?_, split f hf⟩
  obtain ⟨c, rfl⟩ := cls_surjective _ _ c
  have e (i j) : basicOpen (f i * f j) = basicOpen (f i) ⊓ basicOpen (f j) := basicOpen_mul _ _
  let s (i j) : Localization.Away (f i * f j) := O.val _ (O.sheaf.res (e i j).le (c.1 i j))
  have hr {i j : Fin m} {g : R} (h : basicOpen g ≤ basicOpen (f i * f j)) : res h (s i j) =
      O.val g (O.sheaf.toPresheaf.res (h.trans (e i j).le) (c.1 i j)) :=
    (O.val_res h _).symm.trans (congrArg (O.val g) (O.sheaf.res_res _ _ _))
  have hs : Cocycle f s := fun i j k =>
    (congrArg₂ (· + ·) (hr _) (hr _)).trans (((map_add (O.val _) _ _).symm.trans
      (congrArg (O.val _) (Z1.rule c.2 _ _ _))).trans (hr _).symm)
  obtain ⟨g, hg⟩ := split f hf s hs
  have back {i : Fin m} {q : R} (h : basicOpen q ≤ basicOpen (f i)) : res h (g i) =
      O.val q (O.sheaf.res h ((O.val (f i)).symm (g i))) :=
    ((O.val_res h _).trans (congrArg (res h) (RingEquiv.apply_symm_apply _ _))).symm
  refine (cls_eq_zero_iff c).2 ⟨fun i => (O.val _).symm (g i), fun i j => ?_⟩
  apply O.sheaf.toPresheaf.res_injective_of_le (e i j).le (e i j).ge
  apply (O.val _).injective
  refine (hg i j).trans ((congrArg₂ (· - ·) (back _) (back _)).trans
    ((map_sub (O.val _) _ _).symm.trans (congrArg (O.val _) ?_)))
  refine Eq.trans ?_ (map_sub (O.sheaf.toPresheaf.res (e i j).le) _ _).symm
  exact congrArg₂ (· - ·) (O.sheaf.res_res _ _ _).symm (O.sheaf.res_res _ _ _).symm

/-- There is such a sheaf, by the certificate of `top.sheaves.spec`. -/
example : Nonempty (Model R) := ⟨structureSheaf R⟩

end Arche.Lessons.LocalChoices.Fractions
