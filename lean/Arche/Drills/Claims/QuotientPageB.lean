import Mathlib.Algebra.Polynomial.Basis
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Basic.Real.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.Determinant
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Projection
import Mathlib.Tactic

/-! Certificates for claims on the page of `lin.spaces.quotient`. -/

set_option autoImplicit false

namespace Arche.Drills.Claims.QuotientPageB

/-- The coset `v + W`, as the set of all `v + w` with `w` in `W`. -/
def coset {K V : Type*} [Field K] [AddCommGroup V] [Module K V] (W : Submodule K V) (v : V) :
    Set V :=
  (fun w => v + w) '' (W : Set V)

/-- A vector lies in `v + W` exactly if its difference from `v` lies in `W`. -/
theorem mem_coset {K V : Type*} [Field K] [AddCommGroup V] [Module K V] {W : Submodule K V}
    {v x : V} : x ∈ coset W v ↔ x - v ∈ W := by
  constructor
  · rintro ⟨w, hw, rfl⟩
    simpa using hw
  · exact fun h => ⟨x - v, h, by simp⟩

/-- `lin.spaces.quotient#changed-words`: the integers in `ℝ` are closed under sums and negatives,
but the multiples of vectors that count as one need not count as one; a subspace that contains `S`
contains its span, and a linear map that is `0` on `S` is `0` on the span; a complement `C` of `W`
is a copy of `V/W` by `c ↦ c + W`, and has exactly one vector in each coset. -/
theorem changed_words :
    (∃ Z : AddSubgroup ℝ, (∀ x : ℝ, x ∈ Z ↔ ∃ n : ℤ, x = n) ∧
      (0 : ℝ) - 1 ∈ Z ∧ (1 / 2 : ℝ) * 0 - 1 / 2 * 1 ∉ Z) ∧
    (∀ {K V V' : Type*} [Field K] [AddCommGroup V] [Module K V] [AddCommGroup V'] [Module K V']
      (S : Set V),
      (∀ U : Submodule K V, S ⊆ U → Submodule.span K S ≤ U) ∧
      (∀ T : V →ₗ[K] V', (∀ s ∈ S, T s = 0) → ∀ v ∈ Submodule.span K S, T v = 0)) ∧
    (∀ {K V : Type*} [Field K] [AddCommGroup V] [Module K V] (W C : Submodule K V), IsCompl W C →
      (∃ e : C ≃ₗ[K] V ⧸ W, ∀ c : C, e c = W.mkQ c) ∧
      (∀ v : V, ∃! c : V, c ∈ C ∧ c ∈ coset W v)) := by
  refine ⟨⟨(Int.castAddHom ℝ).range, fun x => ?_, ⟨-1, by simp⟩, ?_⟩, ?_, ?_⟩
  · exact ⟨fun ⟨n, hn⟩ => ⟨n, hn.symm⟩, fun ⟨n, hn⟩ => ⟨n, hn.symm⟩⟩
  · rintro ⟨n, hn⟩
    have h : (n : ℝ) = 1 / 2 * 0 - 1 / 2 * 1 := hn
    have h2 : ((2 * n : ℤ) : ℝ) = ((-1 : ℤ) : ℝ) := by push_cast; linarith
    have := Int.cast_injective h2
    omega
  · intro K V V' _ _ _ _ _ S
    refine ⟨fun U h => Submodule.span_le.2 h, fun T h v hv => ?_⟩
    have : Submodule.span K S ≤ LinearMap.ker T := Submodule.span_le.2 h
    exact this hv
  · intro K V _ _ _ W C h
    refine ⟨⟨(W.quotientEquivOfIsCompl C h).symm, fun c => by simp⟩, fun v => ?_⟩
    obtain ⟨w, hw, c, hc, e⟩ := Submodule.mem_sup.1
      (h.sup_eq_top ▸ Submodule.mem_top : v ∈ W ⊔ C)
    refine ⟨c, ⟨hc, mem_coset.2 ?_⟩, ?_⟩
    · rw [← e, sub_add_cancel_right]
      exact W.neg_mem hw
    · rintro d ⟨hd, hd'⟩
      have h₁ : d - c ∈ W := by
        have := W.add_mem (mem_coset.1 hd') hw
        rwa [← e, show d - (w + c) + w = d - c by abel] at this
      exact sub_eq_zero.1 (Submodule.disjoint_def.1 h.disjoint _ h₁ (C.sub_mem hd hc))

/-- The map `(x, y) ↦ (x + y, y)` of the plane to itself. -/
def shear (K : Type*) [Field K] : (K × K) →ₗ[K] (K × K) :=
  (LinearMap.fst K K K + LinearMap.snd K K K).prod (LinearMap.snd K K K)

/-- The line `y = 0` in the plane. -/
def level (K : Type*) [Field K] : Submodule K (K × K) :=
  LinearMap.ker (LinearMap.snd K K K)

/-- `lin.spaces.quotient#neighbours`: the quotients by `{0}` and by `V`; no copy of `ℤ/2ℤ` in `ℤ`;
`0` is not outside `W`; a map that is the identity on `W` and on `V/W`, but not on `V`; the
determinant as the product of the determinants on `W` and on `V/W`; the subspaces of `V/W`. -/
theorem neighbours :
    (∀ {K V : Type*} [Field K] [AddCommGroup V] [Module K V],
      Function.Bijective (⊥ : Submodule K V).mkQ ∧ Nat.card (V ⧸ (⊤ : Submodule K V)) = 1) ∧
    (¬ ∃ f : ZMod 2 →+ ℤ, Function.Injective f) ∧
    (∀ {K V : Type*} [Field K] [AddCommGroup V] [Module K V] (W : Submodule K V),
      (0 : V) ∉ {v : V | v ∉ W}) ∧
    (∀ (K : Type*) [Field K], (∀ x y : K, shear K (x, y) = (x + y, y)) ∧
      (∀ x y : K, (x, y) ∈ level K ↔ y = 0) ∧
      (∀ x : K, shear K (x, 0) = (x, 0)) ∧
      (∀ v : K × K, shear K '' coset (level K) v = coset (level K) v) ∧
      shear K ≠ LinearMap.id) ∧
    (∀ {K V : Type*} [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]
      (W : Submodule K V) (f : V →ₗ[K] V) (h : ∀ w ∈ W, f w ∈ W),
      LinearMap.det f = LinearMap.det (f.restrict h) * LinearMap.det (W.mapQ W f h)) ∧
    (∀ {K V : Type*} [Field K] [AddCommGroup V] [Module K V] (W : Submodule K V),
      Function.Bijective
        (fun U : {U : Submodule K V // W ≤ U} => (U.1.map W.mkQ : Submodule K (V ⧸ W)))) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro K V _ _ _
    refine ⟨⟨LinearMap.ker_eq_bot.1 (Submodule.ker_mkQ _), Submodule.mkQ_surjective _⟩, ?_⟩
    have := Submodule.Quotient.subsingleton_iff.2 (rfl : (⊤ : Submodule K V) = ⊤)
    exact Nat.card_unique
  · rintro ⟨f, hf⟩
    have h : f 1 + f 1 = 0 := by
      rw [← map_add, show (1 : ZMod 2) + 1 = 0 by decide, map_zero]
    exact absurd (hf ((by omega : f 1 = 0).trans (map_zero f).symm)) (by decide)
  · exact fun W h => h W.zero_mem
  · intro K _
    refine ⟨fun _ _ => rfl, fun _ _ => Iff.rfl, fun x => ?_, fun v => ?_, fun h => ?_⟩
    · simp [shear]
    · ext ⟨x, y⟩
      simp only [Set.mem_image, mem_coset]
      constructor
      · rintro ⟨u, hu, e⟩
        have : u.2 = y := congrArg Prod.snd e
        subst this
        exact hu
      · exact fun hu => ⟨(x - y, y), hu, by simp [shear]⟩
    · have := congrArg Prod.fst (LinearMap.congr_fun h (0, 1))
      simp [shear] at this
  · intro K V _ _ _ _ W f h
    exact LinearMap.det_eq_det_mul_det W f h
  · intro K V _ _ _ W
    refine ⟨fun U U' h => Subtype.ext ?_, fun Q => ⟨⟨Q.comap W.mkQ, ?_⟩, ?_⟩⟩
    · have := congrArg (Submodule.comap W.mkQ) h
      simpa only [Submodule.comap_map_mkQ, sup_eq_right.2 U.2, sup_eq_right.2 U'.2] using this
    · exact Submodule.le_comap_mkQ W Q
    · exact Submodule.map_comap_eq_of_surjective W.mkQ_surjective Q

/-- `lin.spaces.quotient#small-steps`: there is a subspace `W` such that `f` leaves each vector of
`W` where it is and carries each coset of `W` onto itself, exactly if `f(f(v)) - 2f(v) + v = 0` for
every `v`. -/
theorem small_steps {K V : Type*} [Field K] [AddCommGroup V] [Module K V] (f : V →ₗ[K] V) :
    (∃ W : Submodule K V, (∀ w ∈ W, f w = w) ∧ ∀ v : V, f '' coset W v = coset W v) ↔
      ∀ v : V, f (f v) - (2 : K) • f v + v = 0 := by
  constructor
  · rintro ⟨W, h₁, h₂⟩ v
    have hv : f v - v ∈ W := mem_coset.1 <|
      h₂ v ▸ Set.mem_image_of_mem f (mem_coset.2 (by simp) : v ∈ coset W v)
    have := h₁ _ hv
    rw [map_sub, ← sub_eq_zero] at this
    rw [← this, two_smul]
    abel
  · intro h
    have key : ∀ v, f (f v - v) = f v - v := fun v => by
      rw [map_sub, ← sub_eq_zero, ← h v, two_smul]
      abel
    refine ⟨LinearMap.ker (f - LinearMap.id), fun w hw => sub_eq_zero.1 (LinearMap.mem_ker.1 hw), fun v => ?_⟩
    have mem : ∀ x, x ∈ LinearMap.ker (f - LinearMap.id) ↔ f x = x := fun x => by
      simp [sub_eq_zero]
    ext x
    simp only [Set.mem_image, mem_coset, mem]
    constructor
    · rintro ⟨u, hu, rfl⟩
      rw [show f u - v = (f u - u) + (u - v) by abel, map_add, key, hu]
    · intro hx
      refine ⟨x - (f x - x), ?_, by rw [map_sub, key]; abel⟩
      rw [show x - (f x - x) - v = (x - v) - (f x - x) by abel, map_sub, key, hx]

/-- The real sequences that are `0` from some place on. -/
def eventuallyZero : Submodule ℝ (ℕ → ℝ) where
  carrier := {a | ∃ N, ∀ n ≥ N, a n = 0}
  zero_mem' := ⟨0, fun _ _ => rfl⟩
  add_mem' := by
    rintro a b ⟨N, hN⟩ ⟨M, hM⟩
    exact ⟨max N M, fun n hn => by
      simp [hN n (le_of_max_le_left hn), hM n (le_of_max_le_right hn)]⟩
  smul_mem' := by
    rintro r a ⟨N, hN⟩
    exact ⟨N, fun n hn => by simp [hN n hn]⟩

/-- Deleting the first number of a sequence. -/
def shift : (ℕ → ℝ) →ₗ[ℝ] (ℕ → ℝ) where
  toFun a n := a (n + 1)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- A sequence is `0` from some place on exactly if it is so after its first number is deleted. -/
theorem shift_mem_iff (a : ℕ → ℝ) : shift a ∈ eventuallyZero ↔ a ∈ eventuallyZero := by
  constructor
  · rintro ⟨N, hN⟩
    refine ⟨N + 1, fun n hn => ?_⟩
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    exact hN m (by omega)
  · rintro ⟨N, hN⟩
    exact ⟨N, fun n hn => hN (n + 1) (by omega)⟩

open Polynomial in
/-- The coset of the sequence `p(0), p(1), p(2), …` of the values of a polynomial `p`. -/
noncomputable def values : ℝ[X] →ₗ[ℝ] (ℕ → ℝ) ⧸ eventuallyZero :=
  eventuallyZero.mkQ ∘ₗ LinearMap.pi fun n : ℕ => Polynomial.leval (n : ℝ)

/-- A polynomial whose values are `0` from some place on is `0`. -/
theorem ker_values : LinearMap.ker values = ⊥ := by
  refine LinearMap.ker_eq_bot'.2 fun p hp => ?_
  obtain ⟨N, hN⟩ := (Submodule.Quotient.mk_eq_zero _).1 hp
  refine Polynomial.eq_zero_of_infinite_isRoot p <|
    ((Set.Ici_infinite N).image (Nat.cast_injective (R := ℝ)).injOn).mono ?_
  rintro _ ⟨n, hn, rfl⟩
  exact hN n hn

/-- `lin.spaces.quotient#in-the-end`: deleting the first number is onto but not one to one on the
real sequences; it carries the sequences that are `0` from some place on, and only these, to such
sequences; it is bijective on the quotient; the cosets of the powers `n ↦ n ^ k` are independent,
and the quotient does not have finite dimension. -/
theorem in_the_end :
    (∀ a : ℕ → ℝ, a ∈ eventuallyZero ↔ ∃ N, ∀ n ≥ N, a n = 0) ∧
    (∀ (a : ℕ → ℝ) (n : ℕ), shift a n = a (n + 1)) ∧
    Function.Surjective shift ∧ ¬ Function.Injective shift ∧
    (∀ a, shift a ∈ eventuallyZero → a ∈ eventuallyZero) ∧
    (∃ h : ∀ a ∈ eventuallyZero, shift a ∈ eventuallyZero,
      Function.Bijective (eventuallyZero.mapQ eventuallyZero shift h)) ∧
    LinearIndependent ℝ (fun k : ℕ => eventuallyZero.mkQ fun n : ℕ => (n : ℝ) ^ k) ∧
    ¬ FiniteDimensional ℝ ((ℕ → ℝ) ⧸ eventuallyZero) := by
  have surj : Function.Surjective shift := fun a => ⟨fun n => a (n - 1), rfl⟩
  have ind : LinearIndependent ℝ
      (fun k : ℕ => eventuallyZero.mkQ fun n : ℕ => (n : ℝ) ^ k) := by
    have h := (Polynomial.basisMonomials ℝ).linearIndependent.map' values ker_values
    convert h using 1
    funext k
    simp only [Function.comp_apply, Polynomial.coe_basisMonomials, values, LinearMap.comp_apply]
    congr 1
    funext n
    simp [Polynomial.leval]
  refine ⟨fun _ => Iff.rfl, fun _ _ => rfl, surj, fun h => ?_, fun a => (shift_mem_iff a).1,
    ⟨fun a => (shift_mem_iff a).2, ?_, ?_⟩, ind, fun _ => ?_⟩
  · have := h (a₁ := Pi.single 0 1) (a₂ := 0) (by funext n; simp [shift])
    simpa using congrFun this 0
  · refine LinearMap.ker_eq_bot.1 (LinearMap.ker_eq_bot'.2 fun q hq => ?_)
    obtain ⟨a, rfl⟩ := eventuallyZero.mkQ_surjective q
    exact (Submodule.Quotient.mk_eq_zero _).2 <|
      (shift_mem_iff a).1 ((Submodule.Quotient.mk_eq_zero _).1 hq)
  · intro q
    obtain ⟨a, rfl⟩ := eventuallyZero.mkQ_surjective q
    obtain ⟨b, rfl⟩ := surj a
    exact ⟨eventuallyZero.mkQ b, rfl⟩
  · exact Set.infinite_univ.not_finite (Set.finite_univ_iff.2 ind.finite)

end Arche.Drills.Claims.QuotientPageB
