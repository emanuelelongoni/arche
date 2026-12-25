import Mathlib
import Arche.Lessons.First.W8Whole.TraceForm

/-! Certificate for the claim `m6` of `dev.nt.whole.discriminant.have-we-found-all`, the problem "Never
two more than a multiple of four" (Stickelberger's theorem on discriminants modulo 4).

`TraceForm.disc b` is the determinant of the matrix of the traces `Tr(bᵢ bⱼ)`. The embeddings are listed
by a bijection `σ` from `Fin n` to all ring homomorphisms `K → ℂ`. -/

set_option autoImplicit false

namespace Arche.Developments.HaveWeFoundAll.Claim6

open Finset Equiv Arche.Lessons.First.W8Whole.TraceForm

section Part
variable {R : Type*} [CommRing R] {n : ℕ}

/-- The sum, over the permutations `s` with the sign `u`, of the products of the entries of `M` in the
places `(s j, j)`. For `u = 1` these are the even permutations, for `u = -1` the odd ones. -/
def part (u : ℤˣ) (M : Matrix (Fin n) (Fin n) R) : R :=
  ∑ s : Perm (Fin n) with Perm.sign s = u, ∏ j, M (s j) j

/-- The determinant is the even part minus the odd part. -/
theorem det_eq (M : Matrix (Fin n) (Fin n) R) : M.det = part 1 M - part (-1) M := by
  rw [Matrix.det_apply, ← sum_filter_add_sum_filter_not univ (fun s => Perm.sign s = 1), part, part,
    sub_eq_add_neg, ← sum_neg_distrib]
  congr 1
  · refine sum_congr rfl fun s hs => ?_
    rw [(mem_filter.mp hs).2, one_smul]
  · refine sum_congr ?_ fun s hs => ?_
    · ext s
      rcases Int.units_eq_one_or (Perm.sign s) with h | h <;> simp [h]
    · rw [(mem_filter.mp hs).2]; simp

/-- Another order of the rows, by the permutation `π`, exchanges the two parts if `π` is odd and keeps
them if `π` is even. -/
theorem part_rows (u : ℤˣ) (M : Matrix (Fin n) (Fin n) R) (π : Perm (Fin n)) :
    part u (fun k j => M (π k) j) = part (Perm.sign π * u) M := by
  refine sum_equiv (Equiv.mulLeft π) (fun s => ?_) fun s _ => rfl
  simp

/-- A ring homomorphism may be applied to the entries. -/
theorem part_map {S : Type*} [CommRing S] (f : R →+* S) (u : ℤˣ) (M : Matrix (Fin n) (Fin n) R) :
    part u (fun k j => f (M k j)) = f (part u M) := by
  simp [part, map_sum, map_prod]

/-- Sum and product of the two parts do not depend on the order of the rows. -/
theorem symmetric (M : Matrix (Fin n) (Fin n) R) (π : Perm (Fin n)) :
    part 1 (fun k j => M (π k) j) + part (-1) (fun k j => M (π k) j) = part 1 M + part (-1) M ∧
    part 1 (fun k j => M (π k) j) * part (-1) (fun k j => M (π k) j) = part 1 M * part (-1) M := by
  simp only [part_rows]
  rcases Int.units_eq_one_or (Perm.sign π) with h | h <;> rw [h]
  · simp
  · simp [add_comm, mul_comm]

end Part

variable {K : Type*} [Field K] [NumberField K] {n : ℕ}

/-- The algebraic numbers in `ℂ`. -/
local notation "E" => algebraicClosure ℚ ℂ

instance : IsGalois ℚ E := by
  have : IsAlgClosure ℚ E := inferInstance
  have : Normal ℚ E := IsAlgClosure.normal ℚ E
  exact {}

/-- An embedding of `K` has its values among the algebraic numbers. -/
noncomputable def lift (f : K →+* ℂ) : K →+* E :=
  f.codRestrict E fun x => mem_algebraicClosure_iff.mpr
    ((Algebra.IsAlgebraic.isAlgebraic (R := ℚ) x).algHom f.toRatAlgHom)

theorem lift_coe (f : K →+* ℂ) (x : K) : (lift f x : ℂ) = f x := rfl

/-- An automorphism `τ` of the algebraic numbers permutes the embeddings. -/
theorem permutes (σ : Fin n ≃ (K →+* ℂ)) (τ : Gal(E/ℚ)) :
    ∃ π : Perm (Fin n), ∀ k x, τ (lift (σ k) x) = lift (σ (π k)) x := by
  let g : Fin n → Fin n := fun k =>
    σ.symm ((algebraMap E ℂ).comp ((τ : E →+* E).comp (lift (σ k))))
  have hg (k x) : τ (lift (σ k) x) = lift (σ (g k)) x := by
    apply Subtype.ext
    rw [lift_coe, Equiv.apply_symm_apply]
    rfl
  have inj : Function.Injective g := by
    intro k l h
    apply σ.injective
    ext x
    have : τ (lift (σ k) x) = τ (lift (σ l) x) := by rw [hg, hg, h]
    exact congrArg (Subtype.val) (τ.injective this)
  exact ⟨Equiv.ofBijective g (Finite.injective_iff_bijective.mp inj), hg⟩

/-- An expression in the images that is an algebraic integer and that all automorphisms fix is an
integer. -/
theorem fixed_integer (x : E) (fixed : ∀ τ : Gal(E/ℚ), τ x = x) (hx : IsIntegral ℤ (x : ℂ)) :
    ∃ z : ℤ, (x : ℂ) = z := by
  obtain ⟨r, rfl⟩ := (InfiniteGalois.mem_range_algebraMap_iff_fixed x).mpr fixed
  have hr : ((algebraMap ℚ E r : E) : ℂ) = algebraMap ℚ ℂ r := rfl
  rw [hr, isIntegral_algebraMap_iff] at hx
  obtain ⟨z, rfl⟩ := IsIntegrallyClosed.isIntegral_iff.mp hx
  exact ⟨z, by rw [hr]; simp⟩

/-- The claim `m6`. -/
theorem certificate (hn : Module.finrank ℚ K = n) (b : Fin n → K) (hb : ∀ j, IsIntegral ℤ (b j)) :
    -- the discriminant is an integer whose remainder modulo 4 is 0 or 1
    (∃ d : ℤ, disc b = d ∧ (d % 4 = 0 ∨ d % 4 = 1)) ∧
    -- there are exactly `n` embeddings, so they can be listed
    Nonempty (Fin n ≃ (K →+* ℂ)) ∧
    -- for every such list, with `P` the sum over the even permutations and `Q` the sum over the odd ones:
    ∀ σ : Fin n ≃ (K →+* ℂ), ∀ P Q : ℂ,
      P = ∑ s : Perm (Fin n) with Perm.sign s = 1, ∏ j, σ (s j) (b j) →
      Q = ∑ s : Perm (Fin n) with Perm.sign s = -1, ∏ j, σ (s j) (b j) →
      -- the determinant is `P - Q`
      (Matrix.of fun k j => σ k (b j)).det = P - Q ∧
      -- the discriminant is `(P + Q)² - 4PQ`
      ((disc b : ℚ) : ℂ) = (P + Q) ^ 2 - 4 * (P * Q) ∧
      -- and `P + Q` and `PQ` are integers
      (∃ u : ℤ, P + Q = u) ∧ ∃ v : ℤ, P * Q = v := by
  have key : ∀ σ : Fin n ≃ (K →+* ℂ), ∀ P Q : ℂ,
      P = ∑ s : Perm (Fin n) with Perm.sign s = 1, ∏ j, σ (s j) (b j) →
      Q = ∑ s : Perm (Fin n) with Perm.sign s = -1, ∏ j, σ (s j) (b j) →
      (Matrix.of fun k j => σ k (b j)).det = P - Q ∧
      ((disc b : ℚ) : ℂ) = (P + Q) ^ 2 - 4 * (P * Q) ∧
      (∃ u : ℤ, P + Q = u) ∧ ∃ v : ℤ, P * Q = v := by
    intro σ P Q hP hQ
    have hdet : (Matrix.of fun k j => σ k (b j)).det = P - Q := by
      rw [det_eq, hP, hQ]; rfl
    let M : Matrix (Fin n) (Fin n) E := fun k j => lift (σ k) (b j)
    have eP : P = ((part 1 M : E) : ℂ) := by
      rw [hP]; exact part_map (algebraMap E ℂ) 1 M
    have eQ : Q = ((part (-1) M : E) : ℂ) := by
      rw [hQ]; exact part_map (algebraMap E ℂ) (-1) M
    have iP : IsIntegral ℤ P := hP ▸ IsIntegral.sum _ fun s _ => IsIntegral.prod _ fun j _ =>
      (hb j).map (σ (s j)).toIntAlgHom
    have iQ : IsIntegral ℤ Q := hQ ▸ IsIntegral.sum _ fun s _ => IsIntegral.prod _ fun j _ =>
      (hb j).map (σ (s j)).toIntAlgHom
    have fix (τ : Gal(E/ℚ)) : τ (part 1 M + part (-1) M) = part 1 M + part (-1) M ∧
        τ (part 1 M * part (-1) M) = part 1 M * part (-1) M := by
      obtain ⟨π, hπ⟩ := permutes σ τ
      have h (u : ℤˣ) : τ (part u M) = part u fun k j => M (π k) j := by
        rw [← RingHom.coe_coe τ, ← part_map]
        congr 1
        funext k j
        exact hπ k (b j)
      rw [map_add, map_mul, h, h]
      exact symmetric M π
    refine ⟨hdet, ?_, ?_, ?_⟩
    · rw [disc_eq_sq σ, images, hdet]; ring
    · have := fixed_integer (part 1 M + part (-1) M) (fun τ => (fix τ).1)
        (by push_cast; rw [← eP, ← eQ]; exact iP.add iQ)
      push_cast at this
      rwa [← eP, ← eQ] at this
    · have := fixed_integer (part 1 M * part (-1) M) (fun τ => (fix τ).2)
        (by push_cast; rw [← eP, ← eQ]; exact iP.mul iQ)
      push_cast at this
      rwa [← eP, ← eQ] at this
  obtain ⟨σ⟩ := exists_images hn
  obtain ⟨-, hd, ⟨u, hu⟩, v, hv⟩ := key σ _ _ rfl rfl
  refine ⟨⟨u ^ 2 - 4 * v, ?_, ?_⟩, ⟨σ⟩, key⟩
  · rw [hu, hv] at hd
    exact_mod_cast hd
  · rcases Int.even_or_odd' u with ⟨m, rfl | rfl⟩ <;> ring_nf <;> omega

end Arche.Developments.HaveWeFoundAll.Claim6
