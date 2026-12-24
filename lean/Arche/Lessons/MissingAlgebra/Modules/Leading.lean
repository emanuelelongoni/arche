import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.RingTheory.Noetherian.Defs
import Mathlib.Algebra.Algebra.Opposite
import Mathlib.Tactic

/-! Leading forms: Steps 3 to 5 of the proof of `ring.ore.weyl-size.proof`, for an algebra `A`
with a basis that is indexed by the monomials in the variables `τ` and is multiplied like
monomials up to terms of lower degree. The hypothesis does not change when the order of the
factors is reversed, so left and right ideals are treated at once. -/

namespace Arche.Lessons.MissingAlgebra.Modules.Leading
open MvPolynomial

variable {K : Type*} [Field K] {τ : Type*}

/-- The polynomials of degree smaller than `m`. -/
def Low (K τ : Type*) [Field K] (m : ℕ) : Submodule K (MvPolynomial τ K) where
  carrier := {p | ∀ a : τ →₀ ℕ, m ≤ a.degree → p.coeff a = 0}
  zero_mem' := fun a _ => rfl
  add_mem' := fun {p q} hp hq a ha => by
    rw [AddMonoidAlgebra.coeff_add, add_apply, hp a ha, hq a ha, add_zero]
  smul_mem' := fun c p hp a ha => by
    rw [AddMonoidAlgebra.coeff_smul, FunLike.coe_smul, Pi.smul_apply, hp a ha, smul_zero]

lemma Low_mono {m n : ℕ} (h : m ≤ n) : Low K τ m ≤ Low K τ n := fun _ hp a ha => hp a (h.trans ha)

lemma monomial_low {a : τ →₀ ℕ} {m : ℕ} (h : a.degree < m) (c : K) : monomial a c ∈ Low K τ m := by
  classical
  intro b hb
  rw [coeff_monomial, ite_eq_right (by rintro rfl; omega)]

/-- Members of `Low` are spanned by monomials. -/
lemma low_induction {m : ℕ} {P : MvPolynomial τ K → Prop} (zero : P 0)
    (add : ∀ p q, P p → P q → P (p + q))
    (mono : ∀ a : τ →₀ ℕ, a.degree < m → ∀ c : K, P (monomial a c)) {p : MvPolynomial τ K}
    (hp : p ∈ Low K τ m) : P p := by
  rw [p.as_sum]
  refine Finset.sum_induction _ P add zero fun a ha => mono a ?_ _
  by_contra h
  exact mem_support_iff.mp ha (hp a (not_lt.mp h))

lemma low_mul {m n : ℕ} {p q : MvPolynomial τ K} (hp : p ∈ Low K τ (m + 1)) (hq : q ∈ Low K τ n) :
    p * q ∈ Low K τ (m + n) := by
  refine low_induction (P := fun p => p * q ∈ Low K τ (m + n)) ?_ (fun p p' h h' => ?_)
    (fun a ha c => ?_) hp
  · rw [zero_mul]; exact zero_mem _
  · rw [add_mul]; exact add_mem h h'
  · refine low_induction (P := fun q => monomial a c * q ∈ Low K τ (m + n)) ?_
      (fun q q' h h' => ?_) (fun b hb c' => ?_) hq
    · rw [mul_zero]; exact zero_mem _
    · rw [mul_add]; exact add_mem h h'
    · rw [monomial_mul_monomial]
      exact monomial_low (by rw [map_add]; omega) _

lemma mem_low_totalDegree (p : MvPolynomial τ K) : p ∈ Low K τ (p.totalDegree + 1) := by
  intro a ha
  by_contra h
  have := le_totalDegree (mem_support_iff.mpr h)
  change a.degree ≤ _ at this
  omega

lemma hom_low {p : MvPolynomial τ K} {m : ℕ} (h : p.IsHomogeneous m) : p ∈ Low K τ (m + 1) :=
  fun a ha => h.coeff_eq_zero (by omega)

/-- `p` and its component of degree `m` differ by terms of lower degree. -/
lemma sub_comp {p : MvPolynomial τ K} {m : ℕ} (h : p ∈ Low K τ (m + 1)) :
    p - homogeneousComponent m p ∈ Low K τ m := by
  intro a ha
  rw [AddMonoidAlgebra.coeff_sub, sub_apply, coeff_homogeneousComponent]
  split_ifs with e
  · exact sub_self _
  · rw [h a (by omega), sub_zero]

lemma comp_low {p : MvPolynomial τ K} {m : ℕ} (h : p ∈ Low K τ m) :
    homogeneousComponent m p = 0 := by
  ext a
  rw [coeff_homogeneousComponent]
  split_ifs with e
  · rw [h a e.ge]; rfl
  · rfl

lemma comp_hom {p : MvPolynomial τ K} {m : ℕ} (h : p.IsHomogeneous m) :
    homogeneousComponent m p = p := homogeneousComponent_eq_self h

/-- The component of degree `m + n` of a product of factors of degree at most `m` and `n`. -/
lemma comp_mul {p q : MvPolynomial τ K} {m n : ℕ} (hp : p ∈ Low K τ (m + 1))
    (hq : q ∈ Low K τ (n + 1)) : homogeneousComponent (m + n) (p * q) =
      homogeneousComponent m p * homogeneousComponent n q := by
  have low : p * q - homogeneousComponent m p * homogeneousComponent n q ∈ Low K τ (m + n) := by
    have : p * q - homogeneousComponent m p * homogeneousComponent n q =
        p * (q - homogeneousComponent n q) +
          homogeneousComponent n q * (p - homogeneousComponent m p) := by ring
    rw [this]
    refine add_mem (low_mul hp (sub_comp hq)) ?_
    rw [add_comm m]
    exact low_mul (hom_low (homogeneousComponent_isHomogeneous n q)) (sub_comp hp)
  have := comp_low low
  rw [map_sub, sub_eq_zero] at this
  rw [this]
  exact comp_hom ((homogeneousComponent_isHomogeneous m p).mul
    (homogeneousComponent_isHomogeneous n q))

/-- The leading form. -/
noncomputable def lead (p : MvPolynomial τ K) : MvPolynomial τ K :=
  homogeneousComponent p.totalDegree p

lemma lead_ne {p : MvPolynomial τ K} (h : p ≠ 0) : lead p ≠ 0 := by
  intro e
  by_cases d : p.totalDegree = 0
  · rw [lead, d, homogeneousComponent_zero, ← totalDegree_eq_zero_iff_eq_C.mp d] at e
    exact h e
  · have low : p ∈ Low K τ p.totalDegree := by
      have := sub_comp (mem_low_totalDegree p)
      change p - lead p ∈ _ at this
      rwa [e, sub_zero] at this
    have : p.totalDegree < p.totalDegree := by
      conv_lhs => rw [totalDegree]
      refine (Finset.sup_lt_iff (Nat.pos_of_ne_zero d)).mpr fun a ha => ?_
      change a.degree < _
      by_contra h
      exact mem_support_iff.mp ha (low a (not_lt.mp h))
    exact lt_irrefl _ this

/-- An element with a component of degree `m` and nothing above has the degree `m`. -/
lemma totalDegree_of {p : MvPolynomial τ K} {m : ℕ} (h : p ∈ Low K τ (m + 1))
    (ne : homogeneousComponent m p ≠ 0) : p.totalDegree = m := by
  refine le_antisymm (Finset.sup_le fun a ha => ?_) ?_
  · change a.degree ≤ _
    by_contra lt
    exact mem_support_iff.mp ha (h a (by omega))
  · by_contra lt
    exact ne (homogeneousComponent_eq_zero _ _ (not_le.mp lt))

variable {A : Type*} [Ring A] [Algebra K A] (e : MvPolynomial τ K ≃ₗ[K] A)

/-- The basis elements of `A` are multiplied like monomials up to terms of lower degree. -/
def Nearly : Prop := ∀ a b : τ →₀ ℕ,
  e.symm (e (monomial a 1) * e (monomial b 1)) - monomial (a + b) 1 ∈
    Low K τ (a.degree + b.degree)

variable {e} (H : Nearly e)
include H

/-- Step 3. For `D = e p` and `E = e q` the product `D E` is `e (p q)` up to terms of lower
degree. -/
lemma mul_low {m n : ℕ} {p q : MvPolynomial τ K} (hp : p ∈ Low K τ (m + 1))
    (hq : q ∈ Low K τ (n + 1)) : e.symm (e p * e q) - p * q ∈ Low K τ (m + n) := by
  refine low_induction (P := fun p => e.symm (e p * e q) - p * q ∈ Low K τ (m + n)) ?_
    (fun p p' h h' => ?_) (fun a ha c => ?_) hp
  · simp
  · have : e.symm (e (p + p') * e q) - (p + p') * q =
        (e.symm (e p * e q) - p * q) + (e.symm (e p' * e q) - p' * q) := by
      rw [map_add, add_mul, map_add, add_mul]; ring
    rw [this]; exact add_mem h h'
  · refine low_induction (P := fun q => e.symm (e (monomial a c) * e q) - monomial a c * q ∈
      Low K τ (m + n)) ?_ (fun q q' h h' => ?_) (fun b hb c' => ?_) hq
    · simp
    · have : e.symm (e (monomial a c) * e (q + q')) - monomial a c * (q + q') =
          (e.symm (e (monomial a c) * e q) - monomial a c * q) +
            (e.symm (e (monomial a c) * e q') - monomial a c * q') := by
        rw [map_add, mul_add, map_add, mul_add]; ring
      rw [this]; exact add_mem h h'
    · have ma : (monomial a c : MvPolynomial τ K) = c • monomial a 1 := by
        rw [smul_monomial, smul_eq_mul, mul_one]
      have mb : (monomial b c' : MvPolynomial τ K) = c' • monomial b 1 := by
        rw [smul_monomial, smul_eq_mul, mul_one]
      have : e.symm (e (monomial a c) * e (monomial b c')) - monomial a c * monomial b c' =
          (c * c') • (e.symm (e (monomial a 1) * e (monomial b 1)) - monomial (a + b) 1) := by
        rw [ma, mb, map_smul, map_smul, smul_mul_smul_comm, map_smul, smul_mul_smul_comm,
          monomial_mul_monomial, one_mul, smul_sub]
      rw [this]
      exact Submodule.smul_mem _ _ (Low_mono (by omega) (H a b))

/-- Step 3. `σ(D E) = σ(D) σ(E)` and `deg (D E) = deg D + deg E`. -/
lemma lead_mul {D E : A} (hD : D ≠ 0) (hE : E ≠ 0) :
    (e.symm (D * E)).totalDegree = (e.symm D).totalDegree + (e.symm E).totalDegree ∧
    lead (e.symm (D * E)) = lead (e.symm D) * lead (e.symm E) := by
  set p := e.symm D with hp
  set q := e.symm E with hq
  have p0 : p ≠ 0 := fun h => hD (e.symm.map_eq_zero_iff.mp h)
  have q0 : q ≠ 0 := fun h => hE (e.symm.map_eq_zero_iff.mp h)
  have low := mul_low H (mem_low_totalDegree p) (mem_low_totalDegree q)
  rw [hp, hq, e.apply_symm_apply, e.apply_symm_apply, ← hp, ← hq] at low
  have top : homogeneousComponent (p.totalDegree + q.totalDegree) (e.symm (D * E)) =
      lead p * lead q := by
    have := comp_low low
    rw [map_sub, sub_eq_zero] at this
    rw [this, comp_mul (mem_low_totalDegree p) (mem_low_totalDegree q)]; rfl
  have mem : e.symm (D * E) ∈ Low K τ (p.totalDegree + q.totalDegree + 1) := by
    rw [← sub_add_cancel (e.symm (D * E)) (p * q)]
    refine add_mem (Low_mono (by omega) low) ?_
    rw [add_assoc]
    exact low_mul (mem_low_totalDegree p) (mem_low_totalDegree q)
  have deg := totalDegree_of mem (by rw [top]; exact mul_ne_zero (lead_ne p0) (lead_ne q0))
  exact ⟨deg, by rw [lead, deg, top]⟩

/-- Step 4. `A` has no zero divisors. -/
lemma no_zero_divisors : NoZeroDivisors A := by
  refine ⟨fun {D E} h => ?_⟩
  by_contra! ne
  have := (lead_mul H ne.1 ne.2).2
  rw [h, map_zero, lead, map_zero] at this
  exact mul_ne_zero (lead_ne fun h => ne.1 (e.symm.map_eq_zero_iff.mp h))
    (lead_ne fun h => ne.2 (e.symm.map_eq_zero_iff.mp h)) this.symm

/-- Step 5. Every left ideal is finitely generated: by elements whose leading forms generate the
ideal of all leading forms, which is finitely generated by Hilbert's basis theorem. -/
lemma noetherian [Finite τ] : IsNoetherianRing A := by
  classical
  refine isNoetherian_def.mpr fun L => ?_
  let S : Set (MvPolynomial τ K) := {s | ∃ D ∈ L, D ≠ 0 ∧ lead (e.symm D) = s}
  obtain ⟨T, hT, span⟩ := (Submodule.fg_span_iff_fg_span_finset_subset S).mp
    ((inferInstance : IsNoetherianRing (MvPolynomial τ K)).noetherian (Ideal.span S))
  have hT' : ∀ s : MvPolynomial τ K, ∃ D : A, s ∈ T → D ∈ L ∧ D ≠ 0 ∧ lead (e.symm D) = s :=
    fun s => by
      by_cases h : s ∈ T
      · obtain ⟨D, hD⟩ := hT h
        exact ⟨D, fun _ => hD⟩
      · exact ⟨0, fun h' => absurd h' h⟩
  choose g hg using hT'
  have gL (s) (hs : s ∈ T) : g s ∈ L := (hg s hs).1
  have gs (s) (hs : s ∈ T) : lead (e.symm (g s)) = s := (hg s hs).2.2
  refine ⟨T.image g, le_antisymm (Submodule.span_le.mpr ?_) ?_⟩
  · intro D hD
    obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hD)
    exact gL s hs
  -- Induction on the degree of `D`.
  have key : ∀ k, ∀ D ∈ L, e.symm D ∈ Low K τ k → D ∈ Submodule.span A (T.image g : Set A) := by
    intro k
    induction k with
    | zero =>
      intro D _ hD
      have : e.symm D = 0 := by ext a; exact hD a (Nat.zero_le _)
      rw [e.symm.map_eq_zero_iff.mp this]; exact zero_mem _
    | succ k ih =>
      intro D hDL hD
      by_cases top : homogeneousComponent k (e.symm D) = 0
      · exact ih D hDL (by have := sub_comp hD; rwa [top, sub_zero] at this)
      have deg := totalDegree_of hD top
      have D0 : D ≠ 0 := by rintro rfl; exact top (by rw [map_zero, map_zero])
      have mem : lead (e.symm D) ∈ Submodule.span (MvPolynomial τ K) (T : Set (MvPolynomial τ K)) := by
        rw [← span]; exact Submodule.subset_span ⟨D, hDL, D0, rfl⟩
      obtain ⟨f, hf⟩ := Submodule.mem_span_finset'.mp mem
      -- The coefficients may be taken homogeneous of the degree `k - deg D_s`.
      let c : MvPolynomial τ K → ℕ := fun s => (e.symm (g s)).totalDegree
      let P : T → MvPolynomial τ K := fun s =>
        if c s ≤ k then homogeneousComponent (k - c s) (f s) else 0
      have hs (s : T) : lead (e.symm (g s)) = s := gs s s.2
      have homs (s : T) : (s : MvPolynomial τ K).IsHomogeneous (c s) := by
        have := homogeneousComponent_isHomogeneous (c s) (e.symm (g s))
        change (lead (e.symm (g s))).IsHomogeneous _ at this
        rwa [hs] at this
      have comp (s : T) : homogeneousComponent k (f s * s.1) = P s * s.1 := by
        by_cases le : c s ≤ k
        · simp only [P, ite_eq_left le]
          exact weightedHomogeneousComponent_mul_of_isWeightedHomogeneous_right (homs s) le
        · simp only [P, ite_eq_right le, zero_mul]
          ext a
          rw [coeff_homogeneousComponent]
          split_ifs with ak
          · rw [coeff_mul]
            refine Finset.sum_eq_zero fun x hx => ?_
            have sum := congrArg Finsupp.degree (Finset.mem_antidiagonal.mp hx)
            rw [map_add] at sum
            rw [(homs s).coeff_eq_zero (by omega), mul_zero]
          · rfl
      have lead_eq : lead (e.symm D) = ∑ s : T, P s * s.1 := by
        have h1 : homogeneousComponent k (lead (e.symm D)) = lead (e.symm D) :=
          comp_hom (by rw [lead, deg]; exact homogeneousComponent_isHomogeneous _ _)
        rw [← h1, ← hf, map_sum]
        exact Finset.sum_congr rfl fun s _ => comp s
      have each (s : T) : P s * s.1 - e.symm (e (P s) * g s) ∈ Low K τ k := by
        by_cases le : c s ≤ k
        · have hP : P s ∈ Low K τ (k - c s + 1) := by
            simp only [P, ite_eq_left le]
            exact hom_low (homogeneousComponent_isHomogeneous _ _)
          have h1 := mul_low H hP (mem_low_totalDegree (e.symm (g s)))
          have h2 := low_mul hP (sub_comp (mem_low_totalDegree (e.symm (g s))))
          change P s * (e.symm (g s) - lead (e.symm (g s))) ∈ Low K τ (k - c s + c s) at h2
          change _ ∈ Low K τ (k - c s + c s) at h1
          rw [Nat.sub_add_cancel le] at h1 h2
          rw [e.apply_symm_apply] at h1
          rw [hs] at h2
          have : P s * s.1 - e.symm (e (P s) * g s) =
              -((e.symm (e (P s) * g s) - P s * e.symm (g s)) +
                P s * (e.symm (g s) - s.1)) := by ring
          rw [this]
          exact neg_mem (add_mem h1 h2)
        · simp only [P, ite_eq_right le, map_zero, zero_mul, sub_zero]
          exact zero_mem _
      let D' := D - ∑ s : T, e (P s) * g s
      have sumL : ∑ s : T, e (P s) * g s ∈ L :=
        L.sum_mem fun s _ => L.smul_mem _ (gL s s.2)
      have sumT : ∑ s : T, e (P s) * g s ∈ Submodule.span A (T.image g : Set A) :=
        Submodule.sum_mem _ fun s _ => Submodule.smul_mem _ _
          (Submodule.subset_span (Finset.mem_coe.mpr (Finset.mem_image_of_mem g s.2)))
      have small : e.symm D' ∈ Low K τ k := by
        have : e.symm D' = (e.symm D - homogeneousComponent k (e.symm D)) +
            ∑ s : T, (P s * s.1 - e.symm (e (P s) * g s)) := by
          rw [Finset.sum_sub_distrib, ← lead_eq, lead, deg, map_sub, map_sum]; ring
        rw [this]
        exact add_mem (sub_comp hD) (Submodule.sum_mem _ fun s _ => each s)
      have := add_mem (ih D' (L.sub_mem hDL sumL) small) sumT
      rwa [sub_add_cancel] at this
  exact fun D hD => key _ D hD (mem_low_totalDegree _)

/-- The hypothesis for the ring with the reversed multiplication. -/
lemma Nearly.op : Nearly (e.trans (MulOpposite.opLinearEquiv K)) := by
  intro a b
  have := H b a
  rw [add_comm b a, add_comm b.degree] at this
  exact this

end Arche.Lessons.MissingAlgebra.Modules.Leading
