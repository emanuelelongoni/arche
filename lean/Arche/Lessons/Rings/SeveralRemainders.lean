import Mathlib

namespace Arche.Rings.SeveralRemainders

open Ideal.Quotient (mk)
open Function

variable {ι : Type*}

section Ring
variable {R : Type*} [Ring R] (I : ι → Ideal R) [∀ i, (I i).IsTwoSided]

def residues : R →+* (∀ i, R ⧸ I i) where
  toFun x i := mk (I i) x
  map_zero' := funext fun i => map_zero (mk (I i))
  map_one' := funext fun i => map_one (mk (I i))
  map_add' x y := funext fun i => map_add (mk (I i)) x y
  map_mul' x y := funext fun i => map_mul (mk (I i)) x y

theorem kernel : (∀ x i, residues I x i = mk (I i) x) ∧
    RingHom.ker (residues I) = ⨅ i, I i := by
  refine ⟨fun _ _ => rfl, ?_⟩
  ext x
  rw [RingHom.mem_ker, funext_iff, Submodule.mem_iInf]
  exact forall_congr' fun i => Ideal.Quotient.eq_zero_iff_mem

theorem offset (i : ι) (r s u v : R) (hu : u ∈ I i) (hv : v ∈ I i) :
    (r + u) * (s + v) - r * s = r * v + u * s + u * v ∧
    r * v + u * s + u * v ∈ I i := by
  refine ⟨by noncomm_ring, ?_⟩
  exact (I i).add_mem ((I i).add_mem ((I i).mul_mem_left _ hv) ((I i).mul_mem_right _ hu))
    ((I i).mul_mem_left _ hv)

theorem exerciseMap :
    (∀ i r s u v, u ∈ I i → v ∈ I i → (r + u) * (s + v) - r * s ∈ I i) ∧
    (∀ x i, residues I x i = mk (I i) x) ∧ RingHom.ker (residues I) = ⨅ i, I i := by
  refine ⟨?_, kernel I⟩
  intro i r s u v hu hv
  obtain ⟨e, h⟩ := offset I i r s u v hu hv
  exact e.symm ▸ h

def others (k : ι) := ⨅ j, ⨅ (_ : j ≠ k), I j

omit [∀ i, (I i).IsTwoSided] in
theorem memOthers (k : ι) (x : R) : x ∈ others I k ↔ ∀ j, j ≠ k → x ∈ I j := by
  simp only [others, Submodule.mem_iInf]

theorem split (k : ι) : I k ⊔ others I k = ⊤ ↔
    ∃ x : R, mk (I k) x = 1 ∧ ∀ j, j ≠ k → x ∈ I j := by
  rw [Ideal.eq_top_iff_one, Submodule.mem_sup]
  constructor
  · rintro ⟨a, ha, x, hx, e⟩
    refine ⟨x, ?_, (memOthers I k x).mp hx⟩
    have h := congrArg (mk (I k)) e
    rwa [map_add, Ideal.Quotient.eq_zero_iff_mem.mpr ha, zero_add, map_one] at h
  · rintro ⟨x, hx, ho⟩
    refine ⟨1 - x, Ideal.Quotient.eq_zero_iff_mem.mp ?_, x, (memOthers I k x).mpr ho,
      sub_add_cancel _ _⟩
    rw [map_sub, map_one, hx, sub_self]

variable [Fintype ι]

theorem combine (x a : ι → R) (hx : ∀ i, mk (I i) (x i) = 1)
    (ho : ∀ i j, j ≠ i → x i ∈ I j) (j : ι) :
    mk (I j) (∑ i, a i * x i) = mk (I j) (a j) := by
  rw [map_sum, Finset.sum_eq_single j]
  · rw [map_mul, hx, mul_one]
  · intro i _ h
    rw [map_mul, Ideal.Quotient.eq_zero_iff_mem.mpr (ho i j h.symm), mul_zero]
  · simp

theorem onto : Surjective (residues I) ↔ ∀ k, I k ⊔ others I k = ⊤ := by
  classical
  constructor
  · intro h k
    obtain ⟨x, hx⟩ := h (fun j => if j = k then 1 else 0)
    apply (split I k).mpr
    refine ⟨x, ?_, fun j hj => Ideal.Quotient.eq_zero_iff_mem.mp ?_⟩
    · simpa [residues] using congrFun hx k
    · simpa [residues, hj] using congrFun hx j
  · intro h b
    choose x hx ho using fun i => (split I i).mp (h i)
    choose a ha using fun i => Ideal.Quotient.mk_surjective (b i)
    exact ⟨∑ i, a i * x i, funext fun j => (combine I x a hx ho j).trans (ha j)⟩

omit [Fintype ι] in
/-- Add one zero coordinate by multiplying on the right, with no change of order. -/
theorem partialSelector (h : Pairwise fun i j => I i ⊔ I j = ⊤) (k : ι) (s : Finset ι)
    (hk : k ∉ s) : ∃ x : R, mk (I k) x = 1 ∧ ∀ j ∈ s, x ∈ I j := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨1, map_one _, by simp⟩
  | @insert j s hj ih =>
    obtain ⟨x, hx, ho⟩ := ih (fun hk' => hk (Finset.mem_insert_of_mem hk'))
    have ne : k ≠ j := by intro e; exact hk (by simp [e])
    obtain ⟨a, ha, y, hy, e⟩ := Submodule.mem_sup.mp
      (show (1 : R) ∈ I k ⊔ I j by rw [h ne]; trivial)
    have one := congrArg (mk (I k)) e
    rw [map_add, Ideal.Quotient.eq_zero_iff_mem.mpr ha, zero_add, map_one] at one
    refine ⟨x * y, by rw [map_mul, hx, one, one_mul], ?_⟩
    intro l hl
    rcases Finset.mem_insert.mp hl with rfl | hl
    · exact (I l).mul_mem_left x hy
    · exact (I l).mul_mem_right y (ho l hl)

theorem ontoPair (h : Pairwise fun i j => I i ⊔ I j = ⊤) : Surjective (residues I) := by
  classical
  apply (onto I).mpr
  intro k
  obtain ⟨x, hx, ho⟩ := partialSelector I h k (Finset.univ.erase k) (by simp)
  exact (split I k).mpr ⟨x, hx, fun j hj => ho j (by simp [hj])⟩

local instance infTwoSided : (⨅ i, I i).IsTwoSided :=
  (kernel I).2 ▸ (inferInstance : (RingHom.ker (residues I)).IsTwoSided)

theorem intersectionCRT (h : Pairwise fun i j => I i ⊔ I j = ⊤) :
    Surjective (residues I) ∧ ∃ e : (R ⧸ (⨅ i, I i)) ≃+* (∀ i, R ⧸ I i),
      ∀ x i, e (mk _ x) i = mk (I i) x := by
  have hs := ontoPair I h
  refine ⟨hs, (Ideal.quotEquivOfEq (kernel I).2.symm).trans
    (RingHom.quotientKerEquivOfSurjective hs), ?_⟩
  intro x i
  rfl

end Ring

section CommRing
variable {R : Type*} [CommRing R] [Fintype ι]

theorem productCRT (I : ι → Ideal R) (h : Pairwise fun i j => I i ⊔ I j = ⊤) :
    (∏ i, I i) = (⨅ i, I i) ∧ ∃ e : (R ⧸ (∏ i, I i)) ≃+* (∀ i, R ⧸ I i),
      ∀ x i, e (mk _ x) i = mk (I i) x := by
  have pair : Pairwise (IsCoprime on I) := fun _ _ hij => Ideal.isCoprime_iff_sup_eq.mpr (h hij)
  have eq : (∏ i, I i) = ⨅ i, I i := by
    simpa using Ideal.prod_eq_iInf_of_pairwise_isCoprime (s := Finset.univ) (J := I) (pair.set_pairwise _)
  obtain ⟨e, he⟩ := (intersectionCRT I h).2
  exact ⟨eq, (Ideal.quotEquivOfEq eq).trans e, he⟩

end CommRing
section Integer

theorem congruence (m x y : ℤ) :
    (mk (Ideal.span {m}) x = mk (Ideal.span {m}) y ↔ m ∣ x - y) ∧
    (m ∣ x - y ↔ x ≡ y [ZMOD m]) := by
  constructor
  · rw [Ideal.Quotient.eq, Ideal.mem_span_singleton]
  · rw [Int.modEq_comm, Int.modEq_iff_dvd]

variable [Fintype ι] (m a : ι → ℤ)

def system (x : ℤ) : Prop := ∀ i, x ≡ a i [ZMOD m i]

omit [Fintype ι] in
theorem intPair (h : Pairwise (IsCoprime on m)) :
    Pairwise fun i j => Ideal.span {m i} ⊔ Ideal.span {m j} = ⊤ :=
  fun _ _ hij => ((Ideal.isCoprime_span_singleton_iff _ _).mpr (h hij)).sup_eq

omit [Fintype ι] in
theorem partialBezout (h : Pairwise (IsCoprime on m)) (k : ι) (s : Finset ι)
    (hk : k ∉ s) : IsCoprime (∏ i ∈ s, m i) (m k) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨1, 0, by simp⟩
  | @insert i s hi ih =>
    have ⟨hki, hks⟩ : k ≠ i ∧ k ∉ s := by simpa only [Finset.mem_insert, not_or] using hk
    obtain ⟨u, v, huv⟩ := ih hks
    obtain ⟨b, c, hbc⟩ := h (Ne.symm hki)
    rw [Finset.prod_insert hi]
    refine ⟨b * u, b * m i * v + c * (u * (∏ j ∈ s, m j) + v * m k), ?_⟩
    linear_combination (b * m i + c * m k) * huv + hbc

omit [Fintype ι] in
theorem simultaneousDvd (h : Pairwise (IsCoprime on m)) (d : ℤ)
    (hd : ∀ i, m i ∣ d) (s : Finset ι) : (∏ i ∈ s, m i) ∣ d := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert k s hk ih =>
    obtain ⟨u, v, huv⟩ := partialBezout m h k s hk
    obtain ⟨q, hq⟩ := ih
    obtain ⟨t, ht⟩ := hd k
    rw [Finset.prod_insert hk]
    refine ⟨u * t + v * q, ?_⟩
    linear_combination -d * huv + u * (∏ i ∈ s, m i) * ht + v * m k * hq

theorem integerCRT (h : Pairwise (IsCoprime on m)) :
    (∃ x, system m a x) ∧ ∀ x, system m a x →
      ∀ y, system m a y ↔ y ≡ x [ZMOD ∏ i, m i] := by
  constructor
  · obtain ⟨e, he⟩ := (productCRT (fun i => Ideal.span {m i}) (intPair m h)).2
    let eq := Ideal.prod_span_singleton Finset.univ m
    let f := (Ideal.quotEquivOfEq eq.symm).trans e
    obtain ⟨z, hz⟩ := f.surjective (fun i => mk _ (a i))
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective z
    refine ⟨x, fun i => (congruence _ _ _).2.mp ((congruence _ _ _).1.mp ?_)⟩
    exact (he x i).symm.trans (congrFun hz i)
  · intro x hx y
    constructor
    · intro hy
      exact Int.modEq_of_dvd (simultaneousDvd m h _ (fun i => ((hy i).trans (hx i).symm).dvd) Finset.univ)
    · intro hy i
      exact (hy.of_dvd (Finset.dvd_prod_of_mem m (Finset.mem_univ i))).trans (hx i)

variable [DecidableEq ι]

def omitted (k : ι) := ∏ j ∈ Finset.univ.erase k, m j

theorem bezout (hp : ∀ i, 0 < m i) (h : Pairwise (IsCoprime on m)) (k : ι) :
    omitted m k = (∏ i, m i) / m k ∧ ∃ u v : ℤ, u * omitted m k + v * m k = 1 := by
  constructor
  · rw [← Finset.mul_prod_erase Finset.univ m (Finset.mem_univ k),
      Int.mul_ediv_cancel_left _ (hp k).ne']
    rfl
  · exact partialBezout m h k (Finset.univ.erase k) (Finset.notMem_erase _ _)

theorem formula (h : Pairwise (IsCoprime on m)) (u v : ι → ℤ)
    (hu : ∀ i, u i * omitted m i + v i * m i = 1) :
    system m a (∑ i, a i * (u i * omitted m i)) ∧
    ∀ y, system m a y ↔ y ≡ (∑ i, a i * (u i * omitted m i)) [ZMOD ∏ i, m i] := by
  let I := fun i => Ideal.span {m i}
  let x := fun i => u i * omitted m i
  have hx (i : ι) : mk (I i) (x i) = 1 := by
    have e := congrArg (mk (I i)) (hu i)
    have z : mk (I i) (m i) = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr
      (Ideal.mem_span_singleton_self _)
    rwa [map_add, map_mul _ (v i), z, mul_zero, add_zero, map_one] at e
  have ho (i j : ι) (hji : j ≠ i) : x i ∈ I j :=
    Ideal.mem_span_singleton.mpr (dvd_mul_of_dvd_right
      (Finset.dvd_prod_of_mem m (Finset.mem_erase.mpr ⟨hji, Finset.mem_univ _⟩)) _)
  have hs : system m a (∑ i, a i * x i) := by
    intro j
    exact (congruence _ _ _).2.mp ((congruence _ _ _).1.mp (combine I x a hx ho j))
  exact ⟨hs, (integerCRT m a h).2 _ hs⟩

theorem numerical :
    (70 : ℤ) - 23 * 3 = 1 ∧ (-2 : ℤ) * 42 + 17 * 5 = 1 ∧ (15 : ℤ) - 14 = 1 ∧
    (5 : ℤ) * 70 + 1 * (-2 * 42) + 2 * 15 = 296 ∧ (296 : ℤ) = 210 + 86 ∧
    3 ∣ ((86 : ℤ) - 5) ∧ 5 ∣ ((86 : ℤ) - 1) ∧ 14 ∣ ((86 : ℤ) - 2) ∧
    ∀ y : ℤ, (y ≡ 5 [ZMOD 3] ∧ y ≡ 1 [ZMOD 5] ∧ y ≡ 2 [ZMOD 14]) ↔
      y ≡ 86 [ZMOD 210] := by
  refine ⟨by decide, by decide, by decide, by decide, by decide,
    by decide, by decide, by decide, ?_⟩
  let d : Fin 3 → ℤ := ![3, 5, 14]
  let b : Fin 3 → ℤ := ![5, 1, 2]
  let p : Fin 3 → ℤ := ![1, -2, 1]
  let q : Fin 3 → ℤ := ![-23, 17, -1]
  have hc : Pairwise (IsCoprime on d) := by
    intro i j
    fin_cases i <;> fin_cases j <;>
      first
      | exact fun h => (h rfl).elim
      | exact fun _ => by simp [d, Function.onFun, Int.isCoprime_iff_gcd_eq_one]; decide
  have he : ∀ i, p i * omitted d i + q i * d i = 1 := by decide
  have e := (formula d b hc p q he).2
  have hs : (∑ i, b i * (p i * omitted d i)) = 296 := by unfold d b p; decide
  have hd : (∏ i, d i) = 210 := by unfold d; decide
  rw [hs, hd] at e
  intro y
  have red : (296 : ℤ) ≡ 86 [ZMOD 210] := by decide
  have hr : y ≡ 296 [ZMOD 210] ↔ y ≡ 86 [ZMOD 210] := ⟨fun h => h.trans red, fun h => h.trans red.symm⟩
  rw [← hr, ← e y]
  simp [system, Fin.forall_fin_succ, d, b]

theorem solution (hp : ∀ i, 0 < m i) (h : Pairwise (IsCoprime on m)) :
    (∃ x, system m a x) ∧
    (∀ k, omitted m k = (∏ i, m i) / m k ∧ ∃ u v : ℤ, u * omitted m k + v * m k = 1) ∧
    ∀ u v : ι → ℤ, (∀ i, u i * omitted m i + v i * m i = 1) →
      system m a (∑ i, a i * (u i * omitted m i)) ∧
      ∀ y, system m a y ↔ y ≡ (∑ i, a i * (u i * omitted m i)) [ZMOD ∏ i, m i] :=
  ⟨(integerCRT m a h).1, bezout m hp h, formula m a h⟩

end Integer
end Arche.Rings.SeveralRemainders
