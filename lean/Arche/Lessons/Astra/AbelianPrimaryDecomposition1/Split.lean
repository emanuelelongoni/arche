import Arche.Lessons.Astra.AbelianPrimaryDecomposition1.Component

namespace Arche.Lessons.Astra.AbelianPrimaryDecomposition1.Split

open Finset CommGroup
variable {A : Type*} [CommGroup A]

open Arche.Lessons.CertFour.AbFinite Shared

lemma separate {m n : ℕ} (co : m.Coprime n) (a : A) (ha : a ^ (m*n) = 1) :
    ∃ x y : A, x ^ m = 1 ∧ y ^ n = 1 ∧ x*y = a := by
  have key := congrArg (fun z : ℤ => a ^ z) (m.gcd_eq_gcd_ab n)
  rw [zpow_add,zpow_mul,zpow_mul,zpow_natCast,zpow_natCast,zpow_natCast,
    co.gcd_eq_one,pow_one] at key
  refine ⟨(a^n)^(m.gcdB n),(a^m)^(m.gcdA n),?_,?_,(mul_comm _ _).trans key.symm⟩
  · rw [← zpow_natCast,zpow_comm,zpow_natCast,← pow_mul,Nat.mul_comm n m,ha,one_zpow]
  · rw [← zpow_natCast,zpow_comm,zpow_natCast,← pow_mul,ha,one_zpow]

lemma separate_unique {m n : ℕ} (co : m.Coprime n) {x y u v : A}
    (hx : x^m = 1) (hy : y^n = 1) (hu : u^m = 1) (hv : v^n = 1)
    (h : x*y = u*v) : x = u ∧ y = v := by
  have eq : x/u = v/y := by rw [div_eq_div_iff_mul_eq_mul, mul_comm v u,h]
  have ord : orderOf (x/u) = 1 :=
    Nat.eq_one_of_dvd_coprimes co
      (orderOf_dvd_of_pow_eq_one (by rw [div_pow,hx,hu,div_one]))
      (orderOf_dvd_of_pow_eq_one (by rw [eq,div_pow,hv,hy,div_one]))
  have hxu := div_eq_one.mp (orderOf_eq_one_iff.mp ord)
  exact ⟨hxu,mul_left_cancel (hxu ▸ h : u*y = u*v)⟩


variable {s : Finset ℕ} {e : ℕ → ℕ}

lemma coprime_rest {p : ℕ} (hp : p.Prime) (hs : ∀ i ∈ s, Nat.Prime i) (h : p ∉ s) :
    p.Coprime (∏ i ∈ s, i ^ e i) := by
  apply Nat.coprime_prod_right_iff.mpr
  intro i hi
  exact ((Nat.coprime_primes hp (hs i hi)).mpr (by rintro rfl; contradiction)).pow_right _

/-- The remaining product is in the complement A[q]. -/
lemma rest_pow (f : ℕ → A) (hf : ∀ i ∈ s, f i ^ (i ^ e i) = 1) :
    (∏ i ∈ s, f i) ^ (∏ i ∈ s, i ^ e i) = 1 := by
  rw [← Finset.prod_pow]
  apply Finset.prod_eq_one
  intro i hi
  apply orderOf_dvd_iff_pow_eq_one.mp
  exact (orderOf_dvd_of_pow_eq_one (hf i hi)).trans (Finset.dvd_prod_of_mem _ hi)

/-- Induction on the number of primes. The induction hypothesis applies to
the elements of A[q] directly, including uniqueness inside this complement. -/
lemma decomposition (s : Finset ℕ) (e : ℕ → ℕ) (hs : ∀ i ∈ s, Nat.Prime i)
    (a : A) (ha : a ^ (∏ i ∈ s, i ^ e i) = 1) :
    ∃ f : ℕ → A, (∀ i ∈ s, f i ^ (i ^ e i) = 1) ∧ (∏ i ∈ s, f i) = a ∧
      ∀ g : ℕ → A, (∀ i ∈ s, g i ^ (i ^ e i) = 1) → (∏ i ∈ s, g i) = a →
        ∀ i ∈ s, g i = f i := by
  induction s using Finset.induction_on generalizing a with
  | empty =>
    simp only [Finset.prod_empty,pow_one] at ha
    exact ⟨fun _ => 1,by simp,by simpa using ha.symm,by simp⟩
  | @insert p s hps ih =>
    rw [prod_insert hps] at ha
    have hs' (i) (hi : i ∈ s) := hs i (mem_insert_of_mem hi)
    have co := (coprime_rest (e := e) (hs p (mem_insert_self _ _)) hs' hps).pow_left (e p)
    obtain ⟨x,y,hx,hy,hxy⟩ := separate co a ha
    obtain ⟨f,hf,prod,uniq⟩ := ih hs' y hy
    let F (i : ℕ) := if i = p then x else f i
    have fp : F p = x := by simp [F]
    have fs (i : ℕ) (hi : i ∈ s) : F i = f i := by
      have ne : i ≠ p := by rintro rfl; contradiction
      simp [F,ne]
    refine ⟨F,?_,?_,?_⟩
    · intro i hi
      rcases mem_insert.mp hi with rfl|h
      · rwa [fp]
      · rw [fs i h]; exact hf i h
    · rw [prod_insert hps,fp,prod_congr rfl fs,prod,hxy]
    · intro g hg eq
      rw [prod_insert hps] at eq
      have hg' (i) (hi : i ∈ s) := hg i (mem_insert_of_mem hi)
      obtain ⟨hp,hr⟩ := separate_unique co (hg p (mem_insert_self _ _)) (rest_pow g hg')
        hx hy (eq.trans hxy.symm)
      intro i hi
      rcases mem_insert.mp hi with rfl|h
      · exact hp.trans fp.symm
      · exact (uniq g hg' hr i h).trans (fs i h).symm

/-- The order and exact annihilator of each component, by splitting that
prime power from the product of all remaining prime powers. -/
theorem component [Finite A] (hs : ∀ i ∈ s, Nat.Prime i)
    (h : Nat.card A = ∏ i ∈ s, i ^ e i) (p : ℕ) (hp : p ∈ s) :
    primaryComponent A p = killed A (p ^ e p) ∧ Nat.card (primaryComponent A p) = p ^ e p := by
  let q := ∏ i ∈ s.erase p, i ^ e i
  have hn : Nat.card A = p ^ e p * q := h.trans (s.mul_prod_erase _ hp).symm
  have co : p.Coprime q := coprime_rest (hs p hp)
    (fun i hi => hs i (mem_of_mem_erase hi)) (notMem_erase _ _)
  have he := Component.exactKernel (hs p hp) _ _ hn ((hs p hp).coprime_iff_not_dvd.mp co)
  refine ⟨he,?_⟩
  rw [he]
  have hq : 0 < q := Finset.prod_pos fun i hi => pow_pos (hs i (mem_of_mem_erase hi)).pos _
  exact ((CoprimeSplitting.by_counting A _ q (pow_pos (hs p hp).pos _) hq
    (co.pow_left (e p)) (fun a => by rw [← hn,pow_card_eq_one'])).2.2 hn).1

/-- All factors are actual primary subgroups of A. Restricting uniqueness
to s makes the empty product literal and avoids any constraints off s. -/
theorem certificate (A : Type*) [CommGroup A] [Finite A] (s : Finset ℕ) (e : ℕ → ℕ)
    (hs : ∀ i ∈ s, Nat.Prime i) (h : Nat.card A = ∏ i ∈ s, i ^ e i) :
    (∀ a : A, ∃ f : ℕ → A,
      (∀ i ∈ s, f i ∈ primaryComponent A i) ∧ (∏ i ∈ s, f i) = a ∧
      ∀ g : ℕ → A, (∀ i ∈ s, g i ∈ primaryComponent A i) → (∏ i ∈ s, g i) = a →
        ∀ i ∈ s, g i = f i) ∧
    (∀ i ∈ s, Nat.card (primaryComponent A i) = i ^ e i) := by
  refine ⟨?_,fun i hi => (component hs h i hi).2⟩
  intro a
  obtain ⟨f,hf,prod,uniq⟩ := decomposition s e hs a (by rw [← h,pow_card_eq_one'])
  refine ⟨f,fun i hi => mem_primaryComponent.mpr ⟨e i,hf i hi⟩,prod,?_⟩
  intro g hg
  apply uniq g
  intro i hi
  have hgi := hg i hi
  rwa [(component hs h i hi).1,mem_killed] at hgi

end Arche.Lessons.Astra.AbelianPrimaryDecomposition1.Split
