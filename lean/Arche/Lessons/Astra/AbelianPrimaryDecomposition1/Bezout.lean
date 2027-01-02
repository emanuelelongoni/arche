import Mathlib

namespace Arche.Lessons.Astra.AbelianPrimaryDecomposition1.Bezout

noncomputable section

def q (n p : ℕ) := n / p ^ n.factorization p

theorem gcd_one (n : ℕ) (hn : 1 < n) :
    n.primeFactors.gcd (fun p => (q n p : ℤ)) = 1 := by
  let d := n.primeFactors.gcd (fun p => (q n p : ℤ))
  have hd (p : ℕ) (hp : p ∈ n.primeFactors) : d.natAbs ∣ q n p := by
    simpa using Int.natAbs_dvd_natAbs.mpr
      (show d ∣ (q n p : ℤ) from Finset.gcd_dvd hp)
  have he : d.natAbs = 1 := by
    by_contra h
    obtain ⟨p,hp,pd⟩ := Nat.exists_prime_and_dvd h
    obtain ⟨r,hr,rn⟩ := Nat.exists_prime_and_dvd (by omega : n ≠ 1)
    have pn := pd.trans ((hd r (Nat.mem_primeFactors.mpr ⟨hr,rn,by omega⟩)).trans
      (Nat.ordCompl_dvd n r))
    exact Nat.not_dvd_ordCompl hp (by omega : n ≠ 0)
      (pd.trans (hd p (Nat.mem_primeFactors.mpr ⟨hp,pn,by omega⟩)))
  rw [← Finset.normalize_gcd, normalize_eq_one]
  exact Int.isUnit_iff_natAbs_eq.mpr he

theorem coefficients (n : ℕ) (hn : 1 < n) :
    ∃ c : ℕ → ℤ, ∑ p ∈ n.primeFactors, c p * ((n / p ^ n.factorization p : ℕ) : ℤ) = 1 := by
  obtain ⟨c,h⟩ := Finset.gcd_eq_sum_mul n.primeFactors (fun p => (q n p : ℤ))
  exact ⟨c,by simpa only [mul_comm,q] using h.symm.trans (gcd_one n hn)⟩

open CommGroup

variable {G : Type*} [CommGroup G]

def Pieces (s : Finset ℕ) (f : ℕ → G) (a : G) : Prop :=
  (∀ p ∈ s, p.Prime ∧ f p ∈ primaryComponent G p) ∧
  (∀ p ∉ s, f p = 1) ∧ ∏ p ∈ s, f p = a

lemma power_mem {n : ℕ} (a : G) (ha : a^n = 1) (p : ℕ) :
    a ^ q n p ∈ primaryComponent G p := by
  apply mem_primaryComponent.mpr
  refine ⟨n.factorization p,?_⟩
  rw [← pow_mul,mul_comm]
  exact (congrArg (a ^ ·) (Nat.ordProj_mul_ordCompl_eq_self n p)).trans ha

def split (n : ℕ) (c : ℕ → ℤ) (a : G) (p : ℕ) : G :=
  if p ∈ n.primeFactors then a ^ (c p * (q n p : ℤ)) else 1

lemma decompose {n : ℕ} {c : ℕ → ℤ}
    (hc : ∑ p ∈ n.primeFactors, c p * (q n p : ℤ) = 1) (a : G) (ha : a^n = 1) :
    Pieces n.primeFactors (split n c a) a := by
  refine ⟨fun p hp => ⟨(Nat.mem_primeFactors.mp hp).1,?_⟩,
    fun p hp => by simp [split,hp],?_⟩
  · rw [split,ite_eq_left hp,mul_comm,zpow_mul,zpow_natCast]
    exact (primaryComponent G p).zpow_mem (power_mem a ha p) _
  · have aux (s : Finset ℕ) : (∏ p ∈ s, a ^ (c p * (q n p : ℤ))) =
        a ^ (∑ p ∈ s, c p * (q n p : ℤ)) := by
      induction s using Finset.induction_on with
      | empty => simp
      | @insert p s hp ih => rw [Finset.prod_insert hp,Finset.sum_insert hp,ih,zpow_add]
    refine (Finset.prod_congr rfl (fun p hp => ite_eq_left hp)).trans ?_
    rw [aux,hc,zpow_one]

lemma exists_pieces {n : ℕ} (hn : 0 < n) (a : G) (ha : a^n = 1) :
    ∃ f, Pieces n.primeFactors f a := by
  rcases eq_or_lt_of_le (show 1 ≤ n from hn) with he|hl
  · subst n
    simp at ha
    exact ⟨fun _ => 1,by simp [Pieces,ha]⟩
  · obtain ⟨c,hc⟩ := coefficients n hl
    exact ⟨_,decompose hc a ha⟩

lemma separate (s : Finset ℕ) (f : ℕ → G)
    (hf : ∀ p ∈ s, p.Prime ∧ f p ∈ primaryComponent G p)
    (h : ∏ p ∈ s, f p = 1) (p : ℕ) (hp : p ∈ s) : f p = 1 := by
  have ord (r : ℕ) (hr : r ∈ s) : ∃ k : ℕ, orderOf (f r) = r^k := by
    have : Fact r.Prime := ⟨(hf r hr).1⟩
    exact mem_primaryComponent_iff_orderOf.mp (hf r hr).2
  let m := ∏ r ∈ s.erase p, orderOf (f r)
  have cop : Nat.Coprime (orderOf (f p)) m := by
    obtain ⟨k,hk⟩ := ord p hp
    rw [hk]
    apply Nat.Coprime.pow_left
    apply Nat.coprime_prod_right_iff.mpr
    intro r hr
    obtain ⟨ne,rs⟩ := Finset.mem_erase.mp hr
    obtain ⟨j,hj⟩ := ord r rs
    rw [hj]
    exact ((Nat.coprime_primes (hf p hp).1 (hf r rs).1).mpr ne.symm).pow_right _
  have pow : f p ^ m = 1 := by
    have eq := congrArg (· ^ m) h
    rw [← Finset.prod_pow,one_pow,Finset.prod_eq_single_of_mem p hp] at eq
    · exact eq
    · intro r hr ne
      exact orderOf_dvd_iff_pow_eq_one.mp (Finset.dvd_prod_of_mem _ (Finset.mem_erase.mpr ⟨ne,hr⟩))
  exact orderOf_eq_one_iff.mp (by simpa [Nat.gcd_eq_left (orderOf_dvd_of_pow_eq_one pow)] using cop.gcd_eq_one)

lemma unique {s t : Finset ℕ} {a : G} {f g : ℕ → G}
    (hf : Pieces s f a) (hg : Pieces t g a) : f = g := by
  let u := s ∪ t
  have extprod {v : Finset ℕ} {k : ℕ → G} (h : Pieces v k a) (hv : v ⊆ u) :
      ∏ p ∈ u, k p = a :=
    (Finset.prod_subset hv (fun p _ hn => h.2.1 p hn)).symm.trans h.2.2
  have extmem {v : Finset ℕ} {k : ℕ → G} (h : Pieces v k a) (p : ℕ) :
      k p ∈ primaryComponent G p := by
    by_cases hp : p ∈ v
    · exact (h.1 p hp).2
    · rw [h.2.1 p hp]; exact Subgroup.one_mem _
  have mem (p : ℕ) (hp : p ∈ u) :
      p.Prime ∧ f p / g p ∈ primaryComponent G p := by
    refine ⟨?_,Subgroup.div_mem _ (extmem hf p) (extmem hg p)⟩
    exact (Finset.mem_union.mp hp).elim (fun h => (hf.1 p h).1) (fun h => (hg.1 p h).1)
  have he : ∏ p ∈ u, f p / g p = 1 := by
    rw [Finset.prod_div_distrib,extprod hf Finset.subset_union_left,
      extprod hg Finset.subset_union_right,div_self']
  funext p
  by_cases hp : p ∈ u
  · exact div_eq_one.mp (separate u (fun r => f r / g r) mem he p hp)
  · rw [hf.2.1 p (fun h => hp (Finset.subset_union_left h)),
      hg.2.1 p (fun h => hp (Finset.subset_union_right h))]

theorem torsion (ht : ∀ a : G, IsOfFinOrder a) (a : G) :
    ∃! f, ∃ s, Pieces s f a := by
  obtain ⟨f,h⟩ := exists_pieces (ht a).orderOf_pos a (pow_orderOf_eq_one a)
  exact ⟨f,⟨_,h⟩,fun _ ⟨_,hk⟩ => unique hk h⟩

variable [Finite G]

theorem internal (a : G) : ∃! f, Pieces (Nat.card G).primeFactors f a := by
  obtain ⟨f,hf⟩ := exists_pieces Nat.card_pos a pow_card_eq_one'
  exact ⟨f,hf,fun _ hg => unique hg hf⟩

theorem component {p : ℕ} (hp : p.Prime) (a : G) :
    a ∈ primaryComponent G p ↔ a ^ (p ^ (Nat.card G).factorization p) = 1 := by
  have : Fact p.Prime := ⟨hp⟩
  refine ⟨fun h => ?_,fun h => mem_primaryComponent.mpr ⟨_,h⟩⟩
  obtain ⟨k,hk⟩ := mem_primaryComponent_iff_orderOf.mp h
  rw [← orderOf_dvd_iff_pow_eq_one,hk,← hp.pow_dvd_iff_dvd_ordProj Nat.card_pos.ne',← hk]
  exact orderOf_dvd_natCard a

omit [Finite G] in
theorem power_image {p : ℕ} (hp : p ∈ (Nat.card G).primeFactors) (a : G) :
    a ∈ primaryComponent G p ↔ ∃ x : G, x ^ q (Nat.card G) p = a := by
  refine ⟨fun h => ?_,by rintro ⟨x,rfl⟩; exact power_mem x pow_card_eq_one' p⟩
  have hn : 1 < Nat.card G := by
    obtain ⟨pp,pd,nz⟩ := Nat.mem_primeFactors.mp hp
    exact pp.one_lt.trans_le (Nat.le_of_dvd (Nat.pos_of_ne_zero nz) pd)
  obtain ⟨c,hc⟩ := coefficients _ hn
  let f (r : ℕ) := if r = p then a else 1
  have hf : Pieces {p} f a := by
    simpa [Pieces,f,(Nat.mem_primeFactors.mp hp).1] using h
  have e := congrFun (unique (decompose hc a pow_card_eq_one') hf) p
  simp only [split,ite_eq_left hp,f,ite_true] at e
  exact ⟨a ^ c p,by rw [← zpow_natCast,← zpow_mul]; exact e⟩

lemma product_size :
    (∏ p ∈ (Nat.card G).primeFactors, Nat.card (primaryComponent G p)) = Nat.card G := by
  let s := (Nat.card G).primeFactors
  let P := (p : ↥s) → primaryComponent G p.val
  let ext (x : P) (p : ℕ) : G := if h : p ∈ s then (x ⟨p,h⟩).val else 1
  let μ (x : P) := ∏ p ∈ s, ext x p
  have hx (x : P) : Pieces s (ext x) (μ x) := by
    refine ⟨fun p hp => ⟨(Nat.mem_primeFactors.mp hp).1,?_⟩,fun p hp => by simp [ext,hp],rfl⟩
    simp [ext,hp]
  have inj : Function.Injective μ := by
    intro x y he
    have e := unique (hx x) (show Pieces s (ext y) (μ x) by rw [he]; exact hx y)
    funext p
    apply Subtype.ext
    simpa [ext,p.property] using congrFun e p.val
  have sur : Function.Surjective μ := by
    intro a
    obtain ⟨f,hf,_⟩ := internal a
    let x : P := fun p => ⟨f p.val,(hf.1 p.val p.property).2⟩
    exact ⟨x,(Finset.prod_congr rfl (fun p (hp : p ∈ s) =>
      show ext x p = f p by simp [ext,hp,x])).trans hf.2.2⟩
  have e := Nat.card_congr (Equiv.ofBijective μ ⟨inj,sur⟩)
  change Nat.card ((p : ↥s) → primaryComponent G p.val) = Nat.card G at e
  rw [Nat.card_pi] at e
  exact (Finset.prod_subtype s (fun _ => Iff.rfl) (fun p => Nat.card (primaryComponent G p))).trans e

theorem size {p : ℕ} (hp : p ∈ (Nat.card G).primeFactors) :
    Nat.card (primaryComponent G p) = p ^ (Nat.card G).factorization p := by
  let f (r : ℕ) := Nat.card (primaryComponent G r)
  have ex (r : ℕ) (hr : r ∈ (Nat.card G).primeFactors) :
      ∃ k : ℕ, f r = r ^ k := by
    have : Fact r.Prime := ⟨(Nat.mem_primeFactors.mp hr).1⟩
    exact IsPGroup.iff_card.mp primaryComponent.isPGroup
  have e := Nat.factorization_prod_apply (p := p) (g := f)
    (S := (Nat.card G).primeFactors) (fun _ _ => Nat.card_pos.ne')
  rw [show (∏ r ∈ (Nat.card G).primeFactors, f r) = Nat.card G from product_size (G := G),
    Finset.sum_eq_single_of_mem p hp] at e
  · obtain ⟨k,hk⟩ := ex p hp
    rw [hk,Nat.factorization_pow,smul_apply,
      (Nat.mem_primeFactors.mp hp).1.factorization_self,smul_eq_mul,mul_one] at e
    rw [e]
    exact hk
  · intro r hr ne
    obtain ⟨k,hk⟩ := ex r hr
    rw [hk,Nat.factorization_pow,(Nat.mem_primeFactors.mp hr).1.factorization]
    simp [ne]

omit [Finite G] in
/-- The factor indexed by p is the same for every Bézout identity. -/
theorem coordinate {c : ℕ → ℤ}
    (hc : ∑ p ∈ (Nat.card G).primeFactors, c p * (q (Nat.card G) p : ℤ) = 1)
    {a : G} {f : ℕ → G} (hf : Pieces (Nat.card G).primeFactors f a)
    (p : ℕ) (hp : p ∈ (Nat.card G).primeFactors) :
    f p = a ^ (c p * (q (Nat.card G) p : ℤ)) := by
  rw [unique hf (decompose hc a pow_card_eq_one'),split,ite_eq_left hp]

theorem certificate :
    (∀ (A : Type*) [CommGroup A] [Finite A],
      let n := Nat.card A
      (∀ a : A, ∃! f, Pieces n.primeFactors f a) ∧
      (∀ p ∈ n.primeFactors, Nat.card (primaryComponent A p) = p ^ n.factorization p) ∧
      (∀ p ∈ n.primeFactors, ∀ a : A,
        (a ∈ primaryComponent A p ↔ a ^ (p ^ n.factorization p) = 1) ∧
        (a ∈ primaryComponent A p ↔ ∃ x : A, x ^ q n p = a)) ∧
      (1 < n →
        n.primeFactors.gcd (fun p => (q n p : ℤ)) = 1 ∧
        (∃ c : ℕ → ℤ, ∑ p ∈ n.primeFactors, c p * (q n p : ℤ) = 1) ∧
        ∀ c : ℕ → ℤ, (∑ p ∈ n.primeFactors, c p * (q n p : ℤ)) = 1 →
          ∀ (a : A) (f : ℕ → A), Pieces n.primeFactors f a →
            ∀ p ∈ n.primeFactors, f p = a ^ (c p * (q n p : ℤ)))) ∧
    (∀ (A : Type*) [CommGroup A], (∀ a : A, IsOfFinOrder a) →
      ∀ a : A, ∃! f, ∃ s, Pieces s f a) := by
  refine ⟨?_,fun _ _ => torsion⟩
  intro A _ _
  exact ⟨internal,fun _ hp => size hp,
    fun _ hp a => ⟨component (Nat.mem_primeFactors.mp hp).1 a,power_image hp a⟩,
    fun hn => ⟨gcd_one _ hn,coefficients _ hn,fun _ hc _ _ hf => coordinate hc hf⟩⟩


end
end Arche.Lessons.Astra.AbelianPrimaryDecomposition1.Bezout
