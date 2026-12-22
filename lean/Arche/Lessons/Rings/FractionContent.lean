import Mathlib.Algebra.Polynomial.Lifts
import Mathlib.RingTheory.Localization.NumDen
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.RingTheory.UniqueFactorizationDomain.NormalizedFactors
import Mathlib.RingTheory.UniqueFactorizationDomain.GCDMonoid
import Mathlib.RingTheory.Polynomial.Content
import Mathlib.RingTheory.Int.Basic
import Mathlib.Algebra.EuclideanDomain.Int
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

namespace Arche.FractionContent
open UniqueFactorizationMonoid Polynomial
variable {R K : Type*} [CommRing R] [IsDomain R] [Field K] [Algebra R K] [IsFractionRing R K]
variable [UniqueFactorizationMonoid R] [NormalizationMonoid R] [DecidableEq R]
local notation "j" => algebraMap R K
local notation "N" => normalizedFactors
open IsFractionRing
-- Integer component only. The exponent at zero is infinite, so contents tests omit zero coefficients.
noncomputable def v (p : R) (x : K) : ℤ :=
  ((N (num R x)).count p : ℤ) - (N (den R x : R)).count p

omit [UniqueFactorizationMonoid R] [IsDomain R] [NormalizationMonoid R] [DecidableEq R] in
theorem nz {a : R} (ha : a ≠ 0) : j a ≠ 0 :=
  fun h => ha ((IsFractionRing.injective R K) (h.trans (map_zero j).symm))

omit [NormalizationMonoid R] [DecidableEq R] in
theorem rep {x : K} {a b : R} (hb : b ≠ 0) (h : j a / j b = x) :
    ∃ m : R, m ≠ 0 ∧ a = num R x * m ∧ b = (den R x : R) * m := by
  have hd := mem_nonZeroDivisors_iff_ne_zero.mp (den R x).property
  have c : a * (den R x : R) = num R x * b := by
    apply IsFractionRing.injective R K
    rw [map_mul,map_mul]
    exact (div_eq_div_iff (nz hb) (nz hd)).mp (h.trans (mk'_num_den' R x).symm)
  obtain ⟨m,hm⟩ := (num_den_reduced R x).symm.dvd_of_dvd_mul_left
    (show (den R x : R) ∣ num R x * b by rw [← c]; exact dvd_mul_left _ _)
  refine ⟨m,right_ne_zero_of_mul (hm ▸ hb),?_,hm⟩
  apply mul_right_cancel₀ hd
  rw [c,hm]
  ring

theorem readRep {x : K} (hx : x ≠ 0) {a b : R} (hb : b ≠ 0) (h : j a / j b = x) (p : R) :
    v p x = ((N a).count p : ℤ) - (N b).count p := by
  obtain ⟨m,hm,rfl,rfl⟩ := rep hb h
  have hd := mem_nonZeroDivisors_iff_ne_zero.mp (den R x).property
  have hn := mt (num_eq_zero (A := R) x).mp hx
  rw [v,normalizedFactors_mul hn hm,normalizedFactors_mul hd hm,
    Multiset.count_add,Multiset.count_add]
  omega

theorem independence {a b c d : R} (ha : a ≠ 0) (hb : b ≠ 0) (hd : d ≠ 0)
    (h : j a / j b = j c / j d) (p : R) :
    ((N a).count p : ℤ) - (N b).count p = ((N c).count p : ℤ) - (N d).count p := by
  have hn : j a / j b ≠ 0 := div_ne_zero (nz ha) (nz hb)
  exact (readRep hn hb rfl p).symm.trans (readRep hn hd h.symm p)

theorem vEmbed (p a : R) : v p (j a) = ((N a).count p : ℤ) := by
  by_cases ha : a = 0
  · subst a
    simp [v,normalizedFactors_of_isUnit (isUnit_den_zero (A := R) (K := K))]
  rw [readRep (nz ha) one_ne_zero (show j a / j 1 = j a by simp)]
  simp

theorem vMul (p : R) {x y : K} (hx : x ≠ 0) (hy : y ≠ 0) :
    v p (x*y) = v p x + v p y := by
  have h (z : K) := mem_nonZeroDivisors_iff_ne_zero.mp (den R z).property
  rw [readRep (mul_ne_zero hx hy) (mul_ne_zero (h x) (h y))
    (show j (num R x * num R y) / j ((den R x : R) * (den R y : R)) = x*y by
      rw [map_mul,map_mul,← div_mul_div_comm,mk'_num_den',mk'_num_den']),
    normalizedFactors_mul (mt (num_eq_zero (A := R) x).mp hx) (mt (num_eq_zero (A := R) y).mp hy),
    normalizedFactors_mul (h x) (h y),Multiset.count_add,Multiset.count_add,v,v]
  omega

theorem integral {x : K} (hx : x ≠ 0) :
    (∃ a : R, j a = x) ↔ ∀ p : R, 0 ≤ v p x := by
  constructor
  · rintro ⟨a,rfl⟩ p
    rw [vEmbed]
    exact Int.natCast_nonneg _
  · intro h
    apply isInteger_of_isUnit_den (A := R) (x := x)
    apply (num_den_reduced R x).symm.isUnit_of_dvd
    apply (dvd_iff_normalizedFactors_le_normalizedFactors
      (mem_nonZeroDivisors_iff_ne_zero.mp (den R x).property)
      (mt (num_eq_zero (A := R) x).mp hx)).mpr
    apply Multiset.le_iff_count.mpr
    intro p
    specialize h p
    unfold v at h
    omega

theorem vOne (p : R) : v p (1 : K) = 0 := by
  simpa using vEmbed (K := K) p 1

theorem vDiv (p : R) {x y : K} (hx : x ≠ 0) (hy : y ≠ 0) :
    v p (x/y) = v p x - v p y := by
  have t := vMul p (div_ne_zero hx hy) hy
  rw [div_mul_cancel₀ _ hy] at t
  omega

theorem vPow (p : R) {x : K} (hx : x ≠ 0) (n : ℤ) :
    v p (x^n) = n * v p x := by
  have nat (m : ℕ) : v p (x^m) = m * v p x := by
    induction m with
    | zero => simp [vOne]
    | succ m ih => rw [pow_succ,vMul p (pow_ne_zero _ hx) hx,ih]; push_cast; ring
  cases n with
  | ofNat m => simpa using nat m
  | negSucc m =>
    rw [zpow_negSucc,← one_div,vDiv _ one_ne_zero (pow_ne_zero _ hx),vOne,nat]
    simp [Int.negSucc_eq]
    ring

theorem units {x y : K} (hx : x ≠ 0) (hy : y ≠ 0) :
    (∀ p : R, v p x = v p y) ↔ ∃ u : Rˣ, x = y * j u := by
  constructor
  · intro h
    obtain ⟨a,ha⟩ := (integral (R := R) (div_ne_zero hx hy)).mpr
      (fun p => by rw [vDiv p hx hy,h]; omega)
    obtain ⟨b,hb⟩ := (integral (R := R) (div_ne_zero hy hx)).mpr
      (fun p => by rw [vDiv p hy hx,h]; omega)
    have h1 : a*b = 1 := by
      apply IsFractionRing.injective R K
      rw [map_mul,ha,hb,map_one]
      field_simp
    refine ⟨⟨a,b,h1,(mul_comm _ _).trans h1⟩,?_⟩
    change x = y * j a
    rw [ha,mul_div_cancel₀ _ hy]
  · rintro ⟨u,rfl⟩ p
    rw [vMul p hy (nz u.ne_zero),vEmbed,normalizedFactors_of_isUnit u.isUnit]
    simp

omit [Algebra R K] [IsFractionRing R K] in
theorem noPrime (x : K) : ¬ Prime x :=
  fun h => h.not_isUnit (isUnit_iff_ne_zero.mpr h.ne_zero)

def Good (s : Finset R) : Prop :=
  (∀ p ∈ s, Prime p) ∧ (∀ p ∈ s, ∀ q ∈ s, Associated p q → p = q)

noncomputable def prod (K : Type*) [Field K] [Algebra R K] (s : Finset R) (e : R → ℤ) : K :=
  ∏ p ∈ s, (algebraMap R K p) ^ e p

variable {s : Finset R}

omit [UniqueFactorizationMonoid R] [IsDomain R] [NormalizationMonoid R] [DecidableEq R] in
theorem prodNz (hs : Good s) (e : R → ℤ) : prod K s e ≠ 0 :=
  Finset.prod_ne_zero_iff.mpr fun p hp => zpow_ne_zero _ (nz (hs.1 p hp).ne_zero)

theorem atCount (hs : Good s) (e : R → ℤ) (q : R) :
    v q (prod K s e) = ∑ p ∈ s, if normalize p = q then e p else 0 := by
  induction s using Finset.induction_on with
  | empty => simp [prod,vOne]
  | @insert p t hp ih =>
    have h : Good t := ⟨fun a ha => hs.1 a (Finset.mem_insert_of_mem ha),
      fun a ha b hb => hs.2 a (Finset.mem_insert_of_mem ha) b (Finset.mem_insert_of_mem hb)⟩
    have ip := hs.1 p (Finset.mem_insert_self _ _)
    rw [show prod K (insert p t) e = j p ^ e p * prod K t e from Finset.prod_insert hp,
      Finset.sum_insert hp,vMul q (zpow_ne_zero _ (nz ip.ne_zero)) (prodNz h _),
      vPow _ (nz ip.ne_zero),vEmbed,normalizedFactors_irreducible ip.irreducible,
      Multiset.count_singleton,ih h]
    by_cases eq : normalize p = q
    · simp [eq]
    · simp [eq,Ne.symm eq]

theorem entry (hs : Good s) (e : R → ℤ) (u : Rˣ) {p : R} (hp : p ∈ s) :
    v (normalize p) (prod K s e * j u) = e p := by
  rw [((units (mul_ne_zero (prodNz hs e) (nz u.ne_zero)) (prodNz hs e)).mpr ⟨u,rfl⟩),
    atCount hs,Finset.sum_eq_single_of_mem p hp,ite_eq_left rfl]
  exact fun q hq h => ite_eq_right fun eq =>
    h (hs.2 q hq p hp (normalize_eq_normalize_iff_associated.mp eq))

theorem recover (hs : Good s) (e : R → ℤ) (u : Rˣ) (p : R)
    (hp : v p (prod K s e * j u) ≠ 0) : ∃ q ∈ s, normalize q = p := by
  by_contra h
  apply hp
  rw [((units (mul_ne_zero (prodNz hs e) (nz u.ne_zero)) (prodNz hs e)).mpr ⟨u,rfl⟩),
    atCount hs]
  exact Finset.sum_eq_zero fun q hq => ite_eq_right fun eq => h ⟨q,hq,eq⟩

theorem unique {t : Finset R} (hs : Good s) (ht : Good t) (e f : R → ℤ)
    (he : ∀ p ∈ s, e p ≠ 0) (hf : ∀ q ∈ t, f q ≠ 0) (u w : Rˣ)
    (h : prod K s e * j u = prod K t f * j w) :
    s.card = t.card ∧ ∀ p ∈ s, ∃! q, q ∈ t ∧ Associated p q ∧ e p = f q := by
  have eq : s.image normalize = t.image normalize := by
    ext x
    simp only [Finset.mem_image]
    constructor
    · rintro ⟨p,hp,rfl⟩
      exact recover ht f w _ (K := K) (by rw [← h,entry hs e u hp]; exact he p hp)
    · rintro ⟨q,hq,rfl⟩
      exact recover hs e u _ (K := K) (by rw [h,entry ht f w hq]; exact hf q hq)
  have size {a : Finset R} (ha : Good a) : (a.image normalize).card = a.card :=
    Finset.card_image_of_injOn fun p hp q hq hh =>
      ha.2 p hp q hq (normalize_eq_normalize_iff_associated.mp hh)
  refine ⟨by rw [← size hs,← size ht,eq],?_⟩
  intro p hp
  obtain ⟨q,hq,hqp⟩ := Finset.mem_image.mp (eq ▸ Finset.mem_image_of_mem normalize hp :
    normalize p ∈ t.image normalize)
  have pq := normalize_eq_normalize_iff_associated.mp hqp.symm
  refine ⟨q,⟨hq,pq,?_⟩,fun r hr => ht.2 r hr.1 q hq (hr.2.1.symm.trans pq)⟩
  rw [← entry hs e u hp (K := K),h,← hqp,entry ht f w hq]

noncomputable def places (R : Type*) [CommRing R] [IsDomain R] [UniqueFactorizationMonoid R]
    [NormalizationMonoid R] [DecidableEq R] [Algebra R K] [IsFractionRing R K] (x : K) :=
  (N (num R x)).toFinset ∪ (N (den R x : R)).toFinset

theorem placesOk (x : K) (p : R) (h : p ∈ places R x) : Prime p ∧ normalize p = p := by
  simp only [places,Finset.mem_union,Multiset.mem_toFinset] at h
  rcases h with h|h <;> exact ⟨(irreducible_of_normalized_factor _ h).prime,
    normalize_normalized_factor _ h⟩

theorem outside (x : K) (p : R) (h : p ∉ places R x) : v p x = 0 := by
  simp only [places,Finset.mem_union,Multiset.mem_toFinset,not_or] at h
  rw [v,Multiset.count_eq_zero.mpr h.1,Multiset.count_eq_zero.mpr h.2]
  simp

theorem realize (e : R → ℤ) (hs : ∀ p ∈ s, Prime p ∧ normalize p = p)
    (ht : ∀ p, p ∉ s → e p = 0) : Good s ∧ prod K s e ≠ 0 ∧ ∀ p, v p (prod K s e) = e p := by
  have g : Good s := ⟨fun p hp => (hs p hp).1,fun p hp q hq h => by
    rw [← (hs p hp).2,← (hs q hq).2,normalize_eq_normalize_iff_associated.mpr h]⟩
  refine ⟨g,prodNz g _,fun p => ?_⟩
  rw [atCount g]
  by_cases hp : p ∈ s
  · rw [Finset.sum_eq_single_of_mem p hp,(hs p hp).2,ite_eq_left rfl]
    intro q hq ne
    rw [(hs q hq).2,ite_eq_right ne]
  · rw [ht p hp]
    exact Finset.sum_eq_zero fun q hq => ite_eq_right fun eq =>
      hp (by rwa [← show q = p from (hs q hq).2.symm.trans eq])

theorem factor (R : Type*) [CommRing R] [IsDomain R] [UniqueFactorizationMonoid R]
    [NormalizationMonoid R] [DecidableEq R] [Algebra R K] [IsFractionRing R K]
    {x : K} (hx : x ≠ 0) :
    ∃ (s : Finset R) (u : Rˣ), Good s ∧ (∀ p ∈ s, v p x ≠ 0) ∧
      x = prod K s (fun p => v p x) * algebraMap R K u := by
  let t := (places R x).filter (fun p => v p x ≠ 0)
  have he (p : R) (h : p ∉ t) : v p x = 0 := by
    by_cases hp : p ∈ places R x
    · exact not_not.mp fun n => h (Finset.mem_filter.mpr ⟨hp,n⟩)
    · exact outside x p hp
  obtain ⟨g,nz',hv⟩ := realize (K := K) (s := t) (fun p => v p x)
    (fun p h => placesOk x p (Finset.mem_filter.mp h).1) he
  obtain ⟨u,hu⟩ := (units (R := R) hx nz').mp fun p => (hv p).symm
  exact ⟨t,u,g,fun p h => (Finset.mem_filter.mp h).2,hu⟩

-- Apply this finite-array lemma to nonzero entries. The content of the zero polynomial is handled separately.
theorem finiteExtrema (R : Type*) [CommRing R] [IsDomain R] [UniqueFactorizationMonoid R]
    [NormalizationMonoid R] [DecidableEq R] [Algebra R K] [IsFractionRing R K]
    (A : Finset K) (hA : A.Nonempty) :
    ∃ g l : K, g ≠ 0 ∧ l ≠ 0 ∧ ∀ p : R,
      (∀ a ∈ A, v p g ≤ v p a ∧ v p a ≤ v p l) ∧
      (∃ a ∈ A, v p g = v p a) ∧ ∃ a ∈ A, v p l = v p a := by
  let t := A.biUnion (places R)
  have ht (p : R) (h : p ∈ t) : Prime p ∧ normalize p = p := by
    obtain ⟨x,_,hx⟩ := Finset.mem_biUnion.mp h
    exact placesOk x p hx
  choose i hi lo using fun p : R => Finset.exists_min_image A (v p) hA
  choose k hk up using fun p : R => Finset.exists_max_image A (v p) hA
  have he (p : R) (h : p ∉ t) (x : K) (hx : x ∈ A) : v p x = 0 :=
    outside x p fun hp => h (Finset.mem_biUnion.mpr ⟨x,hx,hp⟩)
  obtain ⟨_,hg,eg⟩ := realize (K := K) (fun p => v p (i p)) ht (fun p h => he p h _ (hi p))
  obtain ⟨_,hl,el⟩ := realize (K := K) (fun p => v p (k p)) ht (fun p h => he p h _ (hk p))
  refine ⟨_,_,hg,hl,fun p => ?_⟩
  rw [eg,el]
  exact ⟨fun a ha => ⟨lo p a ha,up p a ha⟩,⟨_,hi p,rfl⟩,⟨_,hk p,rfl⟩⟩

variable (R)
def contents (f : K[X]) : Set K :=
  {a | (f = 0 ∧ a = 0) ∨ (a ≠ 0 ∧ ∀ p : R,
    (∀ i, f.coeff i ≠ 0 → v p a ≤ v p (f.coeff i)) ∧
    ∃ i, f.coeff i ≠ 0 ∧ v p a = v p (f.coeff i))}

def over (f : K[X]) : Prop := ∀ i, ∃ a : R, algebraMap R K a = f.coeff i

theorem contentZero : contents R (0 : K[X]) = {0} := by
  ext a
  constructor
  · rintro (⟨_,rfl⟩|⟨_,h⟩)
    · rfl
    · obtain ⟨i,hi,_⟩ := (h 0).2
      simp at hi
  · intro h
    exact Or.inl ⟨rfl,h⟩

theorem existsContent (f : K[X]) : (contents R f).Nonempty := by
  classical
  by_cases hf : f = 0
  · exact ⟨0,Or.inl ⟨hf,rfl⟩⟩
  let A := f.support.image f.coeff
  have ha : A.Nonempty := (support_nonempty.mpr hf).image _
  obtain ⟨g,_,hg,_,hm⟩ := finiteExtrema R A ha
  refine ⟨g,Or.inr ⟨hg,fun p => ⟨fun i hi =>
    ((hm p).1 _ (Finset.mem_image_of_mem _ (mem_support_iff.mpr hi))).1,?_⟩⟩⟩
  obtain ⟨x,hx,he⟩ := (hm p).2.1
  obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hx
  exact ⟨i,mem_support_iff.mp hi,he⟩

theorem homogeneity (a : K) (f : K[X]) :
    contents R (C a * f) = (fun x => a*x) '' contents R f := by
  by_cases ha : a = 0
  · subst a
    obtain ⟨b,hb⟩ := existsContent R f
    rw [map_zero,zero_mul,contentZero]
    ext x
    constructor
    · rintro (rfl : x = 0)
      exact ⟨b,hb,zero_mul b⟩
    · rintro ⟨y,_,rfl⟩
      exact zero_mul _
  by_cases hf : f = 0
  · subst f
    simp [contentZero]
  have h := mul_ne_zero (show C a ≠ (0 : K[X]) by simpa) hf
  ext x
  constructor
  · rintro (⟨hz,_⟩|⟨hx,hm⟩)
    · contradiction
    refine ⟨x/a,Or.inr ⟨div_ne_zero hx ha,fun p => ?_⟩,mul_div_cancel₀ _ ha⟩
    rw [vDiv p hx ha]
    constructor
    · intro i hi
      have hh := (hm p).1 i (by rw [coeff_C_mul]; exact mul_ne_zero ha hi)
      rw [coeff_C_mul,vMul p ha hi] at hh
      omega
    · obtain ⟨i,hi,he⟩ := (hm p).2
      rw [coeff_C_mul] at hi he
      have hn := right_ne_zero_of_mul hi
      rw [vMul p ha hn] at he
      exact ⟨i,hn,by omega⟩
  · rintro ⟨y,(⟨hz,_⟩|⟨hy,hm⟩),rfl⟩
    · contradiction
    refine Or.inr ⟨mul_ne_zero ha hy, fun p => ?_⟩
    rw [vMul p ha hy]
    constructor
    · intro i hi
      rw [coeff_C_mul] at hi
      have hn := right_ne_zero_of_mul hi
      rw [coeff_C_mul,vMul p ha hn]
      exact add_le_add_right ((hm p).1 i hn) _
    · obtain ⟨i,hi,he⟩ := (hm p).2
      refine ⟨i,?_,?_⟩
      · rw [coeff_C_mul]
        exact mul_ne_zero ha hi
      · rw [coeff_C_mul,vMul p ha hi,he]

theorem membership (f : K[X]) :
    (over R f ↔ ∀ a ∈ contents R f, ∃ r : R, j r = a) ∧ (1 ∈ contents R f → over R f) := by
  have one (a : K) (h : a ∈ contents R f) (hr : ∃ r : R, j r = a) : over R f := by
    intro i
    by_cases hz : f.coeff i = 0
    · exact ⟨0,(map_zero j).trans hz.symm⟩
    rcases h with ⟨rfl,_⟩|⟨ha,h⟩
    · simp at hz
    exact (integral hz).mpr fun p => le_trans ((integral ha).mp hr p) ((h p).1 i hz)
  refine ⟨⟨?_,?_⟩,fun h => one 1 h ⟨1,map_one _⟩⟩
  · rintro hf a (⟨_,rfl⟩|⟨ha,h⟩)
    · exact ⟨0,map_zero _⟩
    apply (integral ha).mpr
    intro p
    obtain ⟨i,hi,he⟩ := (h p).2
    rw [he]
    exact (integral hi).mp (hf i) _
  · intro h
    obtain ⟨a,ha⟩ := existsContent R f
    exact one a ha (h a ha)

theorem primitivePart (f : K[X]) (a : K) :
    a ∈ contents R f ↔ ∃ g : K[X], f = C a * g ∧ 1 ∈ contents R g ∧ over R g := by
  constructor
  · intro h
    by_cases hf : f = 0
    · subst f
      rw [contentZero] at h
      have ha : a = 0 := h
      have hp : (1 : K) ∈ contents R (1 : K[X]) := by
        refine Or.inr ⟨one_ne_zero,fun p => ⟨?_,⟨0,by simp,by simp⟩⟩⟩
        intro i hi
        by_cases h0 : i = 0
        · simp [h0]
        · simp [coeff_one,h0] at hi
      exact ⟨1,by simp [ha],hp,(membership R 1).2 hp⟩
    have ha : a ≠ 0 := by
      rcases h with h|h
      · exact (hf h.1).elim
      exact h.1
    let g := C a⁻¹ * f
    have hg : 1 ∈ contents R g := by
      unfold g; rw [homogeneity]
      exact ⟨a,h,inv_mul_cancel₀ ha⟩
    exact ⟨g,by unfold g; rw [← mul_assoc,← map_mul,mul_inv_cancel₀ ha,map_one,one_mul],
      hg,(membership R g).2 hg⟩
  · rintro ⟨g,rfl,hg,_⟩
    rw [homogeneity]
    exact ⟨1,hg,mul_one _⟩

theorem scalingClass {f : K[X]} {a b : K} (ha : a ∈ contents R f) :
    b ∈ contents R f ↔ ∃ u : Rˣ, b = a * j u := by
  by_cases hf : f = 0
  · subst f
    rw [contentZero,Set.mem_singleton_iff] at ha
    simp [ha,contentZero]
  have hn := (Or.resolve_left ha (fun h => hf h.1))
  constructor
  · intro hb
    have hm := Or.resolve_left hb (fun h => hf h.1)
    apply (units hm.1 hn.1).mp
    intro p
    obtain ⟨i,hi,ei⟩ := (hn.2 p).2
    obtain ⟨k,hk,ek⟩ := (hm.2 p).2
    exact le_antisymm (ei.symm ▸ (hm.2 p).1 i hi) (ek.symm ▸ (hn.2 p).1 k hk)
  · rintro ⟨u,rfl⟩
    have h := mul_ne_zero hn.1 (nz (K := K) u.ne_zero)
    refine Or.inr ⟨h,fun p => ?_⟩
    rw [((units h hn.1).mpr ⟨u,rfl⟩)]
    exact hn.2 p

variable {R}
omit [UniqueFactorizationMonoid R] [NormalizationMonoid R] [DecidableEq R]
    [IsDomain R] [IsFractionRing R K] in
theorem mapOver (f : R[X]) : over R (f.map j) :=
  fun i => ⟨f.coeff i,(Polynomial.coeff_map _ _).symm⟩

theorem divides (r : R) (f : R[X]) :
    C r ∣ f ↔ ∀ a ∈ contents R (f.map j), ∃ b : R, a = j r * j b := by
  constructor
  · rintro ⟨g,rfl⟩
    rw [Polynomial.map_mul,map_C,homogeneity]
    rintro a ⟨y,hy,rfl⟩
    obtain ⟨b,hb⟩ := (membership R _).1.mp (mapOver (K := K) g) _ hy
    exact ⟨b,by rw [hb]⟩
  · intro h
    by_cases hz : f.map j = 0
    · have h0 := Polynomial.map_injective j (IsFractionRing.injective R K)
        (hz.trans (Polynomial.map_zero j).symm)
      rw [h0]
      exact dvd_zero _
    obtain ⟨a,ha⟩ := existsContent R (f.map j)
    obtain ⟨g,hg,_,ho⟩ := (primitivePart R _ a).mp ha
    obtain ⟨b,hb⟩ := h a ha
    rw [C_dvd_iff_dvd_coeff]
    intro i
    obtain ⟨c,hc⟩ := ho i
    refine ⟨b*c,IsFractionRing.injective R K ?_⟩
    rw [← coeff_map,hg,coeff_C_mul,hb,← hc,map_mul,map_mul,mul_assoc]

theorem primitiveOver (f : R[X]) :
    1 ∈ contents R (f.map j) ↔ f.IsPrimitive := by
  rw [isPrimitive_iff_isUnit_of_C_dvd]
  constructor
  · intro h r hr
    obtain ⟨b,hb⟩ := (divides (K := K) r f).mp hr 1 h
    exact isUnit_of_dvd_one ⟨b,IsFractionRing.injective R K (by rw [map_one,map_mul,hb])⟩
  · intro h
    obtain ⟨a,ha⟩ := existsContent R (f.map j)
    obtain ⟨r,rfl⟩ := (membership R _).1.mp (mapOver (K := K) f) _ ha
    have hu := h r ((divides (K := K) r f).mpr (by
      intro b hb
      obtain ⟨u,hu⟩ := (scalingClass R ha).mp hb
      exact ⟨u,hu⟩))
    obtain ⟨u,rfl⟩ := hu
    exact (scalingClass R ha).mpr ⟨u⁻¹,by rw [← map_mul,Units.mul_inv,map_one]⟩

theorem allGCD (a : R) (f : R[X]) :
    j a ∈ contents R (f.map j) ↔
      C a ∣ f ∧ ∀ d : R, C d ∣ f → d ∣ a := by
  constructor
  · intro ha
    constructor
    · apply (divides (K := K) a f).mpr
      intro b hb
      obtain ⟨u,hu⟩ := (scalingClass R ha).mp hb
      exact ⟨u,hu⟩
    · intro d hd
      obtain ⟨b,hb⟩ := (divides (K := K) d f).mp hd _ ha
      exact ⟨b,IsFractionRing.injective R K (by rw [map_mul,hb])⟩
  · rintro ⟨had,ha⟩
    obtain ⟨x,hx⟩ := existsContent R (f.map j)
    obtain ⟨b,rfl⟩ := (membership R _).1.mp (mapOver (K := K) f) _ hx
    have hb : C b ∣ f := by
      apply (divides (K := K) b f).mpr
      intro y hy
      obtain ⟨u,hu⟩ := (scalingClass R hx).mp hy
      exact ⟨u,hu⟩
    obtain ⟨c,hc⟩ := (divides (K := K) a f).mp had _ hx
    have ab : a ∣ b := ⟨c,IsFractionRing.injective R K (by rw [map_mul,hc])⟩
    obtain ⟨u,hu⟩ := associated_of_dvd_dvd (ha _ hb) ab
    exact (scalingClass R hx).mpr ⟨u,by rw [← map_mul,hu]⟩

theorem padding :
    Good (∅ : Finset ℤ) ∧ Good ({2} : Finset ℤ) ∧
    prod ℚ (∅ : Finset ℤ) (fun _ => 0) = 1 ∧
    prod ℚ ({2} : Finset ℤ) (fun _ => 0) = 1 ∧
    (∅ : Finset ℤ).card ≠ ({2} : Finset ℤ).card := by
  have two : Prime (2 : ℤ) := by norm_num
  simp [Good,prod,two]

theorem samePrime :
    Prime (2 : ℤ) ∧ Prime (-2 : ℤ) ∧ (-2 : ℤ) ≠ 2 ∧
      Associated (-2 : ℤ) 2 ∧ v (normalize (-2 : ℤ)) (2 : ℚ) = 1 ∧
      v (normalize (-2 : ℤ)) (1 : ℚ) = 0 := by
  have two : Prime (2 : ℤ) := by norm_num
  have assoc : Associated (-2 : ℤ) 2 := ⟨-1,by norm_num⟩
  refine ⟨two,assoc.prime_iff.mpr two,by decide,assoc,?_,vOne _⟩
  rw [show (2 : ℚ) = algebraMap ℤ ℚ 2 by simp,vEmbed,normalizedFactors_irreducible two.irreducible,
    normalize_eq_normalize_iff_associated.mpr assoc]
  simp

theorem extractAll (f : K[X]) (a : K) :
    a ∈ contents R f ↔ ∃ g : R[X], f = C a * g.map j ∧ g.IsPrimitive := by
  rw [primitivePart R f]
  constructor
  · rintro ⟨g,hg,hp,ho⟩
    obtain ⟨q,rfl⟩ := (mem_lifts (f := j) g).mp ((lifts_iff_coeff_lifts g).mpr ho)
    exact ⟨q,hg,(primitiveOver q).mp hp⟩
  · rintro ⟨g,hg,hp⟩
    exact ⟨_,hg,(primitiveOver (K := K) g).mpr hp,mapOver g⟩

theorem extract (f : K[X]) (_hf : f ≠ 0) (a : K) :
    a ∈ contents R f ↔ ∃ g : R[X], f = C a * g.map j ∧ g.IsPrimitive :=
  extractAll f a

theorem contentClass (R : Type*) [CommRing R] [IsDomain R] [UniqueFactorizationMonoid R]
    [NormalizationMonoid R] [DecidableEq R] [Algebra R K] [IsFractionRing R K] (f : K[X]) :
    (contents R f).Nonempty ∧ (∀ a ∈ contents R f, ∀ b : K,
      b ∈ contents R f ↔ ∃ u : Rˣ, b = a * algebraMap R K u) ∧
    contents R (0 : K[X]) = {0} :=
  ⟨existsContent R f,fun _ ha _ => scalingClass R ha,contentZero R⟩

theorem laws (p : R) {x y : K} (hx : x ≠ 0) (hy : y ≠ 0) :
    v p (x*y) = v p x + v p y ∧ v p (x/y) = v p x - v p y ∧
    (∀ n : ℤ, v p (x^n) = n * v p x) ∧ v p (1 : K) = 0 ∧
    (∀ u : Rˣ, v p (j u) = 0) ∧
    ∀ q : R, Prime q → v p (j q) = if normalize q = p then 1 else 0 := by
  refine ⟨vMul p hx hy,vDiv p hx hy,vPow p hx,vOne p,?_,fun q hq => ?_⟩
  · intro u
    simp [vEmbed,normalizedFactors_of_isUnit u.isUnit]
  rw [vEmbed,normalizedFactors_irreducible hq.irreducible,Multiset.count_singleton]
  split <;> simp_all [eq_comm]

theorem independenceFull {a b c d : R} (ha : a ≠ 0) (hb : b ≠ 0) (hd : d ≠ 0)
    (h : j a / j b = j c / j d) :
    (∀ p : R, ((N a).count p : ℤ) - (N b).count p = ((N c).count p : ℤ) - (N d).count p) ∧
    ∀ y : K, y ≠ 0 → ∀ u w : Rˣ, j a / j b = y * j u → j c / j d = y * j w → u = w := by
  refine ⟨independence ha hb hd h,?_⟩
  intro y hy u w hu hw
  rw [hu,hw] at h
  exact Units.ext (IsFractionRing.injective R K (mul_left_cancel₀ hy h))

theorem reduced (R : Type*) [CommRing R] [IsDomain R] [UniqueFactorizationMonoid R]
    [NormalizationMonoid R] [DecidableEq R] [Algebra R K] [IsFractionRing R K] {x : K}
    (hx : x ≠ 0) : ∃ a b : R, a ≠ 0 ∧ b ≠ 0 ∧ IsRelPrime a b ∧
      algebraMap R K a / algebraMap R K b = x ∧
      ∀ c d : R, d ≠ 0 → algebraMap R K c / algebraMap R K d = x →
        (∃ m : R, m ≠ 0 ∧ c = a*m ∧ d = b*m) ∧
        ∀ p : R, v p x = ((N c).count p : ℤ) - (N d).count p :=
  ⟨num R x,den R x,mt (num_eq_zero (A := R) x).mp hx,
    mem_nonZeroDivisors_iff_ne_zero.mp (den R x).property,num_den_reduced R x,
    mk'_num_den' R x,fun _ _ hd h => ⟨rep hd h,readRep hx hd h⟩⟩
end Arche.FractionContent
