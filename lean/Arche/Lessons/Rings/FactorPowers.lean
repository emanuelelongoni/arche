import Mathlib.RingTheory.Int.Basic
import Mathlib.RingTheory.UniqueFactorizationDomain.NormalizedFactors
import Mathlib.RingTheory.UniqueFactorizationDomain.GCDMonoid
import Mathlib.RingTheory.EuclideanDomain
import Mathlib.NumberTheory.Zsqrtd.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Algebra.EuclideanDomain.Int
import Mathlib.Data.Multiset.Powerset
import Mathlib.Data.Multiset.Lattice
import Mathlib.Tactic.Ring

namespace Arche.FactorPowers
open UniqueFactorizationMonoid
variable {R : Type*} [CommRing R] [IsDomain R]

theorem redistribute {ι : Type*} [Fintype ι] (x y : ι → R)
    (hx : ∀ i, Irreducible (x i)) :
    ((∀ i, Associated (x i) (y i)) ∧ ∏ i, y i = ∏ i, x i) ↔
      ∃ u : ι → Rˣ, (∀ i, y i = x i * (u i : R)) ∧ ∏ i, u i = 1 ∧
        ∀ i, Irreducible (y i) := by
  constructor
  · rintro ⟨h, e⟩
    have h0 := h
    choose u hu using h0
    refine ⟨u, fun i => (hu i).symm, ?_, fun i => (h i).irreducible (hx i)⟩
    apply Units.ext
    have hn : ∏ i, x i ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ => (hx i).ne_zero
    apply mul_left_cancel₀ hn
    rw [Units.val_one, mul_one, Units.coe_prod, ← Finset.prod_mul_distrib]
    simpa only [hu] using e
  · rintro ⟨u, h, h1, _⟩
    refine ⟨fun i => ⟨u i, (h i).symm⟩, ?_⟩
    simp only [h, Finset.prod_mul_distrib, ← Units.coe_prod, h1, Units.val_one, mul_one]

omit [IsDomain R] in
open scoped Classical in
theorem collect (s : Multiset R) (hs : ∀ x ∈ s, Irreducible x) :
    let t := s.map Associates.mk
    (∀ p ∈ t.toFinset, Irreducible p ∧ 0 < t.count p) ∧
    ∏ p ∈ t.toFinset, p ^ t.count p = Associates.mk s.prod ∧
    ∀ v : Multiset R, Multiset.Rel Associated s v ↔
      t.toFinset = (v.map Associates.mk).toFinset ∧
        ∀ p ∈ t.toFinset, t.count p = (v.map Associates.mk).count p := by
  intro t
  refine ⟨?_, ?_, ?_⟩
  · intro p hp
    have mem := Multiset.mem_toFinset.mp hp
    refine ⟨?_, Multiset.count_pos.mpr mem⟩
    obtain ⟨x,hx,rfl⟩ := Multiset.mem_map.mp mem
    exact Associates.irreducible_mk.mpr (hs x hx)
  · rw [← Associates.prod_mk]
    change _ = t.prod
    exact (by simpa only [Multiset.prod_sum, Multiset.prod_nsmul, Multiset.prod_singleton]
      using congrArg Multiset.prod (Multiset.toFinset_sum_count_nsmul_eq t))
  · intro v
    rw [Associates.rel_associated_iff_map_eq_map]
    change t = _ ↔ _
    constructor
    · intro e
      rw [e]
      simp
    · rintro ⟨he,hc⟩
      ext p
      by_cases hp : p ∈ t.toFinset
      · exact hc p hp
      · have hv := hp
        rw [he] at hv
        simp only [Multiset.mem_toFinset] at hp hv
        rw [Multiset.count_eq_zero.mpr hp, Multiset.count_eq_zero.mpr hv]

theorem padded :
    IsDomain ℤ ∧ UniqueFactorizationMonoid ℤ ∧ (2 : ℤ) ≠ 0 ∧ ¬ IsUnit (2 : ℤ) ∧
    Irreducible (2 : ℤ) ∧ Irreducible (3 : ℤ) ∧ ¬ Associated (2 : ℤ) 3 ∧
    (2 : ℤ) = 2^1 ∧ (2 : ℤ) = 2^1 * 3^0 ∧
    ([2] : List ℤ).length ≠ ([2,3] : List ℤ).length := by
  have two := (Int.prime_iff_natAbs_prime.mpr (by decide : (2 : ℤ).natAbs.Prime)).irreducible
  exact ⟨inferInstance,inferInstance, two.ne_zero,two.not_isUnit,two,
    (Int.prime_iff_natAbs_prime.mpr (by decide : (3 : ℤ).natAbs.Prime)).irreducible,
    fun h => (by decide : (2 : ℤ).natAbs ≠ (3 : ℤ).natAbs) (Int.associated_iff_natAbs.mp h),
    by decide,by decide,by decide⟩

theorem matching (hp : ∀ p : R, Irreducible p → Prime p)
    (s t : Multiset R) (hs : ∀ x ∈ s, Irreducible x) (ht : ∀ x ∈ t, Irreducible x)
    (h : Associated s.prod t.prod) : Multiset.Rel Associated s t ∧ s.card = t.card := by
  have m := prime_factors_unique (fun x hx => hp _ (hs x hx)) (fun x hx => hp _ (ht x hx)) h
  exact ⟨m, by simpa using congrArg Multiset.card (Associates.rel_associated_iff_map_eq_map.mp m)⟩

section UFD
variable [UniqueFactorizationMonoid R] [NormalizationMonoid R] [DecidableEq R]
local notation "F" => normalizedFactors

omit [IsDomain R] [UniqueFactorizationMonoid R] [NormalizationMonoid R] in
theorem spread (s : Multiset R) (t : Finset R) (h : s.toFinset ⊆ t) :
    ∏ p ∈ t, p ^ s.count p = s.prod := by
  rw [← Finset.prod_subset h (fun p _ hp => by
    rw [Multiset.count_eq_zero.mpr (by simpa using hp),pow_zero])]
  simpa only [Multiset.prod_sum, Multiset.prod_nsmul, Multiset.prod_singleton] using
    congrArg Multiset.prod (Multiset.toFinset_sum_count_nsmul_eq s)

omit [IsDomain R] in
theorem common {a b : R} (ha : a ≠ 0) (hb : b ≠ 0) :
    let s := (F a).toFinset ∪ (F b).toFinset
    (∀ p ∈ s, Irreducible p) ∧ (∀ p ∈ s, ∀ q ∈ s, Associated p q → p = q) ∧
    ∃ u v : Rˣ, a = (∏ p ∈ s, p ^ (F a).count p) * u ∧
      b = (∏ p ∈ s, p ^ (F b).count p) * v := by
  intro s
  have rep (p : R) (h : p ∈ s) : Irreducible p ∧ normalize p = p := by
    simp only [s, Finset.mem_union,Multiset.mem_toFinset] at h
    rcases h with h | h <;> exact ⟨irreducible_of_normalized_factor _ h,
      normalize_normalized_factor _ h⟩
  refine ⟨fun p h => (rep p h).1, ?_, ?_⟩
  · intro p hp q hq e
    rw [← (rep p hp).2, ← (rep q hq).2, normalize_eq_normalize_iff_associated.mpr e]
  · obtain ⟨u,hu⟩ := prod_normalizedFactors ha
    obtain ⟨v,hv⟩ := prod_normalizedFactors hb
    rw [show (∏ p ∈ s, p ^ (F a).count p) = (F a).prod from
      spread _ _ Finset.subset_union_left, show (∏ p ∈ s, p ^ (F b).count p) = (F b).prod
      from spread _ _ Finset.subset_union_right]
    exact ⟨u,v,hu.symm,hv.symm⟩

omit [IsDomain R] in
theorem divides {a b : R} (ha : a ≠ 0) (hb : b ≠ 0) :
    a ∣ b ↔ ∀ p : R, (F a).count p ≤ (F b).count p := by
  constructor
  · rintro ⟨c,rfl⟩ p
    have hc := right_ne_zero_of_mul hb
    by_contra! h
    rw [normalizedFactors_mul ha hc, Multiset.count_add] at h
    omega
  · intro h
    have sub := Multiset.le_iff_count.mpr h
    rw [← (prod_normalizedFactors ha).dvd_iff_dvd_left,
      ← (prod_normalizedFactors hb).dvd_iff_dvd_right]
    exact Multiset.prod_dvd_prod_of_le sub

omit [IsDomain R] in
theorem lower {a b : R} (ha : a ≠ 0) (hb : b ≠ 0) :
    let d := ∏ p ∈ (F a).toFinset ∪ (F b).toFinset, p ^ min ((F a).count p) ((F b).count p)
    d ∣ a ∧ d ∣ b ∧ ∀ z : R, z ∣ a → z ∣ b → z ∣ d := by
  intro d
  have e : d = (F a ∩ F b).prod := by
    unfold d
    simp_rw [← Multiset.count_inter]
    apply spread
    intro p hp
    simp only [Multiset.mem_toFinset,Multiset.mem_inter,Finset.mem_union] at *
    exact .inl hp.1
  rw [e]
  refine ⟨(prod_normalizedFactors ha).dvd_iff_dvd_right.mp
    (Multiset.prod_dvd_prod_of_le inf_le_left),
    (prod_normalizedFactors hb).dvd_iff_dvd_right.mp
    (Multiset.prod_dvd_prod_of_le inf_le_right), ?_⟩
  intro z za zb
  have hz := ne_zero_of_dvd_ne_zero ha za
  rw [← (prod_normalizedFactors hz).dvd_iff_dvd_left]
  apply Multiset.prod_dvd_prod_of_le
  apply Multiset.le_iff_count.mpr
  intro p
  rw [Multiset.count_inter]
  exact le_min ((divides hz ha).mp za p) ((divides hz hb).mp zb p)

omit [IsDomain R] in
theorem upper {a b : R} (ha : a ≠ 0) (hb : b ≠ 0) :
    let m := ∏ p ∈ (F a).toFinset ∪ (F b).toFinset, p ^ max ((F a).count p) ((F b).count p)
    a ∣ m ∧ b ∣ m ∧ ∀ z : R, a ∣ z → b ∣ z → m ∣ z := by
  intro m
  have e : m = (F a ∪ F b).prod := by
    unfold m
    simp_rw [← Multiset.count_union]
    apply spread
    intro p hp
    simpa using hp
  rw [e]
  refine ⟨(prod_normalizedFactors ha).dvd_iff_dvd_left.mp
    (Multiset.prod_dvd_prod_of_le le_sup_left),
    (prod_normalizedFactors hb).dvd_iff_dvd_left.mp
    (Multiset.prod_dvd_prod_of_le le_sup_right), ?_⟩
  intro z az bz
  by_cases hz : z = 0
  · rw [hz]; exact dvd_zero _
  rw [← (prod_normalizedFactors hz).dvd_iff_dvd_right]
  apply Multiset.prod_dvd_prod_of_le
  apply Multiset.le_iff_count.mpr
  intro p
  rw [Multiset.count_union]
  exact max_le ((divides ha hz).mp az p) ((divides hb hz).mp bz p)

omit [IsDomain R] in
theorem finiteDivisors {a : R} (ha : a ≠ 0) :
    ∃ t : Finset R, ∀ z : R, z ∣ a ↔ ∃ y ∈ t, Associated y z := by
  refine ⟨((F a).powerset.map Multiset.prod).toFinset, ?_⟩
  intro z
  simp only [Multiset.mem_toFinset, Multiset.mem_map, Multiset.mem_powerset]
  constructor
  · intro h
    have hz := ne_zero_of_dvd_ne_zero ha h
    exact ⟨_, ⟨F z,Multiset.le_iff_count.mpr ((divides hz ha).mp h), rfl⟩,
      prod_normalizedFactors hz⟩
  · rintro ⟨_,⟨s,hs,rfl⟩,e⟩
    exact e.dvd_iff_dvd_left.mp ((prod_normalizedFactors ha).dvd_iff_dvd_right.mp
      (Multiset.prod_dvd_prod_of_le hs))

omit [UniqueFactorizationMonoid R] [NormalizationMonoid R] [DecidableEq R] in
theorem strip {p x : R} (hp : Prime p) (h : ¬ p ∣ x) (m n : ℕ)
    (d : p^m ∣ p^n * x) : m ≤ n := by
  induction m generalizing n with
  | zero => omega
  | succ m ih =>
    cases n with
    | zero =>
      rw [pow_zero, one_mul] at d
      exact False.elim (h ((dvd_pow_self p (Nat.succ_ne_zero m)).trans d))
    | succ n =>
      rw [pow_succ',pow_succ',mul_assoc] at d
      exact Nat.succ_le_succ (ih n ((mul_dvd_mul_iff_left hp.ne_zero).mp d))

omit [IsDomain R] in
theorem residual {a p : R} (ha : a ≠ 0) (hp : Irreducible p) (hn : normalize p = p) :
    ∃ x : R, a = p ^ (F a).count p * x ∧ ¬ p ∣ x := by
  let n := (F a).count p
  have e : F (p^n) = Multiset.replicate n p := by
    rw [normalizedFactors_of_irreducible_pow hp, hn]
  have sub : F (p^n) ≤ F a := by
    rw [e]
    apply Multiset.le_iff_count.mpr
    intro q
    rw [Multiset.count_replicate]
    split <;> simp_all only [n, le_refl, Nat.zero_le]
  have d := (dvd_iff_normalizedFactors_le_normalizedFactors (pow_ne_zero n hp.ne_zero) ha).mpr sub
  obtain ⟨x,hx⟩ := d
  refine ⟨x,hx,?_⟩
  have hxn : x ≠ 0 := right_ne_zero_of_mul (hx ▸ ha : p^n*x ≠ 0)
  intro h
  have le := (dvd_iff_normalizedFactors_le_normalizedFactors hp.ne_zero hxn).mp h
  rw [normalizedFactors_irreducible hp, hn] at le
  have pos := Multiset.count_le_of_le p le
  simp only [Multiset.count_singleton_self] at pos
  have c := congrArg (fun z => (F z).count p) hx
  rw [normalizedFactors_mul (pow_ne_zero n hp.ne_zero) hxn,e,Multiset.count_add,
    Multiset.count_replicate_self] at c
  unfold n at c
  omega

theorem exercise {a b : R} (ha : a ≠ 0) (hb : b ≠ 0) :
    (a ∣ b ↔ ∀ p : R, (F a).count p ≤ (F b).count p) ∧
    (let d := ∏ p ∈ (F a).toFinset ∪ (F b).toFinset, p ^ min ((F a).count p) ((F b).count p)
     d ∣ a ∧ d ∣ b ∧ ∀ z : R, z ∣ a → z ∣ b → z ∣ d) ∧
    (let m := ∏ p ∈ (F a).toFinset ∪ (F b).toFinset, p ^ max ((F a).count p) ((F b).count p)
     a ∣ m ∧ b ∣ m ∧ ∀ z : R, a ∣ z → b ∣ z → m ∣ z) ∧
    ∃ t : Finset R, ∀ z : R, z ∣ a ↔ ∃ y ∈ t, Associated y z := by
  refine ⟨⟨?_,(divides ha hb).mpr⟩,lower ha hb,upper ha hb,finiteDivisors ha⟩
  intro h p
  by_cases hp : p ∈ F a
  · have hi := prime_of_normalized_factor p hp
    have hn := normalize_normalized_factor p hp
    obtain ⟨x,hx,nx⟩ := residual hb hi.irreducible hn
    obtain ⟨y,hy,_⟩ := residual ha hi.irreducible hn
    apply strip hi nx
    rw [← hx]
    exact Dvd.dvd.trans ⟨y,hy⟩ h
  · simp [Multiset.count_eq_zero.mpr hp]

end UFD

omit [IsDomain R] in
theorem gcds [UniqueFactorizationMonoid R] (a b : R) :
    ∃ d : R, d ∣ a ∧ d ∣ b ∧ ∀ z : R, z ∣ a → z ∣ b → z ∣ d := by
  classical
  by_cases ha : a = 0
  · subst a
    exact ⟨b,dvd_zero _,dvd_refl _,fun _ _ h => h⟩
  by_cases hb : b = 0
  · subst b
    exact ⟨a,dvd_refl _,dvd_zero _,fun _ h _ => h⟩
  let _ : StrongNormalizationMonoid R := UniqueFactorizationMonoid.strongNormalizationMonoid
  exact ⟨_,lower ha hb⟩

inductive Run (a : R) : ℕ → Multiset R → Prop
| start (h : ¬ IsUnit a) : Run a 0 {a}
| step {x y : R} {n : ℕ} {s : Multiset R} (h : Run a n ((x*y) ::ₘ s))
    (hx : ¬ IsUnit x) (hy : ¬ IsUnit y) : Run a (n+1) (x ::ₘ y ::ₘ s)

omit [IsDomain R] in
theorem state {a : R} {n : ℕ} {s : Multiset R} (h : Run a n s) :
    s.prod = a ∧ s.card = n+1 ∧ ∀ x ∈ s, ¬ IsUnit x := by
  induction h with
  | start h => simpa
  | step h hx hy ih =>
    simp only [Multiset.prod_cons, Multiset.card_cons, Multiset.forall_mem_cons] at ih ⊢
    exact ⟨by rw [← mul_assoc, ih.1], congrArg Nat.succ ih.2.1,hx,hy,ih.2.2.2⟩

omit [IsDomain R] in
theorem pieces [UniqueFactorizationMonoid R] (s : Multiset R) (h : s.prod ≠ 0)
    (hu : ∀ x ∈ s, ¬ IsUnit x) : s.card ≤ (factors s.prod).card := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons p s ih =>
    rw [Multiset.prod_cons] at h
    have hh := left_ne_zero_of_mul h
    have ht := right_ne_zero_of_mul h
    have m := factors_mul hh ht
    have e := congrArg Multiset.card (Associates.rel_associated_iff_map_eq_map.mp m)
    simp only [Multiset.card_map, Multiset.card_add] at e
    have pos := (factors_pos hh).mpr (hu _ (by simp))
    have ep : 0 < (factors p).card := Multiset.card_pos.mpr (ne_of_gt pos)
    have l := ih ht (fun x hx => hu x (Multiset.mem_cons_of_mem hx))
    rw [Multiset.card_cons, Multiset.prod_cons]
    omega

omit [IsDomain R] in
theorem splitting [UniqueFactorizationMonoid R] {a : R} (ha : a ≠ 0)
    {s : Multiset R} {k : ℕ} (h : Run a k s) :
    k + 1 ≤ (factors a).card ∧
    ((∃ x ∈ s, ¬ Irreducible x) → ∃ t, Run a (k+1) t) := by
  obtain ⟨ep,ec,hu⟩ := state h
  have hn : s.prod ≠ 0 := by rwa [ep]
  have bound := pieces s hn hu
  rw [ec,ep] at bound
  refine ⟨bound, ?_⟩
  rintro ⟨x,hx,bad⟩
  have sp : ¬ ∀ y z : R, x = y*z → IsUnit y ∨ IsUnit z :=
    fun e => bad ⟨hu x hx,fun {y z} => e y z⟩
  push Not at sp
  obtain ⟨y,z,eq,hy,hz⟩ := sp
  obtain ⟨t,ht⟩ := Multiset.exists_cons_of_mem hx
  rw [ht,eq] at h
  exact ⟨_,Run.step h hy hz⟩

abbrev Q := Zsqrtd (-5)

theorem descent (a : Q) (ha : a ≠ 0) (hu : ¬ IsUnit a) :
    ∃ s : Multiset Q, (∀ x ∈ s, Irreducible x) ∧ s.prod = a := by
  induction e : a.norm.natAbs using Nat.strong_induction_on generalizing a with
  | ind n ih =>
    by_cases h : Irreducible a
    · exact ⟨{a}, by simpa, by simp⟩
    have sp : ¬ ∀ x y, a = x*y → IsUnit x ∨ IsUnit y :=
      fun e => h ⟨hu,fun {x y} => e x y⟩
    push Not at sp
    obtain ⟨x,y,rfl,hx,hy⟩ := sp
    have large (z : Q) (nz : z ≠ 0) (nu : ¬ IsUnit z) : 1 < z.norm.natAbs := by
      have n0 := mt (Zsqrtd.norm_eq_zero_iff (by decide : (-5 : ℤ) < 0) z).mp nz
      have n1 := mt (Zsqrtd.norm_eq_one_iff (x := z)).mp nu
      omega
    have nx : x ≠ 0 := left_ne_zero_of_mul ha
    have ny : y ≠ 0 := right_ne_zero_of_mul ha
    have lx := large x nx hx
    have ly := large y ny hy
    rw [Zsqrtd.norm_mul,Int.natAbs_mul] at e
    obtain ⟨s,hs,es⟩ := ih _ (by rw [← e]; nlinarith : x.norm.natAbs < n) x nx hx rfl
    obtain ⟨t,ht,et⟩ := ih _ (by rw [← e]; nlinarith : y.norm.natAbs < n) y ny hy rfl
    refine ⟨s+t,?_,by rw [Multiset.prod_add,es,et]⟩
    intro p hp
    exact (Multiset.mem_add.mp hp).elim (hs p) (ht p)

theorem quadratic (four : let u : Q := ⟨1,2⟩
                          let v : Q := ⟨1,-2⟩
                          u*v = 3*7 ∧ u*v = 21 ∧ Irreducible (3:Q) ∧ Irreducible (7:Q) ∧
                            Irreducible u ∧ Irreducible v ∧
                            ([3,7,u,v] : List Q).Pairwise (fun a b => ¬ Associated a b)) :
    IsDomain Q ∧
    (∀ a : Q, a ≠ 0 → ¬ IsUnit a →
      ∃ s : Multiset Q, (∀ x ∈ s, Irreducible x) ∧ s.prod = a) ∧
    (21:Q) ≠ 0 ∧ ¬ IsUnit (21:Q) ∧
    ∃ s t : Multiset Q, s.prod = 21 ∧ t.prod = 21 ∧
      (∀ x ∈ s, Irreducible x) ∧ (∀ x ∈ t, Irreducible x) ∧
      ¬ Multiset.Rel Associated s t := by
  have nzd : NoZeroDivisors Q := by
    constructor
    intro a b h
    have e := congrArg Zsqrtd.norm h
    rwa [Zsqrtd.norm_mul,Zsqrtd.norm_zero,mul_eq_zero,
      Zsqrtd.norm_eq_zero_iff (by decide : (-5 : ℤ) < 0),
      Zsqrtd.norm_eq_zero_iff (by decide : (-5 : ℤ) < 0)] at e
  let u : Q := ⟨1,2⟩
  let v : Q := ⟨1,-2⟩
  obtain ⟨_,_,a,b,c,d,dist⟩ := four
  refine ⟨NoZeroDivisors.to_isDomain _, descent, by decide, ?_, 3 ::ₘ {7},u ::ₘ {v}, ?_, ?_, ?_, ?_, ?_⟩
  · rw [← Zsqrtd.norm_eq_one_iff' (by decide : (-5 : ℤ) ≤ 0)]
    decide
  · rw [Multiset.prod_cons,Multiset.prod_singleton]; decide
  · rw [Multiset.prod_cons,Multiset.prod_singleton]; decide
  · simpa using And.intro a b
  · simpa using And.intro c d
  · intro h
    have mem : Associates.mk (3:Q) ∈ (Multiset.map Associates.mk (u ::ₘ {v} : Multiset Q)) := by
      rw [← Associates.rel_associated_iff_map_eq_map.mp h]
      simp
    simp only [Multiset.map_cons, Multiset.map_singleton, Multiset.mem_cons,
      Multiset.mem_singleton, Associates.mk_eq_mk_iff_associated] at mem
    change ([3,7,u,v] : List Q).Pairwise (fun a b => ¬ Associated a b) at dist
    simp only [List.pairwise_cons, List.forall_mem_cons] at dist
    exact mem.elim dist.1.2.1 dist.1.2.2.1
end Arche.FactorPowers
