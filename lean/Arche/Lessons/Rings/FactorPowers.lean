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

theorem aligned {ι : Type*} [Fintype ι] (x y : ι → R)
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
theorem counts (s : Multiset R) (hs : ∀ x ∈ s, Irreducible x) :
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

theorem matchLists (hp : ∀ p : R, Irreducible p → Prime p)
    (s t : Multiset R) (hs : ∀ x ∈ s, Irreducible x) (ht : ∀ x ∈ t, Irreducible x)
    (h : Associated s.prod t.prod) : Multiset.Rel Associated s t ∧ s.card = t.card := by
  have m := prime_factors_unique (fun x hx => hp _ (hs x hx)) (fun x hx => hp _ (ht x hx)) h
  exact ⟨m, by simpa using congrArg Multiset.card (Associates.rel_associated_iff_map_eq_map.mp m)⟩

theorem redistribute {ι κ : Type*} [Fintype ι] [Fintype κ] (x : ι → R)
    (hx : ∀ i, Irreducible (x i)) :
    (∀ y : ι → R, ((∀ i, Associated (x i) (y i)) ∧ ∏ i, y i = ∏ i, x i) ↔
      ∃ u : ι → Rˣ, (∀ i, y i = x i * (u i : R)) ∧ ∏ i, u i = 1 ∧
        ∀ i, Irreducible (y i)) ∧
    ((∀ z : κ → R, (∀ j, Irreducible (z j)) → ∏ j, z j = ∏ i, x i →
       ∃ σ : ι ≃ κ, ∀ i, Associated (x i) (z (σ i))) →
      ∀ z : κ → R, ((∀ j, Irreducible (z j)) ∧ ∏ j, z j = ∏ i, x i) ↔
        ∃ (σ : ι ≃ κ) (u : ι → Rˣ), (∀ i, z (σ i) = x i * (u i : R)) ∧
          ∏ i, u i = 1) := by
  refine ⟨fun y => aligned x y hx, ?_⟩
  intro unique z
  constructor
  · rintro ⟨hz,he⟩
    obtain ⟨σ,hσ⟩ := unique z hz he
    obtain ⟨u,h,h1,_⟩ := (aligned x (z ∘ σ) hx).mp ⟨hσ,(Equiv.prod_comp σ z).trans he⟩
    exact ⟨σ,u,h,h1⟩
  · rintro ⟨σ,u,h,h1⟩
    have hz : ∀ i, Irreducible (z (σ i)) :=
      fun i => (show Associated (x i) (z (σ i)) from ⟨u i,(h i).symm⟩).irreducible (hx i)
    refine ⟨σ.surjective.forall.mpr hz, ?_⟩
    rw [← Equiv.prod_comp σ z]
    exact ((aligned x (z ∘ σ) hx).mpr ⟨u,h,h1,hz⟩).2

omit [IsDomain R] in
open scoped Classical in
theorem collect (s : Multiset R) (hs : ∀ x ∈ s, Irreducible x) (hu : ¬ IsUnit s.prod) :
    let t := s.map Associates.mk
    (∀ p ∈ t.toFinset, Irreducible p ∧ 0 < t.count p) ∧
    ∏ p ∈ t.toFinset, p ^ t.count p = Associates.mk s.prod ∧
    (∀ v : Multiset R, Multiset.Rel Associated s v ↔
      t.toFinset = (v.map Associates.mk).toFinset ∧
        ∀ p ∈ t.toFinset, t.count p = (v.map Associates.mk).count p) ∧
    ((∀ v : Multiset R, (∀ x ∈ v, Irreducible x) → v.prod = s.prod →
      Multiset.Rel Associated s v) ↔
     ∀ w : Multiset (Associates R), (∀ x ∈ w, Irreducible x) → w.prod = Associates.mk s.prod →
      t.toFinset = w.toFinset ∧ ∀ p ∈ t.toFinset, t.count p = w.count p) := by
  intro t
  obtain ⟨a,b,c⟩ := counts s hs
  refine ⟨a,b,c,?_⟩
  constructor
  · intro h w hw e
    choose f hf using (Associates.mk_surjective : Function.Surjective (Associates.mk : R → _))
    let v := w.map f
    have eq : v.map Associates.mk = w := by
      simp [v,Multiset.map_map,hf]
    have hv : ∀ x ∈ v, Irreducible x := by
      intro x hx
      obtain ⟨p,hp,rfl⟩ := Multiset.mem_map.mp hx
      rw [← Associates.irreducible_mk,hf]
      exact hw p hp
    have he : Associated v.prod s.prod := by
      rw [← Associates.mk_eq_mk_iff_associated, ← Associates.prod_mk,eq,e]
    obtain ⟨u,hprod⟩ := he
    obtain (h0 | ⟨x,hx⟩) := v.empty_or_exists_mem
    · rw [h0, Multiset.prod_zero, one_mul] at hprod
      exact False.elim (hu (hprod ▸ u.isUnit))
    obtain ⟨r,er⟩ := Multiset.exists_cons_of_mem hx
    rw [er, Multiset.prod_cons] at hprod
    have assoc : Associated x (x * (u : R)) := ⟨u,rfl⟩
    have fixed : ((x * (u:R)) ::ₘ r).prod = s.prod := by
      rw [Multiset.prod_cons, ← hprod]
      ac_rfl
    have irr : ∀ y ∈ ((x * (u:R)) ::ₘ r), Irreducible y := by
      rw [Multiset.forall_mem_cons]
      refine ⟨assoc.irreducible (hv x hx),?_⟩
      intro y hy
      exact hv y (er.symm ▸ Multiset.mem_cons_of_mem hy)
    have image : ((x * (u:R)) ::ₘ r).map Associates.mk = w := by
      rw [← eq,er,Multiset.map_cons,Multiset.map_cons,
        Associates.mk_eq_mk_iff_associated.mpr assoc]
    simpa only [image] using (c _).mp (h _ irr fixed)
  · intro h v hv e
    apply (c v).mpr
    apply h
    · intro p hp
      obtain ⟨x,hx,rfl⟩ := Multiset.mem_map.mp hp
      exact Associates.irreducible_mk.mpr (hv x hx)
    · rw [Associates.prod_mk, Associates.mk_eq_mk_iff_associated]
      rw [e]
      exact Associated.refl _

theorem matching (hp : ∀ p : R, Irreducible p → Prime p) :
    (∀ s t : Multiset R, (∀ x ∈ s, Irreducible x) → (∀ x ∈ t, Irreducible x) →
      Associated s.prod t.prod → Multiset.Rel Associated s t ∧ s.card = t.card) ∧
    ((∀ a : R, a ≠ 0 → ∃ s : Multiset R, (∀ p ∈ s, Irreducible p) ∧ Associated s.prod a) →
      UniqueFactorizationMonoid R) :=
  ⟨matchLists hp, fun fd => UniqueFactorizationMonoid.of_existsUnique_irreducible_factors fd
    (fun s t hs ht e => (matchLists hp s t hs ht e).1)⟩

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
theorem normalCommon {a b : R} (ha : a ≠ 0) (hb : b ≠ 0) :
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
theorem countsDvd {a b : R} (ha : a ≠ 0) (hb : b ≠ 0) :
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
  exact le_min ((countsDvd hz ha).mp za p) ((countsDvd hz hb).mp zb p)


omit [IsDomain R] in
theorem normFinite {a : R} (ha : a ≠ 0) :
    ∃ t : Finset R, ∀ z : R, z ∣ a ↔ ∃ y ∈ t, Associated y z := by
  refine ⟨((F a).powerset.map Multiset.prod).toFinset, ?_⟩
  intro z
  simp only [Multiset.mem_toFinset, Multiset.mem_map, Multiset.mem_powerset]
  constructor
  · intro h
    have hz := ne_zero_of_dvd_ne_zero ha h
    exact ⟨_, ⟨F z,Multiset.le_iff_count.mpr ((countsDvd hz ha).mp h), rfl⟩,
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
theorem runBound [UniqueFactorizationMonoid R] {a : R} (ha : a ≠ 0)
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

omit [IsDomain R] in
theorem splitting [UniqueFactorizationMonoid R] {a : R} (ha : a ≠ 0)
    {s : Multiset R} {k : ℕ} (h : Run a k s) (v : Multiset R)
    (hv : ∀ x ∈ v, Irreducible x) (ev : v.prod = a) :
    s.prod = a ∧ s.card = k+1 ∧ k+1 ≤ v.card ∧
    ((∃ x ∈ s, ¬ Irreducible x) → ∃ t, Run a (k+1) t) ∧
    ((¬ ∃ t, Run a (k+1) t) → s.prod = a ∧ ∀ x ∈ s, Irreducible x) := by
  obtain ⟨bound,next⟩ := runBound ha h
  have eq := Multiset.card_eq_card_of_rel
    (factors_unique irreducible_of_factor hv ((factors_prod ha).trans (by rw [ev];exact Associated.refl a)))
  rw [eq] at bound
  refine ⟨(state h).1,(state h).2.1,bound,next,fun stop => ⟨(state h).1,?_⟩⟩
  intro x hx
  by_contra bad
  exact stop (next ⟨x,hx,bad⟩)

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
section Arbitrary
variable {s : Finset R}

def Base (s : Finset R) : Prop :=
  (∀ p ∈ s, Irreducible p) ∧ (∀ p ∈ s, ∀ q ∈ s, Associated p q → p = q)

def value (s : Finset R) (u : Rˣ) (e : R → ℕ) := (∏ p ∈ s, p ^ e p) * (u : R)

theorem nonzero (hs : Base s) (u : Rˣ) (e : R → ℕ) : value s u e ≠ 0 :=
  mul_ne_zero (Finset.prod_ne_zero_iff.mpr fun p hp => pow_ne_zero _ (hs.1 p hp).ne_zero)
    u.ne_zero

variable [UniqueFactorizationMonoid R]
local notation "F" => normalizedFactors
section Counts
variable [NormalizationMonoid R] [DecidableEq R]

theorem powerCount (hs : Base s) (e : R → ℕ) (q : R) :
    (F (∏ p ∈ s, p ^ e p)).count q =
      ∑ p ∈ s, if normalize p = q then e p else 0 := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert p s hp ih =>
    have h : Base s := ⟨fun a ha => hs.1 a (Finset.mem_insert_of_mem ha),
      fun a ha b hb => hs.2 a (Finset.mem_insert_of_mem ha) b (Finset.mem_insert_of_mem hb)⟩
    have ip := hs.1 p (Finset.mem_insert_self _ _)
    have nz : (∏ x ∈ s, x ^ e x) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun x hx => pow_ne_zero _ (h.1 x hx).ne_zero
    rw [Finset.prod_insert hp, Finset.sum_insert hp,
      normalizedFactors_mul (pow_ne_zero _ ip.ne_zero) nz, Multiset.count_add,
      normalizedFactors_of_irreducible_pow ip, Multiset.count_replicate, ih h]

theorem atRep (hs : Base s) (u : Rˣ) (e : R → ℕ) {p : R} (hp : p ∈ s) :
    (F (value s u e)).count (normalize p) = e p := by
  have as : Associated (∏ x ∈ s, x ^ e x) (value s u e) := ⟨u,rfl⟩
  rw [← as.normalizedFactors_eq,powerCount hs,Finset.sum_eq_single_of_mem p hp,ite_eq_left rfl]
  exact fun q hq h => ite_eq_right fun eq =>
    h (hs.2 q hq p hp (normalize_eq_normalize_iff_associated.mp eq))

theorem absent (hs : Base s) (u : Rˣ) (e : R → ℕ) {q : R}
    (h : ¬ ∃ p ∈ s, normalize p = q) : (F (value s u e)).count q = 0 := by
  have as : Associated (∏ x ∈ s, x ^ e x) (value s u e) := ⟨u,rfl⟩
  rw [← as.normalizedFactors_eq,powerCount hs]
  exact Finset.sum_eq_zero fun p hp => ite_eq_right fun eq => h ⟨p,hp,eq⟩

theorem extendBase (hs : Base s) {b : R} (hb : b ≠ 0) :
    ∃ t : Finset R, s ⊆ t ∧ Base t ∧ ∃ (v : Rˣ) (f : R → ℕ), b = value t v f := by
  let extra := (F b).toFinset.filter fun q => ¬ ∃ p ∈ s, normalize p = q
  let t := s ∪ extra
  have keep : s ⊆ t := Finset.subset_union_left
  have old {p : R} (hp : p ∈ extra) : p ∈ F b :=
    Multiset.mem_toFinset.mp (Finset.mem_filter.mp hp).1
  have fresh {p q : R} (hp : p ∈ extra) (hq : q ∈ s) (eq : Associated q p) : False :=
    (Finset.mem_filter.mp hp).2 ⟨q,hq,(normalize_eq_normalize_iff_associated.mpr eq).trans
      (normalize_normalized_factor _ (old hp))⟩
  have ht : Base t := by
    constructor
    · intro p hp
      rcases Finset.mem_union.mp hp with h|h
      · exact hs.1 p h
      · exact irreducible_of_normalized_factor _ (old h)
    · intro p hp q hq eq
      rcases Finset.mem_union.mp hp with h|h <;> rcases Finset.mem_union.mp hq with k|k
      · exact hs.2 p h q k eq
      · exact False.elim (fresh k h eq)
      · exact False.elim (fresh h k eq.symm)
      · exact (normalize_normalized_factor _ (old h)).symm.trans
          ((normalize_eq_normalize_iff_associated.mpr eq).trans (normalize_normalized_factor _ (old k)))
  let f := fun p : R => (F b).count (normalize p)
  have assoc : Associated (value t 1 f) b := by
    rw [associated_iff_normalizedFactors_eq_normalizedFactors (nonzero ht _ _) hb]
    ext q
    by_cases h : ∃ p ∈ t, normalize p = q
    · obtain ⟨p,hp,rfl⟩ := h
      exact atRep ht _ _ hp
    · rw [absent ht 1 f h]
      symm
      apply Multiset.count_eq_zero.mpr
      intro hq
      have missing : ¬ ∃ p ∈ s, normalize p = q :=
        fun ⟨p,hp,e⟩ => h ⟨p,keep hp,e⟩
      exact h ⟨q,Finset.mem_union_right s (show q ∈ extra from Finset.mem_filter.mpr
        ⟨Multiset.mem_toFinset.mpr hq,missing⟩),normalize_normalized_factor _ hq⟩
  obtain ⟨v,hv⟩ := assoc
  refine ⟨t,keep,ht,v,f,?_⟩
  simpa [value] using hv.symm
end Counts

theorem common {a b : R} (ha : a ≠ 0) (hb : b ≠ 0) :
    (∃ t : Finset R, Base t ∧ ∃ (u v : Rˣ) (e f : R → ℕ), a = value t u e ∧ b = value t v f) ∧
    (∀ (s : Finset R) (u : Rˣ) (e : R → ℕ), Base s → a = value s u e →
      ∃ t : Finset R, s ⊆ t ∧ Base t ∧ ∃ (v : Rˣ) (g f : R → ℕ), a = value t u g ∧
        b = value t v f ∧ (∀ p ∈ s, g p = e p) ∧ (∀ p ∈ t, p ∉ s → g p = 0)) := by
  classical
  let _ : StrongNormalizationMonoid R := UniqueFactorizationMonoid.strongNormalizationMonoid
  constructor
  · obtain ⟨h,k,u,v,hu,hv⟩ := normalCommon ha hb
    exact ⟨_,⟨h,k⟩,u,v,_,_,hu,hv⟩
  · intro s u e hs h
    obtain ⟨t,keep,ht,v,f,bv⟩ := extendBase hs hb
    let g := fun p => if p ∈ s then e p else 0
    refine ⟨t,keep,ht,v,g,f,?_,bv,fun p hp => ite_eq_left hp,fun p _ hp => ite_eq_right hp⟩
    rw [h]
    unfold value
    congr 1
    calc
      _ = ∏ p ∈ s, p ^ g p := Finset.prod_congr rfl fun p hp => by simp [g,hp]
      _ = _ := Finset.prod_subset keep fun p _ hp => by simp [g,hp]

omit [IsDomain R] in
theorem finiteDivisors {a : R} (ha : a ≠ 0) :
    ∃ t : Finset R, ∀ z : R, z ∣ a ↔ ∃ y ∈ t, Associated y z := by
  classical
  let _ : StrongNormalizationMonoid R := UniqueFactorizationMonoid.strongNormalizationMonoid
  exact normFinite ha

theorem divides (hs : Base s) (u v : Rˣ) (e f : R → ℕ) :
    value s u e ∣ value s v f ↔ ∀ p ∈ s, e p ≤ f p := by
  classical
  let _ : StrongNormalizationMonoid R := UniqueFactorizationMonoid.strongNormalizationMonoid
  constructor
  · intro h p hp
    have le := (countsDvd (nonzero hs u e) (nonzero hs v f)).mp h (normalize p)
    rwa [atRep hs u e hp,atRep hs v f hp] at le
  · intro h
    let x := ∏ p ∈ s, p ^ (f p - e p)
    refine ⟨x * ↑(u⁻¹) * ↑v, ?_⟩
    have ex : (∏ p ∈ s, p ^ e p) * x = ∏ p ∈ s, p ^ f p := by
      unfold x
      rw [← Finset.prod_mul_distrib]
      exact Finset.prod_congr rfl fun p hp => by rw [← pow_add,Nat.add_sub_of_le (h p hp)]
    unfold value
    rw [← ex]
    calc
      _ = ((∏ p ∈ s, p ^ e p) * x * ↑v) * ((u:R) * ↑(u⁻¹)) := by simp
      _ = _ := by ac_rfl

theorem extrema (hs : Base s) (u v : Rˣ) (e f : R → ℕ) :
    let a := value s u e
    let b := value s v f
    let d := value s 1 (fun p => min (e p) (f p))
    let m := value s 1 (fun p => max (e p) (f p))
    (d ∣ a ∧ d ∣ b ∧ ∀ z, z ∣ a → z ∣ b → z ∣ d) ∧
    (a ∣ m ∧ b ∣ m ∧ ∀ z, a ∣ z → b ∣ z → m ∣ z) := by
  classical
  let _ : StrongNormalizationMonoid R := UniqueFactorizationMonoid.strongNormalizationMonoid
  intro a b d m
  have ha := nonzero hs u e
  have hb := nonzero hs v f
  refine ⟨⟨(divides hs _ _ _ _).mpr (fun _ _ => min_le_left _ _),
    (divides hs _ _ _ _).mpr (fun _ _ => min_le_right _ _),?_⟩,
    ⟨(divides hs _ _ _ _).mpr (fun _ _ => le_max_left _ _),
    (divides hs _ _ _ _).mpr (fun _ _ => le_max_right _ _),?_⟩⟩
  · intro z za zb
    have hz := ne_zero_of_dvd_ne_zero ha za
    apply (countsDvd hz (nonzero hs _ _)).mpr
    intro q
    have l := (countsDvd hz ha).mp za q
    have r := (countsDvd hz hb).mp zb q
    by_cases h : ∃ p ∈ s, normalize p = q
    · obtain ⟨p,hp,rfl⟩ := h
      rw [atRep hs _ _ hp] at l r ⊢
      exact le_min l r
    · rw [absent hs _ _ h] at l
      exact l.trans (Nat.zero_le _)
  · intro z az bz
    by_cases hz : z = 0
    · rw [hz]; exact dvd_zero _
    apply (countsDvd (nonzero hs _ _) hz).mpr
    intro q
    by_cases h : ∃ p ∈ s, normalize p = q
    · obtain ⟨p,hp,rfl⟩ := h
      have l := (countsDvd ha hz).mp az (normalize p)
      have r := (countsDvd hb hz).mp bz (normalize p)
      rw [atRep hs _ _ hp] at l r ⊢
      exact max_le l r
    · rw [absent hs _ _ h]
      exact Nat.zero_le _

omit [IsDomain R] in
theorem removePower (hs : Base s) (v : Rˣ) (f : R → ℕ) {p : R} (hp : p ∈ s) :
    ∃ x, value s v f = p ^ f p * x ∧ ¬ p ∣ x := by
  classical
  refine ⟨(∏ q ∈ s.erase p, q ^ f q) * (v:R),?_,?_⟩
  · rw [value, ← Finset.mul_prod_erase _ _ hp, mul_assoc]
  intro dv
  have prime := (hs.1 p hp).prime
  rcases prime.dvd_or_dvd dv with h|h
  · obtain ⟨q,hq,pq⟩ := (prime.dvd_finsetProd_iff _).mp h
    obtain ⟨ne,mem⟩ := Finset.mem_erase.mp hq
    have eq := (hs.1 p hp).associated_of_dvd (hs.1 q mem) (prime.dvd_of_dvd_pow pq)
    exact ne (hs.2 p hp q mem eq).symm
  · exact prime.not_dvd_one (h.trans v.isUnit.dvd)

theorem exercise (hs : Base s) (u v : Rˣ) (e f : R → ℕ) :
    let a := value s u e
    let b := value s v f
    let d := value s 1 (fun p => min (e p) (f p))
    let m := value s 1 (fun p => max (e p) (f p))
    (a ∣ b ↔ ∀ p ∈ s, e p ≤ f p) ∧
    (d ∣ a ∧ d ∣ b ∧ ∀ z, z ∣ a → z ∣ b → z ∣ d) ∧
    (a ∣ m ∧ b ∣ m ∧ ∀ z, a ∣ z → b ∣ z → m ∣ z) ∧
    ∃ t : Finset R, ∀ z : R, z ∣ a ↔ ∃ y ∈ t, Associated y z := by
  intro a b d m
  obtain ⟨lo,hi⟩ := extrema hs u v e f
  refine ⟨⟨?_,(divides hs u v e f).mpr⟩,lo,hi,finiteDivisors (nonzero hs _ _)⟩
  intro h p hp
  obtain ⟨x,hx,nx⟩ := removePower hs v f hp
  obtain ⟨y,hy,_⟩ := removePower hs u e hp
  apply strip (hs.1 p hp).prime nx
  rw [← hx]
  exact dvd_trans ⟨y,hy⟩ h
end Arbitrary

end Arche.FactorPowers
