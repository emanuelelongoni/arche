import Arche.Lessons.GroupProofs.Homomorphisms.SourcesGeneratedByOneElement

/-!
# Homomorphisms between finite cyclic groups

Two proofs that there are `gcd(m, n)` homomorphisms from a cyclic group of order `m` to one of order
`n`: by solving the congruence `n ∣ t m`, and by recognising the solutions of `x ^ m = e` as the
unique subgroup of order `gcd(m, n)`.
-/

namespace Arche.Lessons.GroupProofs.Homomorphisms.CyclicToCyclic

open Subgroup
open Arche.Lessons.GroupProofs.Homomorphisms.SourcesGeneratedByOneElement

variable {A C : Type*} [Group A] [Group C]

theorem card_of_generator {c : C} {n : ℕ} (hc : ∀ x : C, x ∈ zpowers c) (ho : orderOf c = n) :
    Nat.card C = n := (orderOf_eq_card_of_forall_mem_zpowers hc).symm.trans ho

/-- The corollary on counting: evaluation at the generator `a` is injective, and its values are the
solutions of `x ^ m = e`. -/
theorem eval_injective {a : A} {m : ℕ} (hm : 0 < m) (ha : ∀ x : A, x ∈ zpowers a)
    (hoa : orderOf a = m) : Function.Injective (fun f : A →* C => f a) := fun f g hfg =>
  (homs_from_finite_cyclic_by_names a ha m hm (card_of_generator ha hoa) (g a)).2.2.1 f g hfg rfl

theorem exists_hom_iff {a : A} {m : ℕ} (hm : 0 < m) (ha : ∀ x : A, x ∈ zpowers a)
    (hoa : orderOf a = m) (x : C) : (∃ f : A →* C, f a = x) ↔ x ^ m = 1 :=
  (homs_from_finite_cyclic_by_names a ha m hm (card_of_generator ha hoa) x).1

/-- Every element of a finite cyclic group is `c ^ t` with `0 ≤ t < n`. -/
theorem exists_exponent {c : C} {n : ℕ} (hn : 0 < n) (hc : ∀ x : C, x ∈ zpowers c)
    (ho : orderOf c = n) (x : C) : ∃ t : ℕ, t < n ∧ c ^ t = x := by
  classical
  have hfin : IsOfFinOrder c := orderOf_pos_iff.mp (ho ▸ hn)
  obtain ⟨r, hr, hx⟩ :=
    Finset.mem_image.mp (hfin.mem_zpowers_iff_mem_range_orderOf.mp (hc x))
  exact ⟨r, ho ▸ Finset.mem_range.mp hr, hx⟩

theorem exponent_unique {c : C} {n : ℕ} (ho : orderOf c = n) {s t : ℕ} (hs : s < n) (ht : t < n)
    (h : c ^ s = c ^ t) : s = t :=
  pow_injOn_Iio_orderOf (by simpa [ho] using hs) (by simpa [ho] using ht) h

/-- The power map `x ↦ x ^ k` on a cyclic group is a homomorphism, since the group is abelian. -/
def powerMap (c : C) (hc : ∀ x : C, x ∈ zpowers c) (k : ℕ) : C →* C :=
  MonoidHom.mk' (fun x => x ^ k) (by
    intro x y
    obtain ⟨i, rfl⟩ := hc x
    obtain ⟨j, rfl⟩ := hc y
    exact ((Commute.refl c).zpow_zpow i j).mul_pow k)

/-- The `n` power maps `x ↦ x ^ k` with `0 ≤ k < n` are distinct: they differ at `c`. -/
theorem powerMap_injective {c : C} {n : ℕ} (hc : ∀ x : C, x ∈ zpowers c) (ho : orderOf c = n)
    {k l : ℕ} (hk : k < n) (hl : l < n) (h : powerMap c hc k = powerMap c hc l) : k = l :=
  exponent_unique ho hk hl (DFunLike.congr_fun h c)

/-- `grp.homs.homs-between-cyclic.proof-solve-the-congruence`. With `m = d m'` and `n = d n'`, the
condition `n ∣ t m` becomes `n' ∣ t m'` and, by Euclid's lemma, `n' ∣ t`; the solutions below `n` are
the `d` multiples `j n'` with `j < d`. An endomorphism of `C` is the power map with the same value at
the generator `c`. -/
theorem homs_between_cyclic_by_congruence {a : A} {c : C} {m n : ℕ} (hm : 0 < m) (hn : 0 < n)
    (ha : ∀ x : A, x ∈ zpowers a) (hoa : orderOf a = m)
    (hc : ∀ x : C, x ∈ zpowers c) (hoc : orderOf c = n) :
    (Nat.card (A →* C) = Nat.gcd m n ∧
      (∀ f : A →* C, ∃! j : ℕ, j < Nat.gcd m n ∧ f a = c ^ (j * n / Nat.gcd m n)) ∧
      ∀ j < Nat.gcd m n, ∃! f : A →* C, f a = c ^ (j * n / Nat.gcd m n)) ∧
    ∃ p : ℕ → (C →* C), (∀ k x, p k x = x ^ k) ∧
      (∀ f : C →* C, ∃ k < n, f = p k) ∧
      (∀ k < n, ∀ l < n, p k = p l → k = l) ∧
      Nat.card (C →* C) = n ∧
      (∀ k l, (p k).comp (p l) = p (k * l)) ∧
      ∀ k l, k ≡ l [MOD n] → p k = p l := by
  set d := Nat.gcd m n with hd
  have hdpos : 0 < d := Nat.gcd_pos_of_pos_left n hm
  constructor
  · obtain ⟨m', hm'⟩ : d ∣ m := Nat.gcd_dvd_left m n
    obtain ⟨n', hn'⟩ : d ∣ n := Nat.gcd_dvd_right m n
    have hcop : Nat.Coprime n' m' := by
      have h := Nat.coprime_div_gcd_div_gcd (m := m) (n := n) hdpos
      rw [← hd] at h
      rwa [hm', hn', Nat.mul_div_cancel_left _ hdpos, Nat.mul_div_cancel_left _ hdpos,
        Nat.coprime_comm] at h
    have hexp (j : ℕ) : j * n / d = j * n' := by
      rw [hn', Nat.mul_left_comm, Nat.mul_div_cancel_left _ hdpos]
    have hlt {j : ℕ} (hj : j < d) : j * n' < n := by
      rw [hn']
      refine Nat.mul_lt_mul_of_pos_right hj (Nat.pos_of_ne_zero ?_)
      rintro rfl
      omega
    -- the congruence
    have cong (t : ℕ) : (c ^ t) ^ m = 1 ↔ n' ∣ t := by
      rw [← pow_mul, ← orderOf_dvd_iff_pow_eq_one, hoc]
      constructor
      · intro h
        have h1 : d * n' ∣ d * (t * m') := by
          rw [← hn']
          convert h using 1
          conv_rhs => rw [hm']
          ring
        exact hcop.dvd_of_dvd_mul_right (Nat.dvd_of_mul_dvd_mul_left hdpos h1)
      · rintro ⟨q, rfl⟩
        refine ⟨q * m', ?_⟩
        conv_lhs => rw [hm']
        conv_rhs => rw [hn']
        ring
    have values : ∀ f : A →* C, ∃! j : ℕ, j < d ∧ f a = c ^ (j * n / d) := by
      intro f
      obtain ⟨t, ht, hft⟩ := exists_exponent hn hc hoc (f a)
      have h1 : (c ^ t) ^ m = 1 := by
        rw [hft]
        exact (exists_hom_iff hm ha hoa (f a)).mp ⟨f, rfl⟩
      obtain ⟨j, rfl⟩ := (cong t).mp h1
      have hj : j < d := by
        by_contra hge
        have : d * n' ≤ n' * j := by
          rw [Nat.mul_comm n' j]
          exact Nat.mul_le_mul_right n' (not_lt.mp hge)
        rw [← hn'] at this
        omega
      refine ⟨j, ⟨hj, by rw [hexp, ← hft, Nat.mul_comm]⟩, ?_⟩
      rintro i ⟨hi, hfi⟩
      have h2 : i * n' = n' * j :=
        exponent_unique hoc (hlt hi) ht (by rw [← hexp, ← hfi, hft])
      have hn'pos : 0 < n' := Nat.pos_of_ne_zero (by rintro rfl; omega)
      exact Nat.eq_of_mul_eq_mul_right hn'pos (by rw [h2, Nat.mul_comm])
    have attained : ∀ j < d, ∃! f : A →* C, f a = c ^ (j * n / d) := by
      intro j _
      obtain ⟨f, hf⟩ := (exists_hom_iff hm ha hoa (c ^ (j * n / d))).mpr
        ((cong _).mpr (by rw [hexp]; exact Dvd.intro_left j rfl))
      exact ⟨f, hf, fun g hg => eval_injective hm ha hoa (hg.trans hf.symm)⟩
    refine ⟨?_, values, attained⟩
    choose F hF hFu using attained
    have hbij : Function.Bijective (fun j : Fin d => F j.1 j.2) := by
      constructor
      · intro i j hij
        obtain ⟨_, _, hu⟩ := values (F i.1 i.2)
        refine Fin.ext ((hu i.1 ⟨i.2, hF _ _⟩).trans (hu j.1 ⟨j.2, ?_⟩).symm)
        rw [show F i.1 i.2 = F j.1 j.2 from hij]
        exact hF _ _
      · intro f
        obtain ⟨j, ⟨hj, hfj⟩, -⟩ := values f
        exact ⟨⟨j, hj⟩, (hFu j hj f hfj).symm⟩
    rw [← Nat.card_congr (Equiv.ofBijective _ hbij), Nat.card_eq_fintype_card, Fintype.card_fin]
  · have all : ∀ f : C →* C, ∃ k < n, f = powerMap c hc k := by
      intro f
      obtain ⟨k, hk, hfk⟩ := exists_exponent hn hc hoc (f c)
      exact ⟨k, hk, eval_injective hn hc hoc hfk.symm⟩
    refine ⟨powerMap c hc, fun _ _ => rfl, all,
      fun k hk l hl h => powerMap_injective hc hoc hk hl h, ?_, ?_, ?_⟩
    · have hbij : Function.Bijective (fun k : Fin n => powerMap c hc k.1) :=
        ⟨fun k l h => Fin.ext (powerMap_injective hc hoc k.2 l.2 h), fun f => by
          obtain ⟨k, hk, rfl⟩ := all f
          exact ⟨⟨k, hk⟩, rfl⟩⟩
      rw [← Nat.card_congr (Equiv.ofBijective _ hbij), Nat.card_eq_fintype_card, Fintype.card_fin]
    · intro k l
      refine MonoidHom.ext fun x => ?_
      change (x ^ l) ^ k = x ^ (k * l)
      rw [← pow_mul, Nat.mul_comm]
    · intro k l hkl
      refine MonoidHom.ext fun x => ?_
      change x ^ k = x ^ l
      refine pow_eq_pow_iff_modEq.mpr (hkl.of_dvd ?_)
      rw [← card_of_generator hc hoc]
      exact orderOf_dvd_natCard x

/-- For a cyclic source with generator `b` of order `m`: a solution of `x ^ m = e` in `C` is an element
whose order divides `d = gcd(m, n)`, and these are the elements of the subgroup of order `d`. -/
theorem images_form_a_subgroup {B : Type*} [Group B] {b : B} {m n : ℕ} (hm : 0 < m) (hn : 0 < n)
    (hb : ∀ x : B, x ∈ zpowers b) (hob : orderOf b = m) [IsCyclic C] (hC : Nat.card C = n) :
    ∃ D : Subgroup C, Nat.card D = Nat.gcd m n ∧
      Set.BijOn (fun f : B →* C => f b) Set.univ (D : Set C) ∧
      Nat.card (B →* C) = Nat.gcd m n := by
  have hfin : Finite C := Nat.finite_of_card_ne_zero (by omega)
  obtain ⟨c, hc⟩ := IsCyclic.exists_generator (α := C)
  have hoc : orderOf c = n := (orderOf_eq_card_of_forall_mem_zpowers hc).trans hC
  set d := Nat.gcd m n with hd
  have hdn : d ∣ n := Nat.gcd_dvd_right m n
  have hdpos : 0 < d := Nat.gcd_pos_of_pos_left n hm
  -- an element of finite order `N` has a power of each order `e` dividing `N`
  have power {y : C} {N e : ℕ} (hN : 0 < N) (hy : orderOf y = N) (he : e ∣ N) :
      orderOf (y ^ (N / e)) = e := by
    subst hy
    have hepos : 0 < e := Nat.pos_of_dvd_of_pos he hN
    rw [orderOf_pow_of_dvd (Nat.div_pos (Nat.le_of_dvd hN he) hepos).ne' (Nat.div_dvd_of_dvd he),
      Nat.div_div_self he hN.ne']
  -- the subgroup `D` of order `d`, cyclic with generator `g`
  obtain ⟨g, hg⟩ : ∃ g : C, orderOf g = d := ⟨_, power hn hoc hdn⟩
  have hD : Nat.card (zpowers g) = d := (Nat.card_zpowers g).trans hg
  have solutions (x : C) : x ^ m = 1 ↔ x ∈ zpowers g := by
    have h1 : x ^ m = 1 ↔ orderOf x ∣ d := by
      rw [← orderOf_dvd_iff_pow_eq_one, hd, Nat.dvd_gcd_iff]
      exact ⟨fun h => ⟨h, hC ▸ orderOf_dvd_natCard x⟩, fun h => h.1⟩
    rw [h1]
    constructor
    · intro hx
      -- `D` has an element, hence a subgroup, of order `|x|`; it is `⟨x⟩` by uniqueness
      have heq : zpowers (g ^ (d / orderOf x)) = zpowers x :=
        IsCyclic.subgroup_eq_iff_card_eq.mpr
          (by rw [Nat.card_zpowers, Nat.card_zpowers, power hdpos hg hx])
      have hle : zpowers (g ^ (d / orderOf x)) ≤ zpowers g :=
        zpowers_le.mpr (pow_mem (mem_zpowers g) _)
      exact hle (heq ▸ mem_zpowers x)
    · rintro ⟨i, rfl⟩
      refine orderOf_dvd_of_pow_eq_one ?_
      change (g ^ i) ^ d = 1
      rw [← zpow_natCast, zpow_comm, zpow_natCast, ← hg, pow_orderOf_eq_one, one_zpow]
  have bij : Set.BijOn (fun f : B →* C => f b) Set.univ (zpowers g : Set C) := by
    refine ⟨fun f _ => ?_, (eval_injective hm hb hob).injOn, fun x hx => ?_⟩
    · exact (solutions _).mp ((exists_hom_iff hm hb hob (f b)).mp ⟨f, rfl⟩)
    · obtain ⟨f, hf⟩ := (exists_hom_iff hm hb hob x).mpr ((solutions x).mpr hx)
      exact ⟨f, Set.mem_univ f, hf⟩
  exact ⟨zpowers g, hD, bij,
    ((Nat.card_congr (Equiv.Set.univ _)).symm.trans (Nat.card_congr (bij.equiv _))).trans hD⟩

/-- `grp.homs.homs-between-cyclic.proof-unique-subgroup`. A solution of `x ^ m = e` is an element
whose order divides `d = gcd(m, n)`; since `C` has exactly one subgroup of each order dividing `n`,
these are the elements of the subgroup `D` of order `d`. The last clause is part 2 of the proof: a
count shows that the `n` distinct power maps are all the endomorphisms of `C`. -/
theorem images_form_the_unique_subgroup {a : A} {m n : ℕ} (hm : 0 < m) (hn : 0 < n)
    (ha : ∀ x : A, x ∈ zpowers a) (hoa : orderOf a = m) [IsCyclic C] (hC : Nat.card C = n) :
    (∃ D : Subgroup C, Nat.card D = Nat.gcd m n ∧
      (∀ D' : Subgroup C, Nat.card D' = Nat.gcd m n → D' = D) ∧
      Set.BijOn (fun f : A →* C => f a) Set.univ (D : Set C) ∧
      Nat.card (A →* C) = Nat.gcd m n) ∧
    ∃ p : ℕ → (C →* C), (∀ k x, p k x = x ^ k) ∧ ∀ f : C →* C, ∃! k, k < n ∧ f = p k := by
  have hfin : Finite C := Nat.finite_of_card_ne_zero (by omega)
  refine ⟨?_, ?_⟩
  · obtain ⟨D, hD, hbij, hcard⟩ := images_form_a_subgroup (C := C) hm hn ha hoa hC
    exact ⟨D, hD, fun D' hD' => IsCyclic.subgroup_eq_iff_card_eq.mpr (hD'.trans hD.symm), hbij,
      hcard⟩
  · obtain ⟨c, hc⟩ := IsCyclic.exists_generator (α := C)
    have hoc : orderOf c = n := (orderOf_eq_card_of_forall_mem_zpowers hc).trans hC
    obtain ⟨-, -, -, hcard⟩ := images_form_a_subgroup (C := C) hn hn hc hoc hC
    rw [Nat.gcd_self] at hcard
    have : Finite (C →* C) := Nat.finite_of_card_ne_zero (by omega)
    have inj : Function.Injective (fun k : Fin n => powerMap c hc k.1) :=
      fun k l h => Fin.ext (powerMap_injective hc hoc k.2 l.2 h)
    have surj : Function.Surjective (fun k : Fin n => powerMap c hc k.1) :=
      ((Nat.bijective_iff_injective_and_card _).mpr
        ⟨inj, by rw [hcard, Nat.card_eq_fintype_card, Fintype.card_fin]⟩).surjective
    refine ⟨powerMap c hc, fun _ _ => rfl, fun f => ?_⟩
    obtain ⟨k, rfl⟩ := surj f
    exact ⟨k.1, ⟨k.2, rfl⟩, fun l hl => (powerMap_injective hc hoc k.2 hl.1 hl.2).symm⟩

end Arche.Lessons.GroupProofs.Homomorphisms.CyclicToCyclic
