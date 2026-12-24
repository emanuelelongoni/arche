import Mathlib

namespace Arche.Rings.MaximalIdeals

variable {R : Type*} [CommRing R]

theorem fieldCriterion (I : Ideal R) : IsField (R ⧸ I) ↔ I.IsMaximal := by
  let q := Ideal.Quotient.mk I
  have zeroTest (a : R) : q a = 0 ↔ a ∈ I := Ideal.Quotient.eq_zero_iff_mem
  constructor
  · intro F
    have : Nontrivial (R ⧸ I) := ⟨F.exists_pair_ne⟩
    refine Ideal.isMaximal_iff.mpr ⟨fun h => one_ne_zero ((map_one q).symm.trans
      ((zeroTest 1).mpr h)), ?_⟩
    intro J a hIJ ha haJ
    obtain ⟨u, hu⟩ := F.mul_inv_cancel (mt (zeroTest a).mp ha)
    obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective u
    have hd : a * b - 1 ∈ I := (zeroTest _).mp (by
      rw [map_sub, map_mul, map_one, sub_eq_zero]; exact hu)
    have h := J.sub_mem (J.mul_mem_right b haJ) (hIJ hd)
    simpa using h
  · intro h
    obtain ⟨hn, hm⟩ := Ideal.isMaximal_iff.mp h
    have hq : q 1 ≠ 0 := mt (zeroTest 1).mp hn
    refine ⟨⟨_, _, hq⟩, mul_comm, ?_⟩
    intro u hu
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective u
    have h1 := hm (Ideal.span {a} ⊔ I) a le_sup_right (mt (zeroTest a).mpr hu)
      (Ideal.mem_sup_left (Ideal.mem_span_singleton_self a))
    obtain ⟨r, i, hi, he⟩ := Ideal.mem_span_singleton_sup.mp h1
    have hs := congrArg q he
    rw [map_add, map_mul, (zeroTest _).mpr hi, add_zero, map_one, mul_comm] at hs
    exact ⟨q r, hs⟩

def avoids (I : Ideal R) (X : Set R) (J : Ideal R) : Prop :=
  I ≤ J ∧ ∀ x ∈ X, x ∉ J

theorem separation (I : Ideal R) (X : Set R) (hx : X.Nonempty)
    (hd : ∀ x ∈ X, x ∉ I) : ∃ M : Ideal R, M ≠ ⊤ ∧ Maximal (avoids I X) M := by
  let S := {J | avoids I X J}
  have bound : ∀ c ⊆ S, IsChain (· ≤ ·) c → ∀ y ∈ c, ∃ U ∈ S, ∀ z ∈ c, z ≤ U := by
    intro c hc chain y hy
    let U : Ideal R :=
      { carrier := {a | ∃ J ∈ c, a ∈ (J : Ideal R)}
        zero_mem' := ⟨y, hy, y.zero_mem⟩
        add_mem' := by
          rintro a b ⟨J, hJ, ha⟩ ⟨K, hK, hb⟩
          rcases chain.total hJ hK with h | h
          · exact ⟨K, hK, K.add_mem (h ha) hb⟩
          · exact ⟨J, hJ, J.add_mem ha (h hb)⟩
        smul_mem' := by
          rintro r a ⟨J, hJ, ha⟩
          exact ⟨J, hJ, J.mul_mem_left r ha⟩ }
    refine ⟨U, ⟨fun a ha => ⟨y, hy, (hc hy).1 ha⟩, ?_⟩,
      fun z hz a ha => ⟨z, hz, ha⟩⟩
    rintro a ha ⟨J, hJ, hj⟩
    exact (hc hJ).2 a ha hj
  obtain ⟨M, _, hm⟩ := zorn_le_nonempty₀ S bound I ⟨le_rfl, hd⟩
  obtain ⟨x, h⟩ := hx
  exact ⟨M, fun e => hm.1.2 x h (by rw [e]; trivial), hm⟩

theorem above (I : Ideal R) (hI : I ≠ ⊤) : ∃ M : Ideal R, M.IsMaximal ∧ I ≤ M := by
  obtain ⟨M, hn, hm⟩ := separation I {1} (Set.singleton_nonempty _)
    (by rintro x rfl; exact (Ideal.ne_top_iff_one _).mp hI)
  refine ⟨M, Ideal.isMaximal_iff.mpr ⟨(Ideal.ne_top_iff_one _).mp hn, ?_⟩, hm.1.1⟩
  intro J a h ha hj
  by_contra he
  exact ha (hm.2 (show avoids I {1} J from ⟨hm.1.1.trans h, by rintro x rfl; exact he⟩) h hj)

theorem existence : (∃ M : Ideal R, M.IsMaximal) ↔ (1 : R) ≠ 0 := by
  constructor
  · rintro ⟨M, hm⟩ e
    exact (Ideal.isMaximal_iff.mp hm).1 (e.symm ▸ M.zero_mem)
  · intro h
    obtain ⟨M, hm, _⟩ := above (⊥ : Ideal R) ((Ideal.ne_top_iff_one _).mpr h)
    exact ⟨M, hm⟩

theorem nonunits (a : R) : (¬ IsUnit a) ↔ ∃ M : Ideal R, M.IsMaximal ∧ a ∈ M := by
  constructor
  · intro h
    have hp : Ideal.span {a} ≠ ⊤ := (Ideal.ne_top_iff_one _).mpr fun ha =>
      h (isUnit_iff_dvd_one.mpr (Ideal.mem_span_singleton.mp ha))
    obtain ⟨M, hm, hi⟩ := above _ hp
    exact ⟨M, hm, hi (Ideal.mem_span_singleton_self a)⟩
  · rintro ⟨M, hm, ha⟩ u
    obtain ⟨b, hb⟩ := isUnit_iff_dvd_one.mp u
    exact (Ideal.isMaximal_iff.mp hm).1 (hb.symm ▸ M.mul_mem_right b ha)

theorem unitUnion (R : Type*) [CommRing R] :
    let U : Set R := {a | IsUnit a}
    let V : Set R := ⋃ M : Ideal R, ⋃ _ : M.IsMaximal, (M : Set R)
    U ∪ V = Set.univ ∧ Disjoint U V := by
  dsimp only
  constructor
  · apply Set.eq_univ_of_forall
    intro x
    by_cases h : IsUnit x
    · exact Or.inl h
    · obtain ⟨M, hm, hx⟩ := (nonunits x).mp h
      exact Or.inr (Set.mem_iUnion.mpr ⟨M, Set.mem_iUnion.mpr ⟨hm, hx⟩⟩)
  · apply Set.disjoint_left.mpr
    intro x hu hv
    obtain ⟨M, hx⟩ := Set.mem_iUnion.mp hv
    obtain ⟨hm, hx⟩ := Set.mem_iUnion.mp hx
    exact (nonunits x).mpr ⟨M, hm, hx⟩ hu

theorem relative :
    Maximal (avoids (⊥ : Ideal ℤ) {x | x ≠ 0}) ⊥ ∧ ¬(⊥ : Ideal ℤ).IsMaximal := by
  refine ⟨⟨⟨le_rfl, fun _ h => h⟩, ?_⟩, ?_⟩
  · intro J h _ a ha
    exact show a = 0 from Classical.byContradiction fun he => h.2 a he ha
  · intro hm
    have h := (Ideal.isMaximal_iff.mp hm).2 (Ideal.span {2}) 2 bot_le
      (by simp) (Ideal.mem_span_singleton_self _)
    norm_num [Ideal.mem_span_singleton] at h

open Polynomial in
theorem parity : (Ideal.span ({2, X} : Set ℤ[X])).IsMaximal := by
  let I := Ideal.span ({2, X} : Set ℤ[X])
  have two : (2 : ℤ[X]) ∈ I := Ideal.subset_span (by simp)
  have ex : X ∈ I := Ideal.subset_span (by simp)
  refine Ideal.isMaximal_iff.mpr ⟨?_, ?_⟩
  · intro h
    obtain ⟨a, b, e⟩ := Ideal.mem_span_pair.mp h
    have w := congrArg (constantCoeff : ℤ[X] →+* ℤ) e
    simp at w
    omega
  · intro J p h hp hj
    have tailMem := I.mul_mem_left p.divX ex
    have hc : C (p.coeff 0) ∈ J := by
      have t := J.sub_mem hj (h tailMem)
      have hsub : p - p.divX * X = C (p.coeff 0) := sub_eq_iff_eq_add.mpr (by rw [add_comm, divX_mul_X_add])
      rwa [hsub] at t
    rcases Int.even_or_odd (p.coeff 0) with ⟨k, hk⟩ | ⟨k, hk⟩
    · exfalso
      apply hp
      have hck : C (p.coeff 0) ∈ I := by
        rw [hk, map_add, ← mul_two]
        exact I.mul_mem_left _ two
      simpa only [divX_mul_X_add] using I.add_mem tailMem hck
    · rw [hk, map_add, map_mul, map_ofNat, map_one] at hc
      simpa using J.sub_mem hc (J.mul_mem_right (C k) (h two))

theorem primeQuotient {n p : ℕ} (hn : 1 < n) (hp : p.Prime) (hd : p ∣ n) :
    Nonempty ((ZMod n ⧸ Ideal.span {(p : ZMod n)}) ≃+* ZMod p) ∧
    (Ideal.span {(p : ZMod n)}).IsMaximal := by
  have : NeZero n := ⟨by omega⟩
  have : Fact p.Prime := ⟨hp⟩
  let f := ZMod.castHom hd (ZMod p)
  have h : Ideal.span {(p : ZMod n)} = RingHom.ker f := by
    apply le_antisymm
    · rw [Ideal.span_singleton_le_iff_mem, RingHom.mem_ker, map_natCast, ZMod.natCast_self]
    · intro a ha
      rw [RingHom.mem_ker, ← ZMod.natCast_zmod_val a, map_natCast,
        ZMod.natCast_eq_zero_iff] at ha
      exact Ideal.mem_span_singleton.mpr (by
        simpa using (Nat.cast_dvd_cast ha : (p : ZMod n) ∣ (a.val : ZMod n)))
  rw [h]
  let e := RingHom.quotientKerEquivOfSurjective (ZMod.castHom_surjective hd)
  exact ⟨⟨e⟩, (fieldCriterion _).mp (e.toMulEquiv.isField (Field.toIsField _))⟩

theorem residues {n : ℕ} (hn : 1 < n) (M : Ideal (ZMod n)) :
    M.IsMaximal ↔ ∃ p : ℕ, p.Prime ∧ p ∣ n ∧ M = Ideal.span {(p : ZMod n)} := by
  have : NeZero n := ⟨by omega⟩
  constructor
  · intro hm
    let f := Int.castRingHom (ZMod n)
    obtain ⟨d, hd⟩ := Submodule.IsPrincipal.principal (M.comap f)
    let a := f d
    have ha : M = Ideal.span {a} := by
      apply le_antisymm
      · intro x hx
        obtain ⟨k, rfl⟩ := ZMod.ringHom_surjective f x
        have hk : k ∈ M.comap f := hx
        rw [hd] at hk
        obtain ⟨t, rfl⟩ := Ideal.mem_span_singleton'.mp hk
        exact Ideal.mem_span_singleton'.mpr ⟨f t, (map_mul f t d).symm⟩
      · rw [Ideal.span_singleton_le_iff_mem]
        change d ∈ M.comap f
        rw [hd]
        exact Ideal.mem_span_singleton_self d
    have hu : ¬ a.val.Coprime n := by
      intro h
      have u := (ZMod.isUnit_iff_coprime _ _).mpr h
      rw [ZMod.natCast_zmod_val] at u
      exact (nonunits a).mpr ⟨M, hm, by rw [ha]; exact Ideal.mem_span_singleton_self _⟩ u
    obtain ⟨p, hp, hpa, hpn⟩ := Nat.Prime.not_coprime_iff_dvd.mp hu
    refine ⟨p, hp, hpn, hm.eq_of_le (primeQuotient hn hp hpn).2.ne_top ?_⟩
    rw [ha, Ideal.span_singleton_le_iff_mem, Ideal.mem_span_singleton]
    simpa using (Nat.cast_dvd_cast hpa : (p : ZMod n) ∣ (a.val : ZMod n))
  · rintro ⟨p, hp, hd, rfl⟩
    exact (primeQuotient hn hp hd).2

theorem primeCase {p : ℕ} (hp : p.Prime) (M : Ideal (ZMod p)) :
    M.IsMaximal ↔ M = ⊥ := by
  rw [residues hp.one_lt]
  constructor
  · rintro ⟨q, hq, hd, rfl⟩
    rw [(Nat.prime_dvd_prime_iff_eq hq hp).mp hd, ZMod.natCast_self, Ideal.span_singleton_eq_bot.mpr rfl]
  · rintro rfl
    exact ⟨p, hp, dvd_refl _, by simp⟩

theorem six : (Ideal.span {(4 : ZMod 6)}) = Ideal.span {(2 : ZMod 6)} ∧
    (Ideal.span {(4 : ZMod 6)}).IsMaximal ∧ ¬ IsUnit (4 : ZMod 6) := by
  have h : Ideal.span {(4 : ZMod 6)} = Ideal.span {(2 : ZMod 6)} := by
    apply le_antisymm <;> rw [Ideal.span_singleton_le_iff_mem, Ideal.mem_span_singleton]
    · exact ⟨2, by decide⟩
    · exact ⟨2, by decide⟩
  have hm := (primeQuotient (by decide : 1 < 6) (by decide : Nat.Prime 2)
    (by decide : 2 ∣ 6)).2
  refine ⟨h, h.symm ▸ (by simpa using hm : (Ideal.span {(2 : ZMod 6)}).IsMaximal), ?_⟩
  have hn := mt (ZMod.isUnit_iff_coprime 4 6).mp (by decide)
  simpa using hn

theorem partition {n : ℕ} (hn : 1 < n) (a : ZMod n) :
    (∀ k : ℕ, IsUnit (k : ZMod n) ↔ k.Coprime n) ∧
    (¬ IsUnit a ↔ ∃ b ≠ 0, a * b = 0) ∧ ¬ IsUnit (0 : ZMod n) := by
  have : Fact (1 < n) := ⟨hn⟩
  have : NeZero n := ⟨by omega⟩
  refine ⟨fun k => ZMod.isUnit_iff_coprime k n, ⟨?_, ?_⟩, not_isUnit_zero⟩
  · intro h
    by_contra! e
    have inj : Function.Injective (fun b => a * b) := by
      intro b c he
      by_contra hbc
      exact e _ (sub_ne_zero.mpr hbc) ((mul_sub a b c).trans (sub_eq_zero.mpr he))
    exact h (isUnit_iff_dvd_one.mpr (by
      obtain ⟨b, hb⟩ := Finite.surjective_of_injective inj 1
      exact ⟨b, hb.symm⟩))
  · rintro ⟨b, hb, e⟩ u
    exact hb (u.mul_right_inj.mp (e.trans (mul_zero a).symm))

theorem sufficient (a n : ℕ) (h : a.Coprime n) : IsUnit (a : ZMod n) :=
  (ZMod.isUnit_iff_coprime a n).mpr h

open Matrix in
theorem matrixWitness (K : Type*) [Field K] :
    ∃ a : Matrix (Fin 2) (Fin 2) K, a ≠ 0 ∧ ¬ IsUnit a ∧
      ∀ J : TwoSidedIdeal (Matrix (Fin 2) (Fin 2) K), a ∈ J → J = ⊤ := by
  let e (i j : Fin 2) := Matrix.single i j (1 : K)
  refine ⟨e 0 0, ?_, ?_, ?_⟩
  · intro h
    have := congrFun (congrFun h 0) 0
    simp [e] at this
  · intro h
    obtain ⟨b, hb⟩ := h.exists_right_inv
    have t := congrFun (congrFun hb 1) 1
    unfold e at t
    rw [single_mul_apply_of_ne _ _ _ _ _ (by decide), one_apply_eq] at t
    exact zero_ne_one t
  · intro J h
    have x := J.mul_mem_left (e 1 0) _ h
    have y := J.mul_mem_right _ (e 0 1) x
    have z := J.add_mem h y
    have sum : e 0 0 + e 1 0 * e 0 0 * e 0 1 = 1 := by
      simp only [e, single_mul_single_same, one_mul]
      ext i j
      fin_cases i <;> fin_cases j <;> simp
    exact (J.one_mem_iff).mp (sum ▸ z)

theorem quotientExample :
    ¬ IsDomain (ZMod 6) ∧ ¬ IsField (ZMod 6) ∧
    IsField (ZMod 6 ⧸ Ideal.span {(2 : ZMod 6)}) ∧
    IsDomain (ZMod 6 ⧸ Ideal.span {(2 : ZMod 6)}) := by
  have ha : (2 : ZMod 6) ≠ 0 := by decide
  have hb : (3 : ZMod 6) ≠ 0 := by decide
  have he : (2 : ZMod 6) * 3 = 0 := by decide
  have h : ¬ IsDomain (ZMod 6) := fun _ => hb ((mul_eq_zero.mp he).resolve_left ha)
  have hm := (primeQuotient (by decide : 1 < 6) (by decide : Nat.Prime 2)
    (by decide : 2 ∣ 6)).2
  have hm2 : (Ideal.span {(2 : ZMod 6)}).IsMaximal := by simpa using hm
  refine ⟨h, ?_, (fieldCriterion _).mpr hm2, (Ideal.Quotient.isDomain_iff_prime _).mpr hm2.isPrime⟩
  intro F
  obtain ⟨a, e⟩ := F.mul_inv_cancel ha
  exact hb (by calc
    (3 : ZMod 6) = 2 * a * 3 := by rw [e, one_mul]
    _ = 0 := by rw [mul_comm 2 a, mul_assoc, he, mul_zero])

theorem quotientTests (I : Ideal R) :
    (IsDomain (R ⧸ I) ↔ I.IsPrime) ∧ (IsField (R ⧸ I) ↔ I.IsMaximal) :=
  ⟨Ideal.Quotient.isDomain_iff_prime I, fieldCriterion I⟩

end Arche.Rings.MaximalIdeals
