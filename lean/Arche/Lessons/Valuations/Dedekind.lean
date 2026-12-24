import Arche.Lessons.CommutativeRings.Dedekind

/-! Three descriptions of Dedekind domains. -/

namespace Arche.Lessons.Valuations.Dedekind
open scoped nonZeroDivisors
open FractionalIdeal

variable {R : Type*} [CommRing R] [IsDomain R]

/-- An ideal is invertible; written without fractions, `I J = (c)` with an ideal `J` and `c ≠ 0`. -/
def Inv (I : Ideal R) : Prop := ∃ (J : Ideal R) (c : R), c ≠ 0 ∧ I * J = Ideal.span {c}

variable (K : Type*) [Field K] [Algebra R K] [IsFractionRing R K]

/-- This is the invertibility among the fractional ideals. -/
lemma inv_iff (I : Ideal R) :
    Inv I ↔ ∃ J : FractionalIdeal R⁰ K, (I : FractionalIdeal R⁰ K) * J = 1 := by
  constructor
  · rintro ⟨J, c, hc, h⟩
    have hcK : algebraMap R K c ≠ 0 := by simpa using hc
    refine ⟨spanSingleton R⁰ (algebraMap R K c)⁻¹ * J, ?_⟩
    rw [mul_left_comm, ← coeIdeal_mul, h, coeIdeal_span_singleton, ← map_mul,
      inv_mul_cancel₀ hcK, map_one]
  · rintro ⟨J, h⟩
    obtain ⟨a, A, ha, rfl⟩ := exists_eq_spanSingleton_mul J
    have haK : algebraMap R K a ≠ 0 := by simpa using ha
    refine ⟨A, a, ha, coeIdeal_injective (K := K) ?_⟩
    change ((I * A : Ideal R) : FractionalIdeal R⁰ K) = ((Ideal.span {a} : Ideal R) : _)
    rw [coeIdeal_mul, coeIdeal_span_singleton]
    calc (I : FractionalIdeal R⁰ K) * A
        = spanSingleton R⁰ (algebraMap R K a) * (spanSingleton R⁰ (algebraMap R K a)⁻¹) *
          (I * A) := by rw [← map_mul, mul_inv_cancel₀ haK, map_one, one_mul]
      _ = spanSingleton R⁰ (algebraMap R K a) *
          (I * (spanSingleton R⁰ (algebraMap R K a)⁻¹ * A)) := by ring
      _ = _ := by rw [h, mul_one]

omit [IsDomain R] in
/-- A factor of an invertible ideal is invertible. -/
lemma Inv.left {I J : Ideal R} : Inv (I * J) → Inv I := fun ⟨L, c, hc, h⟩ =>
  ⟨J * L, c, hc, by rw [← mul_assoc, h]⟩

lemma Inv.mul {I J : Ideal R} : Inv I → Inv J → Inv (I * J) :=
  fun ⟨L, c, hc, h⟩ ⟨M, d, hd, e⟩ => ⟨L * M, c * d, mul_ne_zero hc hd, by
    rw [mul_mul_mul_comm, h, e, Ideal.span_singleton_mul_span_singleton]⟩

omit [IsDomain R] in
lemma inv_span {c : R} (hc : c ≠ 0) : Inv (Ideal.span {c}) := ⟨⊤, c, hc, Ideal.mul_top _⟩

omit [IsDomain R] in
lemma Inv.ne_bot {I : Ideal R} : Inv I → I ≠ ⊥ := by
  rintro ⟨J, c, hc, h⟩ rfl
  rw [Ideal.bot_mul] at h
  exact hc (Ideal.span_singleton_eq_bot.mp h.symm)

lemma inv_prod (s : Multiset (Ideal R)) (h : ∀ P ∈ s, Inv P) : Inv s.prod := by
  induction s using Multiset.induction with
  | empty => exact ⟨⊤, 1, one_ne_zero, by simp⟩
  | cons P s ih =>
    rw [Multiset.prod_cons]
    exact (h P (Multiset.mem_cons_self P s)).mul
      (ih fun Q hQ => h Q (Multiset.mem_cons_of_mem hQ))

omit [IsDomain R] in
lemma inv_factor {s : Multiset (Ideal R)} (h : Inv s.prod) {P : Ideal R} (hP : P ∈ s) : Inv P := by
  obtain ⟨t, rfl⟩ := Multiset.exists_cons_of_mem hP
  rw [Multiset.prod_cons] at h; exact h.left

/-- An invertible ideal can be cancelled. -/
lemma Inv.cancel_le {P A B : Ideal R} (hP : Inv P) (h : P * A ≤ P * B) : A ≤ B := by
  obtain ⟨L, c, hc, e⟩ := hP
  rw [← Ideal.span_singleton_mul_right_mono hc, ← e, mul_comm P L, mul_assoc, mul_assoc]
  exact Ideal.mul_mono_right h

lemma Inv.cancel {P A B : Ideal R} (hP : Inv P) (h : P * A = P * B) : A = B :=
  le_antisymm (hP.cancel_le h.le) (hP.cancel_le h.ge)

omit [IsDomain R] in
lemma prod_le_factor {s : Multiset (Ideal R)} {P : Ideal R} (hP : P ∈ s) : s.prod ≤ P :=
  Ideal.le_of_dvd (Multiset.dvd_prod hP)

/-- An invertible ideal `J ⊇ I` divides `I`: here `L = J⁻¹ I ⊆ J⁻¹ J = R`. -/
lemma Inv.divides {I J : Ideal R} (hJ : Inv J) (h : I ≤ J) : ∃ L, I = J * L := by
  obtain ⟨J', c, hc, e⟩ := hJ
  let L : Ideal R := Submodule.comap (LinearMap.mulLeft R c) (I * J')
  have hL : I * J' = Ideal.span {c} * L := by
    ext x
    rw [Ideal.mem_span_singleton_mul]
    constructor
    · intro hx
      have : x ∈ Ideal.span {c} := by rw [← e]; exact Ideal.mul_mono_left h hx
      obtain ⟨z, rfl⟩ := Ideal.mem_span_singleton.mp this
      exact ⟨z, hx, rfl⟩
    · rintro ⟨z, hz, rfl⟩; exact hz
  refine ⟨L, (Ideal.span_singleton_mul_right_inj hc).mp ?_⟩
  calc Ideal.span {c} * I = J * (I * J') := by rw [← e]; ring
    _ = Ideal.span {c} * (J * L) := by rw [hL]; ring

/-- (b) All nonzero ideals are invertible. -/
def AllInv (R : Type*) [CommRing R] : Prop := ∀ I : Ideal R, I ≠ ⊥ → Inv I

/-- (c) All nonzero ideals are products of prime ideals. -/
def AllProducts (R : Type*) [CommRing R] : Prop :=
  ∀ I : Ideal R, I ≠ ⊥ → ∃ s : Multiset (Ideal R), (∀ P ∈ s, P.IsPrime) ∧ s.prod = I

omit [IsDomain R] in
/-- (a) implies (c), by `ring.comm.dedekind`. -/
lemma products_of_dedekind [IsDedekindDomain R] : AllProducts R := by
  intro I hI
  obtain ⟨Z, hZ, -⟩ := CommutativeRings.Dedekind.factorization I hI
  refine ⟨Z.map Subtype.val, fun P hP => ?_, hZ⟩
  obtain ⟨p, -, rfl⟩ := Multiset.mem_map.mp hP
  exact p.property.2

/-- If each invertible prime ideal is maximal, factorisations make all nonzero ideals invertible. -/
lemma allInv_of_products (hc : AllProducts R)
    (hmax : ∀ P : Ideal R, P.IsPrime → Inv P → P.IsMaximal) : AllInv R := by
  have primes (P : Ideal R) (hP : P.IsPrime) (h0 : P ≠ ⊥) : Inv P := by
    obtain ⟨a, ha, a0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot h0
    obtain ⟨s, hs, e⟩ := hc (Ideal.span {a}) (by rwa [Ne, Ideal.span_singleton_eq_bot])
    have inv {Q} (hQ : Q ∈ s) : Inv Q := inv_factor (by rw [e]; exact inv_span a0) hQ
    obtain ⟨Q, hQ, le⟩ := hP.multiset_prod_le.mp
      (e.trans_le ((Ideal.span_singleton_le_iff_mem P).mpr ha))
    rw [← (hmax Q (hs Q hQ) (inv hQ)).eq_of_le hP.ne_top le]
    exact inv hQ
  intro I hI
  obtain ⟨s, hs, rfl⟩ := hc I hI
  exact inv_prod s fun P hP => primes P (hs P hP) fun h =>
    hI (le_bot_iff.mp (h ▸ prod_le_factor hP))

omit [IsDomain R] in
/-- Step 1. (a) implies (b). -/
lemma allInv_of_dedekind [IsDedekindDomain R] : AllInv R :=
  allInv_of_products products_of_dedekind fun _ hP h => hP.isMaximal h.ne_bot

/-- Step 2. (b) implies that `R` is Noetherian: finitely many `a_i ∈ I` with `∑ a_i b_i = 1`
generate `I`. -/
lemma noetherian (h : AllInv R) : IsNoetherianRing R := by
  refine (isNoetherianRing_iff_ideal_fg R).mpr fun I => ?_
  by_cases hI : I = ⊥
  · rw [hI]; exact Submodule.fg_bot
  obtain ⟨J, c, hc, e⟩ := h I hI
  have fin : ∃ N : Ideal R, N ≤ I ∧ N.FG ∧ c ∈ N * J := by
    have mem : c ∈ I * J := by rw [e]; exact Ideal.mem_span_singleton_self c
    refine Submodule.mul_induction_on mem (fun a ha b hb => ?_) ?_
    · exact ⟨Ideal.span {a}, (Ideal.span_singleton_le_iff_mem I).mpr ha, ⟨{a}, by simp⟩,
        Ideal.mul_mem_mul (Ideal.mem_span_singleton_self a) hb⟩
    · rintro x y ⟨N, hN, fN, hx⟩ ⟨M, hM, fM, hy⟩
      exact ⟨N ⊔ M, sup_le hN hM, Submodule.FG.sup fN fM, add_mem (Ideal.mul_mono_left le_sup_left hx)
        (Ideal.mul_mono_left le_sup_right hy)⟩
  obtain ⟨N, hN, fN, hcN⟩ := fin
  have le : I ≤ N := by
    rw [← Ideal.span_singleton_mul_right_mono hc]
    calc Ideal.span {c} * I ≤ N * J * I :=
          Ideal.mul_mono_left ((Ideal.span_singleton_le_iff_mem _).mpr hcN)
      _ = N * (I * J) := by ring
      _ = Ideal.span {c} * N := by rw [e, mul_comm]
  rwa [le_antisymm le hN]

/-- If all nonzero ideals are invertible, so are the nonzero fractional ideals. -/
lemma fractional_inv (h : AllInv R) (I : FractionalIdeal R⁰ K) (hI : I ≠ 0) :
    ∃ J : FractionalIdeal R⁰ K, I * J = 1 := by
  obtain ⟨d, A, hd, rfl⟩ := exists_eq_spanSingleton_mul I
  have hdK : algebraMap R K d ≠ 0 := by simpa using hd
  have hA : A ≠ ⊥ := by rintro rfl; simp at hI
  obtain ⟨J, hJ⟩ := (inv_iff K A).mp (h A hA)
  refine ⟨spanSingleton R⁰ (algebraMap R K d) * J, ?_⟩
  rw [mul_mul_mul_comm, hJ, ← map_mul, inv_mul_cancel₀ hdK, map_one, one_mul]

/-- Step 2. (b) implies that `R` is integrally closed: `M = R[x]` satisfies `M² = M`. -/
lemma integrallyClosed (h : AllInv R) (x : K) (hx : IsIntegral R x) :
    ∃ r, algebraMap R K r = x := by
  let M : FractionalIdeal R⁰ K := adjoinIntegral R⁰ x hx
  have memM (y : K) : y ∈ M ↔ y ∈ Algebra.adjoin R {x} := Iff.rfl
  have one : (1 : K) ∈ M := (memM 1).mpr (one_mem _)
  have xM : x ∈ M := (memM x).mpr (Algebra.subset_adjoin (Set.mem_singleton x))
  have sq : M * M = M := by
    apply le_antisymm
    · exact FractionalIdeal.mul_le.mpr fun a ha b hb =>
        (memM _).mpr (mul_mem ((memM a).mp ha) ((memM b).mp hb))
    · intro y hy
      have := FractionalIdeal.mul_mem_mul hy one
      rwa [mul_one] at this
  have M0 : M ≠ 0 := fun e => by
    rw [e] at one; exact one_ne_zero ((FractionalIdeal.mem_zero_iff _).mp one)
  obtain ⟨J, hJ⟩ := fractional_inv K h M M0
  have M1 : M = 1 := by
    calc M = M * M * J := by rw [mul_assoc, hJ, mul_one]
      _ = 1 := by rw [sq, hJ]
  rw [M1] at xM
  exact (FractionalIdeal.mem_one_iff _).mp xM

/-- Step 2. (b) implies that nonzero prime ideals are maximal. -/
lemma prime_maximal (h : AllInv R) (P : Ideal R) (h0 : P ≠ ⊥) (hP : P.IsPrime) :
    P.IsMaximal := by
  obtain ⟨M, hM, le⟩ := Ideal.exists_le_maximal P hP.ne_top
  by_cases ne : M = P
  · rwa [← ne]
  exfalso
  have hM0 : M ≠ ⊥ := fun e => h0 (le_bot_iff.mp (e ▸ le))
  obtain ⟨L, hL⟩ := (h M hM0).divides le
  have LP : L ≤ P := (hP.mul_le.mp hL.ge).resolve_left fun h' => ne (le_antisymm h' le)
  have top : (⊤ : Ideal R) ≤ M := (h P h0).cancel_le (by
    calc P * ⊤ = M * L := by rw [Ideal.mul_top]; exact hL
      _ ≤ M * P := Ideal.mul_mono_right LP
      _ = P * M := mul_comm _ _)
  exact hM.ne_top (top_le_iff.mp top)

lemma dedekind_of_allInv (h : AllInv R) : IsDedekindDomain R :=
  (isDedekindDomain_iff R (FractionRing R)).mpr ⟨inferInstance, noetherian h,
    ⟨fun {P} h0 hP => prime_maximal h P h0 hP⟩, fun {x} hx => integrallyClosed _ h x hx⟩

/-- Step 3. A factorisation into invertible prime ideals is the only one: a minimal factor on the
left occurs on the right, and is cancelled. -/
lemma unique_factors (n : ℕ) : ∀ s t : Multiset (Ideal R), s.card = n →
    (∀ P ∈ s, P.IsPrime ∧ Inv P) → (∀ Q ∈ t, Q.IsPrime) → s.prod = t.prod → s = t := by
  classical
  induction n with
  | zero =>
    intro s t hn _ ht e
    rw [Multiset.card_eq_zero] at hn
    subst hn
    symm
    refine Multiset.eq_zero_of_forall_notMem fun Q hQ => (ht Q hQ).ne_top (top_le_iff.mp ?_)
    rw [← Ideal.one_eq_top, ← Multiset.prod_zero, e]; exact prod_le_factor hQ
  | succ n ih =>
    intro s t hn hs ht e
    have ne : s.toFinset.Nonempty := by
      rw [Multiset.toFinset_nonempty, ← Multiset.card_pos]; omega
    obtain ⟨P, hP⟩ := s.toFinset.exists_minimal ne
    have Ps : P ∈ s := Multiset.mem_toFinset.mp hP.prop
    obtain ⟨Q, hQ, QP⟩ := (hs P Ps).1.multiset_prod_le.mp (e.symm.trans_le (prod_le_factor Ps))
    obtain ⟨P', hP', PQ⟩ := (ht Q hQ).multiset_prod_le.mp (e.trans_le (prod_le_factor hQ))
    have eq : P ≤ P' := hP.le_of_le (Multiset.mem_toFinset.mpr hP') (PQ.trans QP)
    obtain rfl : P = Q := le_antisymm (eq.trans PQ) QP
    obtain ⟨s', rfl⟩ := Multiset.exists_cons_of_mem Ps
    obtain ⟨t', rfl⟩ := Multiset.exists_cons_of_mem hQ
    rw [Multiset.prod_cons, Multiset.prod_cons] at e
    rw [ih s' t' (by simpa using hn) (fun A hA => hs A (Multiset.mem_cons_of_mem hA))
      (fun A hA => ht A (Multiset.mem_cons_of_mem hA)) ((hs P Ps).2.cancel e)]

omit [IsDomain R] in
/-- Images modulo `P` of the factors of an ideal containing `P`. -/
lemma images (P : Ideal R) [P.IsPrime] {s : Multiset (Ideal R)}
    (hs : ∀ Q ∈ s, Q.IsPrime) (h : P ≤ s.prod) :
    (∀ Q ∈ s.map (Ideal.map (Ideal.Quotient.mk P)), Q.IsPrime) ∧
    (s.map (Ideal.map (Ideal.Quotient.mk P))).prod = s.prod.map (Ideal.Quotient.mk P) ∧
    (s.map (Ideal.map (Ideal.Quotient.mk P))).map (Ideal.comap (Ideal.Quotient.mk P)) = s := by
  have cont {Q} (hQ : Q ∈ s) : P ≤ Q := h.trans (prod_le_factor hQ)
  refine ⟨fun Q hQ => ?_, ?_, ?_⟩
  · obtain ⟨Q, hQs, rfl⟩ := Multiset.mem_map.mp hQ
    have := hs Q hQs
    exact Ideal.map_isPrime_of_surjective Ideal.Quotient.mk_surjective
      (by rw [Ideal.mk_ker]; exact cont hQs)
  · exact (map_multiset_prod (Ideal.mapHom (Ideal.Quotient.mk P)) s).symm
  · rw [Multiset.map_map]
    conv_rhs => rw [← Multiset.map_id s]
    refine Multiset.map_congr rfl fun Q hQ => ?_
    rw [Function.comp_apply, Ideal.comap_map_of_surjective _ Ideal.Quotient.mk_surjective,
      ← RingHom.ker_eq_comap_bot, Ideal.mk_ker, id, sup_eq_left]
    exact cont hQ

omit [IsDomain R] in
/-- Step 3. `P + (a²) = (P + (a))²`, since the factors agree modulo `P`. -/
lemma square (hc : AllProducts R) (P : Ideal R) [P.IsPrime] (h0 : P ≠ ⊥) (a : R) (ha : a ∉ P) :
    P ⊔ Ideal.span {a ^ 2} = (P ⊔ Ideal.span {a}) * (P ⊔ Ideal.span {a}) := by
  have nz (b : R) : P ⊔ Ideal.span {b} ≠ ⊥ := fun e => h0 (le_bot_iff.mp (e ▸ le_sup_left))
  obtain ⟨s, hs, es⟩ := hc _ (nz a)
  obtain ⟨t, ht, et⟩ := hc _ (nz (a ^ 2))
  obtain ⟨s1, s2, s3⟩ := images P hs (es ▸ le_sup_left)
  obtain ⟨t1, t2, t3⟩ := images P ht (et ▸ le_sup_left)
  have im (b : R) : (P ⊔ Ideal.span {b}).map (Ideal.Quotient.mk P) =
      Ideal.span {Ideal.Quotient.mk P b} := by
    rw [Ideal.map_sup, Ideal.map_quotient_self, bot_sup_eq, Ideal.map_span, Set.image_singleton]
  rw [es, im] at s2
  rw [et, im, map_pow] at t2
  have a0 : Ideal.Quotient.mk P a ≠ 0 := by rwa [Ne, Ideal.Quotient.eq_zero_iff_mem]
  have inv {Q} (hQ : Q ∈ s.map (Ideal.map (Ideal.Quotient.mk P))) : Inv Q :=
    inv_factor (by rw [s2]; exact inv_span a0) hQ
  have eq := unique_factors _ (s.map (Ideal.map (Ideal.Quotient.mk P)) +
      s.map (Ideal.map (Ideal.Quotient.mk P))) (t.map (Ideal.map (Ideal.Quotient.mk P))) rfl
    (fun Q hQ => by
      rcases Multiset.mem_add.mp hQ with hQ | hQ <;> exact ⟨s1 Q hQ, inv hQ⟩) t1
    (by rw [Multiset.prod_add, s2, t2, Ideal.span_singleton_mul_span_singleton, sq])
  have eq' := congrArg (Multiset.map (Ideal.comap (Ideal.Quotient.mk P))) eq
  rw [Multiset.map_add, s3, t3] at eq'
  rw [← es, ← et, ← eq', Multiset.prod_add]

/-- Step 3. If (c) holds, each invertible prime ideal is maximal. -/
lemma invertible_prime_maximal (hc : AllProducts R) (P : Ideal R) (hP : P.IsPrime) (hI : Inv P) :
    P.IsMaximal := by
  have all (a : R) (ha : a ∉ P) : P ⊔ Ideal.span {a} = ⊤ := by
    have sq := square hc P hI.ne_bot a ha
    have le : P * ⊤ ≤ P * (P ⊔ Ideal.span {a}) := by
      rw [Ideal.mul_top]
      intro x hx
      have mem : x ∈ P * P ⊔ Ideal.span {a} := by
        have h1 : x ∈ (P ⊔ Ideal.span {a}) * (P ⊔ Ideal.span {a}) :=
          sq ▸ Ideal.mem_sup_left hx
        refine (?_ : (P ⊔ Ideal.span {a}) * (P ⊔ Ideal.span {a}) ≤ _) h1
        rw [Ideal.sup_mul, Ideal.mul_sup]
        exact sup_le (sup_le le_sup_left (Ideal.mul_le_right.trans le_sup_right))
          (Ideal.mul_le_left.trans le_sup_right)
      obtain ⟨y, hy, w, hw, rfl⟩ := Submodule.mem_sup.mp mem
      obtain ⟨z, rfl⟩ := Ideal.mem_span_singleton'.mp hw
      have hza : z * a ∈ P := (P.add_mem_iff_right (Ideal.mul_le_left hy)).mp hx
      have hz : z ∈ P := (hP.mem_or_mem hza).resolve_right ha
      rw [Ideal.mul_sup]
      exact add_mem (Ideal.mem_sup_left hy)
        (Ideal.mem_sup_right (Ideal.mul_mem_mul hz (Ideal.mem_span_singleton_self a)))
    exact top_le_iff.mp (hI.cancel_le le)
  refine ⟨⟨hP.ne_top, fun J hJ => ?_⟩⟩
  obtain ⟨a, haJ, haP⟩ := Set.exists_of_ssubset hJ
  exact top_le_iff.mp ((all a haP).ge.trans
    (sup_le hJ.le ((Ideal.span_singleton_le_iff_mem J).mpr haJ)))

/-- `ring.valuations.dedekind.proof`. The inverse of a fractional ideal, the three equivalent
conditions, the group of the fractional ideals, and containment as division. -/
theorem dedekind :
    (∀ I J : FractionalIdeal R⁰ K, I * J = 1 →
      ∀ x : K, x ∈ J ↔ ∀ y ∈ I, ∃ r : R, algebraMap R K r = x * y) ∧
    List.TFAE [IsDedekindDomain R,
      ∀ I : Ideal R, I ≠ ⊥ → ∃ J : FractionalIdeal R⁰ K, (I : FractionalIdeal R⁰ K) * J = 1,
      ∀ I : Ideal R, I ≠ ⊥ → ∃ s : Multiset (Ideal R), (∀ P ∈ s, P.IsPrime) ∧ s.prod = I] ∧
    (IsDedekindDomain R →
      (∃ _ : CommGroup {I : FractionalIdeal R⁰ K // I ≠ 0},
        (∀ I J : {I : FractionalIdeal R⁰ K // I ≠ 0}, (I * J).1 = I.1 * J.1) ∧
        (1 : {I : FractionalIdeal R⁰ K // I ≠ 0}).1 = 1) ∧
      ∀ I J : FractionalIdeal R⁰ K, I ≠ 0 → J ≠ 0 →
        (I ≤ J ↔ ∃ L : Ideal R, I = J * (L : FractionalIdeal R⁰ K))) := by
  have b_iff : (∀ I : Ideal R, I ≠ ⊥ → ∃ J : FractionalIdeal R⁰ K,
      (I : FractionalIdeal R⁰ K) * J = 1) ↔ AllInv R :=
    forall₂_congr fun I _ => (inv_iff K I).symm
  refine ⟨fun I J h x => ⟨fun hx y hy => ?_, fun hx => ?_⟩, ?_, fun ded => ⟨?_, ?_⟩⟩
  · rw [← FractionalIdeal.mem_one_iff R⁰, ← h, mul_comm x]
    exact FractionalIdeal.mul_mem_mul hy hx
  · have le : spanSingleton R⁰ x * I ≤ 1 := by
      rw [spanSingleton_mul_le_iff]
      exact fun y hy => (FractionalIdeal.mem_one_iff R⁰).mpr (hx y hy)
    have le' : spanSingleton R⁰ x ≤ J := by
      calc spanSingleton R⁰ x = spanSingleton R⁰ x * I * J := by rw [mul_assoc, h, mul_one]
        _ ≤ 1 * J := by gcongr
        _ = J := one_mul J
    exact le' (mem_spanSingleton_self R⁰ x)
  · rw [b_iff]
    tfae_have 1 → 2 := fun _ => allInv_of_dedekind
    tfae_have 2 → 1 := dedekind_of_allInv
    tfae_have 1 → 3 := fun _ => products_of_dedekind
    -- Step 4.
    tfae_have 3 → 2 := fun h => allInv_of_products h (invertible_prime_maximal h)
    tfae_finish
  · -- Step 5.
    have inv := fractional_inv K (allInv_of_dedekind (R := R))
    have ne {I J : FractionalIdeal R⁰ K} (h : I * J = 1) : J ≠ 0 := by
      rintro rfl; rw [mul_zero] at h; exact zero_ne_one h
    choose! J hJ using inv
    let G : CommGroup {I : FractionalIdeal R⁰ K // I ≠ 0} :=
      { mul := fun A B => ⟨A.1 * B.1, mul_ne_zero A.2 B.2⟩
        one := ⟨1, one_ne_zero⟩
        inv := fun A => ⟨J A.1, ne (hJ A.1 A.2)⟩
        mul_assoc := fun A B C => Subtype.ext (mul_assoc A.1 B.1 C.1)
        one_mul := fun A => Subtype.ext (one_mul A.1)
        mul_one := fun A => Subtype.ext (mul_one A.1)
        inv_mul_cancel := fun A => Subtype.ext ((mul_comm _ _).trans (hJ A.1 A.2))
        mul_comm := fun A B => Subtype.ext (mul_comm A.1 B.1) }
    exact ⟨G, fun _ _ => rfl, rfl⟩
  · intro I J _ hJ
    obtain ⟨J', h⟩ := fractional_inv K (allInv_of_dedekind (R := R)) J hJ
    constructor
    · intro le
      have L1 : J' * I ≤ 1 := by
        calc J' * I ≤ J' * J := by gcongr
          _ = 1 := by rw [mul_comm, h]
      obtain ⟨L, hL⟩ := le_one_iff_exists_coeIdeal.mp L1
      exact ⟨L, by rw [hL, ← mul_assoc, h, one_mul]⟩
    · rintro ⟨L, rfl⟩
      calc J * (L : FractionalIdeal R⁰ K) ≤ J * 1 := by gcongr; exact coeIdeal_le_one
        _ = J := mul_one J

end Arche.Lessons.Valuations.Dedekind
