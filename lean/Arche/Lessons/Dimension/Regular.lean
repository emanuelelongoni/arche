import Arche.Lessons.Dimension.LocalRings

/-!
Regular local rings are domains, and quotients by a part of a smallest system of generators of the
maximal ideal are regular. Mathlib's height theorem is not used.
-/

namespace Arche.Lessons.Dimension.Regular
open Ideal IsLocalRing Shared LocalRings

attribute [-instance] Ideal.finiteHeight_of_isNoetherianRing
attribute [-instance] instFiniteRingKrullDimOfIsLocalRing

universe u

/-- The definition of the atom: a Noetherian ring with one maximal ideal and of dimension `d` is
regular if its maximal ideal has `d` generators. -/
structure IsRegular (R : Type u) [CommRing R] (d : ℕ) : Prop where
  isLocal : IsLocalRing R
  noetherian : IsNoetherianRing R
  dim : ringKrullDim R = d
  gens : ∃ x : Fin d → R, span (Set.range x) = maximalIdeal R

section Local
variable {R : Type u} [CommRing R] [IsLocalRing R] [IsNoetherianRing R]

/-! ### Step 1: quotients -/

/-- ring.dimension.regular.proof, Step 1. -/
theorem quotient_regular {d : ℕ} (h : IsRegular R d) {x : R} (hx : x ∈ maximalIdeal R)
    (hx' : x ∉ maximalIdeal R ^ 2) : ∃ n, d = n + 1 ∧ IsRegular (R ⧸ span {x}) n := by
  obtain ⟨y, hy⟩ := h.gens
  obtain ⟨n, z, rfl, hz⟩ := replace_generator y hy hx hx'
  obtain ⟨loc, eq⟩ := quotient_local ((span_singleton_le_iff_mem (maximalIdeal R)).mpr hx)
  refine ⟨n, rfl, ⟨loc, inferInstance, dim_iff.mpr ?_, _, (eq.trans hz).symm⟩⟩
  have le := height_le_of_gens _ (eq.trans hz).symm
  obtain ⟨e, he⟩ := ENat.ne_top_iff_exists.mp (ne_top_of_le_ne_top (ENat.natCast_ne_top n) le)
  have ge := height_le_quotient hx (e := e) (by rw [← eq, he])
  rw [dim_iff.mp h.dim] at ge
  rw [← he] at le ⊢
  norm_cast at le ge ⊢
  omega

/-! ### Step 2: a good element -/

/-- ring.dimension.regular.proof, Step 2. -/
theorem good_element {n : ℕ} (hd : (maximalIdeal R).height = (n + 1 : ℕ)) :
    ∃ x ∈ maximalIdeal R, x ∉ maximalIdeal R ^ 2 ∧ ∀ P ∈ minimalPrimes R, x ∉ P := by
  classical
  -- The maximal ideal is not its square.
  obtain ⟨x₀, hx₀, hx₀'⟩ : ∃ x ∈ maximalIdeal R, x ∉ maximalIdeal R ^ 2 := by
    by_contra! all
    have : maximalIdeal R ≤ ⊥ := nakayama (I := maximalIdeal R) le_rfl (by
      rw [bot_sup_eq, ← pow_two]; exact all)
    rw [le_bot_iff.mp this, Ideal.height_bot] at hd
    exact absurd hd (by norm_cast)
  have fin : (minimalPrimes R).Finite := minimalPrimes.finite_of_isNoetherianRing R
  let s := fin.toFinset.filter fun P => x₀ ∈ P
  let t := fin.toFinset.filter fun P => x₀ ∉ P
  let I := maximalIdeal R ^ 2 * ∏ P ∈ t, P
  -- The product is contained in none of the minimal primes that contain `x₀`.
  have none : ∀ P ∈ s, ¬ I ≤ P := by
    intro P hP le
    obtain ⟨min, mem⟩ := Finset.mem_filter.mp hP
    have min := fin.mem_toFinset.mp min
    have prime : P.IsPrime := min.isPrime
    rcases prime.mul_le.mp le with h | h
    · have eq := le_antisymm (le_maximalIdeal prime.ne_top) (prime.le_of_pow_le h)
      have := Ideal.height_eq_zero_iff.mpr min
      rw [eq, hd] at this
      exact absurd this (by norm_cast)
    · obtain ⟨P', hP', le'⟩ := prime.prod_le.mp h
      obtain ⟨min', not⟩ := Finset.mem_filter.mp hP'
      have min' := fin.mem_toFinset.mp min'
      exact not (min.2 ⟨min'.isPrime, bot_le⟩ le' mem)
  obtain ⟨z, hz, out⟩ : ∃ z ∈ I, ∀ P ∈ s, z ∉ P := by
    by_contra! cover
    obtain ⟨P, hP, le⟩ := CommutativeRings.Avoidance.avoidance I (fun P : Ideal R => P) s
      (fun P hP => (fin.mem_toFinset.mp (Finset.mem_filter.mp hP).1).isPrime) cover
    exact none P hP le
  have zsq : z ∈ maximalIdeal R ^ 2 := Ideal.mul_le_left hz
  refine ⟨x₀ + z, add_mem hx₀ (Ideal.pow_le_self two_ne_zero zsq), fun h => hx₀' ?_,
    fun P hP mem => ?_⟩
  · simpa using sub_mem h zsq
  · by_cases h : x₀ ∈ P
    · exact out P (Finset.mem_filter.mpr ⟨fin.mem_toFinset.mpr hP, h⟩)
        (by simpa using P.sub_mem mem h)
    · have ht : P ∈ t := Finset.mem_filter.mpr ⟨fin.mem_toFinset.mpr hP, h⟩
      have zP : z ∈ P := by
        have := Ideal.mul_le_right (I := maximalIdeal R ^ 2) hz
        exact (Ideal.prod_le_inf.trans (Finset.inf_le ht)) this
      exact h (by simpa using P.sub_mem mem zP)

end Local

/-! ### Step 3: no zero divisors -/

/-- ring.dimension.regular.proof, Step 3. -/
theorem isDomain (d : ℕ) : ∀ {R : Type u} [CommRing R], IsRegular R d → IsDomain R := by
  induction d with
  | zero =>
    intro R _ h
    have := h.isLocal
    obtain ⟨x, hx⟩ := h.gens
    have : maximalIdeal R = ⊥ := by rw [← hx]; simp
    exact (isField_iff_maximalIdeal_eq.mpr this).isDomain
  | succ n ih =>
    intro R _ h
    have := h.isLocal
    have := h.noetherian
    obtain ⟨x, hx, hx', out⟩ := good_element (dim_iff.mp h.dim)
    obtain ⟨m, eq, reg⟩ := quotient_regular h hx hx'
    obtain rfl : n = m := by omega
    have := ih reg
    have prime : (span {x}).IsPrime := (Ideal.Quotient.isDomain_iff_prime _).mp this
    obtain ⟨Q, hQ, le⟩ := Ideal.exists_minimalPrimes_le (I := ⊥) (J := span {x}) bot_le
    have pQ : Q.IsPrime := hQ.isPrime
    -- `Q = xQ`.
    have zero : Q ≤ ⊥ := by
      refine nakayama (I := span {x}) ((span_singleton_le_iff_mem _).mpr hx) fun y hy => ?_
      obtain ⟨z, rfl⟩ := mem_span_singleton'.mp (le hy)
      rw [bot_sup_eq, mul_comm z x]
      exact Ideal.mul_mem_mul (mem_span_singleton_self x)
        ((pQ.mem_or_mem hy).resolve_right (out Q hQ))
    rw [le_bot_iff.mp zero] at pQ
    exact IsDomain.of_bot_isPrime R

/-! ### Step 4: chains -/

lemma IsRegular.of_ringEquiv {R S : Type u} [CommRing R] [CommRing S] {d : ℕ} (h : IsRegular R d)
    (e : R ≃+* S) : IsRegular S d := by
  have := h.isLocal
  have := h.noetherian
  have loc := e.isLocalRing
  obtain ⟨x, hx⟩ := h.gens
  refine ⟨loc, isNoetherianRing_of_ringEquiv R e, by rw [← ringKrullDim_eq_of_ringEquiv e, h.dim],
    fun i => e (x i), ?_⟩
  rw [← IsLocalRing.map_ringEquiv_maximalIdeal e, ← hx]
  exact (map_span_range (e : R →+* S) x).symm

/-- The least number of generators is the dimension, so the first generator is not in the square. -/
lemma first_notMem {R : Type u} [CommRing R] [IsLocalRing R] [IsNoetherianRing R] {n : ℕ}
    (h : IsRegular R (n + 1)) (y : Fin (n + 1) → R) (hy : span (Set.range y) = maximalIdeal R) :
    y 0 ∉ maximalIdeal R ^ 2 := by
  intro mem
  have le : maximalIdeal R ≤ span (Set.range fun i : Fin n => y i.succ) := by
    refine nakayama (I := maximalIdeal R) le_rfl ?_
    conv_lhs => rw [← hy]
    rw [span_le, ← pow_two]
    rintro _ ⟨i, rfl⟩
    refine Fin.cases (Ideal.mem_sup_right mem) (fun i => ?_) i
    exact Ideal.mem_sup_left (subset_span ⟨i, rfl⟩)
  have eq : span (Set.range fun i : Fin n => y i.succ) = maximalIdeal R := by
    refine le_antisymm (span_le.mpr ?_) le
    rintro _ ⟨i, rfl⟩
    exact hy ▸ subset_span ⟨i.succ, rfl⟩
  have := height_le_of_gens _ eq
  rw [dim_iff.mp h.dim] at this
  norm_cast at this
  omega

/-- The images of the remaining generators generate the maximal ideal of the quotient. -/
lemma remaining {R : Type u} [CommRing R] {d : ℕ} (x : Fin d → R) (i k : ℕ) (h : i + k = d) :
    (span (Set.range x)).map (Ideal.Quotient.mk (span (x '' {j | j.val < i}))) =
      span (Set.range fun j : Fin k =>
        Ideal.Quotient.mk (span (x '' {j | j.val < i})) (x ⟨i + j, by omega⟩)) := by
  rw [map_span_range]
  apply le_antisymm
  · rw [span_le]
    rintro _ ⟨j, rfl⟩
    by_cases hj : j.val < i
    · dsimp only
      have mem : x j ∈ span (x '' {j | j.val < i}) := subset_span ⟨j, hj, rfl⟩
      rw [Ideal.Quotient.eq_zero_iff_mem.mpr mem]
      exact zero_mem _
    · refine subset_span ⟨⟨j - i, by omega⟩, ?_⟩
      dsimp only
      congr 2
      exact Fin.ext (by simp; omega)
  · rw [span_le]
    rintro _ ⟨j, rfl⟩
    exact subset_span ⟨_, rfl⟩

/-- ring.dimension.regular.proof, Step 4. -/
theorem quotients_regular {R : Type u} [CommRing R] {d : ℕ} (h : IsRegular R d) [IsLocalRing R]
    (x : Fin d → R) (hx : span (Set.range x) = maximalIdeal R) (i : ℕ) : ∀ k : ℕ, i + k = d →
      IsRegular (R ⧸ span (x '' {j | j.val < i})) k := by
  have := h.noetherian
  induction i with
  | zero =>
    intro k hk
    obtain rfl : k = d := by omega
    refine h.of_ringEquiv ((RingEquiv.quotientBot R).symm.trans (Ideal.quotEquivOfEq ?_))
    simp
  | succ i ih =>
    intro k hk
    have reg := ih (k + 1) (by omega)
    set I := span (x '' {j | j.val < i}) with hI
    have := reg.isLocal
    have IM : I ≤ maximalIdeal R := by
      rw [← hx]; exact Ideal.span_mono (Set.image_subset_range _ _)
    obtain ⟨_, eq⟩ := quotient_local IM
    have gen := remaining x i (k + 1) (by omega)
    rw [hx, ← eq] at gen
    -- The next generator is not in the square, so Step 1 applies.
    have first := first_notMem reg _ gen.symm
    obtain ⟨m, hm, next⟩ := quotient_regular reg (gen ▸ subset_span ⟨0, rfl⟩) first
    obtain rfl : k = m := by omega
    let b := x ⟨i, by omega⟩
    refine next.of_ringEquiv ((Ideal.quotEquivOfEq ?_).trans
      ((DoubleQuot.quotQuotEquivQuotSup I (span {b})).trans (Ideal.quotEquivOfEq ?_)))
    · rw [Ideal.map_span, Set.image_singleton]
      rfl
    · rw [hI, ← Ideal.span_union]
      congr 1
      ext r
      constructor
      · rintro (⟨j, hj, rfl⟩ | rfl)
        · exact ⟨j, Nat.lt_succ_of_lt hj, rfl⟩
        · exact ⟨_, Nat.lt_succ_self i, rfl⟩
      · rintro ⟨j, hj, rfl⟩
        obtain hj | hj := Nat.lt_succ_iff_lt_or_eq.mp hj
        · exact Or.inl ⟨j, hj, rfl⟩
        · exact Or.inr (congrArg x (Fin.ext hj))

/-- ring.dimension.regular.proof. In (b) the ideal `(x 1, ..., x i)` is generated by the `x j` whose
index, counted from zero, is smaller than `i`. -/
theorem regular {R : Type u} [CommRing R] {d : ℕ} (h : IsRegular R d) :
    IsDomain R ∧
    ∀ (_ : IsLocalRing R) (x : Fin d → R), span (Set.range x) = maximalIdeal R → ∀ i ≤ d,
      (span (x '' {j | j.val < i})).IsPrime ∧
        IsRegular (R ⧸ span (x '' {j | j.val < i})) (d - i) := by
  refine ⟨isDomain d h, fun _ x hx i hi => ?_⟩
  have reg := quotients_regular h x hx i (d - i) (by omega)
  exact ⟨(Ideal.Quotient.isDomain_iff_prime _).mp (isDomain _ reg), reg⟩

/-- The definition agrees with the one of Mathlib. -/
theorem isRegular_iff {R : Type u} [CommRing R] {d : ℕ} :
    IsRegular R d ↔ IsRegularLocalRing R ∧ ringKrullDim R = d := by
  constructor
  · intro h
    have := h.isLocal
    have := h.noetherian
    obtain ⟨x, hx⟩ := h.gens
    refine ⟨.of_spanFinrank_maximalIdeal_le R ?_, h.dim⟩
    have : (maximalIdeal R).spanFinrank ≤ d := by
      rw [← hx]
      refine (Submodule.spanFinrank_span_le_ncard_of_finite (Set.finite_range x)).trans ?_
      rw [← Set.image_univ]
      exact (Set.ncard_image_le).trans (by simp [Set.ncard_univ])
    rw [h.dim]
    exact_mod_cast this
  · rintro ⟨h, dim⟩
    have rank : (maximalIdeal R).spanFinrank = d := by
      have := h.spanFinrank_maximalIdeal
      rw [dim] at this
      exact_mod_cast this
    refine ⟨inferInstance, inferInstance, dim, ?_⟩
    have fg : (maximalIdeal R).FG := IsNoetherian.noetherian _
    obtain ⟨s, card, hs⟩ := Submodule.FG.exists_span_set_encard_eq_spanFinrank fg
    rw [rank] at card
    have fin : s.Finite := Set.finite_of_encard_eq_coe card
    have : Fintype s := fin.fintype
    have cd : Fintype.card s = d := by
      rw [← Set.toFinset_card, ← Set.ncard_eq_toFinset_card']
      rw [Set.ncard, card]; rfl
    refine ⟨fun i => ((Fintype.equivFinOfCardEq cd).symm i : R), ?_⟩
    have range := (Fintype.equivFinOfCardEq cd).symm.surjective.range_comp (Subtype.val : s → R)
    rw [Subtype.range_val] at range
    exact (congrArg span range).trans hs

end Arche.Lessons.Dimension.Regular
