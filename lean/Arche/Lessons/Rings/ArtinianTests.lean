import Mathlib

namespace Arche.ArtinianTests

open Polynomial

theorem unitAvoids {A : Type*} [Ring A] {a b : A} (ha : IsUnit a) (hb : b ≠ 0) :
    a * b ≠ 0 ∧ b * a ≠ 0 :=
  ⟨mt ha.mul_right_eq_zero.mp hb, mt ha.mul_left_eq_zero.mp hb⟩

theorem indeterminate (K : Type*) [Field K] :
    (1 : K[X]) ≠ 0 ∧ (X : K[X]) ≠ 0 ∧ ¬ IsUnit (X : K[X]) ∧
    ∀ q : K[X], q ≠ 0 → X * q ≠ 0 :=
  ⟨one_ne_zero, X_ne_zero, not_isUnit_X, fun _ h => mul_ne_zero X_ne_zero h⟩

variable {R : Type*} [CommRing R]

theorem nilOfPower {A : Type*} [Ring A] (I : Ideal A) (n : ℕ) (hn : 0 < n) (h : I ^ n = ⊥) :
    ∀ a ∈ I, a ^ n = 0 ∧ ∃ k : ℕ, 0 < k ∧ a ^ k = 0 := by
  intro a ha
  have hm := Ideal.pow_mem_pow ha n
  rw [h] at hm
  exact ⟨hm, n, hn, hm⟩

theorem comaximal {I J : Ideal R} (hi : I.IsMaximal) (hj : J.IsMaximal)
    (ne : I ≠ J) : IsCoprime I J := by
  rw [Ideal.isCoprime_iff_sup_eq]
  by_contra h
  exact ne ((hi.eq_of_le h le_sup_left).trans (hj.eq_of_le h le_sup_right).symm)

theorem singleton :
    IsArtinianRing (ZMod 1) ∧ (0 : ZMod 1) = 1 ∧ IsUnit (0 : ZMod 1) := by
  have eq : (0 : ZMod 1) = 1 := Subsingleton.elim _ _
  exact ⟨isArtinian_of_finite,eq, eq.symm ▸ isUnit_one⟩

theorem properZero :
    IsArtinianRing (ZMod 2) ∧ (1 : ZMod 2) ≠ 0 ∧
    (⊥ : Ideal (ZMod 2)) ≠ ⊤ ∧ (0 : ZMod 2) ∈ (⊥ : Ideal (ZMod 2)) ∧
    ¬ ((0 : ZMod 2) ≠ 0 ∧ ∃ x : ZMod 2, x ≠ 0 ∧ 0*x = 0) :=
  ⟨isArtinian_of_finite, one_ne_zero, bot_ne_top, zero_mem _, fun h => h.1 rfl⟩

section
variable [IsArtinianRing R]

theorem stable (I : Ideal R) :
    ∃ n : ℕ, 0 < n ∧ ∀ m ≥ n, I ^ m = I ^ n := by
  let c : ℕ →o (Ideal R)ᵒᵈ := ⟨fun n => OrderDual.toDual (I ^ n),
    fun _ _ h => Ideal.pow_le_pow_right h⟩
  obtain ⟨k, hk⟩ := IsArtinian.monotone_stabilizes c
  refine ⟨k + 1, by omega, fun m hm => ?_⟩
  exact congrArg OrderDual.ofDual ((hk m (by omega)).symm.trans (hk (k+1) (by omega)))

theorem nonunit (a : R) (hu : ¬ IsUnit a) : ∃ b : R, b ≠ 0 ∧ a * b = 0 := by
  obtain ⟨n, _, hn⟩ := stable (Ideal.span {a})
  have eq := hn (n+1) (by omega)
  rw [Ideal.span_singleton_pow, Ideal.span_singleton_pow] at eq
  have mem : a^n ∈ Ideal.span {a^(n+1)} := by rw [eq]; exact Ideal.subset_span rfl
  obtain ⟨r, hr⟩ := Ideal.mem_span_singleton.mp mem
  have ann : a^n * (1-a*r) = 0 := by rw [mul_sub, mul_one, ← mul_assoc, ← pow_succ, ← hr, sub_self]
  by_contra! h
  have cancel (k : ℕ) (e : a^k * (1-a*r) = 0) : 1-a*r = 0 := by
    induction k with
    | zero => simpa using e
    | succ k ih =>
      rw [pow_succ', mul_assoc] at e
      exact ih (by by_contra he; exact h _ he e)
  exact hu (IsUnit.of_mul_eq_one r (sub_eq_zero.mp (cancel n ann)).symm)

theorem partition [Nontrivial R] :
    (∀ a : R, a ≠ 0 → (¬ IsUnit a ↔ ∃ b : R, b ≠ 0 ∧ a * b = 0)) ∧
    ¬ IsUnit (0 : R) ∧
    ∀ I : Ideal R, I ≠ ⊤ → ∀ a ∈ I, a = 0 ∨ (a ≠ 0 ∧ ∃ b : R, b ≠ 0 ∧ a*b = 0) := by
  refine ⟨fun a _ => ⟨nonunit a, ?_⟩, not_isUnit_zero, ?_⟩
  · rintro ⟨b,hb,h⟩ hunit
    exact (unitAvoids hunit hb).1 h
  · intro I hI a ha
    by_cases h : a = 0
    · exact Or.inl h
    · exact Or.inr ⟨h, nonunit a (fun u => hI (I.eq_top_of_isUnit_mem ha u))⟩

theorem domainField (R : Type*) [CommRing R] [IsArtinianRing R] [IsDomain R] : IsField R := by
  refine ⟨Nontrivial.exists_pair_ne, mul_comm, fun {a} ha => ?_⟩
  have u : IsUnit a := by
    by_contra h
    obtain ⟨b,hb,e⟩ := (partition.1 a ha).mp h
    exact mul_ne_zero ha hb e
  exact u.exists_right_inv

theorem primes (P : Ideal R) : P.IsPrime ↔ P.IsMaximal := by
  constructor
  · intro hp
    have : IsArtinianRing (R ⧸ P) :=
      (Ideal.Quotient.mk_surjective (I := P)).isArtinianRing
    exact Ideal.Quotient.maximal_of_isField P (domainField (R ⧸ P))
  · exact fun h => h.isPrime

theorem radicals (R : Type*) [CommRing R] [IsArtinianRing R] :
    Ring.jacobson R = nilradical R ∧
    ∀ x : R, x ∈ Ring.jacobson R ↔ IsNilpotent x := by
  have eq : Ring.jacobson R = nilradical R := by
    rw [Ring.jacobson_eq_sInf_isMaximal, nilradical_eq_sInf]
    simp_rw [primes]
  exact ⟨eq, fun x => by rw [eq, mem_nilradical]⟩

theorem product (P Q : Ideal R) (hp : P.IsPrime) (hq : Q.IsPrime) (hne : P ≠ Q) :
    P * Q = P ⊓ Q := by
  exact Ideal.mul_eq_inf_of_isCoprime (comaximal ((primes P).mp hp) ((primes Q).mp hq) hne)

theorem finitelyMany (R : Type*) [CommRing R] [IsArtinianRing R] :
    {I : Ideal R | I.IsMaximal}.Finite := by
  classical
  by_contra inf
  let s := {I : Ideal R | I.IsMaximal}
  let e : ℕ ↪ s := Set.Infinite.natEmbedding s inf
  let M := fun i => (e i).val
  have mx (i) : (M i).IsMaximal := (e i).property
  have inj : Function.Injective M := fun _ _ h => e.injective (Subtype.ext h)
  let c : ℕ →o (Ideal R)ᵒᵈ :=
    ⟨fun n => OrderDual.toDual ((Finset.range n).inf M),
     fun i j h => by
       change (Finset.range j).inf M ≤ (Finset.range i).inf M
       exact Finset.le_inf fun _ hi => Finset.inf_le (Finset.range_mono h hi)⟩
  obtain ⟨k,hk⟩ := IsArtinian.monotone_stabilizes c
  have eq : (Finset.range k).inf M = (Finset.range (k+1)).inf M :=
    congrArg OrderDual.ofDual (hk (k+1) (by omega))
  have inter : (Finset.range k).inf M ≤ M k :=
    eq ▸ Finset.inf_le (Finset.mem_range.mpr (by omega))
  have pair : ((Finset.range k : Finset ℕ) : Set ℕ).Pairwise
      (fun i j => IsCoprime (M i) (M j)) := by
    intro i _ j _ hij
    exact comaximal (mx i) (mx j) (inj.ne hij)
  have incl : (Finset.range k).prod M ≤ M k := by
    rw [Ideal.prod_eq_iInf_of_pairwise_isCoprime pair, ← Finset.inf_eq_iInf]
    exact inter
  obtain ⟨i,hi,h⟩ := ((primes _).mpr (mx k)).prod_le.mp incl
  exact (Finset.mem_range.mp hi).ne (inj ((mx i).eq_of_le (mx k).ne_top h))

end

theorem nilpotent (R : Type*) [CommRing R] [IsArtinianRing R] :
    ∃ n : ℕ, 0 < n ∧ Ring.jacobson R ^ n = ⊥ := by
  let J := Ring.jacobson R
  obtain ⟨s,hs,eq⟩ := stable J
  let K := J ^ s
  have kk : K * K = K := by
    change J ^ s * J ^ s = J ^ s
    rw [← pow_add]
    exact eq _ (by omega)
  refine ⟨s,hs,?_⟩
  change K = ⊥
  by_contra hn
  let F : Set (Ideal R) := {I | I * K ≠ ⊥}
  have hK : K ∈ F := by change K * K ≠ ⊥; rwa [kk]
  obtain ⟨I,hI,minimal⟩ := IsArtinian.set_has_minimal F ⟨K,hK⟩
  change I * K ≠ ⊥ at hI
  have ex : ∃ a ∈ I, ∃ b ∈ K, a * b ≠ 0 := by
    by_contra! h
    exact hI (le_bot_iff.mp (Ideal.mul_le.mpr h))
  obtain ⟨a,ha,b,hb,ab⟩ := ex
  let A := Ideal.span {a}
  have aA : a ∈ A := Ideal.subset_span rfl
  have mem : A ∈ F := by
    intro h
    have m := Ideal.mul_mem_mul aA hb
    rw [h] at m
    exact ab m
  have principal : A = I :=
    ((Ideal.span_singleton_le_iff_mem I).mpr ha).eq_or_lt.resolve_right (minimal A mem)
  have again : A * K ∈ F := by
    change A * K * K ≠ ⊥
    rw [mul_assoc, kk]
    exact mem
  have fixed : A * K = A := by
    have le : A * K ≤ A := Ideal.mul_le_left
    exact le.eq_or_lt.resolve_right (by rw [principal] at again ⊢; exact minimal _ again)
  have ma : a ∈ A * K := by rwa [fixed]
  obtain ⟨l,hl,e⟩ := Ideal.mem_span_singleton_mul.mp ma
  have lj : l ∈ Ring.jacobson R := Ideal.pow_le_self hs.ne' hl
  rw [(radicals R).1] at lj
  obtain ⟨m,hm⟩ := mem_nilradical.mp lj
  have loop (n : ℕ) : a * l ^ n = a := by
    induction n with
    | zero => simp
    | succ n ih => rw [pow_succ, ← mul_assoc, ih, e]
  have zero := loop m
  rw [hm, mul_zero] at zero
  exact ab (by rw [← zero, zero_mul])

theorem maximalPowers (s : Finset (Ideal R)) (hs : ∀ M, M ∈ s ↔ M.IsMaximal)
    (n : ℕ) (h : Ring.jacobson R ^ n = ⊥) : ∏ M ∈ s, M ^ n = ⊥ := by
  have pair : (s : Set (Ideal R)).Pairwise (fun i j => IsCoprime i j) := by
    intro i hi j hj ne
    exact comaximal ((hs i).mp hi) ((hs j).mp hj) ne
  have eq : ∏ M ∈ s, M = Ring.jacobson R := by
    rw [Ring.jacobson_eq_sInf_isMaximal, sInf_eq_iInf]
    rw [Ideal.prod_eq_iInf_of_pairwise_isCoprime (J := fun I => I) pair]
    simp_rw [hs]
    rfl
  rw [Finset.prod_pow, eq, h]

theorem repeated :
    IsArtinianRing (ZMod 4) ∧
    ∃ M : Ideal (ZMod 4), M = Ideal.span {(2 : ZMod 4)} ∧
      M.IsPrime ∧ M * M = ⊥ ∧ M ⊓ M = M ∧ M ⊓ M ≠ ⊥ := by
  let M := Ideal.span {(2 : ZMod 4)}
  have test (x : ZMod 4) : x ∈ M ↔ ∃ z, x = 2 * z := Ideal.mem_span_singleton
  have hp : M.IsPrime := by
    constructor
    · intro h
      have m : (1 : ZMod 4) ∈ M := h.symm ▸ Submodule.mem_top
      exact (by decide : ¬ ∃ z : ZMod 4, 1 = 2 * z) ((test _).mp m)
    · intro x y he
      simp only [test] at he ⊢
      exact (by decide : ∀ x y : ZMod 4, (∃ z, x*y = 2*z) →
        (∃ z, x = 2*z) ∨ ∃ z, y = 2*z) x y he
  refine ⟨isArtinian_of_finite, M, rfl, hp, ?_, inf_idem M, ?_⟩
  · rw [show M = Ideal.span {(2 : ZMod 4)} from rfl, Ideal.span_singleton_mul_span_singleton,
        Ideal.span_singleton_eq_bot]
    decide
  · rw [inf_idem]
    exact mt Ideal.span_singleton_eq_bot.mp (by decide : (2 : ZMod 4) ≠ 0)
end Arche.ArtinianTests
