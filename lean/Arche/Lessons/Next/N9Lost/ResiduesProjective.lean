import Arche.Lessons.First.W2Sequences.Coprime
import Arche.Lessons.Next.N9Lost.Injective

/-!
# Which cyclic groups are projective over the integers modulo n?

Certificate for `mod.lost.residues-projective.proof`.  A `ℤ/n`-module is an abelian group that `n` kills,
and its linear maps are the homomorphisms, so the maps below are constructed as homomorphisms.
-/

set_option autoImplicit false

noncomputable section

namespace Arche.Lessons.Next.N9Lost.ResiduesProjective

open Injective

universe w w'

/-- Step 1. If `m` and `n / m` are coprime, the sequence `ℤ/(n/m) → ℤ/n → ℤ/m` splits, and `ℤ/m` is a
summand of `ℤ/n`. -/
theorem retract {n m : ℕ} (hn : 1 ≤ n) (h : m ∣ n) (hc : m.Coprime (n / m)) :
    ∃ (σ : ZMod m →+ ZMod n) (γ : ZMod n →+ ZMod m), ∀ x, γ (σ x) = x := by
  obtain ⟨l, rfl⟩ := exists_eq_mul_left_of_dvd h
  have hm : 1 ≤ m := Nat.pos_of_ne_zero (by rintro rfl; simp at hn)
  have hl : 1 ≤ l := Nat.pos_of_ne_zero (by rintro rfl; simp at hn)
  rw [Nat.mul_div_cancel _ hm] at hc
  obtain ⟨s, hs⟩ := (First.W2Sequences.Coprime.coprime l m hl hm).2.2.2 hc.symm
  exact ⟨s.toAddMonoidHom, (First.W2Sequences.Coprime.g l m).toAddMonoidHom,
    fun x => LinearMap.congr_fun hs x⟩

/-- Step 1. Part (a) holds. -/
theorem cyclic {n m : ℕ} (hn : 1 ≤ n) (h : m ∣ n) [Module (ZMod n) (ZMod m)] :
    IsProjective.{0, 0, w} (ZMod n) (ZMod m) ↔ m.Coprime (n / m) := by
  constructor
  · intro hP
    have hP : IsProjective.{0, 0, 0} (ZMod n) (ZMod m) :=
      (isProjective_iff.{0, 0, 0} _ _).2 ((isProjective_iff.{0, 0, w} _ _).1 hP)
    obtain ⟨l, rfl⟩ := exists_eq_mul_left_of_dvd h
    have hm : 1 ≤ m := Nat.pos_of_ne_zero (by rintro rfl; simp at hn)
    have hl : 1 ≤ l := Nat.pos_of_ne_zero (by rintro rfl; simp at hn)
    rw [Nat.mul_div_cancel _ hm]
    obtain ⟨-, ⟨-, -, onto⟩, splits⟩ := First.W2Sequences.Coprime.coprime l m hl hm
    -- a projective module splits the sequence
    obtain ⟨t, ht⟩ := hP _ _
      ((First.W2Sequences.Coprime.g l m).toAddMonoidHom.toZModLinearMap (l * m)) onto LinearMap.id
    exact Nat.Coprime.symm (splits.1 ⟨t.toAddMonoidHom.toIntLinearMap,
      LinearMap.ext fun x => LinearMap.congr_fun ht x⟩)
  · intro hc
    obtain ⟨σ, γ, hσ⟩ := retract hn h hc
    exact of_summand (σ.toZModLinearMap n) (γ.toZModLinearMap n) hσ

section NoSquare
variable {n : ℕ} {M : Type w} [AddCommGroup M]

variable (M) in
/-- The elements `x` with `p x = 0`. -/
def part (p : ℕ) : AddSubgroup M := (zsmulAddGroupHom (p : ℤ) : M →+ M).ker

theorem mem_part {p : ℕ} {x : M} : x ∈ part M p ↔ (p : ℤ) • x = 0 := Iff.rfl

theorem kill {p : ℕ} {x : M} (hx : x ∈ part M p) {k : ℤ} (h : (p : ℤ) ∣ k) : k • x = 0 := by
  obtain ⟨d, rfl⟩ := h
  rw [mul_comm, mul_smul, mem_part.1 hx, smul_zero]

/-- `q_p = n / p`, as the product of the other prime factors. -/
def q (n p : ℕ) : ℤ := ∏ j ∈ n.primeFactors \ {p}, (j : ℤ)

/-- Step 2. If `n` is a product of different primes, each module is the direct sum of the parts that
these primes kill. -/
theorem parts (hs : Squarefree n) (h1 : n ≠ 1) (hM : ∀ x : M, n • x = 0) :
    Function.Bijective fun x : (∀ p : n.primeFactors, part M p) => ∑ p, (x p : M) := by
  have hn0 : n ≠ 0 := hs.ne_zero
  have hprod (p : ℕ) (hp : p ∈ n.primeFactors) : (p : ℤ) * q n p = n := by
    rw [q, ← Finset.erase_eq, Finset.mul_prod_erase _ (fun j : ℕ => (j : ℤ)) hp, ← Nat.cast_prod,
      Nat.prod_primeFactors_of_squarefree hs]
  -- the numbers `q_p` have no common factor
  obtain ⟨c, hc⟩ : ∃ c : ℕ → ℤ, ∑ p ∈ n.primeFactors, c p * q n p = 1 := by
    refine (exists_sum_eq_one_iff_pairwise_coprime (s := fun j : ℕ => (j : ℤ))
      (Nat.nonempty_primeFactors.2 (by omega))).2 ?_
    rintro ⟨a, ha⟩ ⟨b, hb⟩ hab
    exact Nat.isCoprime_iff_coprime.2 ((Nat.coprime_primes (Nat.prime_of_mem_primeFactors ha)
      (Nat.prime_of_mem_primeFactors hb)).2 fun e => hab (Subtype.ext e))
  have other {i j : ℕ} (hi : i ∈ n.primeFactors) (hij : i ≠ j) : (i : ℤ) ∣ q n j :=
    Finset.dvd_prod_of_mem _ (by simp [hi, hij] : i ∈ n.primeFactors \ {j})
  constructor
  · let S : (∀ p : n.primeFactors, part M p) →+ M :=
      { toFun := fun x => ∑ p, (x p : M)
        map_zero' := by simp
        map_add' := fun x y => by simp [Finset.sum_add_distrib] }
    refine (injective_iff_map_eq_zero S).2 fun x hx => funext fun j => Subtype.ext ?_
    change (x j : M) = 0
    -- multiply by `c_j q_j`
    have h := congrArg (fun y => (c j * q n j) • y) (show ∑ p, (x p : M) = 0 from hx)
    simp only [smul_zero, Finset.smul_sum] at h
    rw [Finset.sum_eq_single j (fun i _ hij => kill (x i).2
      ((other i.2 fun e => hij (Subtype.ext e)).mul_left _)) (by simp)] at h
    -- `c_j q_j` is `1` modulo `p_j`
    have one : (j.1 : ℤ) ∣ 1 - c j * q n j := by
      rw [← hc, ← Finset.add_sum_erase _ _ j.2, add_sub_cancel_left]
      exact Finset.dvd_sum fun i hi => (other j.2 (Finset.ne_of_mem_erase hi).symm).mul_left _
    have := kill (x j).2 one
    rwa [sub_smul, one_smul, h, sub_zero] at this
  · intro x
    have mem (p : n.primeFactors) : (c p * q n p) • x ∈ part M p := by
      rw [mem_part, smul_smul, mul_left_comm, hprod p p.2, mul_smul, natCast_zsmul, hM, smul_zero]
    refine ⟨fun p => ⟨_, mem p⟩, ?_⟩
    change ∑ p : n.primeFactors, (c p * q n p) • x = x
    rw [← Finset.sum_smul, Finset.sum_coe_sort n.primeFactors fun p => c p * q n p, hc, one_smul]

/-- Step 2. The part that `p` kills is a sum of copies of `ℤ/p`, which is a summand of `ℤ/n`.  So it is a
summand of a sum of copies of `ℤ/n`. -/
theorem part_summand (hs : ∀ p : ℕ, p.Prime → ¬ p ^ 2 ∣ n) (hn : 1 ≤ n) (p : ℕ)
    (hp : p ∈ n.primeFactors) : ∃ (ι : Type w) (a : part M p →+ (ι →₀ ZMod n))
      (b : (ι →₀ ZMod n) →+ part M p), ∀ x, b (a x) = x := by
  have pp := Nat.prime_of_mem_primeFactors hp
  have hd := Nat.dvd_of_mem_primeFactors hp
  have : Fact p.Prime := ⟨pp⟩
  have cop : p.Coprime (n / p) := (Nat.Prime.coprime_iff_not_dvd pp).2 fun h => hs p pp <| by
    rw [pow_two]
    exact (Nat.dvd_div_iff_mul_dvd hd).1 h
  obtain ⟨σ, γ, hσ⟩ := retract hn hd cop
  let _ : Module (ZMod p) (part M p) := AddCommGroup.zmodModule fun x =>
    Subtype.ext (by simpa using mem_part.1 x.2)
  let B := Module.Basis.ofVectorSpace (ZMod p) (part M p)
  let β := B.repr.toAddEquiv
  refine ⟨_, (Finsupp.mapRange.addMonoidHom σ).comp β.toAddMonoidHom,
    β.symm.toAddMonoidHom.comp (Finsupp.mapRange.addMonoidHom γ), fun x => ?_⟩
  have : Finsupp.mapRange.addMonoidHom γ (Finsupp.mapRange.addMonoidHom σ (β x)) = β x :=
    Finsupp.ext fun i => hσ _
  exact (congrArg β.symm this).trans (β.symm_apply_apply x)

/-- Step 2. If no square of a prime divides `n`, every module is projective. -/
theorem all_projective (hn : 1 ≤ n) (hs : ∀ p : ℕ, p.Prime → ¬ p ^ 2 ∣ n) [Module (ZMod n) M] :
    IsProjective.{0, w, w'} (ZMod n) M := by
  have hM (x : M) : n • x = 0 := by
    rw [← Nat.cast_smul_eq_nsmul (ZMod n), ZMod.natCast_self, zero_smul]
  by_cases h1 : n = 1
  · -- the module is `0`
    subst h1
    have zero (x : M) : x = 0 := by simpa using hM x
    exact of_summand (F := ZMod 1) 0 0 fun x => (zero _).trans (zero x).symm
  · have sq : Squarefree n := Nat.squarefree_iff_prime_squarefree.2 fun p hp h =>
      hs p hp (by rwa [pow_two])
    have bij := parts sq h1 hM
    choose ι a b hab using fun p : n.primeFactors => part_summand (M := M) hs hn p p.2
    let S : (∀ p : n.primeFactors, part M p) →+ M :=
      { toFun := fun x => ∑ p, (x p : M)
        map_zero' := by simp
        map_add' := fun x y => by simp [Finset.sum_add_distrib] }
    let T := AddEquiv.ofBijective S bij
    -- `M` is a summand of the free module `F`
    let into : M →+ (∀ p : n.primeFactors, ι p →₀ ZMod n) :=
      { toFun := fun x p => a p (T.symm x p)
        map_zero' := by funext p; simp
        map_add' := fun x y => by funext p; simp }
    let out : (∀ p : n.primeFactors, ι p →₀ ZMod n) →+ M :=
      T.toAddMonoidHom.comp
        { toFun := fun z p => b p (z p)
          map_zero' := by funext p; simp
          map_add' := fun x y => by funext p; simp }
    refine of_summand (into.toZModLinearMap n) (out.toZModLinearMap n) fun x => ?_
    change T (fun p => b p (a p (T.symm x p))) = x
    simp only [hab]
    exact T.apply_symm_apply x

end NoSquare

/-- `mod.lost.residues-projective.proof`.  A `ℤ/n`-module is an abelian group in which `n` kills every
element, and its linear maps are the homomorphisms.  (a) For a divisor `m` of `n` the module `ℤ/m` is
projective if and only if `m` and `n / m` are coprime.  (b) Every `ℤ/n`-module is projective if and only
if no square of a prime divides `n`. -/
theorem residues_projective (n : ℕ) (hn : 1 ≤ n) :
    ((∀ (A : Type w) [AddCommGroup A], Nonempty (Module (ZMod n) A) ↔ ∀ x : A, n • x = 0) ∧
      ∀ (A : Type w) (B : Type w') [AddCommGroup A] [AddCommGroup B] [Module (ZMod n) A]
        [Module (ZMod n) B] (f : A →+ B), ∃ g : A →ₗ[ZMod n] B, ∀ x, g x = f x) ∧
    (∀ m : ℕ, 1 ≤ m → m ∣ n → Nonempty (Module (ZMod n) (ZMod m)) ∧
      ∀ [Module (ZMod n) (ZMod m)],
        IsProjective.{0, 0, w} (ZMod n) (ZMod m) ↔ m.Coprime (n / m)) ∧
    ((∀ (M : Type w) [AddCommGroup M] [Module (ZMod n) M], IsProjective.{0, w, max w w'} (ZMod n) M) ↔
      ∀ p : ℕ, p.Prime → ¬ p ^ 2 ∣ n) := by
  refine ⟨⟨fun A _ => ⟨fun ⟨_⟩ x => ?_, fun h => ⟨AddCommGroup.zmodModule h⟩⟩,
    fun A B _ _ _ _ f => ⟨f.toZModLinearMap n, fun _ => rfl⟩⟩,
    fun m _ h => ⟨⟨(ZMod.castHom h (ZMod m)).toModule⟩, cyclic hn h⟩, ?_, fun hs M _ _ =>
      all_projective hn hs⟩
  · rw [← Nat.cast_smul_eq_nsmul (ZMod n), ZMod.natCast_self, zero_smul]
  · -- Step 3. A square factor
    intro all p hp hsq
    have hd : p ∣ n := (Dvd.intro_left (p ^ 1) (by ring)).trans hsq
    let _ : Module (ZMod n) (ZMod p) := (ZMod.castHom hd (ZMod p)).toModule
    have hU : Module.Projective (ZMod n) (ULift.{w} (ZMod p)) :=
      (isProjective_iff.{0, w, w'} _ _).1 (all (ULift.{w} (ZMod p)))
    have cop := (cyclic.{0} hn hd).1
      ((isProjective_iff.{0, 0, 0} _ _).2 (Module.Projective.of_equiv ULift.moduleEquiv))
    exact (Nat.Prime.coprime_iff_not_dvd hp).1 cop
      ((Nat.dvd_div_iff_mul_dvd hd).2 (by rwa [← pow_two]))

end Arche.Lessons.Next.N9Lost.ResiduesProjective
