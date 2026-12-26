import Arche.Lessons.GroupProofs.ProductsCrt1.Shared
import Mathlib.Data.ZMod.QuotientGroup
import Mathlib.RingTheory.Coprime.Lemmas

set_option autoImplicit false

namespace Arche.Lessons.GroupProofs.ProductsCrt1.PrimePowersInside

open Shared

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

omit [DecidableEq ι] in
/-- `⟨n / d i⟩` has `d i` elements. -/
theorem card_part (d : ι → ℕ) (pos : ∀ i, 0 < d i) (i : ι) :
    Nat.card (AddSubgroup.zmultiples (((∏ j, d j) / d i : ℕ) : ZMod (∏ j, d j))) = d i := by
  have n0 : ∏ j, d j ≠ 0 := (Finset.prod_pos fun j _ => pos j).ne'
  have hd : d i ∣ ∏ j, d j := Finset.dvd_prod_of_mem d (Finset.mem_univ i)
  rw [Nat.card_zmultiples, ZMod.addOrderOf_coe _ n0, Nat.gcd_eq_right (Nat.div_dvd_of_dvd hd),
    Nat.div_div_self hd n0]

/-- The splitting theorem for the generator `1` of `ℤ/n`: the addition map on the product of the
subgroups `⟨n / d i⟩` is bijective. It is onto because the numbers `n / d i` have an integer
combination equal to `1`, and both sides have `n` elements. -/
theorem addition_bijective [Nonempty ι] (d : ι → ℕ) (pos : ∀ i, 0 < d i)
    (co : Pairwise fun i j => (d i).Coprime (d j)) :
    Function.Bijective fun x : (i : ι) →
        AddSubgroup.zmultiples (((∏ j, d j) / d i : ℕ) : ZMod (∏ j, d j)) =>
      ∑ i, (x i : ZMod (∏ j, d j)) := by
  have : NeZero (∏ j, d j) := ⟨(Finset.prod_pos fun j _ => pos j).ne'⟩
  have onto : Function.Surjective fun x : (i : ι) →
        AddSubgroup.zmultiples (((∏ j, d j) / d i : ℕ) : ZMod (∏ j, d j)) =>
      ∑ i, (x i : ZMod (∏ j, d j)) := by
    intro z
    obtain ⟨k, rfl⟩ := ZMod.intCast_surjective z
    obtain ⟨μ, hμ⟩ := (exists_sum_eq_one_iff_pairwise_coprime' (s := fun i => (d i : ℤ))).mpr
      fun i j ne => (co ne).isCoprime
    refine ⟨fun i => ⟨(k * μ i) • (((∏ j, d j) / d i : ℕ) : ZMod (∏ j, d j)), k * μ i, rfl⟩, ?_⟩
    have e (i : ι) : (((∏ j, d j) / d i : ℕ) : ℤ) = ∏ j ∈ {i}ᶜ, (d j : ℤ) := by
      rw [div_eq_prod_erase d pos, Nat.cast_prod, Finset.compl_singleton]
    have h : ∑ i, (k * μ i) * (((∏ j, d j) / d i : ℕ) : ℤ) = k := by
      simp_rw [e, mul_assoc]
      rw [← Finset.mul_sum, hμ, mul_one]
    change ∑ i, (k * μ i) • (((∏ j, d j) / d i : ℕ) : ZMod (∏ j, d j)) = (k : ZMod (∏ j, d j))
    conv_rhs => rw [← h]
    rw [Int.cast_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [zsmul_eq_mul, Int.cast_mul (k * μ i), Int.cast_natCast]
  refine (Nat.bijective_iff_surjective_and_card _).mpr ⟨onto, ?_⟩
  rw [Nat.card_pi, Nat.card_zmod]
  exact Finset.prod_congr rfl fun i _ => card_part d pos i

/-- Reduction modulo `d i`, as a homomorphism on `ℤ/n`. -/
def reduce (d : ι → ℕ) (i : ι) : ZMod (∏ j, d j) →+ ZMod (d i) :=
  (ZMod.castHom (Finset.dvd_prod_of_mem d (Finset.mem_univ i)) (ZMod (d i))).toAddMonoidHom

omit [DecidableEq ι] in
theorem reduce_coe (d : ι → ℕ) (i : ι) (x : ℤ) :
    reduce d i (x : ZMod (∏ j, d j)) = (x : ZMod (d i)) :=
  map_intCast (ZMod.castHom (Finset.dvd_prod_of_mem d (Finset.mem_univ i)) (ZMod (d i))) x

omit [DecidableEq ι] in
theorem reduce_multiple (d : ι → ℕ) (i j : ι) (k : ℤ) :
    reduce d i (k • (((∏ l, d l) / d j : ℕ) : ZMod (∏ l, d l))) =
      ((k * ((∏ l, d l) / d j : ℕ) : ℤ) : ZMod (d i)) := by
  rw [← reduce_coe, zsmul_eq_mul, Int.cast_mul, Int.cast_natCast]

/-- The restriction `β i` of the reduction modulo `d i` to `⟨n / d i⟩` is bijective: it is injective
by Euclid's lemma, and both sides have `d i` elements. -/
theorem beta_bijective (d : ι → ℕ) (pos : ∀ i, 0 < d i)
    (co : Pairwise fun i j => (d i).Coprime (d j)) (i : ι) :
    Function.Bijective ((reduce d i).comp
      (AddSubgroup.zmultiples (((∏ j, d j) / d i : ℕ) : ZMod (∏ j, d j))).subtype) := by
  have : NeZero (d i) := ⟨(pos i).ne'⟩
  refine (Nat.bijective_iff_injective_and_card _).mpr ⟨?_, ?_⟩
  · rw [injective_iff_map_eq_zero]
    rintro ⟨_, k, rfl⟩ hx
    apply Subtype.ext
    change reduce d i (k • (((∏ j, d j) / d i : ℕ) : ZMod (∏ j, d j))) = 0 at hx
    rw [reduce_multiple, ZMod.intCast_zmod_eq_zero_iff_dvd] at hx
    have dk : (d i : ℤ) ∣ k := (coprime_div d pos co i).symm.isCoprime.dvd_of_dvd_mul_right hx
    change k • (((∏ j, d j) / d i : ℕ) : ZMod (∏ j, d j)) = 0
    rw [zsmul_eq_mul, ← Int.cast_natCast (R := ZMod _), ← Int.cast_mul,
      ZMod.intCast_zmod_eq_zero_iff_dvd]
    have hd : d i ∣ ∏ j, d j := Finset.dvd_prod_of_mem d (Finset.mem_univ i)
    have hn : ((∏ j, d j : ℕ) : ℤ) = d i * ((∏ j, d j) / d i : ℕ) := by
      rw [← Nat.cast_mul, Nat.mul_div_cancel' hd]
    rw [hn]
    exact mul_dvd_mul_right dk _
  · rw [card_part d pos i, Nat.card_zmod]

/-- For `x = ∑ x j` with `x j ∈ ⟨n / d j⟩`, the reduction of `x` modulo `d i` is that of `x i`. -/
theorem reduce_sum (d : ι → ℕ) (pos : ∀ i, 0 < d i)
    (x : (i : ι) → AddSubgroup.zmultiples (((∏ j, d j) / d i : ℕ) : ZMod (∏ j, d j))) (i : ι) :
    reduce d i (∑ j, (x j : ZMod (∏ j, d j))) = reduce d i (x i) := by
  rw [map_sum]
  refine Finset.sum_eq_single i (fun j _ ne => ?_) (fun h => absurd (Finset.mem_univ i) h)
  obtain ⟨_, k, rfl⟩ := x j
  change reduce d i (k • (((∏ l, d l) / d j : ℕ) : ZMod (∏ l, d l))) = 0
  rw [reduce_multiple, ZMod.intCast_zmod_eq_zero_iff_dvd]
  exact dvd_mul_of_dvd_right (Int.natCast_dvd_natCast.mpr (dvd_div_of_ne d pos ne.symm)) _

/-- Certifies `grp.products.crt-prime-powers.proof-split-inside`: for `n ≥ 2` with prime
factorisation `n = ∏ p i ^ a i`, reduction gives an isomorphism of `ℤ/n` with the product of the
`ℤ/(p i ^ a i)`, under which the factors correspond to the subgroups generated by `n / p i ^ a i`,
and `ℤ/n` is the internal direct sum of these. -/
theorem prime_powers_split_inside (n r : ℕ) (hn : 2 ≤ n) (p a : Fin r → ℕ)
    (hp : ∀ i, (p i).Prime) (inj : Function.Injective p) (_ha : ∀ i, 1 ≤ a i)
    (h : n = ∏ i, p i ^ a i) : SplitsAlong n fun i => p i ^ a i := by
  subst h
  have : Nonempty (Fin r) := by
    rcases Nat.eq_zero_or_pos r with rfl | h
    · simp at hn
    · exact ⟨⟨0, h⟩⟩
  have co := pairwise_coprime_prime_powers (a := a) hp inj
  have pos (i : Fin r) : 0 < p i ^ a i := Nat.pow_pos (hp i).pos
  generalize hd : (fun i => p i ^ a i) = d at *
  have hdi (i : Fin r) : p i ^ a i = d i := congrFun hd i
  simp only [hdi] at co pos ⊢
  have add := addition_bijective d pos co
  -- the reduction map, factored as `(β₁ × ⋯ × β_r) ∘ μ⁻¹`
  let ρ : ZMod (∏ j, d j) →+ ((i : Fin r) → ZMod (d i)) := AddMonoidHom.mk' (fun x i => reduce d i x)
    fun x y => funext fun i => map_add (reduce d i) x y
  have factored : (ρ ∘ fun x : (i : Fin r) →
        AddSubgroup.zmultiples (((∏ j, d j) / d i : ℕ) : ZMod (∏ j, d j)) =>
      ∑ i, (x i : ZMod (∏ j, d j))) = Pi.map fun i => (reduce d i).comp
      (AddSubgroup.zmultiples (((∏ j, d j) / d i : ℕ) : ZMod (∏ j, d j))).subtype := by
    funext x i
    exact reduce_sum d pos x i
  have bij : Function.Bijective ρ := by
    rw [← Function.Bijective.of_comp_iff ρ add, factored]
    exact Function.Bijective.piMap fun i => beta_bijective d pos co i
  refine ⟨⟨AddEquiv.ofBijective ρ bij, fun x => funext fun i => reduce_coe d i x, fun i => ?_⟩,
    (isInternal_iff_bijective_sum _).mpr add⟩
  -- the image of `⟨n / d i⟩` is the `i`-th coordinate copy
  have image (x : AddSubgroup.zmultiples (((∏ j, d j) / d i : ℕ) : ZMod (∏ j, d j))) :
      ρ x = Pi.single i (reduce d i x) := by
    funext j
    have h := reduce_sum d pos (Pi.single i x) j
    have s : ∑ k, ((Pi.single i x : (i : Fin r) →
        AddSubgroup.zmultiples (((∏ j, d j) / d i : ℕ) : ZMod (∏ j, d j))) k :
          ZMod (∏ j, d j)) = x := by
      rw [Finset.sum_eq_single i (fun k _ ne => by rw [Pi.single_eq_of_ne ne]; rfl)
        (fun h => absurd (Finset.mem_univ i) h), Pi.single_eq_same]
    rw [s] at h
    change reduce d j x = _
    by_cases hj : j = i
    · subst hj; rw [Pi.single_eq_same]
    · rw [h, Pi.single_eq_of_ne hj, Pi.single_eq_of_ne hj]
      exact map_zero (reduce d j)
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact ⟨reduce d i x, (image ⟨x, hx⟩).symm⟩
  · rintro ⟨z, rfl⟩
    obtain ⟨x, hx⟩ := (beta_bijective d pos co i).surjective z
    refine ⟨x, x.2, (image x).trans ?_⟩
    exact congrArg (AddMonoidHom.single (fun j => ZMod (d j)) i) hx

end Arche.Lessons.GroupProofs.ProductsCrt1.PrimePowersInside
