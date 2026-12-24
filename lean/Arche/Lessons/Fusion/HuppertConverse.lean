import Arche.Lessons.Fusion.Supersolvable
import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.LinearAlgebra.Eigenspace.Minpoly
import Mathlib.GroupTheory.Complement

/-!
# Huppert's theorem on groups whose maximal subgroups have prime index
-/

namespace Arche.Lessons.Fusion.HuppertConverse

open Subgroup Supersolvable Nilpotent.Fitting
open scoped commutatorElement

variable {G : Type*} [Group G]

instance : (fittingSubgroup G).Normal :=
  have := fittingSubgroup_characteristic (G := G)
  inferInstance

section Exercise14

/-- A Sylow subgroup for the largest prime divisor is normal, if all maximal subgroups have prime
index. -/
theorem sylow_normal [Finite G] (h : ∀ M : Subgroup G, IsCoatom M → M.index.Prime) {p : ℕ}
    [hp : Fact p.Prime] (hmax : ∀ q : ℕ, q.Prime → q ∣ Nat.card G → q ≤ p) (P : Sylow p G) :
    (P : Subgroup G).Normal := by
  by_contra hn
  have hne : normalizer ((P : Subgroup G) : Set G) ≠ ⊤ := fun e => hn (normalizer_eq_top_iff.1 e)
  obtain ⟨M, hM, hle⟩ := (IsCoatomic.eq_top_or_exists_le_coatom _).resolve_left hne
  have hPM : (P : Subgroup G) ≤ M := le_normalizer.trans hle
  have e1 : (normalizer ((P : Subgroup G) : Set G)).index ≡ 1 [MOD p] := by
    have h1 := card_sylow_modEq_one p G
    rwa [P.card_eq_index_normalizer] at h1
  let Q : Sylow p M := P.subtype hPM
  have e2 : (normalizer ((P : Subgroup G) : Set G)).relIndex M ≡ 1 [MOD p] := by
    have h1 := card_sylow_modEq_one p M
    rw [Q.card_eq_index_normalizer] at h1
    have h2 : normalizer (Q : Set M) =
        (normalizer ((P : Subgroup G) : Set G)).subgroupOf M :=
      (subgroupOf_normalizer_eq hPM).symm
    rwa [h2] at h1
  have e3 := relIndex_mul_index hle
  have e4 : M.index ≡ 1 [MOD p] := by
    have := e2.mul_right M.index
    rw [e3, one_mul] at this
    exact this.symm.trans e1
  have hq := h M hM
  have h5 := hmax _ hq M.index_dvd_card
  have h6 := (Nat.modEq_iff_dvd' hq.one_lt.le).1 e4.symm
  have h7 := Nat.le_of_dvd (by have := hq.one_lt; omega) h6
  have := hp.out.one_lt
  omega

end Exercise14

/-- The facts on a counterexample of least order that are used: `G/K` is supersolvable for all
normal `K ≠ 1`, and `G` is not. -/
structure Least (G : Type*) [Group G] : Prop where
  maximal : ∀ M : Subgroup G, IsCoatom M → M.index.Prime
  quotient : ∀ (K : Subgroup G) [K.Normal], K ≠ ⊥ → IsSupersolvable (G ⧸ K)
  not : ¬ IsSupersolvable G

section Step1

variable [Finite G] (hG : Least G)
include hG

omit [Finite G] in
theorem Least.not_prime (K : Subgroup G) [K.Normal] : ¬ (Nat.card K).Prime := fun hK => by
  have := Fact.mk hK
  refine hG.not (of_cyclic_normal K (isCyclic_of_prime_card rfl) (hG.quotient K ?_))
  rintro rfl
  rw [card_bot] at hK
  exact Nat.not_prime_one hK

omit [Finite G] in
theorem Least.nontrivial : Nontrivial G := by
  by_contra h
  rw [not_nontrivial_iff_subsingleton] at h
  exact hG.not ⟨0, fun _ => ⊥, rfl, Subsingleton.elim _ _, fun i hi => absurd hi (by omega)⟩

/-- The group `G` is solvable. -/
theorem Least.solvable : Group.IsSolvable G := by
  have := hG.nontrivial
  have hc : 1 < Nat.card G := Finite.one_lt_card
  have hne : (Nat.card G).primeFactors.Nonempty := Nat.nonempty_primeFactors.2 hc
  let p := (Nat.card G).primeFactors.max' hne
  have hp : p ∈ (Nat.card G).primeFactors := Finset.max'_mem _ _
  have := Fact.mk (Nat.prime_of_mem_primeFactors hp)
  obtain ⟨P⟩ : Nonempty (Sylow p G) := inferInstance
  have hP := sylow_normal hG.maximal (p := p) (fun q hq hd =>
    Finset.le_max' _ _ (Nat.mem_primeFactors.2 ⟨hq, hd, by omega⟩)) P
  have hP0 : (P : Subgroup G) ≠ ⊥ := P.ne_bot_of_dvd_card (Nat.dvd_of_mem_primeFactors hp)
  have h1 := isSolvable (hG.quotient (P : Subgroup G) hP0)
  have : Group.IsNilpotent (P : Subgroup G) := P.isPGroup.isNilpotent
  exact Group.isSolvable_of_subgroup_quotient (P : Subgroup G)

/-- There is exactly one minimal normal subgroup `N`: each normal subgroup `K ≠ 1` contains it. -/
theorem Least.exists_minimal : ∃ N : Subgroup G, N.Normal ∧ N ≠ ⊥ ∧
    ∀ K : Subgroup G, K.Normal → K ≠ ⊥ → N ≤ K := by
  have := hG.nontrivial
  have hfin : {K : Subgroup G | K.Normal ∧ K ≠ ⊥}.Finite := Set.toFinite _
  obtain ⟨N, ⟨hN, hN0⟩, hmin⟩ := hfin.exists_minimal ⟨⊤, inferInstance, top_ne_bot⟩
  refine ⟨N, hN, hN0, fun K hK hK0 => ?_⟩
  by_contra hle
  have hbot : N ⊓ K = ⊥ := by
    by_contra hne
    exact hle ((hmin ⟨inferInstance, hne⟩ inf_le_left).trans inf_le_right)
  -- the image of `N` in `G/K` is a minimal normal subgroup, so it has prime order
  let π := QuotientGroup.mk' K
  have hNn : (N.map π).Normal := hN.map π (QuotientGroup.mk'_surjective K)
  have hinj : ∀ x ∈ N, π x = 1 → x = 1 := fun x hx h => by
    have : x ∈ N ⊓ K := ⟨hx, (QuotientGroup.eq_one_iff x).1 h⟩
    rw [hbot] at this
    exact mem_bot.1 this
  have hN' : N.map π ≠ ⊥ := fun h => hN0 ((eq_bot_iff_forall N).2 fun x hx =>
    hinj x hx (mem_bot.1 (h ▸ mem_map_of_mem π hx)))
  obtain ⟨A, hA, hAN, hAp⟩ := exists_prime_normal (hG.quotient K hK0) hN'
  have hA1 : (A.comap π ⊓ N).Normal := inferInstance
  have hA2 : A.comap π ⊓ N ≠ ⊥ := fun h => by
    refine hAp.one_lt.ne' (card_eq_one.2 ((eq_bot_iff_forall A).2 fun a ha => ?_))
    obtain ⟨x, hx, rfl⟩ := hAN ha
    have : x ∈ A.comap π ⊓ N := ⟨ha, hx⟩
    rw [h] at this
    rw [mem_bot.1 this, map_one]
  have hNA : N ≤ A.comap π := (hmin ⟨hA1, hA2⟩ inf_le_right).trans inf_le_left
  have hNA' : N.map π = A := le_antisymm (map_le_iff_le_comap.2 hNA) hAN
  refine hG.not_prime N ?_
  have hc : Nat.card N = Nat.card (N.map π) := by
    refine Nat.card_congr (Equiv.ofBijective (π.subgroupMap N)
      ⟨(injective_iff_map_eq_one _).2 fun x hx => ?_, π.subgroupMap_surjective N⟩)
    exact Subtype.ext (hinj x x.2 (congrArg Subtype.val hx))
  rwa [hc, hNA']

variable {N : Subgroup G} [hN : N.Normal] (hN0 : N ≠ ⊥)
  (hmin : ∀ K : Subgroup G, K.Normal → K ≠ ⊥ → N ≤ K)
include hN0 hmin

/-- The group `N` is abelian. -/
theorem Least.abelian : ∀ x ∈ N, ∀ y ∈ N, x * y = y * x := by
  have := hG.solvable
  have hlt : ⁅N, N⁆ < N := Group.IsSolvable.commutator_lt_of_ne_bot hN0
  have hbot : ⁅N, N⁆ = ⊥ := by
    by_contra h
    exact absurd (hmin _ inferInstance h) (not_le_of_gt hlt)
  intro x hx y hy
  have := commutator_mem_commutator hx hy
  rw [hbot] at this
  exact commutatorElement_eq_one_iff_mul_comm.1 (mem_bot.1 this)

/-- The group `N` is elementary abelian. -/
theorem Least.exponent : ∃ p : ℕ, p.Prime ∧ ∀ x ∈ N, x ^ p = 1 := by
  have hab := hG.abelian hN0 hmin
  have hc : Nat.card N ≠ 1 := fun h => hN0 (card_eq_one.1 h)
  obtain ⟨p, hp, hd⟩ := Nat.exists_prime_and_dvd hc
  have := Fact.mk hp
  let Ω : Subgroup G :=
    { carrier := {x | x ∈ N ∧ x ^ p = 1}
      one_mem' := ⟨one_mem _, one_pow _⟩
      mul_mem' := fun {x y} hx hy => ⟨mul_mem hx.1 hy.1, by
        rw [(show Commute x y from hab x hx.1 y hy.1).mul_pow, hx.2, hy.2, one_mul]⟩
      inv_mem' := fun {x} hx => ⟨inv_mem hx.1, by rw [inv_pow, hx.2, inv_one]⟩ }
  have hΩ : Ω.Normal := ⟨fun x hx g => ⟨hN.conj_mem x hx.1 g, by
    rw [conj_pow, hx.2, mul_one, mul_inv_cancel]⟩⟩
  obtain ⟨x, hx⟩ := exists_prime_orderOf_dvd_card' p hd
  have hΩ0 : Ω ≠ ⊥ := fun h => by
    have h1 : (x : G) ∈ Ω := ⟨x.2, by
      have := pow_orderOf_eq_one x
      rw [hx] at this
      exact congrArg Subtype.val this⟩
    rw [h] at h1
    have h2 : x = 1 := Subtype.ext (mem_bot.1 h1)
    rw [h2, orderOf_one] at hx
    exact hp.one_lt.ne hx
  exact ⟨p, hp, fun x hx => (hmin Ω hΩ hΩ0 hx).2⟩

/-- `N` is contained in `Φ(G)`: otherwise a maximal subgroup has the index `|N|`. -/
theorem Least.le_frattini : N ≤ frattini G := by
  have hab := hG.abelian hN0 hmin
  refine le_iInf₂ fun M hM => ?_
  by_contra hle
  have htop : N ⊔ M = ⊤ := by
    have : M < N ⊔ M := lt_of_le_of_ne le_sup_right fun h => hle (by rw [h]; exact le_sup_left)
    exact hM.2 _ this
  -- `N ⊓ M` is normalised by `M` and centralised by `N`
  have hnorm : (N ⊓ M).Normal := by
    refine normalizer_eq_top_iff.1 (top_le_iff.1 ?_)
    rw [← htop]
    refine sup_le (fun x hx => mem_normalizer_iff.2 fun y => ?_) fun x hx =>
      mem_normalizer_iff.2 fun y => ?_
    · have key (z : G) (hz : z ∈ N) : x * z * x⁻¹ = z := by
        rw [hab x hx z hz, mul_inv_cancel_right]
      constructor
      · intro hy
        rw [key y hy.1]; exact hy
      · intro hy
        have h1 : y ∈ N := by simpa [mul_assoc] using hN.conj_mem _ hy.1 x⁻¹
        change x * y * x⁻¹ ∈ _ at hy
        rwa [key y h1] at hy
    · constructor
      · exact fun hy => ⟨hN.conj_mem _ hy.1 x, mul_mem (mul_mem hx hy.2) (M.inv_mem hx)⟩
      · intro hy
        have h1 : x⁻¹ * (x * y * x⁻¹) * x ∈ M := mul_mem (mul_mem (M.inv_mem hx) hy.2) hx
        exact ⟨by simpa [mul_assoc] using hN.conj_mem _ hy.1 x⁻¹, by simpa [mul_assoc] using h1⟩
  have hbot : N ⊓ M = ⊥ := by
    by_contra h
    exact hle ((hmin _ hnorm h).trans inf_le_right)
  have hcomp : IsComplement' N M := isComplement'_of_disjoint_and_mul_eq_univ
    (disjoint_iff.2 hbot) (by rw [← normal_mul, htop]; rfl)
  refine hG.not_prime N ?_
  rw [← hcomp.index_eq_card]
  exact hG.maximal M hM

omit hG hN in
/-- The Fitting subgroup is a `p`-group. -/
theorem fitting_isPGroup {p : ℕ} (hp : p.Prime) (hNp : ∀ x ∈ N, x ^ p = 1) :
    IsPGroup p (fittingSubgroup G) := by
  have := Fact.mk hp
  refine IsPGroup.of_card (n := (Nat.card (fittingSubgroup G)).primeFactorsList.length)
    (Nat.eq_prime_pow_of_unique_prime_dvd Nat.card_pos.ne' fun {q} hq hd => ?_)
  by_contra hne
  have := Fact.mk hq
  have hnil := fittingSubgroup_isNilpotent (G := G)
  obtain ⟨Q⟩ : Nonempty (Sylow q (fittingSubgroup G)) := inferInstance
  have hQc : (Q : Subgroup (fittingSubgroup G)).Characteristic := Q.characteristic_of_normal
    inferInstance
  have hQ : ((Q : Subgroup (fittingSubgroup G)).map (fittingSubgroup G).subtype).Normal :=
    inferInstance
  have hQ0 : (Q : Subgroup (fittingSubgroup G)).map (fittingSubgroup G).subtype ≠ ⊥ := fun h =>
    Q.ne_bot_of_dvd_card hd ((map_eq_bot_iff_of_injective _ (subtype_injective _)).1 h)
  have hle := hmin _ hQ hQ0
  refine hN0 ((eq_bot_iff_forall N).2 fun x hx => ?_)
  obtain ⟨k, hk⟩ := (Q.isPGroup.map (fittingSubgroup G).subtype) ⟨x, hle hx⟩
  have hk' : x ^ q ^ k = 1 := congrArg Subtype.val hk
  have h1 := Nat.dvd_gcd (orderOf_dvd_of_pow_eq_one (hNp x hx)) (orderOf_dvd_of_pow_eq_one hk')
  rw [Nat.Coprime.pow_right k ((Nat.coprime_primes hp hq).2 (Ne.symm hne)), Nat.dvd_one,
    orderOf_eq_one_iff] at h1
  exact h1

end Step1

section Step2

/-- Step 2. In a solvable group `C_H(F̄) ≤ F̄`, for `H = G/Φ(G)` and `F̄ = F/Φ(G)`. Here
`act Φ(G) F` is the inverse image of `C_H(F̄)` in `G`. -/
theorem step2 [Finite G] (hs : Group.IsSolvable G) :
    act (frattini G) (fittingSubgroup G) ≤ fittingSubgroup G := by
  have hΦ : frattini G ≤ fittingSubgroup G :=
    le_fittingSubgroup _ inferInstance frattini_nilpotent
  set F := fittingSubgroup G with hF
  set C := act (frattini G) F with hC
  by_contra hCF
  -- a normal subgroup `K` with a chief factor `K/F` in `CF/F`
  have hfin : {K : Subgroup G | K.Normal ∧ F < K ∧ K ≤ C ⊔ F}.Finite := Set.toFinite _
  obtain ⟨K, ⟨hK, hFK, hKC⟩, hmin⟩ := hfin.exists_minimal
    ⟨C ⊔ F, inferInstance, lt_of_le_of_ne le_sup_right fun h => hCF (by rw [h]; exact le_sup_left),
      le_rfl⟩
  -- `K/F` is abelian
  have hKK : ⁅K, K⁆ ≤ F := by
    let π := QuotientGroup.mk' F
    have h0 : K.map π ≠ ⊥ := fun h => not_le_of_gt hFK (by
      have := (Subgroup.map_eq_bot_iff _).1 h
      rwa [QuotientGroup.ker_mk'] at this)
    have hlt : ⁅K.map π, K.map π⁆ < K.map π := Group.IsSolvable.commutator_lt_of_ne_bot h0
    rw [← map_commutator] at hlt
    by_contra hne
    have h1 : F < ⁅K, K⁆ ⊔ F := lt_of_le_of_ne le_sup_right fun h => hne (by
      conv_rhs => rw [h]
      exact le_sup_left)
    have h2 : ⁅K, K⁆ ⊔ F ≤ K := sup_le (commutator_le_left K K) hFK.le
    have h3 : K ≤ ⁅K, K⁆ ⊔ F := hmin ⟨inferInstance, h1, h2.trans hKC⟩ h2
    refine not_le_of_gt hlt ((map_mono h3).trans ?_)
    rw [Subgroup.map_sup, show F.map π = ⊥ from (Subgroup.map_eq_bot_iff _).2 (by rw [QuotientGroup.ker_mk']),
      sup_bot_eq]
  -- `K = (K ∩ C)F`
  have hKJ : K ≤ (K ⊓ C) ⊔ F := by
    intro k hk
    obtain ⟨c, hc, f, hf, rfl⟩ := mem_sup_of_normal_right.1 (hKC hk)
    refine mul_mem_sup ⟨?_, hc⟩ hf
    simpa using mul_mem hk (inv_mem (hFK.le hf))
  -- `K ∩ C` is nilpotent
  have hFC : ⁅F, C⁆ ≤ frattini G := by
    rw [commutator_comm]
    exact commutator_le.2 fun c hc f hf => mem_act.1 hc f hf
  have hΦC : frattini G ≤ C := fun x hx => mem_act.2 fun b hb => by
    have h1 : b * x⁻¹ * b⁻¹ ∈ frattini G :=
      (inferInstance : (frattini G).Normal).conj_mem _ (inv_mem hx) b
    simpa [mul_assoc] using mul_mem hx h1
  have hJ : Group.IsNilpotent (K ⊓ C : Subgroup G) := by
    refine nilpotent_modulo_frattini _ (le_inf (hΦ.trans hFK.le) hΦC) ?_
    refine isNilpotent_of_lowerCentralSeries_eq_bot (n := 2) ?_
    rw [lowerCentralSeries_succ, lowerCentralSeries_succ, lowerCentralSeries_zero,
      ← map_commutator, ← map_commutator, Subgroup.map_eq_bot_iff, QuotientGroup.ker_mk']
    refine (commutator_mono ?_ inf_le_right).trans hFC
    exact (commutator_mono inf_le_left inf_le_left).trans hKK
  have hJF : K ⊓ C ≤ F := le_fittingSubgroup _ inferInstance hJ
  exact not_le_of_gt hFK (hKJ.trans (sup_le hJF le_rfl))

end Step2

section Step3

variable [Finite G] (hG : Least G) {N : Subgroup G} [hN : N.Normal] (hN0 : N ≠ ⊥)
  (hmin : ∀ K : Subgroup G, K.Normal → K ≠ ⊥ → N ≤ K)

/-- The elements that act trivially on every factor of order `p` between `Φ(G)` and `F`. -/
def D (G : Type*) [Group G] (p : ℕ) : Subgroup G :=
  ⨅ (A : Subgroup G) (B : Subgroup G) (_ : A.Normal) (_ : B.Normal) (_ : frattini G ≤ A)
    (_ : A ≤ B) (_ : B ≤ fittingSubgroup G) (_ : A.relIndex B = p), act A B

omit [Finite G] in
theorem mem_D {p : ℕ} {g : G} : g ∈ D G p ↔ ∀ (A B : Subgroup G) (_ : A.Normal) (_ : B.Normal),
    frattini G ≤ A → A ≤ B → B ≤ fittingSubgroup G → A.relIndex B = p → g ∈ act A B := by
  simp only [D, mem_iInf]

omit [Finite G] in
theorem D_normal (p : ℕ) : (D G p).Normal := ⟨fun x hx g => mem_D.2 fun A B hA hB h1 h2 h3 h4 =>
  (inferInstance : (act A B).Normal).conj_mem x (mem_D.1 hx A B hA hB h1 h2 h3 h4) g⟩

omit [Finite G] in
/-- One step in the chain: if `h` moves the elements of `F` by elements of `B` and acts trivially
on `B/A`, and `B^p ≤ A`, then `h^p` moves them by elements of `A`. -/
theorem pow_mem_act {A B F : Subgroup G} [hA : A.Normal] [B.Normal] {p : ℕ}
    (hp : ∀ b ∈ B, b ^ p ∈ A) {h : G} (h1 : h ∈ act B F) (h2 : h ∈ act A B) :
    h ^ p ∈ act A F := by
  refine mem_act.2 fun f hf => ?_
  let c := h * f * h⁻¹ * f⁻¹
  have hc : c ∈ B := mem_act.1 h1 f hf
  have e1 : (h : G ⧸ A) * c * (h : G ⧸ A)⁻¹ * (c : G ⧸ A)⁻¹ = 1 :=
    (QuotientGroup.eq_one_iff _).2 (mem_act.1 h2 c hc)
  have e2 : (h : G ⧸ A) * f * (h : G ⧸ A)⁻¹ = c * f := by
    change _ = (h : G ⧸ A) * f * (h : G ⧸ A)⁻¹ * (f : G ⧸ A)⁻¹ * f
    rw [inv_mul_cancel_right]
  have e3 (n : ℕ) : (h : G ⧸ A) ^ n * f * ((h : G ⧸ A) ^ n)⁻¹ = (c : G ⧸ A) ^ n * f := by
    induction n with
    | zero => simp
    | succ n ih =>
      have hcomm : (h : G ⧸ A) * c * (h : G ⧸ A)⁻¹ = c := mul_inv_eq_one.1 e1
      calc (h : G ⧸ A) ^ (n + 1) * f * ((h : G ⧸ A) ^ (n + 1))⁻¹
          = h * ((h : G ⧸ A) ^ n * f * ((h : G ⧸ A) ^ n)⁻¹) * (h : G ⧸ A)⁻¹ := by
            rw [pow_succ']; group
        _ = (h * c * (h : G ⧸ A)⁻¹) ^ n * (h * f * (h : G ⧸ A)⁻¹) := by
            rw [ih, conj_pow]; group
        _ = (c : G ⧸ A) ^ (n + 1) * f := by rw [hcomm, e2, ← mul_assoc, ← pow_succ]
  have e4 : (c : G ⧸ A) ^ p = 1 := (QuotientGroup.eq_one_iff _).2 (hp c hc)
  refine (QuotientGroup.eq_one_iff _).1 ?_
  change (h : G ⧸ A) ^ p * f * ((h : G ⧸ A) ^ p)⁻¹ * (f : G ⧸ A)⁻¹ = 1
  rw [e3, e4, one_mul, mul_inv_cancel]

include hG hN0 hmin

/-- Every `g ∈ D` has a `p`-power that acts trivially on `F/A`, by descent along a chain of normal
subgroups with factors of order `p`. -/
theorem descent {p : ℕ} (hp : p.Prime) (hF : IsPGroup p (fittingSubgroup G)) {g : G}
    (hg : g ∈ D G p) (A : Subgroup G) [hA : A.Normal] (hΦ : frattini G ≤ A)
    (hAF : A ≤ fittingSubgroup G) : ∃ m : ℕ, g ^ p ^ m ∈ act A (fittingSubgroup G) := by
  have := Fact.mk hp
  by_contra hcon
  have hfin : {A : Subgroup G | ∃ _ : A.Normal, frattini G ≤ A ∧ A ≤ fittingSubgroup G ∧
      ¬ ∃ m : ℕ, g ^ p ^ m ∈ act A (fittingSubgroup G)}.Finite := Set.toFinite _
  obtain ⟨A, ⟨hA, hΦ, hAF, hcon⟩, hmax⟩ := hfin.exists_maximal ⟨A, hA, hΦ, hAF, hcon⟩
  have hNA : N ≤ A := (hG.le_frattini hN0 hmin).trans hΦ
  have hA0 : A ≠ ⊥ := fun h => hN0 (le_bot_iff.1 (h ▸ hNA))
  have hne : ¬ fittingSubgroup G ≤ A := fun hle => hcon ⟨0, mem_act.2 fun b hb =>
    hle (mul_mem ((inferInstance : (fittingSubgroup G).Normal).conj_mem b hb _) (inv_mem hb))⟩
  -- the next term `B` of the chain
  let π := QuotientGroup.mk' A
  have hFn : ((fittingSubgroup G).map π).Normal :=
    (inferInstance : (fittingSubgroup G).Normal).map π (QuotientGroup.mk'_surjective A)
  have hF0 : (fittingSubgroup G).map π ≠ ⊥ := fun h => hne (by
    have := (Subgroup.map_eq_bot_iff _).1 h
    rwa [QuotientGroup.ker_mk'] at this)
  obtain ⟨B', hB', hB'F, hB'p⟩ := exists_prime_normal (hG.quotient A hA0) hF0
  let B := B'.comap π
  have hB : B.Normal := hB'.comap π
  have hAB : A ≤ B := fun a ha => by
    change π a ∈ B'
    rw [show π a = 1 from (QuotientGroup.eq_one_iff a).2 ha]; exact one_mem _
  have hBF : B ≤ fittingSubgroup G := by
    have := comap_mono (f := π) hB'F
    rwa [comap_map_eq, QuotientGroup.ker_mk', sup_eq_left.2 hAF] at this
  have hBB' : B.map π = B' := map_comap_eq_self_of_surjective (QuotientGroup.mk'_surjective A) B'
  have hidx : A.relIndex B = Nat.card B' := by
    rw [← hBB', ← relIndex_ker, QuotientGroup.ker_mk']
  have hidxp : A.relIndex B = p := by
    obtain ⟨n, hn⟩ := IsPGroup.iff_card.1 hF
    have h1 : A.relIndex B ∣ p ^ n := by
      rw [← hn]
      exact (relIndex_dvd_card A B).trans (card_dvd_of_le hBF)
    rw [hidx] at h1 ⊢
    exact (Nat.prime_dvd_prime_iff_eq hB'p hp).1 (hB'p.dvd_of_dvd_pow h1)
  have hlt : ¬ B ≤ A := fun hle => by
    have := relIndex_eq_one.2 hle
    rw [this] at hidxp
    exact hp.one_lt.ne hidxp
  have hBm : ∃ m : ℕ, g ^ p ^ m ∈ act B (fittingSubgroup G) := by
    by_contra h
    exact hlt (hmax ⟨hB, hΦ.trans hAB, hBF, h⟩ hAB)
  obtain ⟨m, hm⟩ := hBm
  refine hcon ⟨m + 1, ?_⟩
  rw [pow_succ, pow_mul]
  refine pow_mem_act (B := B) (fun b hb => ?_) hm
    (mem_D.1 (pow_mem hg _) A B hA hB hΦ hAB hBF hidxp)
  have h1 : (⟨π b, hb⟩ : B') ^ Nat.card B' = 1 := pow_card_eq_one'
  rw [← hidx, hidxp] at h1
  exact (QuotientGroup.eq_one_iff _).1 (congrArg Subtype.val h1)

/-- Step 3. The group `G/F` is abelian and its exponent divides `p - 1`. -/
theorem step3 {p : ℕ} (hp : p.Prime) (hF : IsPGroup p (fittingSubgroup G)) :
    (∀ g h : G, ⁅g, h⁆ ∈ fittingSubgroup G) ∧ ∀ g : G, g ^ (p - 1) ∈ fittingSubgroup G := by
  have := Fact.mk hp
  have hΦ : frattini G ≤ fittingSubgroup G :=
    le_fittingSubgroup _ inferInstance frattini_nilpotent
  have hD : D G p ≤ fittingSubgroup G := by
    have hDp : IsPGroup p (D G p) := fun g => by
      obtain ⟨m, hm⟩ := descent hG hN0 hmin hp hF g.2 (frattini G) le_rfl hΦ
      obtain ⟨k, hk⟩ := hF ⟨_, step2 hG.solvable hm⟩
      refine ⟨m + k, Subtype.ext ?_⟩
      have hk' : ((g : G) ^ p ^ m) ^ p ^ k = 1 := congrArg Subtype.val hk
      rw [← pow_mul, ← pow_add] at hk'
      exact hk'
    exact le_fittingSubgroup _ (D_normal p) hDp.isNilpotent
  exact ⟨fun g h => hD (mem_D.2 fun A B _ _ _ _ _ h4 => (act_of_prime hp A B h4).1 g h),
    fun g => hD (mem_D.2 fun A B _ _ _ _ _ h4 => (act_of_prime hp A B h4).2 g)⟩

end Step3

section Step4

/-- A linear map `α` with `α^(p-1) = 1` over the field with `p` elements has an eigenvector, because
`X^(p-1) - 1` is a product of linear factors. -/
theorem exists_eigenvector {p : ℕ} [hp : Fact p.Prime] {V : Type*} [AddCommGroup V]
    [Module (ZMod p) V] [Finite V] [Nontrivial V] (α : Module.End (ZMod p) V)
    (h : α ^ (p - 1) = 1) : ∃ (c : ZMod p) (v : V), v ≠ 0 ∧ α v = c • v := by
  have hfd : Module.Finite (ZMod p) V := Module.Finite.of_finite
  have hsp : (Polynomial.X ^ p - Polynomial.X : Polynomial (ZMod p)).Splits := by
    have := FiniteField.splits_X_pow_card_sub_X (K := ZMod p) p
    simpa using this
  have hne : (Polynomial.X ^ p - Polynomial.X : Polynomial (ZMod p)) ≠ 0 :=
    Polynomial.X_pow_sub_X_ne_zero hp.out.one_lt
  have hdvd : minpoly (ZMod p) α ∣ Polynomial.X ^ p - Polynomial.X := by
    refine minpoly.dvd _ _ ?_
    have : α ^ p = α := by
      calc α ^ p = α ^ (p - 1 + 1) := by congr 1; have := hp.out.one_lt; omega
        _ = α := by rw [pow_succ, h, one_mul]
    simp [this]
  have hint : IsIntegral (ZMod p) α := Algebra.IsIntegral.isIntegral α
  obtain ⟨c, hc⟩ := (hsp.of_dvd hne hdvd).exists_eval_eq_zero (minpoly.degree_pos hint).ne'
  obtain ⟨v, hv⟩ := (Module.End.hasEigenvalue_of_isRoot hc).exists_hasEigenvector
  exact ⟨c, v, hv.2, hv.apply_eq_smul⟩

/-- The same for an endomorphism of an elementary abelian group, written multiplicatively. -/
theorem exists_eigenvector' {p : ℕ} [hp : Fact p.Prime] {M : Type*} [CommGroup M] [Finite M]
    [Nontrivial M] (hM : ∀ x : M, x ^ p = 1) (θ : M →* M) (hθ : ∀ x, θ^[p - 1] x = x) :
    ∃ (c : ℕ) (v : M), v ≠ 1 ∧ θ v = v ^ c := by
  let _ : Module (ZMod p) (Additive M) := AddCommGroup.zmodModule fun x =>
    congrArg Additive.ofMul (hM (Additive.toMul x))
  let α : Module.End (ZMod p) (Additive M) := (MonoidHom.toAdditive θ).toZModLinearMap p
  obtain ⟨c, v, hv, hc⟩ := exists_eigenvector α (LinearMap.ext fun x => by
    rw [pow_apply_eq_iterate]
    exact hθ (Additive.toMul x))
  refine ⟨c.val, Additive.toMul v, hv, ?_⟩
  rw [← ZMod.natCast_zmod_val c, Nat.cast_smul_eq_nsmul] at hc
  exact hc

/-- Step 4. A counterexample of least order does not exist. -/
theorem step4 [Finite G] (hG : Least G) : False := by
  obtain ⟨N, hN, hN0, hmin⟩ := hG.exists_minimal
  have hab := hG.abelian hN0 hmin
  obtain ⟨p, hp, hNp⟩ := hG.exponent hN0 hmin
  have := Fact.mk hp
  have hF := fitting_isPGroup hN0 hmin hp hNp
  obtain ⟨h3, h3'⟩ := step3 hG hN0 hmin hp hF
  have hNF : N ≤ fittingSubgroup G := (hG.le_frattini hN0 hmin).trans
    (le_fittingSubgroup _ inferInstance frattini_nilpotent)
  -- `N ≤ Z(F)`
  have hNZ : N ≤ centralizer (fittingSubgroup G : Set G) := by
    have hnil := fittingSubgroup_isNilpotent (G := G)
    have h1 : N.subgroupOf (fittingSubgroup G) ≠ ⊥ := fun h => hN0 (by
      have := subgroupOf_eq_bot.1 h
      rwa [disjoint_iff, inf_eq_left.2 hNF] at this)
    have h2 := Group.IsNilpotent.inf_center_ne_bot_of_normal h1
    have h4 : N ⊓ centralizer (fittingSubgroup G : Set G) ≠ ⊥ := fun h => h2 (by
      refine (eq_bot_iff_forall _).2 fun x hx => Subtype.ext ?_
      have h5 : (x : G) ∈ N ⊓ centralizer (fittingSubgroup G : Set G) :=
        ⟨mem_subgroupOf.1 hx.1, mem_centralizer_iff.2 fun y hy =>
          congrArg Subtype.val (mem_center_iff.1 hx.2 ⟨y, hy⟩)⟩
      rw [h] at h5
      exact mem_bot.1 h5)
    exact (hmin _ inferInstance h4).trans inf_le_right
  have hFN (f : G) (hf : f ∈ fittingSubgroup G) (x : G) (hx : x ∈ N) : f * x * f⁻¹ = x :=
    mul_inv_eq_iff_eq_mul.2 (mem_centralizer_iff.1 (hNZ hx) f hf)
  -- `N` as an elementary abelian group
  let _ : CommGroup N := { mul_comm := fun x y => Subtype.ext (hab x x.2 y y.2) }
  have hnt : Nontrivial N := (nontrivial_iff_ne_bot N).2 hN0
  -- each element of `G` acts on `N` by a scalar
  have hscal (g : G) : ∃ c : ℕ, ∀ x ∈ N, g * x * g⁻¹ = x ^ c := by
    let θ : N →* N := (MulAut.conjNormal g : MulAut N).toMonoidHom
    have hθ (n : ℕ) (x : N) : ((θ^[n] x : N) : G) = g ^ n * x * (g ^ n)⁻¹ := by
      induction n with
      | zero => simp
      | succ n ih =>
        rw [Function.iterate_succ_apply', pow_succ']
        change g * ((θ^[n] x : N) : G) * g⁻¹ = _
        rw [ih]; group
    obtain ⟨c, v, hv, hc⟩ := exists_eigenvector' (fun x : N => Subtype.ext (hNp x x.2)) θ
      fun x => Subtype.ext (by rw [hθ]; exact hFN _ (h3' g) x x.2)
    have hcv : g * (v : G) * g⁻¹ = (v : G) ^ c := congrArg Subtype.val hc
    -- the eigenspace is invariant under the other maps
    let E : Subgroup G :=
      { carrier := {x | x ∈ N ∧ g * x * g⁻¹ = x ^ c}
        one_mem' := ⟨one_mem _, by simp⟩
        mul_mem' := fun {x y} hx hy => ⟨mul_mem hx.1 hy.1, by
          rw [(show Commute x y from hab x hx.1 y hy.1).mul_pow, ← hx.2, ← hy.2]; group⟩
        inv_mem' := fun {x} hx => ⟨inv_mem hx.1, by
          rw [inv_pow, ← hx.2]; group⟩ }
    have hE : E.Normal := ⟨fun x hx h => ⟨hN.conj_mem x hx.1 h, by
      have h6 := hFN _ (h3 g h) (h * (g * x * g⁻¹) * h⁻¹)
        (hN.conj_mem _ (hN.conj_mem x hx.1 g) h)
      calc g * (h * x * h⁻¹) * g⁻¹
          = ⁅g, h⁆ * (h * (g * x * g⁻¹) * h⁻¹) * ⁅g, h⁆⁻¹ := by
            rw [commutatorElement_def]; group
        _ = h * (g * x * g⁻¹) * h⁻¹ := h6
        _ = (h * x * h⁻¹) ^ c := by rw [hx.2, conj_pow]⟩⟩
    have hE0 : E ≠ ⊥ := fun h => hv (by
      have h7 : (v : G) ∈ E := ⟨v.2, hcv⟩
      rw [h] at h7
      exact Subtype.ext (mem_bot.1 h7))
    exact ⟨c, fun x hx => (hmin E hE hE0 hx).2⟩
  -- a line in `N` is normal in `G`
  obtain ⟨v, hv, hv1⟩ : ∃ v ∈ N, v ≠ 1 := by
    by_contra h
    push Not at h
    exact hN0 ((eq_bot_iff_forall N).2 h)
  have hline : (zpowers v).Normal := ⟨fun x hx g => by
    obtain ⟨k, rfl⟩ := hx
    obtain ⟨c, hc⟩ := hscal g
    change g * v ^ k * g⁻¹ ∈ _
    rw [← conj_zpow, hc v hv]
    exact zpow_mem (pow_mem (mem_zpowers v) c) k⟩
  have hNv : N = zpowers v := le_antisymm
    (hmin _ hline fun h => hv1 (zpowers_eq_bot.1 h)) (zpowers_le.2 hv)
  refine hG.not_prime N ?_
  rw [hNv, Nat.card_zpowers, orderOf_eq_prime (hNp v hv) hv1]
  exact hp

end Step4

theorem all_least (n : ℕ) : ∀ (G : Type*) [Group G] [Finite G], Nat.card G = n →
    (∀ M : Subgroup G, IsCoatom M → M.index.Prime) → IsSupersolvable G := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro G _ _ hn h
  by_contra hnot
  refine step4 (G := G) ⟨h, fun K hK hK0 => ?_, hnot⟩
  refine ih _ ?_ (G ⧸ K) rfl fun M hM => ?_
  · rw [← hn, K.card_eq_card_quotient_mul_card_subgroup]
    refine lt_mul_of_one_lt_right Nat.card_pos ?_
    have := (nontrivial_iff_ne_bot K).2 hK0
    exact Finite.one_lt_card
  · -- the maximal subgroups of `G/K` come from those of `G`
    have h1 := h _ (isCoatom_comap_of_surjective (QuotientGroup.mk'_surjective K) hM)
    rwa [index_comap_of_surjective _ (QuotientGroup.mk'_surjective K)] at h1

/-- Certificate for `grp.solvable.huppert-converse.proof-act-on-the-minimal-normal-subgroup`
(Huppert). A finite group in which every maximal subgroup has prime index is supersolvable, that
is, it has a normal series with cyclic factors. -/
theorem huppertConverse (G : Type*) [Group G] [Finite G]
    (h : ∀ M : Subgroup G, IsCoatom M → M.index.Prime) : IsSupersolvable G :=
  all_least _ G rfl h

end Arche.Lessons.Fusion.HuppertConverse
