import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic

/-!
# Many sign vectors contain two orthogonal ones

The certificate for `geo.discrete.no-right-angles.proof` (Frankl and Wilson).
-/

namespace Arche.Lessons.DiscreteGeometry.NoRightAngles

open Finset

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The set `V`: sign vectors whose entry at `o` is `1` and with an even number of entries `-1`. -/
def signs (o : ι) : Finset (ι → ℤ) :=
  (Fintype.piFinset fun _ => ({1, -1} : Finset ℤ)).filter
    fun x => x o = 1 ∧ Even (univ.filter fun i => x i = -1).card

lemma mem_signs {o : ι} {x : ι → ℤ} : x ∈ signs o ↔
    (∀ i, x i = 1 ∨ x i = -1) ∧ x o = 1 ∧ Even (univ.filter fun i => x i = -1).card := by
  simp [signs]

/-- The sign vector with entries `-1` exactly on `T`. -/
def ofSet (T : Finset ι) (i : ι) : ℤ := if i ∈ T then -1 else 1

lemma ofSet_neg (T : Finset ι) : (univ.filter fun i => ofSet T i = -1) = T := by
  ext i; by_cases h : i ∈ T <;> simp [ofSet, h]

/-- `V` has `2 ^ (n - 2)` elements: a vector is given by the even set of its entries `-1`. -/
lemma card_signs (o : ι) (h2 : 2 ≤ Fintype.card ι) :
    (signs o).card = 2 ^ (Fintype.card ι - 2) := by
  obtain ⟨q, hq⟩ : ∃ q, q ≠ o := by
    have : Nontrivial ι := Fintype.one_lt_card_iff_nontrivial.1 h2
    exact exists_ne o
  have hc : ((univ.erase o).erase q).card = Fintype.card ι - 2 := by
    rw [card_erase_of_mem (by simp [hq]), card_erase_of_mem (mem_univ _), card_univ]; omega
  rw [← hc, ← card_powerset]
  -- the entry at `q` is fixed by the parity of the others
  refine card_bij' (fun x _ => (univ.filter fun i => x i = -1).erase q)
    (fun T _ => ofSet (if Even T.card then T else insert q T)) ?_ ?_ ?_ ?_
  · intro x hx
    rw [mem_signs] at hx
    rw [mem_powerset]
    intro i hi
    simp only [mem_erase, mem_filter, mem_univ, true_and, and_true] at hi ⊢
    refine ⟨hi.1, ?_⟩
    rintro rfl
    rw [hx.2.1] at hi; norm_num at hi
  · intro T hT
    rw [mem_powerset] at hT
    have ho : o ∉ T := fun h => by simpa using hT h
    have hqT : q ∉ T := fun h => by simpa using hT h
    rw [mem_signs, ofSet_neg]
    refine ⟨fun i => ?_, ?_, ?_⟩
    · unfold ofSet; split_ifs <;> simp
    · unfold ofSet; split_ifs <;> simp_all [Ne.symm hq]
    · split_ifs with h
      · exact h
      · rw [card_insert_of_notMem hqT]; exact (Nat.not_even_iff_odd.1 h).add_one
  · intro x hx
    rw [mem_signs] at hx
    have hS : (if Even ((univ.filter fun i => x i = -1).erase q).card
        then (univ.filter fun i => x i = -1).erase q
        else insert q ((univ.filter fun i => x i = -1).erase q)) = univ.filter fun i => x i = -1 := by
      by_cases hm : q ∈ univ.filter fun i => x i = -1
      · have := card_erase_add_one hm
        have hne : ¬ Even ((univ.filter fun i => x i = -1).erase q).card := by
          intro h; have h' := hx.2.2; rw [← this] at h'
          exact (Nat.not_even_iff_odd.2 h.add_one) h'
        rw [ite_eq_right hne, insert_erase hm]
      · rw [erase_eq_of_notMem hm, ite_eq_left hx.2.2]
    simp only [hS]
    funext i
    rcases hx.1 i with h | h <;> simp [ofSet, h]
  · intro T hT
    rw [mem_powerset] at hT
    have hqT : q ∉ T := fun h => by simpa using hT h
    simp only [ofSet_neg]
    split_ifs with h
    · exact erase_eq_of_notMem hqT
    · exact erase_insert hqT

omit [DecidableEq ι] in
/-- If `x` and `y` differ at `k` places, then `⟨x, y⟩ = n - 2 k`. -/
lemma inner_eq {x y : ι → ℤ} (hx : ∀ i, x i = 1 ∨ x i = -1) (hy : ∀ i, y i = 1 ∨ y i = -1) :
    ∑ i, x i * y i = Fintype.card ι - 2 * ((univ.filter fun i => x i ≠ y i).card : ℤ) := by
  have h : ∀ i, x i * y i = 1 - 2 * (if x i ≠ y i then 1 else 0) := by
    intro i; rcases hx i with h | h <;> rcases hy i with h' | h' <;> norm_num [h, h']
  simp_rw [h]
  rw [sum_sub_distrib, ← mul_sum, sum_boole]; simp

/-- The number of places where two vectors of `V` differ is even. -/
lemma even_differ {o : ι} {x y : ι → ℤ} (hx : x ∈ signs o) (hy : y ∈ signs o) :
    Even (univ.filter fun i => x i ≠ y i).card := by
  rw [mem_signs] at hx hy
  have h : ((univ.filter fun i => x i ≠ y i).card : ℤ) =
      (univ.filter fun i => x i = -1).card + (univ.filter fun i => y i = -1).card
        - 2 * (univ.filter fun i => x i = -1 ∧ y i = -1).card := by
    simp only [card_filter, Nat.cast_sum, mul_sum]
    rw [← sum_add_distrib, ← sum_sub_distrib]
    refine sum_congr rfl fun i _ => ?_
    rcases hx.1 i with h | h <;> rcases hy.1 i with h' | h' <;> norm_num [h, h']
  obtain ⟨a, ha⟩ := hx.2.2
  obtain ⟨b, hb⟩ := hy.2.2
  rw [ha, hb] at h
  rw [Nat.even_iff]; omega

/-- **Step 1.** For different `x, y ∈ V` the number `⟨x, y⟩` is divisible by `4`, and it is
divisible by `p` only if it is `0`. -/
lemma step1 {p : ℕ} (hp : p.Prime) (hodd : p ≠ 2) (hn : Fintype.card ι = 4 * p) {o : ι}
    {x y : ι → ℤ} (hx : x ∈ signs o) (hy : y ∈ signs o) (hxy : x ≠ y) :
    (4 : ℤ) ∣ ∑ i, x i * y i ∧ ((p : ℤ) ∣ ∑ i, x i * y i → ∑ i, x i * y i = 0) := by
  obtain ⟨m, hm⟩ := even_differ hx hy
  have hx' := mem_signs.1 hx
  have hy' := mem_signs.1 hy
  have e := inner_eq hx'.1 hy'.1
  have h4 : (4 : ℤ) ∣ ∑ i, x i * y i := by
    rw [e, hm, hn]; exact ⟨p - m, by push_cast; ring⟩
  refine ⟨h4, fun hdiv => ?_⟩
  have hcop : IsCoprime (4 : ℤ) (p : ℤ) := by
    have : Nat.Coprime 4 p := by
      have : Nat.Coprime 2 p := (Nat.coprime_primes Nat.prime_two hp).2 (Ne.symm hodd)
      exact Nat.Coprime.pow_left 2 this
    exact_mod_cast Nat.isCoprime_iff_coprime.2 this
  obtain ⟨c, hc⟩ := hcop.mul_dvd h4 hdiv
  -- strictly between `-n` and `n`
  have hpos : 0 < (univ.filter fun i => x i ≠ y i).card := by
    obtain ⟨i, hi⟩ := Function.ne_iff.1 hxy
    exact card_pos.2 ⟨i, by simp [hi]⟩
  have hlt : (univ.filter fun i => x i ≠ y i).card < Fintype.card ι := by
    rw [← card_univ]
    refine card_lt_card (filter_ssubset.2 ⟨o, mem_univ _, ?_⟩)
    simp [hx'.2.1, hy'.2.1]
  have hp0 : (0 : ℤ) < p := by exact_mod_cast hp.pos
  have h1 : (4 * p : ℤ) * c < 4 * p * 1 := by rw [← hc, e, hn]; push_cast; omega
  have h2 : (4 * p : ℤ) * (-1) < 4 * p * c := by rw [← hc, e, hn]; push_cast; omega
  have h1' := lt_of_mul_lt_mul_left h1 (by positivity)
  have h2' := lt_of_mul_lt_mul_left h2 (by positivity)
  have : c = 0 := by omega
  rw [hc, this, mul_zero]

section Polynomials

variable (p : ℕ) (o : ι)

/-- The product of the variables `x_i`, `i ∈ S`, as a function `V → 𝔽_p`. -/
def mono (S : Finset ι) (x : signs o) : ZMod p := ∏ i ∈ S, (x.1 i : ZMod p)

/-- The combinations of products of at most `k` different variables other than `x_o`. -/
def low (k : ℕ) : Submodule (ZMod p) (signs o → ZMod p) :=
  Submodule.span (ZMod p) (mono p o '' {S | o ∉ S ∧ S.card ≤ k})

lemma sq_one (x : signs o) (i : ι) : (x.1 i : ZMod p) * (x.1 i : ZMod p) = 1 := by
  rcases (mem_signs.1 x.2).1 i with h | h <;> simp [h]

/-- Multiplication by one variable raises the degree by at most one, as `x_o = 1`, `x_i² = 1`. -/
lemma var_mul {k : ℕ} (i : ι) {F : signs o → ZMod p} (hF : F ∈ low p o k) :
    (fun x => (x.1 i : ZMod p) * F x) ∈ low p o (k + 1) := by
  induction hF using Submodule.span_induction with
  | mem F hF =>
    obtain ⟨S, ⟨hoS, hS⟩, rfl⟩ := hF
    by_cases hi : i = o
    · subst hi
      refine Submodule.subset_span ⟨S, ⟨hoS, by omega⟩, ?_⟩
      funext x; simp [(mem_signs.1 x.2).2.1]
    by_cases hiS : i ∈ S
    · refine Submodule.subset_span ⟨S.erase i, ⟨by simp [hoS], ?_⟩, ?_⟩
      · exact (card_le_card (erase_subset _ _)).trans (by omega)
      · funext x
        simp only [mono]
        rw [← mul_prod_erase S _ hiS, ← mul_assoc, sq_one, one_mul]
    · refine Submodule.subset_span ⟨insert i S, ⟨by simp [hoS, Ne.symm hi], ?_⟩, ?_⟩
      · rw [card_insert_of_notMem hiS]; omega
      · funext x; simp only [mono]; rw [prod_insert hiS]
  | zero => convert (low p o (k + 1)).zero_mem using 1; funext x; simp
  | add F G _ _ h h' => convert Submodule.add_mem _ h h' using 1; funext x; simp [mul_add]
  | smul c F _ h => convert Submodule.smul_mem _ c h using 1; funext x; simp; ring

lemma low_mono {k l : ℕ} (h : k ≤ l) : low p o k ≤ low p o l :=
  Submodule.span_mono (Set.image_mono fun _ hS => ⟨hS.1, hS.2.trans h⟩)

/-- `∏ (⟨a, x⟩ - i)` for `1 ≤ i ≤ k`, as a function `V → 𝔽_p`. -/
def poly (a : ι → ℤ) (k : ℕ) (x : signs o) : ZMod p :=
  ∏ i ∈ range k, (((∑ j, a j * x.1 j : ℤ) : ZMod p) - ((i + 1 : ℕ) : ZMod p))

/-- Each `F_a` is a combination of products of at most `p - 1` different variables. -/
lemma poly_low (a : ι → ℤ) (k : ℕ) : poly p o a k ∈ low p o k := by
  induction k with
  | zero =>
    refine Submodule.subset_span ⟨∅, by simp, ?_⟩
    funext x; simp [mono, poly]
  | succ k ih =>
    have e : poly p o a (k + 1) =
        ∑ j, (a j : ZMod p) • (fun x : signs o => (x.1 j : ZMod p) * poly p o a k x)
          - ((k + 1 : ℕ) : ZMod p) • poly p o a k := by
      funext x
      simp only [poly, prod_range_succ, Pi.sub_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      simp_rw [← mul_assoc]
      rw [← sum_mul]; push_cast; ring
    rw [e]
    exact Submodule.sub_mem _ (Submodule.sum_mem _ fun j _ =>
      Submodule.smul_mem _ _ (var_mul p o j ih))
      (Submodule.smul_mem _ _ (low_mono p o (Nat.le_succ k) ih))

/-- There are `∑_{i<p} C(n-1, i)` products of at most `p - 1` of the variables. -/
lemma card_products (k : ℕ) : ((univ : Finset (Finset ι)).filter fun S => o ∉ S ∧ S.card ≤ k).card =
    ∑ i ∈ range (k + 1), (Fintype.card ι - 1).choose i := by
  have : ((univ : Finset (Finset ι)).filter fun S => o ∉ S ∧ S.card ≤ k) =
      (range (k + 1)).biUnion fun i => powersetCard i (univ.erase o) := by
    ext S
    simp only [mem_filter, mem_univ, true_and, mem_biUnion, mem_range, mem_powersetCard]
    constructor
    · rintro ⟨h, h'⟩
      exact ⟨S.card, by omega, fun i hi => by simp; rintro rfl; exact h hi, rfl⟩
    · rintro ⟨i, hi, hS, rfl⟩
      exact ⟨fun h => by simpa using hS h, by omega⟩
  rw [this, card_biUnion]
  · refine sum_congr rfl fun i _ => ?_
    rw [card_powersetCard, card_erase_of_mem (mem_univ _), card_univ]
  · intro i _ j _ hij
    rw [Function.onFun, disjoint_left]
    intro S h h'
    exact hij ((mem_powersetCard.1 h).2.symm.trans (mem_powersetCard.1 h').2)

end Polynomials

/-- **Step 2.** The bound holds, by independent functions `F_a : V → 𝔽_p`. -/
lemma step2 {p : ℕ} (hp : p.Prime) (hodd : p ≠ 2) (hn : Fintype.card ι = 4 * p) (o : ι)
    (Q : Finset (ι → ℤ)) (hQ : Q ⊆ signs o)
    (horth : ∀ x ∈ Q, ∀ y ∈ Q, x ≠ y → ∑ i, x i * y i ≠ 0) :
    Q.card ≤ ∑ i ∈ range p, (Fintype.card ι - 1).choose i := by
  have : Fact p.Prime := ⟨hp⟩
  -- `F_a a ≠ 0`
  have hself : ∀ a : Q, poly p o a.1 (p - 1) ⟨a.1, hQ a.2⟩ ≠ 0 := by
    intro a
    have h1 : ∑ j, a.1 j * a.1 j = 4 * p := by
      have h := inner_eq (mem_signs.1 (hQ a.2)).1 (mem_signs.1 (hQ a.2)).1
      simpa [hn] using h
    simp only [poly, h1]
    rw [prod_ne_zero_iff]
    intro i hi h
    have hi' := mem_range.1 hi
    have h0 : ((i + 1 : ℕ) : ZMod p) = 0 := by
      have : (((4 * p : ℤ)) : ZMod p) = 0 := by push_cast; simp
      rw [this, zero_sub, neg_eq_zero] at h; exact h
    rw [ZMod.natCast_eq_zero_iff] at h0
    have := Nat.le_of_dvd (by omega) h0
    omega
  -- `F_a b = 0` for `b ≠ a`
  have hother : ∀ a b : Q, a ≠ b → poly p o a.1 (p - 1) ⟨b.1, hQ b.2⟩ = 0 := by
    intro a b hab
    have hne : a.1 ≠ b.1 := fun h => hab (Subtype.ext h)
    have hnd : ¬ (p : ℤ) ∣ ∑ i, a.1 i * b.1 i := fun h =>
      horth _ a.2 _ b.2 hne ((step1 hp hodd hn (hQ a.2) (hQ b.2) hne).2 h)
    set z : ZMod p := ((∑ i, a.1 i * b.1 i : ℤ) : ZMod p) with hz
    have hz0 : z ≠ 0 := by rwa [Ne, hz, ZMod.intCast_zmod_eq_zero_iff_dvd]
    have hv : z.val ≠ 0 := by rwa [Ne, ZMod.val_eq_zero]
    have hvp := ZMod.val_lt z
    refine prod_eq_zero (i := z.val - 1) (mem_range.2 (by omega)) ?_
    rw [Nat.sub_add_cancel (by omega), ZMod.natCast_zmod_val, ← hz, sub_self]
  -- so they are independent
  have hind : LinearIndependent (ZMod p) fun a : Q => poly p o a.1 (p - 1) := by
    rw [Fintype.linearIndependent_iff]
    intro g hg b
    have h := congrFun hg ⟨b.1, hQ b.2⟩
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at h
    rw [sum_eq_single b (fun a _ hab => by rw [hother a b hab, mul_zero])
      (fun h => absurd (mem_univ _) h)] at h
    exact (mul_eq_zero.1 h).resolve_right (hself b)
  -- and they lie in a space spanned by few products
  have hle : Submodule.span (ZMod p) (Set.range fun a : Q => poly p o a.1 (p - 1)) ≤
      low p o (p - 1) := Submodule.span_le.2 (by rintro _ ⟨a, rfl⟩; exact poly_low p o _ _)
  have h1 := finrank_span_eq_card hind
  have h2 := Submodule.finrank_mono hle
  have h3 : Module.finrank (ZMod p) (low p o (p - 1)) ≤
      ((univ : Finset (Finset ι)).filter fun S => o ∉ S ∧ S.card ≤ p - 1).card := by
    classical
    have e : mono p o '' {S | o ∉ S ∧ S.card ≤ p - 1} =
        (((univ : Finset (Finset ι)).filter fun S => o ∉ S ∧ S.card ≤ p - 1).image
          (mono p o) : Finset _) := by simp
    unfold low
    rw [e]
    exact (finrank_span_finset_le_card _).trans card_image_le
  rw [card_products, Nat.sub_add_cancel hp.one_le] at h3
  rw [h1, Fintype.card_coe] at h2
  exact h2.trans h3

/-- `geo.discrete.no-right-angles.proof`: for an odd prime `p` and `n = 4 p`, the set `V` of the sign
vectors with first entry `1` and an even number of entries `-1` has `2 ^ (n - 2)` elements, and a
subset of `V` without two orthogonal vectors has at most `∑_{i<p} C(n-1, i)` elements. -/
theorem noRightAngles (p : ℕ) (hp : p.Prime) (hodd : p ≠ 2) (h0 : 0 < 4 * p) :
    (signs (⟨0, h0⟩ : Fin (4 * p))).card = 2 ^ (4 * p - 2) ∧
    ∀ Q : Finset (Fin (4 * p) → ℤ), Q ⊆ signs (⟨0, h0⟩ : Fin (4 * p)) →
      (∀ x ∈ Q, ∀ y ∈ Q, x ≠ y → ∑ i, x i * y i ≠ 0) →
      Q.card ≤ ∑ i ∈ range p, (4 * p - 1).choose i := by
  have hp2 := hp.two_le
  refine ⟨?_, fun Q hQ h => ?_⟩
  · have := card_signs (⟨0, h0⟩ : Fin (4 * p)) (by simp; omega)
    simpa using this
  · have := step2 hp hodd (by simp) (⟨0, h0⟩ : Fin (4 * p)) Q hQ h
    simpa using this

end Arche.Lessons.DiscreteGeometry.NoRightAngles
