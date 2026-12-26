import Mathlib.Algebra.Module.ZMod
import Mathlib.FieldTheory.Finiteness
import Mathlib.GroupTheory.SpecificGroups.Cyclic
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.Tactic

/-!
# The classification of finite elementary abelian groups, twice

A finite abelian group in which every `p`-th power is trivial is `C_p^n` for exactly one `n`. The
first proof takes a smallest spanning set of the vector space over the field with `p` elements, the
second splits off one cyclic factor after another and uses no linear algebra.
-/

namespace Arche.Lessons.PGroups.ElementaryAbelianClassification

open Subgroup Module

universe u v

variable {p : ℕ} [hp : Fact p.Prime]

/-- The group `C_p^n`, written multiplicatively. -/
abbrev Power (p n : ℕ) : Type := Fin n → Multiplicative (ZMod p)

theorem card_power (n : ℕ) : Nat.card (Power p n) = p ^ n := by
  rw [Nat.card_pi]
  simp

/-- The last lines, common to both proofs: the order fixes `n`, and with it the group. -/
theorem of_exists {E : Type u} [CommGroup E] [Finite E]
    (hE : ∃ n, Nonempty (E ≃* Power p n))
    (all : ∀ (E' : Type v) [CommGroup E'] [Finite E'], (∀ x : E', x ^ p = 1) →
      ∃ n, Nonempty (E' ≃* Power p n)) :
    ∃ n, Nat.card E = p ^ n ∧ Nonempty (E ≃* Power p n) ∧
      (∀ m, Nonempty (E ≃* Power p m) → m = n) ∧
      (∀ _ : Module (ZMod p) (Additive E), finrank (ZMod p) (Additive E) = n) ∧
      ∀ (E' : Type v) [CommGroup E'] [Finite E'], (∀ x : E', x ^ p = 1) →
        (Nonempty (E ≃* E') ↔ Nat.card E = Nat.card E') := by
  obtain ⟨n, ⟨e⟩⟩ := hE
  have card : Nat.card E = p ^ n := (Nat.card_congr e.toEquiv).trans (card_power n)
  refine ⟨n, card, ⟨e⟩, ?_, ?_, ?_⟩
  · rintro m ⟨f⟩
    have : p ^ m = p ^ n := by rw [← card_power (p := p) m, ← Nat.card_congr f.toEquiv, card]
    exact Nat.pow_right_injective hp.out.two_le this
  · intro inst
    have h := Module.natCard_eq_pow_finrank (K := ZMod p) (V := Additive E)
    rw [Nat.card_congr (Additive.toMul (α := E)), card, Nat.card_zmod] at h
    exact (Nat.pow_right_injective hp.out.two_le h).symm
  · intro E' _ _ h'
    refine ⟨fun ⟨f⟩ => Nat.card_congr f.toEquiv, fun h => ?_⟩
    obtain ⟨m, ⟨f⟩⟩ := all E' h'
    have : p ^ n = p ^ m := by rw [← card, h, Nat.card_congr f.toEquiv, card_power]
    obtain rfl := Nat.pow_right_injective hp.out.two_le this
    exact ⟨e.trans f.symm⟩

/-! ### Proof A -/

/-- A spanning tuple of smallest length is linearly independent: a vector in a relation could be
dropped. -/
theorem independent_of_smallest {V : Type*} [AddCommGroup V] [Module (ZMod p) V] {n : ℕ}
    (w : Fin n → V) (span : Submodule.span (ZMod p) (Set.range w) = ⊤)
    (small : ∀ m < n, ¬ ∃ w' : Fin m → V, Submodule.span (ZMod p) (Set.range w') = ⊤) :
    LinearIndependent (ZMod p) w := by
  rw [Fintype.linearIndependent_iff]
  intro a rel
  by_contra! hj
  obtain ⟨j, hj⟩ := hj
  obtain _ | n := n
  · exact j.elim0
  refine small n n.lt_succ_self ⟨w ∘ j.succAbove, ?_⟩
  -- `w j` is a combination of the others
  have mem : w j ∈ Submodule.span (ZMod p) (Set.range (w ∘ j.succAbove)) := by
    rw [Fin.sum_univ_succAbove _ j] at rel
    have e : w j = -(a j)⁻¹ • ∑ i, a (j.succAbove i) • w (j.succAbove i) := by
      rw [← neg_eq_of_add_eq_zero_right rel, smul_neg, neg_smul, neg_neg, smul_smul,
        inv_mul_cancel₀ hj, one_smul]
    rw [e]
    exact Submodule.smul_mem _ _ (Submodule.sum_mem _ fun i _ =>
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩))
  rw [eq_top_iff, ← span, Submodule.span_le]
  rintro _ ⟨i, rfl⟩
  rcases Fin.eq_self_or_eq_succAbove j i with rfl | ⟨k, rfl⟩
  · exact mem
  · exact Submodule.subset_span ⟨k, rfl⟩

theorem exists_equiv_of_basis {E : Type*} [CommGroup E] [Finite E] (h : ∀ x : E, x ^ p = 1) :
    ∃ n, Nonempty (E ≃* Power p n) := by
  classical
  let _ : Module (ZMod p) (Additive E) := AddCommGroup.zmodModule (n := p) h
  have ex : ∃ n, ∃ w : Fin n → Additive E, Submodule.span (ZMod p) (Set.range w) = ⊤ := by
    have := Fintype.ofFinite (Additive E)
    refine ⟨_, (Fintype.equivFin (Additive E)).symm, ?_⟩
    rw [Equiv.range_eq_univ, Submodule.span_univ]
  obtain ⟨w, span⟩ := Nat.find_spec ex
  have ind := independent_of_smallest w span fun m hm => Nat.find_min ex hm
  let b := Basis.mk ind span.ge
  exact ⟨Nat.find ex, ⟨{ toFun := fun x i => Multiplicative.ofAdd (b.equivFun (Additive.ofMul x) i)
                         invFun := fun a => (b.equivFun.symm fun i => (a i).toAdd).toMul
                         left_inv := fun x => by simp
                         right_inv := fun a => by
                           have := b.equivFun.apply_symm_apply fun i => (a i).toAdd
                           exact funext fun i => congrArg Multiplicative.ofAdd (congrFun this i)
                         map_mul' := fun x y => by ext i; simp }⟩⟩

/-- grp.pgroups.elementary-abelian-classification.proof-choose-a-basis. A finite abelian group with
`x ^ p = 1` for all `x` has order `p ^ n` and is `C_p^n`, for one `n` only, which is its dimension
over the field with `p` elements; two such groups are isomorphic exactly if they have the same
order. -/
theorem choose_a_basis {E : Type u} [CommGroup E] [Finite E] (h : ∀ x : E, x ^ p = 1) :
    ∃ n, Nat.card E = p ^ n ∧ Nonempty (E ≃* Power p n) ∧
      (∀ m, Nonempty (E ≃* Power p m) → m = n) ∧
      (∀ _ : Module (ZMod p) (Additive E), finrank (ZMod p) (Additive E) = n) ∧
      ∀ (E' : Type v) [CommGroup E'] [Finite E'], (∀ x : E', x ^ p = 1) →
        (Nonempty (E ≃* E') ↔ Nat.card E = Nat.card E') :=
  of_exists (exists_equiv_of_basis h) fun _ _ _ h' => exists_equiv_of_basis h'

/-! ### Proof B -/

section Split
variable {E : Type*} [CommGroup E]

/-- The claim: a subgroup of largest order among those that meet `⟨x⟩` trivially is a complement
of `⟨x⟩`. -/
theorem sup_eq_top_of_largest [Finite E] (h : ∀ x : E, x ^ p = 1) (x : E) (H : Subgroup E)
    (meet : H ⊓ zpowers x = ⊥)
    (largest : ∀ K : Subgroup E, K ⊓ zpowers x = ⊥ → Nat.card K ≤ Nat.card H) :
    zpowers x ⊔ H = ⊤ := by
  by_contra ne
  obtain ⟨y, hy⟩ : ∃ y, y ∉ zpowers x ⊔ H := by
    by_contra! all
    exact ne ((eq_top_iff' _).2 all)
  have hyH : y ∉ H := fun m => hy (mem_sup_right m)
  -- `H' = H⟨y⟩` is larger than `H`
  have lt : H < H ⊔ zpowers y := lt_of_le_of_ne le_sup_left fun e =>
    hyH (e ▸ mem_sup_right (mem_zpowers y))
  have card : Nat.card H < Nat.card ↥(H ⊔ zpowers y) :=
    Set.Finite.card_lt_card (Set.toFinite _) lt
  have big : (H ⊔ zpowers y) ⊓ zpowers x ≠ ⊥ := fun e => (largest _ e).not_gt card
  obtain ⟨g, hg, g1⟩ : ∃ g ∈ (H ⊔ zpowers y) ⊓ zpowers x, g ≠ 1 := by
    by_contra! all
    exact big ((eq_bot_iff_forall _).2 all)
  obtain ⟨k, hk, z, hz, rfl⟩ := mem_sup.1 hg.1
  obtain ⟨b, rfl⟩ := mem_zpowers_iff.1 hz
  by_cases hb : (p : ℤ) ∣ b
  · -- `y ^ b = 1`
    obtain ⟨c, rfl⟩ := hb
    have : y ^ ((p : ℤ) * c) = 1 := by rw [zpow_mul, zpow_natCast, h, one_zpow]
    rw [this, mul_one] at hg g1
    exact g1 ((eq_bot_iff_forall _).1 meet k ⟨hk, hg.2⟩)
  · -- `b` has an inverse `c` modulo `p`, and `y = (y ^ b) ^ c`
    have cop : IsCoprime b (p : ℤ) :=
      ((Nat.prime_iff_prime_int.1 hp.out).coprime_iff_not_dvd.2 hb).symm
    obtain ⟨c, d, hcd⟩ := cop
    apply hy
    have yb : y ^ b ∈ zpowers x ⊔ H := by
      have e : y ^ b = k⁻¹ * (k * y ^ b) := by group
      rw [e]
      exact mul_mem (inv_mem (mem_sup_right hk)) (mem_sup_left hg.2)
    have e : y = (y ^ b) ^ c := by
      calc y = y ^ (c * b + d * p) := by rw [hcd, zpow_one]
        _ = (y ^ b) ^ c := by
          rw [zpow_add, mul_comm d, zpow_mul y (p : ℤ), zpow_natCast, h, one_zpow, mul_one,
            mul_comm c, zpow_mul]
    rw [e]
    exact zpow_mem yb c

/-- Two subgroups of an abelian group that meet trivially and generate it: the internal direct
product. -/
noncomputable def internalProduct (A H : Subgroup E) (meet : A ⊓ H = ⊥) (join : A ⊔ H = ⊤) :
    A × H ≃* E :=
  MulEquiv.ofBijective (A.subtype.coprod H.subtype) <| by
    constructor
    · rw [injective_iff_map_eq_one]
      rintro ⟨a, b⟩ e
      have e : (a : E) * b = 1 := e
      have ha : (a : E) ∈ A ⊓ H := ⟨a.2, by
        rw [eq_inv_of_mul_eq_one_left e]; exact H.inv_mem b.2⟩
      rw [meet, mem_bot] at ha
      rw [ha, one_mul] at e
      exact Prod.ext (Subtype.ext ha) (Subtype.ext e)
    · intro g
      obtain ⟨a, ha, b, hb, rfl⟩ := mem_sup.1 (join ▸ mem_top g : g ∈ A ⊔ H)
      exact ⟨(⟨a, ha⟩, ⟨b, hb⟩), rfl⟩

/-- `C_p × C_p^m = C_p^(m+1)`. -/
def consPower (p m : ℕ) : Multiplicative (ZMod p) × Power p m ≃* Power p (m + 1) where
  toFun a := Fin.cons a.1 a.2
  invFun f := (f 0, Fin.tail f)
  left_inv a := by simp
  right_inv f := by simp
  map_mul' a b := by
    funext i
    refine Fin.cases ?_ (fun j => ?_) i <;> simp

end Split

theorem exists_equiv_of_splitting (k : ℕ) : ∀ (E : Type u) [CommGroup E] [Finite E],
    Nat.card E = k → (∀ x : E, x ^ p = 1) → ∃ n, Nonempty (E ≃* Power p n) := by
  induction k using Nat.strong_induction_on with | _ k ih =>
  intro E _ _ hk h
  rcases subsingleton_or_nontrivial E with hs | hn
  · have : Unique E := ⟨⟨1⟩, fun a => Subsingleton.elim _ _⟩
    exact ⟨0, ⟨MulEquiv.ofUnique⟩⟩
  obtain ⟨x, hx⟩ := exists_ne (1 : E)
  have ord : orderOf x = p := orderOf_eq_prime (h x) hx
  have : Nonempty {H : Subgroup E // H ⊓ zpowers x = ⊥} := ⟨⟨⊥, bot_inf_eq _⟩⟩
  obtain ⟨⟨H, meet⟩, largest⟩ := Finite.exists_max
    fun H : {H : Subgroup E // H ⊓ zpowers x = ⊥} => Nat.card H.1
  have join := sup_eq_top_of_largest h x H meet fun K hK => largest ⟨K, hK⟩
  let e := internalProduct (zpowers x) H (inf_comm H _ ▸ meet) join
  -- `|E| = p |H|`, so the induction applies to `H`
  have card : k = p * Nat.card H := by
    rw [← hk, ← Nat.card_congr e.toEquiv, Nat.card_prod, Nat.card_zpowers, ord]
  have pos : 0 < Nat.card H := Nat.card_pos
  obtain ⟨m, ⟨f⟩⟩ := ih (Nat.card H) (by nlinarith [hp.out.two_le]) H rfl
    fun y => Subtype.ext (h y)
  have c : zpowers x ≃* Multiplicative (ZMod p) :=
    (zmodMulEquivOfGenerator (g := (⟨x, mem_zpowers x⟩ : zpowers x))
      (fun ⟨_, k, hk⟩ => ⟨k, Subtype.ext (by simpa using hk)⟩)
      ((Nat.card_zpowers x).trans ord)).symm
  exact ⟨m + 1, ⟨e.symm.trans ((c.prodCongr f).trans (consPower p m))⟩⟩

/-- grp.pgroups.elementary-abelian-classification.proof-split-off-a-cyclic-factor. The same
statement, by induction on the order: a subgroup of largest order among those that avoid a given
`x ≠ 1` is a complement of `⟨x⟩`. -/
theorem split_off_a_cyclic_factor {E : Type u} [CommGroup E] [Finite E]
    (h : ∀ x : E, x ^ p = 1) :
    ∃ n, Nat.card E = p ^ n ∧ Nonempty (E ≃* Power p n) ∧
      (∀ m, Nonempty (E ≃* Power p m) → m = n) ∧
      (∀ _ : Module (ZMod p) (Additive E), finrank (ZMod p) (Additive E) = n) ∧
      ∀ (E' : Type v) [CommGroup E'] [Finite E'], (∀ x : E', x ^ p = 1) →
        (Nonempty (E ≃* E') ↔ Nat.card E = Nat.card E') :=
  of_exists (exists_equiv_of_splitting _ E rfl h)
    fun E' _ _ h' => exists_equiv_of_splitting _ E' rfl h'

end Arche.Lessons.PGroups.ElementaryAbelianClassification
