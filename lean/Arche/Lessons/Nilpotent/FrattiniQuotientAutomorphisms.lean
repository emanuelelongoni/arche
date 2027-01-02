import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Module.ZMod
import Mathlib.GroupTheory.Frattini
import Mathlib.GroupTheory.GroupAction.Quotient
import Mathlib.GroupTheory.Nilpotent
import Mathlib.GroupTheory.PGroup
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
import Mathlib.Tactic

namespace Arche.Lessons.Nilpotent.FrattiniQuotientAutomorphisms

open Subgroup
open scoped MatrixGroups

/-! ### What both proofs use -/

variable {P : Type*} [Group P]

/-- An automorphism `a` of `P` induces the automorphism `xΦ ↦ a(x)Φ` of `P/Φ(P)`; this is a
homomorphism. -/
def induced (P : Type*) [Group P] : MulAut P →* MulAut (P ⧸ frattini P) where
  toFun a := QuotientGroup.congr _ _ a (characteristic_iff_map_eq.1 inferInstance a)
  map_one' := by
    ext x
    obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective x
    rfl
  map_mul' a b := by
    ext x
    obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective x
    rfl

theorem induced_mk (a : MulAut P) (x : P) :
    induced P a (x : P ⧸ frattini P) = (a x : P ⧸ frattini P) := rfl

/-- The automorphisms of `P` inducing the identity on `P/Φ(P)`. -/
abbrev K (P : Type*) [Group P] : Subgroup (MulAut P) := (induced P).ker

theorem mem_K {a : MulAut P} :
    a ∈ K P ↔ ∀ x : P, (a x : P ⧸ frattini P) = (x : P ⧸ frattini P) := by
  rw [MonoidHom.mem_ker, DFunLike.ext_iff]
  exact ⟨fun h x => h x, fun h y => QuotientGroup.induction_on y h⟩

/-- Burnside's basis theorem in the form used: a subgroup that meets every coset of `Φ(P)` is `P`. -/
theorem eq_top_of_meets [Finite P] (H : Subgroup P)
    (h : ∀ x : P, ∃ y ∈ H, (y : P ⧸ frattini P) = x) : H = ⊤ := by
  refine frattini_nongenerating (eq_top_iff.2 fun x _ => ?_)
  obtain ⟨y, hy, e⟩ := h x
  rw [← mul_inv_cancel_left y x]
  exact mul_mem_sup hy (QuotientGroup.eq.1 e)

/-- The number of elements of a coset of `Φ(P)`. -/
theorem card_coset (x : P) :
    Nat.card {y : P // (y : P ⧸ frattini P) = x} = Nat.card (frattini P) := by
  refine Nat.card_congr ⟨fun y => ⟨x⁻¹ * y, QuotientGroup.eq.1 y.2.symm⟩,
    fun f => ⟨x * f, by simp⟩, fun y => by simp, fun f => by simp⟩

/-! ### Proof A: lifts of a basis -/

section elementary
variable {p : ℕ} [hp : Fact p.Prime] {Q : Type*}

/-- The automorphisms of an abelian group that is a vector space over the field with `p` elements are
the invertible linear maps. -/
def autEquivLinear [CommGroup Q] [Module (ZMod p) (Additive Q)] :
    MulAut Q ≃* (Additive Q ≃ₗ[ZMod p] Additive Q) where
  toFun a := { MulEquiv.toAdditive a with map_smul' := ZMod.map_smul (MulEquiv.toAdditive a) }
  invFun f := MulEquiv.toAdditive.symm f.toAddEquiv
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' _ _ := by ext; rfl

theorem elementary_of_module [CommGroup Q] [Finite Q] [Module (ZMod p) (Additive Q)] {d : ℕ}
    (hd : Nat.card Q = p ^ d) :
    Nonempty (MulAut Q ≃* GL (Fin d) (ZMod p)) ∧
      ∃ x : Fin d → Q, closure (Set.range x) = ⊤ := by
  have : Finite (Additive Q) := inferInstanceAs (Finite Q)
  have : Module.Finite (ZMod p) (Additive Q) := Module.Finite.of_finite
  have dim : Module.finrank (ZMod p) (Additive Q) = d := by
    have h := Module.natCard_eq_pow_finrank (K := ZMod p) (V := Additive Q)
    rw [Nat.card_zmod] at h
    exact Nat.pow_right_injective hp.out.two_le (h.symm.trans hd)
  let b : Module.Basis (Fin d) (ZMod p) (Additive Q) := Module.finBasisOfFinrankEq _ _ dim
  constructor
  · exact ⟨(autEquivLinear (p := p)).trans
      ((LinearMap.GeneralLinearGroup.generalLinearEquiv _ _).symm.trans
        (Matrix.GeneralLinearGroup.toLin' b).symm)⟩
  · refine ⟨fun i => (b i).toMul, (eq_top_iff' _).2 fun q => ?_⟩
    let W : Submodule (ZMod p) (Additive Q) :=
      AddSubgroup.toZModSubmodule p (toAddSubgroup (closure (Set.range fun i => (b i).toMul)))
    have : Submodule.span (ZMod p) (Set.range b) ≤ W := by
      rw [Submodule.span_le]
      rintro _ ⟨i, rfl⟩
      exact Subgroup.subset_closure (G := Q) ⟨i, rfl⟩
    exact this (b.span_eq ▸ Submodule.mem_top (x := Additive.ofMul q))

/-- An elementary abelian group of order `p ^ d` is a vector space of dimension `d` over the field
with `p` elements: its automorphism group is `GL_d`, and a basis gives `d` generators. -/
theorem elementary [Group Q] [Finite Q] (hc : ∀ x y : Q, x * y = y * x) (he : ∀ x : Q, x ^ p = 1)
    {d : ℕ} (hd : Nat.card Q = p ^ d) :
    Nonempty (MulAut Q ≃* GL (Fin d) (ZMod p)) ∧
      ∃ x : Fin d → Q, closure (Set.range x) = ⊤ := by
  let _ : CommGroup Q := { (inferInstance : Group Q) with mul_comm := hc }
  let _ : Module (ZMod p) (Additive Q) := AddCommGroup.zmodModule fun x => he x.toMul
  exact elementary_of_module hd

end elementary

section
variable [Finite P] {p : ℕ} [hp : Fact p.Prime]

omit [Finite P] in
theorem mem_frattini {x : P} (h : ∀ M : Subgroup P, IsCoatom M → x ∈ M) : x ∈ frattini P := by
  rw [← zpowers_le]
  exact le_iInf₂ fun M hM => zpowers_le.2 (h M hM)

/-- The Frattini quotient of a finite `p`-group is elementary abelian: a maximal subgroup is normal
of index `p`, so it contains the commutators and the `p`-th powers. -/
theorem frattini_quotient (hP : IsPGroup p P) :
    (∀ x y : P ⧸ frattini P, x * y = y * x) ∧ ∀ x : P ⧸ frattini P, x ^ p = 1 := by
  have := hP.isNilpotent
  have key (M : Subgroup P) (hM : IsCoatom M) : M.index = p ∧ M.Normal :=
    ⟨hP.isCoatom_iff_index_eq_prime.1 hM,
      Group.normalizerCondition_of_isNilpotent.normal_of_coatom M hM⟩
  constructor
  · intro x y
    obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective x
    obtain ⟨y, rfl⟩ := QuotientGroup.mk_surjective y
    refine QuotientGroup.eq.2 (mem_frattini fun M hM => ?_)
    obtain ⟨hi, hn⟩ := key M hM
    have : IsCyclic (P ⧸ M) := isCyclic_of_prime_card (p := p) hi
    exact QuotientGroup.eq.1 (mul_comm' (x : P ⧸ M) (y : P ⧸ M))
  · intro x
    obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective x
    refine (QuotientGroup.eq_one_iff (x ^ p)).2
      (mem_frattini fun M hM => ?_)
    obtain ⟨hi, hn⟩ := key M hM
    exact hi ▸ M.pow_index_mem x

/-- The tuples `(y_1, …, y_d)` with `y_k ∈ x_k Φ(P)`. -/
abbrev Lifts {d : ℕ} (x : Fin d → P) : Type _ :=
  ∀ k, {y : P // (y : P ⧸ frattini P) = x k}

/-- The group `K` acts on the tuples. -/
instance {d : ℕ} (x : Fin d → P) : MulAction (K P) (Lifts x) where
  smul a y k := ⟨a.1 (y k), (mem_K.1 a.2 _).trans (y k).2⟩
  one_smul _ := rfl
  mul_smul _ _ _ := rfl

/-- The bound of part 1: `K` acts freely on the lifts of a basis. -/
theorem card_K_dvd (x : Fin d → P) (hx : closure (Set.range fun k => (x k : P ⧸ frattini P)) = ⊤) :
    Nat.card (K P) ∣ Nat.card (frattini P) ^ d := by
  -- each tuple generates `P`
  have gen (y : Lifts x) : closure (Set.range fun k => (y k : P)) = ⊤ := by
    refine eq_top_of_meets _ fun g => ?_
    have h : (closure (Set.range fun k => (y k : P))).map (QuotientGroup.mk' (frattini P)) = ⊤ := by
      rw [MonoidHom.map_closure, ← hx, ← Set.range_comp]
      congr 2
      ext k
      exact (y k).2
    exact mem_map.1 (h ▸ mem_top (g : P ⧸ frattini P))
  -- every stabiliser is trivial
  have free (y : Lifts x) : MulAction.stabilizer (K P) y = ⊥ := by
    refine (eq_bot_iff_forall _).2 fun a ha => Subtype.ext (MulEquiv.ext fun g => ?_)
    have : closure (Set.range fun k => (y k : P)) ≤
        (a.1 : P ≃* P).toMonoidHom.eqLocus (MonoidHom.id P) := by
      rw [closure_le]
      rintro _ ⟨k, rfl⟩
      exact congrArg Subtype.val (congrFun (MulAction.mem_stabilizer_iff.1 ha) k)
    exact this (gen y ▸ mem_top g)
  -- the orbits partition the set of tuples, and each has `|K|` elements
  have h := Nat.card_congr (MulAction.selfEquivOrbitsQuotientProd free)
  rw [Nat.card_prod, Nat.card_pi, Finset.prod_congr rfl fun k _ => card_coset (x k),
    Finset.prod_const, Finset.card_univ, Fintype.card_fin] at h
  exact Dvd.intro_left _ h.symm

/-- Certificate for `grp.nilpotent.action-on-frattini-quotient.proof-count-lifts-of-a-basis`. -/
theorem countLifts {n d : ℕ} (hn : Nat.card P = p ^ n)
    (hd : Nat.card (P ⧸ frattini P) = p ^ d) :
    Nonempty (MulAut (P ⧸ frattini P) ≃* GL (Fin d) (ZMod p)) ∧
    (Nat.card (K P) ∣ p ^ (d * (n - d)) ∧ IsPGroup p (K P)) ∧
    (∀ a : MulAut P, (orderOf a).Coprime p →
      (∀ x : P, (a x : P ⧸ frattini P) = (x : P ⧸ frattini P)) → a = 1) ∧
    Nat.card (MulAut P) ∣ p ^ (d * (n - d)) * Nat.card (GL (Fin d) (ZMod p)) := by
  have hP : IsPGroup p P := IsPGroup.of_card hn
  obtain ⟨hc, he⟩ := frattini_quotient hP
  obtain ⟨⟨e⟩, q, hq⟩ := elementary hc he hd
  choose x hx using fun k => QuotientGroup.mk_surjective (q k)
  have cardΦ : Nat.card (frattini P) = p ^ (n - d) := by
    have h := card_eq_card_quotient_mul_card_subgroup (frattini P)
    rw [hn, hd] at h
    have le : d ≤ n := (Nat.pow_dvd_pow_iff_le_right hp.out.one_lt).1 (Dvd.intro _ h.symm)
    refine Nat.eq_of_mul_eq_mul_left (pow_pos hp.out.pos d) ?_
    rw [← h, ← pow_add, Nat.add_sub_cancel' le]
  have one : Nat.card (K P) ∣ p ^ (d * (n - d)) := by
    have := card_K_dvd x (by simpa only [hx] using hq)
    rwa [cardΦ, ← pow_mul, mul_comm] at this
  have pK : IsPGroup p (K P) := by
    obtain ⟨k, -, hk⟩ := (Nat.dvd_prime_pow hp.out).1 one
    exact IsPGroup.of_card hk
  refine ⟨⟨e⟩, ⟨one, pK⟩, fun a ha h => ?_, ?_⟩
  · -- the order of `a` divides a power of `p` and is prime to `p`
    have : orderOf a ∣ p ^ (d * (n - d)) :=
      (orderOf_mk a (mem_K.2 h) ▸ orderOf_dvd_natCard (⟨a, mem_K.2 h⟩ : K P)).trans one
    exact orderOf_eq_one_iff.1 (Nat.Coprime.eq_one_of_dvd (ha.pow_right _) this)
  · -- `|Aut P| = |K| |I|` for the image `I`
    have h := card_mul_index (K P)
    rw [index_ker] at h
    rw [← h, ← Nat.card_congr e.toEquiv]
    exact mul_dvd_mul one (card_subgroup_dvd_card _)

/-! ### Proof B: fixed points in each coset -/

/-- An automorphism of prime order `q ≠ p` does not induce the identity on `P/Φ(P)`. -/
theorem no_other_prime (hP : IsPGroup p P) {q : ℕ} (hq : q.Prime) (hqp : q ≠ p) (a : MulAut P)
    (ha : a ∈ K P) : orderOf a ≠ q := by
  intro oa
  have : Fact q.Prime := ⟨hq⟩
  have qg : IsPGroup q (zpowers a) := IsPGroup.of_card (n := 1) (by rw [Nat.card_zpowers, oa, pow_one])
  -- the subgroup of fixed points
  let C : Subgroup P := (a : P ≃* P).toMonoidHom.eqLocus (MonoidHom.id P)
  have top : C = ⊤ := by
    refine eq_top_of_meets C fun x => ?_
    -- `⟨a⟩` acts on the coset of `x`, whose order is a power of `p`
    let X := {y : P // (y : P ⧸ frattini P) = x}
    have hz (b : zpowers a) : b.1 ∈ K P := zpowers_le.2 ha b.2
    let _ : MulAction (zpowers a) X :=
      { smul := fun b y => ⟨b.1 y, (mem_K.1 (hz b) _).trans y.2⟩
        one_smul := fun _ => rfl
        mul_smul := fun _ _ _ => rfl }
    have nd : ¬ q ∣ Nat.card X := by
      obtain ⟨k, hk⟩ := IsPGroup.iff_card.1 (hP.to_subgroup (frattini P))
      rw [card_coset, hk]
      exact fun h => hqp ((Nat.prime_dvd_prime_iff_eq hq hp.out).1 (hq.dvd_of_dvd_pow h))
    obtain ⟨y, hy⟩ := qg.nonempty_fixed_point_of_prime_not_dvd_card X nd
    exact ⟨y, congrArg Subtype.val (hy ⟨a, mem_zpowers a⟩), y.2⟩
  have : a = 1 := MulEquiv.ext fun g => (top ▸ mem_top g : g ∈ C)
  rw [this, orderOf_one] at oa
  exact hq.one_lt.ne oa

/-- Certificate for
`grp.nilpotent.action-on-frattini-quotient.proof-fixed-points-in-each-coset-of-phi`, which proves
`grp.nilpotent.frattini-action-prime-support`. -/
theorem fixedPoints (hP : IsPGroup p P) :
    IsPGroup p (K P) ∧
    ∀ a : MulAut P, (∀ x : P, (a x : P ⧸ frattini P) = (x : P ⧸ frattini P)) →
      (orderOf a).Coprime p → a = 1 := by
  constructor
  · -- by Cauchy's theorem `p` is the only prime divisor of `|K|`
    refine IsPGroup.of_card (Nat.eq_prime_pow_of_unique_prime_dvd Nat.card_pos.ne' ?_)
    intro q hq hdvd
    have : Fact q.Prime := ⟨hq⟩
    obtain ⟨a, ha⟩ := exists_prime_orderOf_dvd_card' (G := K P) q hdvd
    by_contra hqp
    exact no_other_prime hP hq hqp a.1 a.2 ((orderOf_coe a).trans ha)
  · intro a h co
    by_contra ne
    -- a prime `q` dividing the order `m` of `a` gives `a ^ (m / q)` of order `q`
    obtain ⟨q, hq, hdvd⟩ := Nat.exists_prime_and_dvd fun e => ne (orderOf_eq_one_iff.1 e)
    refine no_other_prime hP hq ?_ (a ^ (orderOf a / q)) (pow_mem (mem_K.2 h) _)
      (orderOf_pow_orderOf_div (orderOf_pos a).ne' hdvd)
    rintro rfl
    exact hq.one_lt.ne' (Nat.eq_one_of_dvd_coprimes co hdvd dvd_rfl)

end

end Arche.Lessons.Nilpotent.FrattiniQuotientAutomorphisms
