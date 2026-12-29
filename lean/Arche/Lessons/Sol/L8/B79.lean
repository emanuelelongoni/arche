import Mathlib
import Arche.Lessons.CertFour.PermSmall.A4NoSix
import Arche.Lessons.Astra.ClassificationOrder1.Largest

/-!
Solutions of exercise 15 on characteristic subgroups and of exercises 1 to 7 on recognising a
product from inside.
-/

namespace Arche.Lessons.Sol.L8.B79

open Subgroup
open scoped Pointwise

abbrev C (n : ℕ) := Multiplicative (ZMod n)

theorem card_C (n : ℕ) [NeZero n] : Nat.card (C n) = n := by
  rw [Nat.card_eq_fintype_card, Fintype.card_multiplicative, ZMod.card]

/-- Internal direct product from two normal subgroups. -/
theorem internal {G : Type*} [Group G] [Finite G] (H K : Subgroup G) [H.Normal] [K.Normal]
    (d : Disjoint H K) (c : Nat.card H * Nat.card K = Nat.card G) :
    ∃ e : H × K ≃* G, ∀ h k, e (h, k) = h.1 * k.1 := by
  have comm : ∀ (h : H) (k : K), Commute (H.subtype h) (K.subtype k) := fun h k =>
    commute_of_normal_of_disjoint H K ‹_› ‹_› d _ _ h.2 k.2
  let f := H.subtype.noncommCoprod K.subtype comm
  have inj : Function.Injective f := by
    intro x y h
    exact mul_injective_of_disjoint d h
  have bij : Function.Bijective f := by
    rw [Nat.bijective_iff_injective_and_card, Nat.card_prod]
    exact ⟨inj, c⟩
  exact ⟨MulEquiv.ofBijective f bij, fun h k => rfl⟩

/-! ## Exercise 15 on characteristic subgroups -/

section Rule
universe u

/-- The rule of `x.tech.pass-through-a-characteristic-subgroup.15.solution`. -/
theorem rule (S : (X : Type u) → [Group X] → Subgroup X)
    (hS : ∀ (X Y : Type u) [Group X] [Group Y] (φ : X ≃* Y), (S X).map φ.toMonoidHom = S Y)
    (G : Type u) [Group G] (N : Subgroup G) [N.Normal] :
    (S N).Characteristic ∧ ((S N).map N.subtype).Normal ∧
      (N.Characteristic → ((S N).map N.subtype).Characteristic) := by
  have ch : (S N).Characteristic :=
    characteristic_iff_map_eq.mpr fun φ => hS N N φ
  refine ⟨ch, inferInstance, fun hN => ?_⟩
  refine characteristic_iff_map_eq.mpr fun φ => ?_
  have h : N.map φ.toMonoidHom = N := characteristic_iff_map_eq.mp hN φ
  let ψ : N ≃* N := (φ.subgroupMap N).trans (MulEquiv.subgroupCongr h)
  have comp : φ.toMonoidHom.comp N.subtype = N.subtype.comp ψ.toMonoidHom := by
    ext x; rfl
  rw [map_map, comp, ← map_map, hS N N ψ]

end Rule

abbrev A4 := alternatingGroup (Fin 4)
abbrev S4 := Equiv.Perm (Fin 4)

/-- The 3-cycle `(1 2 3)`. -/
def a : A4 := ⟨Equiv.swap 0 1 * Equiv.swap 1 2, by rw [Equiv.Perm.mem_alternatingGroup]; decide⟩
def u1 : A4 := ⟨Equiv.swap 0 1 * Equiv.swap 2 3, by rw [Equiv.Perm.mem_alternatingGroup]; decide⟩
def u2 : A4 := ⟨Equiv.swap 0 2 * Equiv.swap 1 3, by rw [Equiv.Perm.mem_alternatingGroup]; decide⟩
def u3 : A4 := ⟨Equiv.swap 0 3 * Equiv.swap 1 2, by rw [Equiv.Perm.mem_alternatingGroup]; decide⟩

theorem cardA4 : Nat.card A4 = 12 := by
  rw [Nat.card_eq_fintype_card]; decide

theorem orderA : orderOf a = 3 :=
  orderOf_eq_prime (by decide) (by decide)

theorem mem_a (x : A4) : x ∈ zpowers a ↔ x = 1 ∨ x = a ∨ x = a ^ 2 := by
  constructor
  · intro h
    rw [← (isOfFinOrder_of_finite a).mem_powers_iff_mem_zpowers,
      (isOfFinOrder_of_finite a).mem_powers_iff_mem_range_orderOf, orderA] at h
    simp only [Finset.mem_image, Finset.mem_range] at h
    obtain ⟨n, hn, rfl⟩ := h
    interval_cases n <;> simp
  · rintro (rfl | rfl | rfl)
    exacts [one_mem _, mem_zpowers _, pow_mem (mem_zpowers _) _]

theorem cardH : Nat.card (zpowers a) = 3 := by rw [Nat.card_zpowers, orderA]

theorem notNormalS4 : ¬ ((zpowers a).map A4.subtype).Normal := by
  intro h
  have m : (a : S4) ∈ (zpowers a).map A4.subtype := ⟨a, mem_zpowers a, rfl⟩
  obtain ⟨y, hy, e⟩ := h.conj_mem _ m (Equiv.swap 2 3)
  change (y : S4) = Equiv.swap 2 3 * (a : S4) * (Equiv.swap 2 3)⁻¹ at e
  rcases (mem_a y).mp hy with rfl | rfl | rfl <;> revert e <;> decide

theorem sylowH : ∃ P : Sylow 3 A4, (P : Subgroup A4) = zpowers a := by
  have : Fact (Nat.Prime 3) := ⟨by decide⟩
  have hp : IsPGroup 3 (zpowers a) := IsPGroup.of_card (n := 1) (by rw [cardH]; rfl)
  obtain ⟨P, hP⟩ := hp.exists_le_sylow
  refine ⟨P, (eq_of_le_of_card_ge hP ?_).symm⟩
  obtain ⟨k, hk⟩ := IsPGroup.iff_card.mp P.isPGroup
  have d := card_subgroup_dvd_card (P : Subgroup A4)
  rw [hk, cardA4] at d
  have : k ≤ 1 := by
    by_contra c
    have : 3 ^ 2 ∣ 12 := dvd_trans (pow_dvd_pow 3 (by omega : 2 ≤ k)) d
    norm_num at this
  rw [hk, cardH]
  calc 3 ^ k ≤ 3 ^ 1 := Nat.pow_le_pow_right (by norm_num) this
    _ = 3 := rfl

theorem maximalH : IsCoatom (zpowers a) := by
  constructor
  · intro h
    have := cardH
    rw [h, card_top, cardA4] at this
    omega
  · intro K hK
    have d3 := card_dvd_of_le hK.le
    rw [cardH] at d3
    have d12 := card_subgroup_dvd_card K
    rw [cardA4] at d12
    have n6 : Nat.card K ≠ 6 :=
      Arche.Lessons.CertFour.PermSmall.A4NoSix.bySquares.2.1 K
    have n3 : Nat.card K ≠ 3 := fun c =>
      hK.ne (eq_of_le_of_card_ge hK.le (by rw [c, cardH]))
    have : Nat.card K = 12 := by
      have := Nat.le_of_dvd (by norm_num) d12
      interval_cases h : Nat.card K <;> omega
    exact eq_top_of_card_eq K (this.trans cardA4.symm)

theorem centraliserH : centralizer {a} = zpowers a := by
  have key : ∀ x : A4, a * x = x * a ↔ x = 1 ∨ x = a ∨ x = a ^ 2 := by decide
  ext x
  rw [mem_centralizer_singleton_iff, mem_a, ← key]
  exact eq_comm

theorem normaliserH : normalizer (zpowers a : Set A4) = zpowers a := by
  have key : ∀ x : A4, (x * a * x⁻¹ = 1 ∨ x * a * x⁻¹ = a ∨ x * a * x⁻¹ = a ^ 2) →
      (x = 1 ∨ x = a ∨ x = a ^ 2) := by decide
  apply le_antisymm
  · intro x hx
    exact (mem_a x).mpr (key x ((mem_a _).mp ((mem_normalizer_iff.mp hx a).mp (mem_zpowers a))))
  · exact le_normalizer

def V : Subgroup A4 where
  carrier := {x | x * x = 1}
  one_mem' := one_mul 1
  mul_mem' := by
    intro x y hx hy
    have key : ∀ x y : A4, x * x = 1 → y * y = 1 → (x * y) * (x * y) = 1 := by decide
    exact key x y hx hy
  inv_mem' := by
    intro x hx
    change x⁻¹ * x⁻¹ = 1
    rw [← mul_inv_rev, hx, inv_one]

instance : DecidablePred (· ∈ V) := fun x => inferInstanceAs (Decidable (x * x = 1))

instance : V.Normal := ⟨fun x hx g => by
  change (g * x * g⁻¹) * (g * x * g⁻¹) = 1
  have : (g * x * g⁻¹) * (g * x * g⁻¹) = g * (x * x) * g⁻¹ := by group
  rw [this, show x * x = 1 from hx]; group⟩

theorem cardV : Nat.card V = 4 := by
  rw [Nat.card_eq_fintype_card]; decide

def v1 : V := ⟨u1, show u1 * u1 = 1 by decide⟩
def v2 : V := ⟨u2, show u2 * u2 = 1 by decide⟩
def v3 : V := ⟨u3, show u3 * u3 = 1 by decide⟩

theorem V_cases : ∀ x : V, x = 1 ∨ x = v1 ∨ x = v2 ∨ x = v3 := by decide

theorem cardv (v : V) (h : v ^ 2 = 1) (n : v ≠ 1) : Nat.card (zpowers v) = 2 := by
  rw [Nat.card_zpowers]
  exact orderOf_eq_prime h n

theorem of_card_two (M : Subgroup V) (h : Nat.card M = 2) :
    M = zpowers v1 ∨ M = zpowers v2 ∨ M = zpowers v3 := by
  have : Nontrivial M := Finite.one_lt_card_iff_nontrivial.mp (by omega)
  obtain ⟨x, hx⟩ := exists_ne (1 : M)
  have hx' : (x : V) ≠ 1 := fun c => hx (Subtype.ext c)
  have key : ∀ v : V, v ^ 2 = 1 → v ≠ 1 → (x : V) = v → M = zpowers v := by
    intro v h2 n e
    symm
    apply eq_of_le_of_card_ge
    · rw [zpowers_le, ← e]; exact x.2
    · rw [cardv v h2 n, h]
  rcases V_cases x with c | c | c | c
  · exact absurd c hx'
  · exact Or.inl (key v1 (by decide) (by decide) c)
  · exact Or.inr (Or.inl (key v2 (by decide) (by decide) c))
  · exact Or.inr (Or.inr (key v3 (by decide) (by decide) c))

theorem coatomV (M : Subgroup V) : IsCoatom M ↔ Nat.card M = 2 := by
  have p2 : ∀ K : Subgroup V, Nat.card K = 1 ∨ Nat.card K = 2 ∨ Nat.card K = 4 := by
    intro K
    have d := card_subgroup_dvd_card K
    rw [cardV] at d
    have := Nat.le_of_dvd (by norm_num) d
    have : 0 < Nat.card K := Nat.card_pos
    interval_cases h : Nat.card K <;> omega
  have up : ∀ K L : Subgroup V, K < L → Nat.card K < Nat.card L := by
    intro K L h
    by_contra c
    exact h.ne (eq_of_le_of_card_ge h.le (by omega))
  constructor
  · intro h
    rcases p2 M with c | c | c
    · have b : M = ⊥ := eq_bot_of_card_eq M c
      have c1 : Nat.card (zpowers v1) = 2 := cardv v1 (by decide) (by decide)
      have : M < zpowers v1 := by
        rw [b, bot_lt_iff_ne_bot]
        intro e
        rw [e, card_bot] at c1
        omega
      have t := h.2 _ this
      rw [t, card_top, cardV] at c1
      omega
    · exact c
    · exact absurd (eq_top_of_card_eq M (c.trans cardV.symm)) h.1
  · intro h
    constructor
    · intro t
      rw [t, card_top, cardV] at h
      omega
    · intro K hK
      have := up _ _ hK
      rcases p2 K with c | c | c
      · omega
      · omega
      · exact eq_top_of_card_eq K (c.trans cardV.symm)

theorem conj_line (v w : V) (e : a * (v : A4) * a⁻¹ = (w : A4)) :
    ((zpowers v).map V.subtype).map (MulAut.conj a).toMonoidHom = (zpowers w).map V.subtype := by
  rw [MonoidHom.map_zpowers, MonoidHom.map_zpowers, MonoidHom.map_zpowers]
  exact congrArg zpowers e

universe w in
/-- `x.tech.pass-through-a-characteristic-subgroup.15.solution` -/
theorem char15 :
    -- (a), (c), (e), (f): always normal
    (∀ (G : Type*) [Group G] [Finite G] (N : Subgroup G) [N.Normal],
      ((center N).map N.subtype).Normal ∧
      (∀ p : ℕ, p.Prime → ((⨅ P : Sylow p N, (P : Subgroup N)).map N.subtype).Normal) ∧
      ((⨅ M : {M : Subgroup N // IsCoatom M}, M.1).map N.subtype).Normal ∧
      ((closure {x : N | orderOf x = 2}).map N.subtype).Normal) ∧
    -- (b), (d), (g), (h): one witness for all four, `N = A₄` in `S₄`
    (A4.Normal ∧ orderOf a = 3 ∧ (a : S4) = Equiv.swap 0 1 * Equiv.swap 1 2 ∧
      (∃ P : Sylow 3 A4, (P : Subgroup A4) = zpowers a) ∧
      IsCoatom (zpowers a) ∧
      centralizer {a} = zpowers a ∧
      normalizer (zpowers a : Set A4) = zpowers a ∧
      ¬ ((zpowers a).map A4.subtype).Normal ∧
      -- conjugation by `(3 4)` sends `(1 2 3)` to `(1 2 4)`, outside the subgroup
      Equiv.swap (2 : Fin 4) 3 * (a : S4) * (Equiv.swap 2 3)⁻¹
        = Equiv.swap 0 1 * Equiv.swap 1 3 ∧
      Equiv.swap (0 : Fin 4) 1 * Equiv.swap 1 3 ∉ (zpowers a).map A4.subtype ∧
      (Finset.univ.image fun x : A4 => x * a * x⁻¹).card = 4 ∧
      (normalizer (zpowers a : Set A4)).index = 4 ∧ Nat.card (Sylow 3 A4) = 4) ∧
    -- second witness for (d): `N = V₄` in `G = A₄`
    (V.Normal ∧ Nat.card V = 4 ∧ (∀ M : Subgroup V, IsCoatom M ↔ Nat.card M = 2) ∧
      (∀ M : Subgroup V, IsCoatom M → ¬ (M.map V.subtype).Normal) ∧
      ∃ M1 M2 M3 : Subgroup V, M1 ≠ M2 ∧ M2 ≠ M3 ∧ M1 ≠ M3 ∧
        (∀ M : Subgroup V, IsCoatom M ↔ M = M1 ∨ M = M2 ∨ M = M3) ∧
        (M1.map V.subtype).map (MulAut.conj a).toMonoidHom = M2.map V.subtype ∧
        (M2.map V.subtype).map (MulAut.conj a).toMonoidHom = M3.map V.subtype ∧
        (M3.map V.subtype).map (MulAut.conj a).toMonoidHom = M1.map V.subtype) ∧
    -- what the other cases have in common: an automorphism carries the choice with it
    (∀ (X : Type*) [Group X] (φ : X ≃* X),
      (∀ x : X, (centralizer {x}).map φ.toMonoidHom = centralizer {φ x}) ∧
      (∀ H : Subgroup X, (normalizer (H : Set X)).map φ.toMonoidHom
        = normalizer (H.map φ.toMonoidHom : Set X)) ∧
      (∀ M : Subgroup X, IsCoatom M → IsCoatom (M.map φ.toMonoidHom)) ∧
      (∀ (p : ℕ) (P : Sylow p X), ∃ Q : Sylow p X, (Q : Subgroup X)
        = (P : Subgroup X).map φ.toMonoidHom)) ∧
    (∀ (G : Type*) [Group G] [Finite G] (N : Subgroup G) [N.Normal] [Group.IsNilpotent N]
      (p : ℕ) [Fact p.Prime] (P : Sylow p N), ((P : Subgroup N).map N.subtype).Normal) ∧
    -- subgroups described with `G`
    (∀ (G : Type*) [Group G] (N : Subgroup G) [N.Normal],
      (N ⊓ center G).Normal ∧ (⁅(⊤ : Subgroup G), N⁆).Normal) ∧
    -- the rule
    (∀ (S : (X : Type w) → [Group X] → Subgroup X),
      (∀ (X Y : Type w) [Group X] [Group Y] (φ : X ≃* Y), (S X).map φ.toMonoidHom = S Y) →
      ∀ (G : Type w) [Group G] (N : Subgroup G) [N.Normal],
        (S N).Characteristic ∧ ((S N).map N.subtype).Normal ∧
          (N.Characteristic → ((S N).map N.subtype).Characteristic)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, fun S hS G _ N _ => rule S hS G N⟩
  · intro G _ _ N _
    refine ⟨inferInstance, fun p hp => ?_, ?_, ?_⟩
    · have : (⨅ P : Sylow p N, (P : Subgroup N)).Characteristic := by
        refine characteristic_iff_le_comap.mpr fun φ x hx => ?_
        rw [mem_comap, mem_iInf]
        intro Q
        have := (mem_iInf.mp hx) ((φ : MulAut N)⁻¹ • Q)
        exact mem_inv_pointwise_smul_iff.mp this
      infer_instance
    · have e : (⨅ M : {M : Subgroup N // IsCoatom M}, M.1) = frattini N := by
        rw [frattini, Order.radical, iInf_subtype]
        rfl
      rw [e]
      infer_instance
    · have : (closure {x : N | orderOf x = 2}).Characteristic := by
        refine characteristic_iff_le_comap.mpr fun φ => ?_
        rw [closure_le]
        intro x hx
        change φ x ∈ closure {x : N | orderOf x = 2}
        apply Subgroup.subset_closure
        change orderOf (φ x) = 2
        rw [MulEquiv.orderOf_eq]
        exact hx
      infer_instance
  · have idx : (zpowers a).index = 4 := by
      have := (zpowers a).index_mul_card
      rw [cardH, cardA4] at this
      omega
    have : Fact (Nat.Prime 3) := ⟨by decide⟩
    have n4 : Nat.card (Sylow 3 A4) = 4 := by
      obtain ⟨P, hP⟩ := sylowH
      rw [P.card_eq_index_normalizer]
      change (normalizer ((P : Subgroup A4) : Set A4)).index = 4
      rw [hP, normaliserH, idx]
    refine ⟨inferInstance, orderA, rfl, sylowH, maximalH, centraliserH, normaliserH, notNormalS4,
      by decide, ?_, by decide, by rw [normaliserH, idx], n4⟩
    rintro ⟨y, hy, e⟩
    change (y : S4) = _ at e
    rcases (mem_a y).mp hy with rfl | rfl | rfl <;> revert e <;> decide
  · have c1 : Nat.card (zpowers v1) = 2 := cardv v1 (by decide) (by decide)
    have c2 : Nat.card (zpowers v2) = 2 := cardv v2 (by decide) (by decide)
    have c3 : Nat.card (zpowers v3) = 2 := cardv v3 (by decide) (by decide)
    have r1 : ((zpowers v1).map V.subtype).map (MulAut.conj a).toMonoidHom
        = (zpowers v3).map V.subtype := conj_line v1 v3 (by decide)
    have r3 : ((zpowers v3).map V.subtype).map (MulAut.conj a).toMonoidHom
        = (zpowers v2).map V.subtype := conj_line v3 v2 (by decide)
    have r2 : ((zpowers v2).map V.subtype).map (MulAut.conj a).toMonoidHom
        = (zpowers v1).map V.subtype := conj_line v2 v1 (by decide)
    have ne : ∀ v w : V, v ≠ 1 → w ≠ v → w ^ 2 = 1 → v ^ 2 = 1 → zpowers v ≠ zpowers w := by
      intro v w nv wv hw hv e
      have : w ∈ zpowers v := e ▸ mem_zpowers w
      rw [← (isOfFinOrder_of_finite v).mem_powers_iff_mem_zpowers,
        (isOfFinOrder_of_finite v).mem_powers_iff_mem_range_orderOf,
        orderOf_eq_prime hv nv] at this
      simp only [Finset.mem_image, Finset.mem_range] at this
      obtain ⟨n, hn, h⟩ := this
      interval_cases n
      · rw [pow_zero] at h
        subst h
        have : Nat.card (zpowers (1 : V)) = 2 := by
          rw [← e]; exact cardv v hv nv
        rw [zpowers_one_eq_bot, card_bot] at this
        omega
      · rw [pow_one] at h
        exact wv h.symm
    have not : ∀ v : V, (a * (v : A4) * a⁻¹ ≠ 1) → (a * (v:A4) * a⁻¹ ≠ (v : A4)) → v ^ 2 = 1 →
        v ≠ 1 → ¬ ((zpowers v).map V.subtype).Normal := by
      intro v h1 h2 hv nv h
      obtain ⟨y, hy, e⟩ := h.conj_mem _ ⟨v, mem_zpowers v, rfl⟩ a
      change (y : A4) = a * (v : A4) * a⁻¹ at e
      change y ∈ zpowers v at hy
      rw [← (isOfFinOrder_of_finite v).mem_powers_iff_mem_zpowers,
        (isOfFinOrder_of_finite v).mem_powers_iff_mem_range_orderOf,
        orderOf_eq_prime hv nv] at hy
      simp only [Finset.mem_image, Finset.mem_range] at hy
      obtain ⟨n, hn, rfl⟩ := hy
      interval_cases n
      · rw [pow_zero] at e
        exact h1 e.symm
      · rw [pow_one] at e
        exact h2 e.symm
    refine ⟨inferInstance, cardV, coatomV, ?_, zpowers v1, zpowers v3, zpowers v2,
      ne v1 v3 (by decide) (by decide) (by decide) (by decide),
      ne v3 v2 (by decide) (by decide) (by decide) (by decide),
      ne v1 v2 (by decide) (by decide) (by decide) (by decide), ?_, r1, r3, r2⟩
    · intro M hM
      rcases of_card_two M ((coatomV M).mp hM) with rfl | rfl | rfl
      · exact not v1 (by decide) (by decide) (by decide) (by decide)
      · exact not v2 (by decide) (by decide) (by decide) (by decide)
      · exact not v3 (by decide) (by decide) (by decide) (by decide)
    · intro M
      rw [coatomV]
      constructor
      · intro h
        rcases of_card_two M h with h | h | h
        exacts [Or.inl h, Or.inr (Or.inr h), Or.inr (Or.inl h)]
      · rintro (rfl | rfl | rfl)
        exacts [c1, c3, c2]
  · intro X _ φ
    refine ⟨fun x => ?_, fun H => ?_, fun M hM => ?_, fun p P => ?_⟩
    · ext y
      rw [mem_map_equiv, mem_centralizer_singleton_iff, mem_centralizer_singleton_iff,
        commute_iff_eq, commute_iff_eq]
      constructor
      · intro h
        have := congrArg φ h
        simpa using this
      · intro h
        apply φ.injective
        simpa using h
    · exact map_equiv_normalizer_eq H φ
    · exact (OrderIso.isCoatom_iff φ.mapSubgroup M).mpr hM
    · refine ⟨(φ : MulAut X) • P, ?_⟩
      rfl
  · intro G _ _ N _ _ p _ P
    have hP : (P : Subgroup N).Normal := by
      have h := ((Group.isNilpotent_of_finite_tfae (G := N)).out 1 4).mp ‹_›
      exact h p inferInstance P
    have := Sylow.characteristic_of_normal P hP
    infer_instance
  · intro G _ N _
    exact ⟨inferInstance, inferInstance⟩

/-! ## Exercise 1: units modulo 20 -/

def t3 : (ZMod 20)ˣ := ⟨3, 7, by decide, by decide⟩
def t11 : (ZMod 20)ˣ := ⟨11, 11, by decide, by decide⟩

/-- `x.tech.recognise-a-product-from-inside.01.solution` -/
theorem units20 :
    (∀ x : ZMod 20, IsUnit x ↔ x ∈ ({1, 3, 7, 9, 11, 13, 17, 19} : Finset (ZMod 20))) ∧
    Nat.card (ZMod 20)ˣ = 8 ∧
    ((t3 : ZMod 20) = 3 ∧ (t11 : ZMod 20) = 11) ∧
    orderOf t3 = 4 ∧ orderOf t11 = 2 ∧
    (∀ u : (ZMod 20)ˣ, u ∈ zpowers t3 ↔ (u : ZMod 20) ∈ ({1, 3, 9, 7} : Finset (ZMod 20))) ∧
    (∀ u : (ZMod 20)ˣ, u ∈ zpowers t11 ↔ (u : ZMod 20) ∈ ({1, 11} : Finset (ZMod 20))) ∧
    Disjoint (zpowers t3) (zpowers t11) ∧
    (∃ e : zpowers t3 × zpowers t11 ≃* (ZMod 20)ˣ, ∀ h k, e (h, k) = h.1 * k.1) ∧
    Nonempty ((ZMod 20)ˣ ≃* C 4 × C 2) ∧
    (∀ u : (ZMod 20)ˣ, u ^ 4 = 1) ∧
    ¬ IsCyclic (ZMod 20)ˣ := by
  have c8 : Nat.card (ZMod 20)ˣ = 8 := by
    rw [Nat.card_eq_fintype_card, ZMod.card_units_eq_totient]; decide
  have o3 : orderOf t3 = 4 := by
    have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    exact orderOf_eq_prime_pow (p := 2) (n := 1) (by decide) (by decide)
  have o11 : orderOf t11 = 2 := orderOf_eq_prime (by decide) (by decide)
  have m : ∀ (g : (ZMod 20)ˣ) (u), u ∈ zpowers g ↔ u ∈ (Finset.range (orderOf g)).image (g ^ ·) := by
    intro g u
    rw [← (isOfFinOrder_of_finite g).mem_powers_iff_mem_zpowers,
      (isOfFinOrder_of_finite g).mem_powers_iff_mem_range_orderOf]
  have m3 : ∀ u : (ZMod 20)ˣ, u ∈ zpowers t3 ↔
      (u : ZMod 20) ∈ ({1, 3, 9, 7} : Finset (ZMod 20)) := by
    intro u
    rw [m, o3]
    revert u
    decide
  have m11 : ∀ u : (ZMod 20)ˣ, u ∈ zpowers t11 ↔
      (u : ZMod 20) ∈ ({1, 11} : Finset (ZMod 20)) := by
    intro u
    rw [m, o11]
    revert u
    decide
  have d : Disjoint (zpowers t3) (zpowers t11) := by
    rw [disjoint_def]
    intro u h1 h2
    rw [m3] at h1
    rw [m11] at h2
    revert u
    decide
  have e := internal (zpowers t3) (zpowers t11) d
    (by rw [Nat.card_zpowers, Nat.card_zpowers, o3, o11, c8])
  have iso : Nonempty ((ZMod 20)ˣ ≃* C 4 × C 2) := by
    obtain ⟨e, -⟩ := e
    have h4 : zpowers t3 ≃* C 4 :=
      mulEquivOfCyclicCardEq (by rw [Nat.card_zpowers, o3, card_C])
    have h2 : zpowers t11 ≃* C 2 :=
      mulEquivOfCyclicCardEq (by rw [Nat.card_zpowers, o11, card_C])
    exact ⟨e.symm.trans (h4.prodCongr h2)⟩
  have p4 : ∀ u : (ZMod 20)ˣ, u ^ 4 = 1 := by decide
  refine ⟨by decide, c8, ⟨rfl, rfl⟩, o3, o11, m3, m11, d, e, iso, p4, fun h => ?_⟩
  obtain ⟨g, hg⟩ := h.exists_ofOrder_eq_natCard
  rw [c8] at hg
  have := orderOf_dvd_of_pow_eq_one (p4 g)
  rw [hg] at this
  exact absurd this (by decide)

/-! ## Exercise 2: `S₄` and `A₄ × C₂` -/

theorem center_S4 : center S4 = ⊥ := by
  rw [eq_bot_iff]
  intro x hx
  have key : ∀ x : S4, (∀ g : S4, g * x = x * g) → x = 1 := by decide
  exact key x (mem_center_iff.mp hx)

theorem no_normal_two (K : Subgroup S4) [K.Normal] : Nat.card K ≠ 2 := by
  intro h
  obtain ⟨x, y, hxy, hu⟩ := Nat.card_eq_two_iff.mp h
  have : ∃ z : K, z ≠ 1 ∧ ∀ w : K, w ≠ 1 → w = z := by
    have all : ∀ w : K, w = x ∨ w = y := fun w => by
      have : w ∈ ({x, y} : Set K) := by rw [hu]; trivial
      simpa using this
    rcases all 1 with c | c
    · refine ⟨y, fun e => hxy (c.symm.trans e.symm), fun w hw => ?_⟩
      rcases all w with d | d
      · exact absurd (d.trans c.symm) hw
      · exact d
    · refine ⟨x, fun e => hxy (e.trans c), fun w hw => ?_⟩
      rcases all w with d | d
      · exact d
      · exact absurd (d.trans c.symm) hw
  obtain ⟨z, hz, uniq⟩ := this
  have zc : (z : S4) ∈ center S4 := by
    rw [mem_center_iff]
    intro g
    have c : g * (z : S4) * g⁻¹ ∈ K := ‹K.Normal›.conj_mem _ z.2 g
    have ne : (⟨_, c⟩ : K) ≠ 1 := by
      intro e
      have e' : g * (z : S4) * g⁻¹ = 1 := congrArg Subtype.val e
      exact hz (Subtype.ext (conj_eq_one_iff.mp e'))
    have := congrArg Subtype.val (uniq _ ne)
    change g * (z : S4) * g⁻¹ = z at this
    exact mul_inv_eq_iff_eq_mul.mp this
  rw [center_S4, mem_bot] at zc
  exact hz (Subtype.ext zc)

/-- `x.tech.recognise-a-product-from-inside.02.solution` -/
theorem s4product :
    center S4 = ⊥ ∧
    (∀ K : Subgroup S4, K.Normal → Nat.card K ≠ 2) ∧
    -- (a) false
    (¬ ∃ K : Subgroup S4, Nat.card K = 2 ∧ A4.Normal ∧ K.Normal ∧ Disjoint A4 K ∧ A4 ⊔ K = ⊤) ∧
    -- the semidirect product
    (A4.Normal ∧ A4.index = 2 ∧ Nat.card (zpowers (Equiv.swap (0 : Fin 4) 1)) = 2 ∧
      A4.IsComplement' (zpowers (Equiv.swap (0 : Fin 4) 1))) ∧
    -- (b) false
    IsEmpty (A4 × C 2 ≃* S4) ∧
    (∀ x : C 2, ((1 : A4), x) ∈ center (A4 × C 2)) ∧ Nat.card (C 2) = 2 := by
  have nn : ∀ K : Subgroup S4, K.Normal → Nat.card K ≠ 2 := fun K h => no_normal_two K
  have cen : ∀ x : C 2, ((1 : A4), x) ∈ center (A4 × C 2) := by
    intro x
    rw [mem_center_iff]
    intro g
    exact Prod.ext (by simp) (mul_comm _ _)
  have ct : Nat.card (zpowers (Equiv.swap (0 : Fin 4) 1)) = 2 := by
    rw [Nat.card_zpowers]
    exact orderOf_eq_prime (by decide) (by decide)
  have idx : A4.index = 2 := alternatingGroup.index_eq_two
  refine ⟨center_S4, nn, fun ⟨K, c, _, n, _⟩ => nn K n c,
    ⟨inferInstance, idx, ct, ?_⟩, ⟨fun θ => ?_⟩, cen, card_C 2⟩
  · apply isComplement'_of_card_mul_and_disjoint
    · rw [ct, cardA4, Nat.card_eq_fintype_card]; decide
    · rw [disjoint_def]
      intro x h1 h2
      rw [← (isOfFinOrder_of_finite _).mem_powers_iff_mem_zpowers,
        (isOfFinOrder_of_finite _).mem_powers_iff_mem_range_orderOf,
        orderOf_eq_prime (p := 2) (by decide) (by decide)] at h2
      simp only [Finset.mem_image, Finset.mem_range] at h2
      obtain ⟨n, hn, rfl⟩ := h2
      interval_cases n
      · simp
      · rw [pow_one, Equiv.Perm.mem_alternatingGroup] at h1
        exact absurd h1 (by decide)
  · let z : A4 × C 2 := (1, Multiplicative.ofAdd 1)
    have zc : z ∈ center (A4 × C 2) := cen _
    have : θ z ∈ center S4 := by
      rw [mem_center_iff]
      intro g
      have := congrArg θ (mem_center_iff.mp zc (θ.symm g))
      simpa using this
    rw [center_S4, mem_bot] at this
    have e : z = 1 := θ.injective (by rw [this, map_one])
    have := congrArg Prod.snd e
    exact absurd this (by decide)

/-! ## Exercise 3: order 99 -/

theorem sylow_one {G : Type*} [Group G] [Finite G] (p m k : ℕ) [Fact p.Prime]
    (hc : Nat.card G = p ^ k * m) (hm : ¬ p ∣ m)
    (h : ∀ d ∈ m.divisors, d % p = 1 → d = 1) :
    Nat.card (Sylow p G) = 1 ∧ ∀ P : Sylow p G, P.Normal ∧ Nat.card P = p ^ k := by
  have hp : p.Prime := Fact.out
  have m0 : m ≠ 0 := by rintro rfl; exact hm (dvd_zero _)
  have card : ∀ P : Sylow p G, Nat.card P = p ^ k := by
    intro P
    rw [P.card_eq_multiplicity, hc, Nat.factorization_mul (pow_ne_zero _ hp.ne_zero) m0,
      add_apply, Nat.factorization_pow_self hp, Nat.factorization_eq_zero_of_not_dvd hm,
      add_zero]
  have one : Nat.card (Sylow p G) = 1 := by
    obtain ⟨P⟩ : Nonempty (Sylow p G) := inferInstance
    have d : Nat.card (Sylow p G) ∣ m := by
      have h1 := P.card_dvd_index
      have h2 := (P : Subgroup G).card_mul_index
      rw [card P, hc] at h2
      rwa [Nat.eq_of_mul_eq_mul_left (pow_pos hp.pos k) h2] at h1
    refine h _ (Nat.mem_divisors.mpr ⟨d, m0⟩) ?_
    have := card_sylow_modEq_one p G
    rw [Nat.ModEq, Nat.mod_eq_of_lt hp.one_lt] at this
    exact this
  refine ⟨one, fun P => ⟨?_, card P⟩⟩
  have : Subsingleton (Sylow p G) := (Nat.card_eq_one_iff_unique.mp one).1
  exact P.normal_of_subsingleton

theorem two_gens {G : Type*} [Group G] [Finite G] (c : Nat.card G = 9) (nc : ¬ IsCyclic G)
    (com : ∀ x y : G, x * y = y * x) : Nonempty (G ≃* C 3 × C 3) := by
  have h3 : ∀ x : G, x ≠ 1 → orderOf x = 3 := by
    intro x hx
    have d : orderOf x ∣ 3 ^ 2 := by
      have := orderOf_dvd_natCard x; rwa [c] at this
    obtain ⟨k, hk, e⟩ := (Nat.dvd_prime_pow Nat.prime_three).mp d
    interval_cases k
    · exact absurd (orderOf_eq_one_iff.mp e) hx
    · exact e
    · exact absurd (isCyclic_of_orderOf_eq_card x (e.trans c.symm)) nc
  have : Nontrivial G := Finite.one_lt_card_iff_nontrivial.mp (by omega)
  obtain ⟨x, hx⟩ := exists_ne (1 : G)
  have cx : Nat.card (zpowers x) = 3 := by rw [Nat.card_zpowers, h3 x hx]
  obtain ⟨y, hy⟩ : ∃ y, y ∉ zpowers x := by
    by_contra h
    push Not at h
    have : zpowers x = ⊤ := eq_top_iff.mpr fun y _ => h y
    rw [this, card_top, c] at cx
    omega
  have y1 : y ≠ 1 := fun e => hy (e ▸ one_mem _)
  have cy : Nat.card (zpowers y) = 3 := by rw [Nat.card_zpowers, h3 y y1]
  have norm : ∀ H : Subgroup G, H.Normal := fun H => ⟨fun n hn g => by
    rw [com g n, mul_inv_cancel_right]; exact hn⟩
  have := norm (zpowers x)
  have := norm (zpowers y)
  have d : Disjoint (zpowers x) (zpowers y) := by
    rw [disjoint_iff]
    have dv := card_dvd_of_le (inf_le_right : zpowers x ⊓ zpowers y ≤ zpowers y)
    rw [cy] at dv
    rcases (Nat.dvd_prime Nat.prime_three).mp dv with h | h
    · exact eq_bot_of_card_eq _ h
    · have e : zpowers x ⊓ zpowers y = zpowers y :=
        eq_of_le_of_card_ge inf_le_right (by rw [h, cy])
      have le : zpowers y ≤ zpowers x := e ▸ inf_le_left
      exact absurd (le (mem_zpowers y)) hy
  obtain ⟨e, -⟩ := internal (zpowers x) (zpowers y) d (by rw [cx, cy, c])
  have e1 : zpowers x ≃* C 3 := mulEquivOfCyclicCardEq (by rw [cx, card_C])
  have e2 : zpowers y ≃* C 3 := mulEquivOfCyclicCardEq (by rw [cy, card_C])
  exact ⟨e.symm.trans (e1.prodCongr e2)⟩

theorem cyc_mul (m n : ℕ) [NeZero m] [NeZero n] (h : m.Coprime n) :
    Nonempty (C m × C n ≃* C (m * n)) := by
  have : NeZero (m * n) := ⟨mul_ne_zero (NeZero.ne m) (NeZero.ne n)⟩
  have : IsCyclic (C m × C n) :=
    Group.isCyclic_prod_iff.mpr ⟨inferInstance, inferInstance, by rwa [card_C, card_C]⟩
  exact ⟨mulEquivOfCyclicCardEq (by rw [Nat.card_prod, card_C, card_C, card_C])⟩

/-- `x.tech.recognise-a-product-from-inside.03.solution` -/
theorem order99 :
    (∀ (G : Type*) [Group G], Nat.card G = 99 →
      Nat.card (Sylow 11 G) = 1 ∧ Nat.card (Sylow 3 G) = 1 ∧
      (∀ (P : Sylow 3 G) (Q : Sylow 11 G), P.Normal ∧ Q.Normal ∧ Nat.card P = 9 ∧
        Nat.card Q = 11 ∧ Disjoint (P : Subgroup G) Q ∧ IsCyclic Q ∧
        Nonempty (P × Q ≃* G)) ∧
      (∀ x y : G, x * y = y * x) ∧
      (Nonempty (G ≃* C 99) ∨ Nonempty (G ≃* C 3 × C 3 × C 11))) ∧
    Nat.card (C 99) = 99 ∧ Nat.card (C 3 × C 3 × C 11) = 99 ∧
    IsEmpty (C 99 ≃* C 3 × C 3 × C 11) ∧
    (∃ x : C 99, orderOf x = 99) ∧ (∀ x : C 3 × C 3 × C 11, x ^ 33 = 1) := by
  have h33 : ∀ x : C 3 × C 3 × C 11, x ^ 33 = 1 := by
    have h3 : ∀ a : C 3, a ^ 33 = 1 := by decide
    have h11 : ∀ a : C 11, a ^ 33 = 1 := by decide
    rintro ⟨a, b, c⟩
    simp only [Prod.pow_mk, h3, h11, Prod.mk_eq_one, and_self]
  have gen : orderOf (Multiplicative.ofAdd (1 : ZMod 99)) = 99 := by
    rw [orderOf_ofAdd_eq_addOrderOf, ZMod.addOrderOf_one]
  refine ⟨?_, card_C 99, by rw [Nat.card_prod, Nat.card_prod, card_C, card_C], ⟨fun e => ?_⟩,
    ⟨_, gen⟩, h33⟩
  swap
  · have := orderOf_dvd_of_pow_eq_one (h33 (e (Multiplicative.ofAdd 1)))
    rw [MulEquiv.orderOf_eq, gen] at this
    exact absurd this (by decide)
  intro G _ c
  have : Finite G := Nat.finite_of_card_ne_zero (by omega)
  have : Fact (Nat.Prime 11) := ⟨by decide⟩
  have : Fact (Nat.Prime 3) := ⟨by decide⟩
  obtain ⟨n11, s11⟩ := sylow_one (G := G) 11 9 1 (by rw [c]; rfl) (by decide) (by decide)
  obtain ⟨n3, s3⟩ := sylow_one (G := G) 3 11 2 (by rw [c]; rfl) (by decide) (by decide)
  have pair : ∀ (P : Sylow 3 G) (Q : Sylow 11 G), P.Normal ∧ Q.Normal ∧ Nat.card P = 9 ∧
      Nat.card Q = 11 ∧ Disjoint (P : Subgroup G) Q ∧ IsCyclic Q ∧ Nonempty (P × Q ≃* G) := by
    intro P Q
    obtain ⟨nP, cP⟩ := s3 P
    obtain ⟨nQ, cQ⟩ := s11 Q
    have cP' : Nat.card (P : Subgroup G) = 9 := cP
    have cQ' : Nat.card (Q : Subgroup G) = 11 := by simpa using cQ
    have d : Disjoint (P : Subgroup G) Q :=
      Subgroup.disjoint_of_coprime_natCard (by rw [cP', cQ']; decide)
    have : (P : Subgroup G).Normal := nP
    have : (Q : Subgroup G).Normal := nQ
    obtain ⟨e, -⟩ := internal (P : Subgroup G) Q d (by rw [cP', cQ', c])
    exact ⟨nP, nQ, cP', cQ', d, isCyclic_of_prime_card cQ', ⟨e⟩⟩
  obtain ⟨P⟩ : Nonempty (Sylow 3 G) := inferInstance
  obtain ⟨Q⟩ : Nonempty (Sylow 11 G) := inferInstance
  obtain ⟨-, -, cP, cQ, -, cycQ, ⟨e⟩⟩ := pair P Q
  have comP : ∀ x y : P, x * y = y * x := by
    have h := IsPGroup.isMulCommutative_of_card_eq_prime_sq (p := 3) (G := P)
      (show Nat.card P = 3 ^ 2 from cP)
    exact fun x y => h.is_comm.comm x y
  have comQ : ∀ x y : Q, x * y = y * x := by
    intro x y
    obtain ⟨g, hg⟩ := cycQ.exists_generator
    obtain ⟨i, rfl⟩ := mem_zpowers_iff.mp (hg x)
    obtain ⟨j, rfl⟩ := mem_zpowers_iff.mp (hg y)
    exact zpow_mul_comm g i j
  have com : ∀ x y : G, x * y = y * x := by
    intro x y
    obtain ⟨⟨a, b⟩, rfl⟩ := e.surjective x
    obtain ⟨⟨a', b'⟩, rfl⟩ := e.surjective y
    rw [← map_mul, ← map_mul]
    exact congrArg e (Prod.ext (comP a a') (comQ b b'))
  refine ⟨n11, n3, pair, com, ?_⟩
  have eQ : Q ≃* C 11 := mulEquivOfCyclicCardEq (by rw [card_C]; exact cQ)
  by_cases h : IsCyclic P
  · left
    have eP : P ≃* C 9 := mulEquivOfCyclicCardEq (by rw [card_C]; exact cP)
    obtain ⟨f⟩ := cyc_mul 9 11 (by decide)
    exact ⟨e.symm.trans ((eP.prodCongr eQ).trans f)⟩
  · right
    obtain ⟨eP⟩ := two_gens (G := P) cP h comP
    exact ⟨e.symm.trans ((eP.prodCongr eQ).trans MulEquiv.prodAssoc)⟩

/-! ## Exercise 4: one element of order two -/

theorem pow_two_in {G : Type*} [Group G] [Finite G] (c : Nat.card G = 8) (z : G)
    (uz : ∀ y : G, orderOf y = 2 → y = z) (K : Subgroup G) (hK : K ≠ ⊥) : z ∈ K := by
  obtain ⟨⟨x, hx⟩, x1'⟩ := K.ne_bot_iff_exists_ne_one.mp hK
  have x1 : x ≠ 1 := fun e => x1' (Subtype.ext e)
  have d : orderOf x ∣ 2 ^ 3 := by
    have := orderOf_dvd_natCard x; rwa [c] at this
  obtain ⟨k, -, e⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp d
  have k0 : k ≠ 0 := by
    rintro rfl
    exact x1 (orderOf_eq_one_iff.mp e)
  have o : orderOf (x ^ 2 ^ (k - 1)) = 2 := by
    rw [orderOf_pow_of_dvd (pow_ne_zero _ two_ne_zero), e, Nat.pow_div (by omega) two_pos,
      show k - (k - 1) = 1 by omega, pow_one]
    rw [e]; exact pow_dvd_pow 2 (by omega)
  rw [← uz _ o]
  exact pow_mem hx _

theorem uniq_of (H : Type) [Group H] [Fintype H] [DecidableEq H] (z : H)
    (h : z ^ 2 = 1 ∧ z ≠ 1 ∧ ∀ y : H, y ^ 2 = 1 → y ≠ 1 → y = z) :
    ∃! y : H, orderOf y = 2 := by
  refine ⟨z, orderOf_eq_prime h.1 h.2.1, fun y hy => ?_⟩
  refine h.2.2 y (hy ▸ pow_orderOf_eq_one y) fun e => ?_
  rw [e, orderOf_one] at hy
  omega

open Arche.Lessons.Astra.ClassificationOrder1 in
/-- `x.tech.recognise-a-product-from-inside.04.solution` -/
theorem order8 :
    (∀ (G : Type*) [Group G], Nat.card G = 8 → (∃! z : G, orderOf z = 2) →
      (∀ z : G, orderOf z = 2 → ∀ K : Subgroup G, K ≠ ⊥ → z ∈ K) ∧
      ∀ N H : Subgroup G, N ≠ ⊥ → H ≠ ⊥ → N ⊓ H ≠ ⊥ ∧ ¬ N.IsComplement' H) ∧
    (Nat.card (C 8) = 8 ∧ ∃! z : C 8, orderOf z = 2) ∧
    (Nat.card (QuaternionGroup 2) = 8 ∧ ∃! z : QuaternionGroup 2, orderOf z = 2) ∧
    (∀ (G : Type*) [Group G], Nat.card G = 8 →
      ((∃! z : G, orderOf z = 2) ↔ Nonempty (G ≃* C 8) ∨ Nonempty (G ≃* QuaternionGroup 2))) := by
  have u8 : ∃! z : C 8, orderOf z = 2 :=
    uniq_of (C 8) (Multiplicative.ofAdd 4) (by decide)
  have uq : ∃! z : QuaternionGroup 2, orderOf z = 2 :=
    uniq_of (QuaternionGroup 2) (QuaternionGroup.a 2) (by decide)
  have cq : Nat.card (QuaternionGroup 2) = 8 := by
    rw [Nat.card_eq_fintype_card, QuaternionGroup.card]
  refine ⟨?_, ⟨card_C 8, u8⟩, ⟨cq, uq⟩, ?_⟩
  · intro G _ c ⟨z, hz, uz⟩
    have : Finite G := Nat.finite_of_card_ne_zero (by omega)
    have mem := pow_two_in c z uz
    refine ⟨fun y hy K hK => (uz y hy) ▸ mem K hK, fun N H hN hH => ?_⟩
    have ne : N ⊓ H ≠ ⊥ := by
      intro e
      have : z ∈ N ⊓ H := ⟨mem N hN, mem H hH⟩
      rw [e, mem_bot] at this
      rw [this, orderOf_one] at hz
      omega
    exact ⟨ne, fun h => ne (disjoint_iff.mp h.disjoint)⟩
  · intro G _ c
    have tr : ∀ (H : Type) [Group H], (G ≃* H) → (∃! z : H, orderOf z = 2) →
        ∃! z : G, orderOf z = 2 := by
      intro H _ e ⟨z, hz, uz⟩
      refine ⟨e.symm z, by change orderOf (e.symm z) = 2; rw [MulEquiv.orderOf_eq]; exact hz,
        fun y hy => ?_⟩
      have := uz (e y) (by change orderOf (e y) = 2; rw [MulEquiv.orderOf_eq]; exact hy)
      rw [← this, e.symm_apply_apply]
    constructor
    · intro u
      have no : ∀ (H : Type) [Group H] (x y : H), orderOf x = 2 → orderOf y = 2 → x ≠ y →
          (G ≃* H) → False := by
        intro H _ x y hx hy ne e
        obtain ⟨z, -, uz⟩ := u
        have h1 := uz (e.symm x) (by change orderOf (e.symm x) = 2; rw [MulEquiv.orderOf_eq]; exact hx)
        have h2 := uz (e.symm y) (by change orderOf (e.symm y) = 2; rw [MulEquiv.orderOf_eq]; exact hy)
        exact ne (e.symm.injective (h1.trans h2.symm))
      have o2 : ∀ {H : Type} [Group H] [DecidableEq H] (x : H), x ^ 2 = 1 → x ≠ 1 →
          orderOf x = 2 := fun x h n => orderOf_eq_prime h n
      obtain ⟨i, hi, -⟩ := (Largest.certificate (G := G) c).2.2.2.2.2.2.2.2.2.2
      fin_cases i
      · exact Or.inl hi
      · obtain ⟨e⟩ : Nonempty (G ≃* C 4 × C 2) := hi
        exact (no (C 4 × C 2) (Multiplicative.ofAdd 2, 1) (1, Multiplicative.ofAdd 1)
          (o2 _ (by decide) (by decide)) (o2 _ (by decide) (by decide)) (by decide) e).elim
      · obtain ⟨e⟩ : Nonempty (G ≃* Models.E) := hi
        exact (no (C 2 × C 2 × C 2) (Multiplicative.ofAdd 1, 1, 1) (1, Multiplicative.ofAdd 1, 1)
          (o2 _ (by decide) (by decide)) (o2 _ (by decide) (by decide)) (by decide) e).elim
      · obtain ⟨e⟩ : Nonempty (G ≃* DihedralGroup 4) := hi
        exact (no (DihedralGroup 4) (.sr 0) (.sr 1)
          (o2 _ (by decide) (by decide)) (o2 _ (by decide) (by decide)) (by decide) e).elim
      · exact Or.inr hi
    · rintro (⟨⟨e⟩⟩ | ⟨⟨e⟩⟩)
      · exact tr _ e u8
      · exact tr _ e uq

/-! ## Exercises 5 and 6: affine maps of `F₅` -/

/-- The group of maps `x ↦ p x + t` of `F₅` with `p ≠ 0`. -/
def F20 : Subgroup (Equiv.Perm (ZMod 5)) where
  carrier := {s | ∃ p t : ZMod 5, p ≠ 0 ∧ ∀ x, s x = p * x + t}
  one_mem' := ⟨1, 0, by decide, fun x => by simp⟩
  mul_mem' := by
    rintro s r ⟨p, t, hp, hs⟩ ⟨q, u, hq, hr⟩
    have : Fact (Nat.Prime 5) := ⟨by decide⟩
    refine ⟨p * q, p * u + t, mul_ne_zero hp hq, fun x => ?_⟩
    rw [Equiv.Perm.mul_apply, hr, hs]; ring
  inv_mem' := by
    rintro s ⟨p, t, hp, hs⟩
    have : Fact (Nat.Prime 5) := ⟨by decide⟩
    refine ⟨p⁻¹, -(p⁻¹ * t), inv_ne_zero hp, fun x => ?_⟩
    apply s.injective
    rw [show s (s⁻¹ x) = x from s.apply_symm_apply x, hs]
    field_simp
    ring

def cy : Equiv.Perm (ZMod 5) where
  toFun x := x + 1
  invFun x := x - 1
  left_inv x := by ring
  right_inv x := by ring

def hh : Equiv.Perm (ZMod 5) where
  toFun x := 2 * x
  invFun x := 3 * x
  left_inv := by decide
  right_inv := by decide

theorem cy_mem : cy ∈ F20 := ⟨1, 1, by decide, fun x => by change x + 1 = 1 * x + 1; ring⟩
theorem hh_mem : hh ∈ F20 := ⟨2, 0, by decide, fun x => by change 2 * x = 2 * x + 0; ring⟩

theorem ocy : orderOf cy = 5 := by
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  exact orderOf_eq_prime (by decide) (by decide)

theorem ohh : orderOf hh = 4 := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  exact orderOf_eq_prime_pow (p := 2) (n := 1) (by decide) (by decide)

theorem card_F20 : Nat.card F20 = 20 := by
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  let f : (ZMod 5)ˣ × ZMod 5 → F20 := fun z =>
    ⟨⟨fun x => z.1.1 * x + z.2, fun y => z.1⁻¹.1 * (y - z.2),
      fun x => by
        change z.1⁻¹.1 * (z.1.1 * x + z.2 - z.2) = x
        rw [add_sub_cancel_right, Units.inv_mul_cancel_left],
      fun y => by
        change z.1.1 * (z.1⁻¹.1 * (y - z.2)) + z.2 = y
        rw [Units.mul_inv_cancel_left, sub_add_cancel]⟩, z.1.1, z.2, z.1.ne_zero, fun x => rfl⟩
  have bij : Function.Bijective f := by
    constructor
    · rintro ⟨p, t⟩ ⟨q, u⟩ h
      have h0 : (p : ZMod 5) * 0 + t = q * 0 + u := congrArg (fun s : F20 => s.1 0) h
      have h1 : (p : ZMod 5) * 1 + t = q * 1 + u := congrArg (fun s : F20 => s.1 1) h
      simp only [mul_zero, zero_add, mul_one] at h0 h1
      subst h0
      exact Prod.ext (Units.ext (add_right_cancel h1)) rfl
    · rintro ⟨s, p, t, hp, hs⟩
      refine ⟨(Units.mk0 p hp, t), Subtype.ext (Equiv.ext fun x => ?_)⟩
      exact (hs x).symm
  rw [← Nat.card_eq_of_bijective f bij, Nat.card_prod, Nat.card_eq_fintype_card,
    ZMod.card_units, Nat.card_zmod]

theorem closure_F20 : closure {cy, hh} = F20 := by
  have le : closure {cy, hh} ≤ F20 := by
    rw [closure_le]
    rintro x (rfl | rfl)
    exacts [cy_mem, hh_mem]
  apply eq_of_le_of_card_ge le
  have d5 : 5 ∣ Nat.card (closure {cy, hh}) := by
    have := orderOf_dvd_natCard (⟨cy, subset_closure (Or.inl rfl)⟩ : closure {cy, hh})
    rwa [orderOf_mk, ocy] at this
  have d4 : 4 ∣ Nat.card (closure {cy, hh}) := by
    have := orderOf_dvd_natCard (⟨hh, subset_closure (Or.inr rfl)⟩ : closure {cy, hh})
    rwa [orderOf_mk, ohh] at this
  have : 20 ∣ Nat.card (closure {cy, hh}) :=
    Nat.Coprime.mul_dvd_of_dvd_of_dvd (by decide : Nat.Coprime 4 5) d4 d5
  rw [card_F20]
  exact Nat.le_of_dvd Nat.card_pos this

/-- Multiplication by `2` on `C₇` or `C₅`. -/
def dbl (n : ℕ) (b : ZMod n) (h : 2 * b = 1) : MulAut (C n) where
  toFun x := Multiplicative.ofAdd (2 * x.toAdd)
  invFun x := Multiplicative.ofAdd (b * x.toAdd)
  left_inv x := by
    change Multiplicative.ofAdd (b * (2 * x.toAdd)) = x
    rw [← mul_assoc, mul_comm b, h, one_mul]; rfl
  right_inv x := by
    change Multiplicative.ofAdd (2 * (b * x.toAdd)) = x
    rw [← mul_assoc, h, one_mul]; rfl
  map_mul' x y := by
    change Multiplicative.ofAdd (2 * (x.toAdd + y.toAdd)) = _
    rw [mul_add]; rfl

/-- The homomorphism from `Cₘ` sending the generator to `g`. -/
def zh {G : Type*} [Group G] (m : ℕ) [NeZero m] (g : G) (h : g ^ m = 1) : C m →* G where
  toFun x := g ^ x.toAdd.val
  map_one' := by simp
  map_mul' x y := by
    rw [← pow_add]
    apply pow_eq_pow_iff_modEq.mpr
    refine Nat.ModEq.of_dvd (orderOf_dvd_of_pow_eq_one h) ?_
    rw [toAdd_mul, ZMod.val_add]
    exact Nat.mod_modEq _ _

theorem zh_one {G : Type*} [Group G] (m : ℕ) [NeZero m] [Fact (1 < m)] (g : G) (h : g ^ m = 1) :
    zh m g h (Multiplicative.ofAdd 1) = g := by
  change g ^ (1 : ZMod m).val = g
  rw [ZMod.val_one, pow_one]

theorem zh_inj {G : Type*} [Group G] (m : ℕ) [NeZero m] (g : G) (h : g ^ m = 1)
    (o : orderOf g = m) : Function.Injective (zh m g h) := by
  intro x y e
  have e' : g ^ x.toAdd.val = g ^ y.toAdd.val := e
  rw [pow_eq_pow_iff_modEq, o] at e'
  have := Nat.ModEq.eq_of_lt_of_lt e' (ZMod.val_lt _) (ZMod.val_lt _)
  exact Multiplicative.toAdd.injective (ZMod.val_injective m this)

/-- `x.tech.recognise-a-product-from-inside.05.solution` -/
theorem s5order20 :
    let c : Equiv.Perm (ZMod 5) := cy
    let h : Equiv.Perm (ZMod 5) := hh
    let K := closure {c, h}
    (∀ x : ZMod 5, c x = x + 1) ∧ (∀ x : ZMod 5, h x = 2 * (x + 1) - 1 - 1) ∧
    -- `c = (1 2 3 4 5)` and `h = (2 3 5 4)` on the points `1, …, 5`, shifted to `0, …, 4`
    (c 0 = 1 ∧ c 1 = 2 ∧ c 2 = 3 ∧ c 3 = 4 ∧ c 4 = 0) ∧
    (h 0 = 0 ∧ h 1 = 2 ∧ h 2 = 4 ∧ h 4 = 3 ∧ h 3 = 1) ∧
    orderOf c = 5 ∧ orderOf h = 4 ∧ h * c * h⁻¹ = c ^ 2 ∧
    Nat.card K = 20 ∧ K = F20 ∧
    ((K : Set (Equiv.Perm (ZMod 5)))
      = (zpowers c : Set (Equiv.Perm (ZMod 5))) * (zpowers h : Set (Equiv.Perm (ZMod 5)))) ∧
    ((K : Set (Equiv.Perm (ZMod 5)))
      = (zpowers h : Set (Equiv.Perm (ZMod 5))) * (zpowers c : Set (Equiv.Perm (ZMod 5)))) ∧
    ((zpowers c).subgroupOf K).Normal ∧
    ((zpowers c).subgroupOf K).IsComplement' ((zpowers h).subgroupOf K) ∧
    ∃ φ : C 4 →* MulAut (C 5), (∀ x, φ (Multiplicative.ofAdd 1) x = x ^ 2) ∧
      Nonempty (C 5 ⋊[φ] C 4 ≃* K) := by
  intro c h K
  have : Fact (1 < 4) := ⟨by decide⟩
  have conj : h * c * h⁻¹ = c ^ 2 := by
    change hh * cy * hh⁻¹ = cy ^ 2
    decide
  have KF : K = F20 := closure_F20
  have cK : Nat.card K = 20 := by rw [KF]; exact card_F20
  have cm : c ∈ K := subset_closure (Or.inl rfl)
  have hm : h ∈ K := subset_closure (Or.inr rfl)
  have zc : zpowers c ≤ K := zpowers_le.mpr cm
  have zh' : zpowers h ≤ K := zpowers_le.mpr hm
  have kc : Nat.card (zpowers c) = 5 := by rw [Nat.card_zpowers]; exact ocy
  have kh : Nat.card (zpowers h) = 4 := by rw [Nat.card_zpowers]; exact ohh
  have dis : Disjoint (zpowers c) (zpowers h) :=
    Subgroup.disjoint_of_coprime_natCard (by rw [kc, kh]; decide)
  have nz : h ∈ normalizer (zpowers c : Set (Equiv.Perm (ZMod 5))) := by
    have le : (zpowers c).map (MulAut.conj h).toMonoidHom ≤ zpowers c := by
      rw [MonoidHom.map_zpowers, zpowers_le]
      change h * c * h⁻¹ ∈ zpowers c
      rw [conj]; exact pow_mem (mem_zpowers _) _
    have eq : (zpowers c).map (MulAut.conj h).toMonoidHom = zpowers c :=
      eq_of_le_of_card_ge le (by rw [card_map_of_injective (MulAut.conj h).injective])
    rw [mem_normalizer_iff]
    intro x
    constructor
    · intro hx
      exact le ⟨x, hx, rfl⟩
    · intro hx
      have : h * x * h⁻¹ ∈ (zpowers c).map (MulAut.conj h).toMonoidHom := by rw [eq]; exact hx
      obtain ⟨y, hy, e⟩ := this
      have : y = x := (MulAut.conj h).injective e
      exact this ▸ hy
  have nK : K ≤ normalizer (zpowers c : Set (Equiv.Perm (ZMod 5))) := by
    change closure {c, h} ≤ _
    rw [closure_le]
    rintro x (rfl | rfl)
    exacts [le_normalizer (mem_zpowers _), nz]
  have nrm : ((zpowers c).subgroupOf K).Normal :=
    (normal_subgroupOf_iff_le_normalizer zc).mpr nK
  have comp : ((zpowers c).subgroupOf K).IsComplement' ((zpowers h).subgroupOf K) := by
    apply isComplement'_of_card_mul_and_disjoint
    · rw [Nat.card_congr (subgroupOfEquivOfLe zc).toEquiv,
        Nat.card_congr (subgroupOfEquivOfLe zh').toEquiv, kc, kh, cK]
    · rw [disjoint_def]
      intro x h1 h2
      exact Subtype.ext (disjoint_def.mp dis h1 h2)
  have set : (K : Set (Equiv.Perm (ZMod 5)))
      = (zpowers c : Set (Equiv.Perm (ZMod 5))) * (zpowers h : Set (Equiv.Perm (ZMod 5))) := by
    apply Set.Subset.antisymm
    · intro x hx
      obtain ⟨⟨a, b⟩, e⟩ := comp.2 ⟨x, hx⟩
      exact Set.mem_mul.mpr ⟨_, a.2, _, b.2, congrArg Subtype.val e⟩
    · rintro x ⟨a, ha, b, hb, rfl⟩
      exact mul_mem (zc ha) (zh' hb)
  have set' : (K : Set (Equiv.Perm (ZMod 5)))
      = (zpowers h : Set (Equiv.Perm (ZMod 5))) * (zpowers c : Set (Equiv.Perm (ZMod 5))) := by
    apply Set.Subset.antisymm
    · intro x hx
      have : x⁻¹ ∈ (K : Set (Equiv.Perm (ZMod 5))) := inv_mem hx
      rw [set] at this
      obtain ⟨u, hu, v, hv, e⟩ := Set.mem_mul.mp this
      refine Set.mem_mul.mpr ⟨v⁻¹, inv_mem hv, u⁻¹, inv_mem hu, ?_⟩
      rw [← mul_inv_rev, e, inv_inv]
    · rintro x ⟨u, hu, v, hv, rfl⟩
      exact mul_mem (zh' hu) (zc hv)
  refine ⟨fun x => rfl, fun x => by change 2 * x = 2 * (x + 1) - 1 - 1; ring,
    by change cy 0 = 1 ∧ cy 1 = 2 ∧ cy 2 = 3 ∧ cy 3 = 4 ∧ cy 4 = 0; decide,
    by change hh 0 = 0 ∧ hh 1 = 2 ∧ hh 2 = 4 ∧ hh 4 = 3 ∧ hh 3 = 1; decide,
    ocy, ohh, conj, cK, KF, set, set', nrm, comp, ?_⟩
  have d4 : dbl 5 3 (by decide) ^ 4 = 1 := by
    apply MulEquiv.ext
    intro x
    change dbl 5 3 (by decide) (dbl 5 3 _ (dbl 5 3 _ (dbl 5 3 _ x))) = x
    revert x
    decide
  let φ := zh 4 (dbl 5 3 (by decide)) d4
  have p1 : ∀ x, φ (Multiplicative.ofAdd 1) x = x ^ 2 := by
    intro x
    change zh 4 (dbl 5 3 (by decide)) d4 (Multiplicative.ofAdd 1) x = x ^ 2
    rw [zh_one]
    revert x
    decide
  refine ⟨φ, p1, ?_⟩
  let c' : K := ⟨c, cm⟩
  let h' : K := ⟨h, hm⟩
  have c5 : c' ^ 5 = 1 := by
    apply Subtype.ext
    change cy ^ 5 = 1
    decide
  have h4 : h' ^ 4 = 1 := by
    apply Subtype.ext
    change hh ^ 4 = 1
    decide
  let fn := zh 5 c' c5
  let fg := zh 4 h' h4
  have compat : ∀ g, fn.comp (φ g).toMonoidHom = (MulAut.conj (fg g)).toMonoidHom.comp fn := by
    have one : ∀ y : C 5, fn (dbl 5 3 (by decide) y) = h' * fn y * h'⁻¹ := by
      intro y
      apply Subtype.ext
      change cy ^ (2 * y.toAdd : ZMod 5).val = hh * cy ^ y.toAdd.val * hh⁻¹
      revert y
      decide
    have it : ∀ (k : ℕ) (y : C 5), fn ((dbl 5 3 (by decide) ^ k) y) = h' ^ k * fn y * (h' ^ k)⁻¹ := by
      intro k
      induction k with
      | zero => intro y; simp
      | succ k ih =>
        intro y
        rw [pow_succ' (dbl 5 3 (by decide)), MulAut.mul_apply, one, ih, pow_succ' h']
        group
    intro g
    exact MonoidHom.ext fun y => it g.toAdd.val y
  let F := SemidirectProduct.lift fn fg compat
  have inj : Function.Injective F := by
    rw [injective_iff_map_eq_one]
    rintro ⟨n, g⟩ e
    change fn n * fg g = 1 at e
    have e' : c ^ n.toAdd.val * h ^ g.toAdd.val = 1 := congrArg Subtype.val e
    have m : c ^ n.toAdd.val ∈ zpowers h := by
      rw [eq_inv_of_mul_eq_one_left e']
      exact inv_mem (pow_mem (mem_zpowers _) _)
    have one := disjoint_def.mp dis (pow_mem (mem_zpowers c) _) m
    have n1 : fn n = 1 := Subtype.ext one
    have n1' : n = 1 := zh_inj 5 c' c5 (by rw [orderOf_mk]; exact ocy) (n1.trans (map_one fn).symm)
    rw [n1, one_mul] at e
    have g1 : g = 1 := zh_inj 4 h' h4 (by rw [orderOf_mk]; exact ohh) (e.trans (map_one fg).symm)
    subst n1' g1
    rfl
  have bij : Function.Bijective F := by
    rw [Nat.bijective_iff_injective_and_card]
    exact ⟨inj, by rw [SemidirectProduct.card, card_C, card_C, cK]⟩
  exact ⟨MulEquiv.ofBijective F bij⟩

abbrev GL2 := GL (Fin 2) (ZMod 5)

theorem mul_entry (g h : GL2) (i j : Fin 2) :
    (g * h).val i j = g.val i 0 * h.val 0 j + g.val i 1 * h.val 1 j := by
  rw [Units.val_mul, Matrix.mul_apply, Fin.sum_univ_two]

theorem diag_ne (g : GL2) (h : g.val 1 0 = 0) : g.val 0 0 ≠ 0 ∧ g.val 1 1 ≠ 0 := by
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  have d : g.val.det ≠ 0 :=
    ((Matrix.isUnit_iff_isUnit_det _).mp g.isUnit).ne_zero
  rw [Matrix.det_fin_two, h, mul_zero, sub_zero] at d
  exact ⟨left_ne_zero_of_mul d, right_ne_zero_of_mul d⟩

/-- Invertible upper triangular matrices. -/
def B : Subgroup GL2 where
  carrier := {g | g.val 1 0 = 0}
  one_mem' := by simp
  mul_mem' := by
    intro g h hg hh
    change (g * h).val 1 0 = 0
    rw [mul_entry, show g.val 1 0 = 0 from hg, show h.val 1 0 = 0 from hh]
    ring
  inv_mem' := by
    intro g hg
    have : Fact (Nat.Prime 5) := ⟨by decide⟩
    have e := mul_entry g⁻¹ g 1 0
    rw [inv_mul_cancel, show g.val 1 0 = 0 from hg, mul_zero, add_zero] at e
    have : (1 : GL2).val 1 0 = 0 := by simp
    rw [this] at e
    exact (mul_eq_zero.mp e.symm).resolve_right (diag_ne g hg).1

def mk (p : (ZMod 5)ˣ) (t : ZMod 5) (q : (ZMod 5)ˣ) : GL2 :=
  Matrix.GeneralLinearGroup.mkOfDetNeZero !![p.1, t; 0, q.1] (by
    have : Fact (Nat.Prime 5) := ⟨by decide⟩
    rw [Matrix.det_fin_two_of, mul_zero, sub_zero]
    exact mul_ne_zero p.ne_zero q.ne_zero)

theorem mk_val (p t q) : (mk p t q).val = !![p.1, t; 0, q.1] := rfl

theorem card_B : Nat.card B = 80 := by
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  let f : (ZMod 5)ˣ × ZMod 5 × (ZMod 5)ˣ → B := fun z =>
    ⟨mk z.1 z.2.1 z.2.2, show (mk _ _ _).val 1 0 = 0 by rw [mk_val]; rfl⟩
  have bij : Function.Bijective f := by
    constructor
    · rintro ⟨p, t, q⟩ ⟨p', t', q'⟩ h
      have h' : (mk p t q).val = (mk p' t' q').val := congrArg (fun s : B => s.1.val) h
      have a := congrFun (congrFun h' 0) 0
      have b := congrFun (congrFun h' 0) 1
      have c := congrFun (congrFun h' 1) 1
      rw [mk_val, mk_val] at a b c
      simp at a b c
      rw [Units.ext a, b, Units.ext c]
    · rintro ⟨g, hg⟩
      obtain ⟨h0, h1⟩ := diag_ne g hg
      refine ⟨(Units.mk0 _ h0, g.val 0 1, Units.mk0 _ h1), Subtype.ext (Units.ext ?_)⟩
      change !![g.val 0 0, g.val 0 1; 0, g.val 1 1] = g.val
      rw [← show g.val 1 0 = 0 from hg]
      exact (Matrix.eta_fin_two _).symm
  rw [← Nat.card_eq_of_bijective f bij, Nat.card_prod, Nat.card_prod, Nat.card_eq_fintype_card,
    ZMod.card_units, Nat.card_zmod]

/-- The scalar matrices, inside `B`. -/
def scal : (ZMod 5)ˣ →* B where
  toFun l := ⟨mk l 0 l, show (mk _ _ _).val 1 0 = 0 by rw [mk_val]; rfl⟩
  map_one' := by
    refine Subtype.ext (Units.ext ?_)
    change !![(1 : ZMod 5), 0; 0, 1] = 1
    exact Matrix.one_fin_two.symm
  map_mul' x y := by
    refine Subtype.ext (Units.ext ?_)
    change !![x.1 * y.1, 0; 0, x.1 * y.1] = !![x.1, 0; 0, x.1] * !![y.1, 0; 0, y.1]
    simp

/-- The lower right entry. -/
def chi : B →* ZMod 5 where
  toFun g := g.1.val 1 1
  map_one' := by simp
  map_mul' g h := by
    change (g.1 * h.1).val 1 1 = g.1.val 1 1 * h.1.val 1 1
    rw [mul_entry, show g.1.val 1 0 = 0 from g.2, zero_mul, zero_add]

theorem order_two_F5 : orderOf (2 : ZMod 5) = 4 := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  exact orderOf_eq_prime_pow (p := 2) (n := 1) (by decide) (by decide)

/-- `x.tech.recognise-a-product-from-inside.06.solution` -/
theorem borel :
    (∀ g : GL2, g ∈ B ↔ g.val 1 0 = 0) ∧ Nat.card B = 80 ∧
    ∃ Z K : Subgroup B,
      (∀ g : B, g ∈ Z ↔ ∃ l : ZMod 5, l ≠ 0 ∧ g.1.val = !![l, 0; 0, l]) ∧
      (∀ g : B, g ∈ K ↔ g.1.val 1 1 = 1) ∧
      Nat.card Z = 4 ∧ Z ≤ center B ∧ Z.Normal ∧ Nonempty (Z ≃* (ZMod 5)ˣ) ∧
      orderOf (2 : ZMod 5) = 4 ∧ Nonempty (Z ≃* C 4) ∧
      Nat.card K = 20 ∧ K.Normal ∧ Disjoint Z K ∧ Z ⊔ K = ⊤ ∧
      (∃ e : Z × K ≃* B, ∀ z k, e (z, k) = z.1 * k.1) ∧
      (∃ f : K ≃* F20, ∀ (k : K) (x : ZMod 5), (f k).1 x = k.1.1.val 0 0 * x + k.1.1.val 0 1) ∧
      Nat.card F20 = 20 ∧
      Nonempty (B ≃* C 4 × F20) := by
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  let Z := scal.range
  let K := chi.toHomUnits.ker
  have memZ : ∀ g : B, g ∈ Z ↔ ∃ l : ZMod 5, l ≠ 0 ∧ g.1.val = !![l, 0; 0, l] := by
    intro g
    constructor
    · rintro ⟨l, rfl⟩
      exact ⟨l.1, l.ne_zero, rfl⟩
    · rintro ⟨l, hl, e⟩
      exact ⟨Units.mk0 l hl, Subtype.ext (Units.ext e.symm)⟩
  have memK : ∀ g : B, g ∈ K ↔ g.1.val 1 1 = 1 := by
    intro g
    change chi.toHomUnits g = 1 ↔ _
    rw [Units.ext_iff]; rfl
  have sinj : Function.Injective scal := by
    intro x y e
    have := congrArg (fun s : B => s.1.val 0 0) e
    exact Units.ext this
  have cZ : Nat.card Z = 4 := by
    rw [← Nat.card_congr (MonoidHom.ofInjective sinj).toEquiv, Nat.card_eq_fintype_card,
      ZMod.card_units]
  have central : Z ≤ center B := by
    intro z hz
    obtain ⟨l, -, e⟩ := (memZ z).mp hz
    rw [mem_center_iff]
    intro g
    refine Subtype.ext (Units.ext ?_)
    change g.1.val * z.1.val = z.1.val * g.1.val
    have s : !![l, 0; 0, l] = Matrix.scalar (Fin 2) l := by
      ext i j
      fin_cases i <;> fin_cases j <;> rfl
    rw [e, s]
    exact (Matrix.scalar_commute l (fun r => Commute.all l r) g.1.val).symm.eq
  have zn : Z.Normal := ⟨fun n hn g => by
    rw [mem_center_iff.mp (central hn) g, mul_inv_cancel_right]; exact hn⟩
  have eZ : Nonempty (Z ≃* (ZMod 5)ˣ) := ⟨(MonoidHom.ofInjective sinj).symm⟩
  have o2 : orderOf (2 : ZMod 5) = 4 := order_two_F5
  have e4 : Nonempty (Z ≃* C 4) := by
    obtain ⟨e⟩ := eZ
    have : IsCyclic (ZMod 5)ˣ := inferInstance
    have f : (ZMod 5)ˣ ≃* C 4 := mulEquivOfCyclicCardEq
      (by rw [card_C, Nat.card_eq_fintype_card, ZMod.card_units])
    exact ⟨e.trans f⟩
  have kn : K.Normal := inferInstance
  have dis : Disjoint Z K := by
    rw [disjoint_def]
    rintro g ⟨l, rfl⟩ h
    have : (l : ZMod 5) = 1 := (memK _).mp h
    rw [Units.val_eq_one.mp this, map_one]
  let f : K →* F20 :=
    { toFun := fun k =>
        ⟨⟨fun x => k.1.1.val 0 0 * x + k.1.1.val 0 1,
          fun y => (k.1.1.val 0 0)⁻¹ * (y - k.1.1.val 0 1),
          fun x => by
            have := (diag_ne k.1.1 k.1.2).1
            field_simp
            ring,
          fun y => by
            have := (diag_ne k.1.1 k.1.2).1
            field_simp
            ring⟩, _, _, (diag_ne k.1.1 k.1.2).1, fun x => rfl⟩
      map_one' := by
        refine Subtype.ext (Equiv.ext fun x => ?_)
        change (1 : GL2).val 0 0 * x + (1 : GL2).val 0 1 = x
        simp
      map_mul' := by
        intro g h
        refine Subtype.ext (Equiv.ext fun x => ?_)
        change (g.1.1 * h.1.1).val 0 0 * x + (g.1.1 * h.1.1).val 0 1
          = g.1.1.val 0 0 * (h.1.1.val 0 0 * x + h.1.1.val 0 1) + g.1.1.val 0 1
        have h1 : h.1.1.val 1 1 = 1 := (memK _).mp h.2
        have h0 : h.1.1.val 1 0 = 0 := h.1.2
        rw [mul_entry, mul_entry, h0, h1]
        ring }
  have fbij : Function.Bijective f := by
    constructor
    · intro g h e
      have e0 : g.1.1.val 0 0 * 0 + g.1.1.val 0 1 = h.1.1.val 0 0 * 0 + h.1.1.val 0 1 :=
        congrArg (fun s : F20 => s.1 0) e
      have e1 : g.1.1.val 0 0 * 1 + g.1.1.val 0 1 = h.1.1.val 0 0 * 1 + h.1.1.val 0 1 :=
        congrArg (fun s : F20 => s.1 1) e
      simp only [mul_zero, zero_add, mul_one] at e0 e1
      rw [e0] at e1
      have a := add_right_cancel e1
      refine Subtype.ext (Subtype.ext (Units.ext ?_))
      ext i j
      fin_cases i <;> fin_cases j
      · exact a
      · exact e0
      · exact (show g.1.1.val 1 0 = 0 from g.1.2).trans (show h.1.1.val 1 0 = 0 from h.1.2).symm
      · exact ((memK _).mp g.2).trans ((memK _).mp h.2).symm
    · rintro ⟨s, p, t, hp, hs⟩
      let m : B := ⟨mk (Units.mk0 p hp) t 1, show (mk _ _ _).val 1 0 = 0 by rw [mk_val]; rfl⟩
      have mk' : m ∈ K := (memK _).mpr rfl
      exact ⟨⟨m, mk'⟩, Subtype.ext (Equiv.ext fun x => (hs x).symm)⟩
  let eF : K ≃* F20 := MulEquiv.ofBijective f fbij
  have cK : Nat.card K = 20 := by rw [Nat.card_congr eF.toEquiv, card_F20]
  have prod := internal Z K dis (by rw [cZ, cK, card_B])
  have sup : Z ⊔ K = ⊤ := by
    obtain ⟨e, he⟩ := prod
    rw [eq_top_iff]
    intro g _
    obtain ⟨⟨z, k⟩, rfl⟩ := e.surjective g
    rw [he]
    exact mul_mem (Subgroup.mem_sup_left z.2) (Subgroup.mem_sup_right k.2)
  have final : Nonempty (B ≃* C 4 × F20) := by
    obtain ⟨e, -⟩ := prod
    obtain ⟨g⟩ := e4
    exact ⟨e.symm.trans (g.prodCongr eF)⟩
  exact ⟨fun g => Iff.rfl, card_B, Z, K, memZ, memK, cZ, central, zn, eZ, o2, e4, cK, kn, dis,
    sup, prod, ⟨eF, fun k x => rfl⟩, card_F20, final⟩

/-! ## Exercise 7: order 63 -/

theorem dbl_pow {m : ℕ} (h : m % 3 = 0) : dbl 7 4 (by decide) ^ m = 1 := by
  have d3 : dbl 7 4 (by decide) ^ 3 = 1 := by
    apply MulEquiv.ext
    intro x
    change dbl 7 4 (by decide) (dbl 7 4 _ (dbl 7 4 _ x)) = x
    revert x
    decide
  obtain ⟨k, rfl⟩ : 3 ∣ m := Nat.dvd_of_mod_eq_zero h
  rw [pow_mul, d3, one_pow]

def φ9 : C 9 →* MulAut (C 7) := zh 9 (dbl 7 4 (by decide)) (dbl_pow (by decide))
def φ3 : C 3 →* MulAut (C 7) := zh 3 (dbl 7 4 (by decide)) (dbl_pow (by decide))

abbrev M9 := C 7 ⋊[φ9] C 9
abbrev M3 := C 7 ⋊[φ3] C 3

theorem lift_hom {G : Type*} [Group G] (m : ℕ) [NeZero m] (hm : m % 3 = 0) (a b : G)
    (a7 : a ^ 7 = 1) (bm : b ^ m = 1) (r : b * a * b⁻¹ = a ^ 2) :
    ∃ F : C 7 ⋊[zh m (dbl 7 4 (by decide)) (dbl_pow hm)] C m →* G,
      ∀ x, F x = zh 7 a a7 x.left * zh m b bm x.right := by
  let fn := zh 7 a a7
  let fg := zh m b bm
  have one : ∀ y : C 7, fn (dbl 7 4 (by decide) y) = b * fn y * b⁻¹ := by
    intro y
    change a ^ (2 * y.toAdd : ZMod 7).val = b * a ^ y.toAdd.val * b⁻¹
    rw [← conj_pow, r, ← pow_mul]
    apply pow_eq_pow_iff_modEq.mpr
    refine Nat.ModEq.of_dvd (orderOf_dvd_of_pow_eq_one a7) ?_
    have key : ∀ z : ZMod 7, (2 * z).val % 7 = (2 * z.val) % 7 := by decide
    exact key _
  have it : ∀ (k : ℕ) (y : C 7), fn ((dbl 7 4 (by decide) ^ k) y) = b ^ k * fn y * (b ^ k)⁻¹ := by
    intro k
    induction k with
    | zero => intro y; simp
    | succ k ih =>
      intro y
      rw [pow_succ' (dbl 7 4 (by decide)), MulAut.mul_apply, one, ih, pow_succ' b]
      group
  refine ⟨SemidirectProduct.lift fn fg fun g => ?_, fun x => rfl⟩
  exact MonoidHom.ext fun y => it g.toAdd.val y

theorem conj_iter {G : Type*} [Group G] (a b : G) (r : ℕ) (h : b * a * b⁻¹ = a ^ r) (k : ℕ) :
    b ^ k * a * (b ^ k)⁻¹ = a ^ r ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    have : b ^ (k + 1) * a * (b ^ (k + 1))⁻¹ = b * (b ^ k * a * (b ^ k)⁻¹) * b⁻¹ := by
      rw [pow_succ']; group
    rw [this, ih, ← conj_pow, h, ← pow_mul, pow_succ']

theorem exps {G : Type*} [Group G] (a : G) (oa : orderOf a = 7) (b : G) (n : ℕ)
    (hn : b * a * b⁻¹ = a ^ n) (b9 : b ^ 9 = 1) :
    b * a * b⁻¹ = a ∨ b * a * b⁻¹ = a ^ 2 ∨ b * a * b⁻¹ = a ^ 4 := by
  have it := conj_iter a b n hn 9
  rw [b9, one_mul, inv_one, mul_one] at it
  have m : n ^ 9 ≡ 1 [MOD 7] := by
    have : a ^ n ^ 9 = a ^ 1 := by rw [pow_one, ← it]
    rwa [pow_eq_pow_iff_modEq, oa] at this
  have red : a ^ n = a ^ (n % 7) := by rw [← oa, pow_mod_orderOf]
  have m' : (n % 7) ^ 9 % 7 = 1 := by rw [← Nat.pow_mod]; exact m
  have lt : n % 7 < 7 := Nat.mod_lt _ (by decide)
  rw [hn, red]
  interval_cases h : n % 7
  all_goals first
    | exact Or.inl (pow_one a)
    | exact Or.inr (Or.inl rfl)
    | exact Or.inr (Or.inr rfl)
    | exact absurd m' (by decide)

theorem cube_C3 : ∀ w : C 3, w ^ 3 = 1 := by decide

theorem classify63 (G : Type*) [Group G] (c : Nat.card G = 63) :
    (∃ N : Subgroup G, N.Normal ∧ Nat.card N = 7 ∧ IsCyclic N ∧
      ∀ P : Sylow 3 G, Nat.card P = 9 ∧ Disjoint N (P : Subgroup G) ∧
        N.IsComplement' (P : Subgroup G)) ∧ Nat.card (Sylow 7 G) = 1 ∧
    (Nonempty (G ≃* C 63) ∨ Nonempty (G ≃* C 3 × C 21) ∨ Nonempty (G ≃* M9) ∨
      Nonempty (G ≃* C 3 × M3)) := by
  have : Finite G := Nat.finite_of_card_ne_zero (by omega)
  have : Fact (Nat.Prime 7) := ⟨by decide⟩
  have : Fact (Nat.Prime 3) := ⟨by decide⟩
  obtain ⟨n7, s7⟩ := sylow_one (G := G) 7 9 1 (by rw [c]; rfl) (by decide) (by decide)
  obtain ⟨S⟩ : Nonempty (Sylow 7 G) := inferInstance
  obtain ⟨nS, cS⟩ := s7 S
  set N : Subgroup G := (S : Subgroup G) with hN
  have nN : N.Normal := nS
  have cN : Nat.card N = 7 := by simpa using cS
  have cycN : IsCyclic N := isCyclic_of_prime_card cN
  have cardP : ∀ P : Sylow 3 G, Nat.card P = 9 := by
    intro P
    rw [P.card_eq_multiplicity, c, show (63 : ℕ) = 3 ^ 2 * 7 from rfl,
      Nat.factorization_mul (by decide) (by decide), add_apply,
      Nat.factorization_pow_self Nat.prime_three,
      Nat.factorization_eq_zero_of_not_dvd (by decide : ¬ 3 ∣ 7)]
    rfl
  have dis : ∀ P : Sylow 3 G, Disjoint N (P : Subgroup G) := by
    intro P
    have cP : Nat.card (P : Subgroup G) = 9 := cardP P
    exact Subgroup.disjoint_of_coprime_natCard (by rw [cN, cP]; decide)
  have compl : ∀ P : Sylow 3 G, N.IsComplement' (P : Subgroup G) := by
    intro P
    have cP : Nat.card (P : Subgroup G) = 9 := cardP P
    exact isComplement'_of_card_mul_and_disjoint (by rw [cN, cP, c]) (dis P)
  refine ⟨⟨N, nN, cN, cycN, fun P => ⟨cardP P, dis P, compl P⟩⟩, n7, ?_⟩
  obtain ⟨P0⟩ : Nonempty (Sylow 3 G) := inferInstance
  set P : Subgroup G := (P0 : Subgroup G) with hP
  have cP : Nat.card P = 9 := cardP P0
  have dNP : Disjoint N P := dis P0
  obtain ⟨g, hg⟩ := cycN.exists_generator
  set a : G := g.1 with ha
  have aN : a ∈ N := g.2
  have oa : orderOf a = 7 := by
    rw [ha, orderOf_coe, orderOf_eq_card_of_forall_mem_zpowers hg, cN]
  have a7 : a ^ 7 = 1 := by rw [← oa]; exact pow_orderOf_eq_one a
  have zaN : zpowers a = N :=
    eq_of_le_of_card_ge (zpowers_le.mpr aN) (by rw [Nat.card_zpowers, oa, cN])
  have act : ∀ x : G, ∃ n : ℕ, x * a * x⁻¹ = a ^ n := by
    intro x
    have m : x * a * x⁻¹ ∈ zpowers a := by rw [zaN]; exact nN.conj_mem a aN x
    rw [← (isOfFinOrder_of_finite a).mem_powers_iff_mem_zpowers] at m
    obtain ⟨n, hn⟩ := m
    exact ⟨n, hn.symm⟩
  have p9 : ∀ x ∈ P, x ^ 9 = 1 := by
    intro x hx
    have : (⟨x, hx⟩ : P) ^ 9 = 1 := by rw [← cP]; exact pow_card_eq_one'
    exact congrArg Subtype.val this
  -- if a subgroup meets `N` trivially, `a^x * p = 1` forces both to be trivial
  have sep : ∀ (x : ℕ) (p : G), p ∈ P → a ^ x * p = 1 → a ^ x = 1 ∧ p = 1 := by
    intro x p hp e
    have m : a ^ x ∈ P := by
      rw [eq_inv_of_mul_eq_one_left e]; exact inv_mem hp
    have one := disjoint_def.mp dNP (pow_mem aN x) m
    rw [one, one_mul] at e
    exact ⟨one, e⟩
  have trivN : ∀ y : C 7, ∀ p ∈ P, zh 7 a a7 y * p = 1 → y = 1 ∧ p = 1 := by
    intro y p hp e
    obtain ⟨h1, h2⟩ := sep _ p hp e
    exact ⟨zh_inj 7 a a7 oa (h1.trans (map_one (zh 7 a a7)).symm), h2⟩
  by_cases cyc : IsCyclic P
  · obtain ⟨k, hk⟩ := cyc.exists_generator
    have ok : orderOf (k : G) = 9 := by
      rw [orderOf_coe, orderOf_eq_card_of_forall_mem_zpowers hk, cP]
    obtain ⟨n, hn⟩ := act k
    have nine : ∀ b : G, b ∈ P → orderOf b = 9 → b * a * b⁻¹ = a ^ 2 → Nonempty (G ≃* M9) := by
      intro b bP ob r
      have b9 : b ^ 9 = 1 := p9 b bP
      obtain ⟨F, hF⟩ := lift_hom 9 (by decide) a b a7 b9 r
      have inj : Function.Injective F := by
        rw [injective_iff_map_eq_one]
        rintro ⟨x, y⟩ e
        rw [hF] at e
        obtain ⟨h1, h2⟩ := trivN x _ (pow_mem bP _) e
        have : y = 1 := zh_inj 9 b b9 ob (h2.trans (map_one (zh 9 b b9)).symm)
        subst h1 this
        rfl
      have bij : Function.Bijective F := by
        rw [Nat.bijective_iff_injective_and_card]
        exact ⟨inj, by rw [SemidirectProduct.card, card_C, card_C, c]⟩
      exact ⟨(MulEquiv.ofBijective F bij).symm⟩
    rcases exps a oa k n hn (p9 _ k.2) with r | r | r
    · left
      have com : Commute a k := by
        change a * k = k * a
        exact (mul_inv_eq_iff_eq_mul.mp r).symm
      have o : orderOf (a * k) = 63 := by
        rw [com.orderOf_mul_eq_mul_orderOf_of_coprime (by rw [oa, ok]; decide), oa, ok]
      have : IsCyclic G := isCyclic_of_orderOf_eq_card _ (o.trans c.symm)
      exact ⟨mulEquivOfCyclicCardEq (by rw [c, card_C])⟩
    · exact Or.inr (Or.inr (Or.inl (nine k k.2 ok r)))
    · refine Or.inr (Or.inr (Or.inl (nine ((k : G) ^ 2) (pow_mem k.2 _) ?_ ?_)))
      · rw [Nat.Coprime.orderOf_pow (by rw [ok]; decide), ok]
      · rw [conj_iter a k 4 r 2, ← pow_mod_orderOf, oa]
        rfl
  · have comP : ∀ x y : P, x * y = y * x := by
      have h := IsPGroup.isMulCommutative_of_card_eq_prime_sq (p := 3) (G := P)
        (show Nat.card P = 3 ^ 2 from cP)
      exact fun x y => h.is_comm.comm x y
    have comP' : ∀ x ∈ P, ∀ y ∈ P, Commute x y := fun x hx y hy =>
      congrArg Subtype.val (comP ⟨x, hx⟩ ⟨y, hy⟩)
    have p3 : ∀ x ∈ P, x ^ 3 = 1 := by
      intro x hx
      have d : orderOf x ∣ 3 ^ 2 := by
        have := orderOf_dvd_natCard (⟨x, hx⟩ : P)
        rwa [orderOf_mk, cP] at this
      obtain ⟨k, hk, e⟩ := (Nat.dvd_prime_pow Nat.prime_three).mp d
      have : k ≠ 2 := by
        rintro rfl
        exact cyc (isCyclic_of_orderOf_eq_card (⟨x, hx⟩ : P) (by rw [orderOf_mk, e, cP]; rfl))
      apply orderOf_dvd_iff_pow_eq_one.mp
      rw [e]
      exact (pow_dvd_pow 3 (by omega : k ≤ 1)).trans (by norm_num)
    have acts : ∀ x ∈ P, x * a * x⁻¹ = a ∨ x * a * x⁻¹ = a ^ 2 ∨ x * a * x⁻¹ = a ^ 4 := by
      intro x hx
      obtain ⟨n, hn⟩ := act x
      exact exps a oa x n hn (p9 x hx)
    by_cases triv : ∀ x ∈ P, x * a * x⁻¹ = a
    · right; left
      have comm : ∀ (x : N) (y : P), Commute (x : G) y := by
        intro x y
        have m : (x : G) ∈ zpowers a := by rw [zaN]; exact x.2
        obtain ⟨i, hi⟩ := mem_zpowers_iff.mp m
        have : Commute a (y : G) := (mul_inv_eq_iff_eq_mul.mp (triv y y.2)).symm
        rw [← hi]; exact this.zpow_left i
      let f := N.subtype.noncommCoprod P.subtype comm
      have inj : Function.Injective f := by
        intro x y h
        exact mul_injective_of_disjoint dNP h
      have bij : Function.Bijective f := by
        rw [Nat.bijective_iff_injective_and_card, Nat.card_prod]
        exact ⟨inj, by rw [cN, cP, c]⟩
      have e := (MulEquiv.ofBijective f bij).symm
      obtain ⟨eP⟩ := two_gens (G := P) cP cyc comP
      have eN : N ≃* C 7 := mulEquivOfCyclicCardEq (by rw [cN, card_C])
      obtain ⟨m37⟩ := cyc_mul 3 7 (by decide)
      let sh : C 7 × C 3 × C 3 ≃* C 3 × C 3 × C 7 :=
        MulEquiv.prodComm.trans MulEquiv.prodAssoc
      exact ⟨e.trans ((eN.prodCongr eP).trans (sh.trans
        ((MulEquiv.refl (C 3)).prodCongr m37)))⟩
    · right; right; right
      push Not at triv
      obtain ⟨x, xP, hx⟩ := triv
      obtain ⟨b, bP, r⟩ : ∃ b ∈ P, b * a * b⁻¹ = a ^ 2 := by
        rcases acts x xP with h | h | h
        · exact absurd h hx
        · exact ⟨x, xP, h⟩
        · refine ⟨x ^ 2, pow_mem xP _, ?_⟩
          rw [conj_iter a x 4 h 2, ← pow_mod_orderOf, oa]
          rfl
      have b3 : b ^ 3 = 1 := p3 b bP
      have b1 : b ≠ 1 := by
        rintro rfl
        rw [one_mul, inv_one, mul_one] at r
        have : a ^ 1 = a ^ 2 := by rw [pow_one, ← r]
        rw [pow_eq_pow_iff_modEq, oa] at this
        exact absurd this (by decide)
      have ob : orderOf b = 3 := orderOf_eq_prime b3 b1
      obtain ⟨y, yP, yb⟩ : ∃ y ∈ P, y ∉ zpowers b := by
        by_contra h
        push Not at h
        have : P ≤ zpowers b := h
        have := card_dvd_of_le this
        rw [cP, Nat.card_zpowers, ob] at this
        exact absurd this (by decide)
      obtain ⟨i, hi⟩ : ∃ i : ℕ, y * a * y⁻¹ = b ^ i * a * (b ^ i)⁻¹ := by
        rcases acts y yP with h | h | h
        · exact ⟨0, by rw [h]; simp⟩
        · exact ⟨1, by rw [h, pow_one, r]⟩
        · refine ⟨2, ?_⟩
          rw [h, conj_iter a b 2 r 2]
          rfl
      set l := (b ^ i)⁻¹ * y with hl
      have lP : l ∈ P := mul_mem (inv_mem (pow_mem bP _)) yP
      have la : Commute l a := by
        have : l * a * l⁻¹ = a := by
          have : l * a * l⁻¹ = (b ^ i)⁻¹ * (y * a * y⁻¹) * b ^ i := by rw [hl]; group
          rw [this, hi]; group
        exact mul_inv_eq_iff_eq_mul.mp this
      have lb : l ∉ zpowers b := by
        intro h
        apply yb
        have : y = b ^ i * l := by rw [hl]; group
        rw [this]
        exact mul_mem (pow_mem (mem_zpowers _) _) h
      have l1 : l ≠ 1 := fun h => lb (h ▸ one_mem _)
      have l3 : l ^ 3 = 1 := p3 l lP
      have ol : orderOf l = 3 := orderOf_eq_prime l3 l1
      obtain ⟨F0, hF0⟩ := lift_hom 3 (by decide) a b a7 b3 r
      let F : M3 →* G := F0
      have hF : ∀ x : M3, F x = zh 7 a a7 x.left * zh 3 b b3 x.right := hF0
      have c3 : ∀ w : C 3, w ^ 3 = 1 := cube_C3
      have comm : ∀ (z : C 3) (w : M3), Commute (zh 3 l l3 z) (F w) := by
        intro z w
        rw [hF]
        exact Commute.pow_left (Commute.mul_right (la.pow_right _)
          ((comP' l lP b bP).pow_right _)) _
      let H := (zh 3 l l3).noncommCoprod F comm
      have inj : Function.Injective H := by
        rw [injective_iff_map_eq_one]
        rintro ⟨z, ⟨x', y'⟩⟩ e
        change zh 3 l l3 z * F ⟨x', y'⟩ = 1 at e
        rw [hF] at e
        set lz := zh 3 l l3 z with hlz
        have lzP : lz ∈ P := pow_mem lP _
        have lza : Commute lz (zh 7 a a7 x') := (la.pow_left _).pow_right _
        rw [← mul_assoc, lza.eq, mul_assoc] at e
        obtain ⟨h1, h2⟩ := trivN x' _ (mul_mem lzP (pow_mem bP _)) e
        have lzb : lz ∈ zpowers b := by
          rw [eq_inv_of_mul_eq_one_left h2]
          exact inv_mem (pow_mem (mem_zpowers _) _)
        have lz1 : lz = 1 := by
          by_contra n
          have olz : orderOf lz = 3 :=
            orderOf_eq_prime (by rw [hlz, ← map_pow, c3, map_one]) n
          have le1 : zpowers lz ≤ zpowers l :=
            zpowers_le.mpr (show lz ∈ zpowers l from pow_mem (mem_zpowers l) _)
          have eq1 : zpowers lz = zpowers l :=
            eq_of_le_of_card_ge le1 (by rw [Nat.card_zpowers, Nat.card_zpowers, ol, olz])
          apply lb
          have : zpowers l ≤ zpowers b := eq1 ▸ zpowers_le.mpr lzb
          exact this (mem_zpowers l)
        have z1 : z = 1 := zh_inj 3 l l3 ol (lz1.trans (map_one (zh 3 l l3)).symm)
        rw [lz1, one_mul] at h2
        have y1 : y' = 1 := zh_inj 3 b b3 ob (h2.trans (map_one (zh 3 b b3)).symm)
        subst h1 z1 y1
        rfl
      have bij : Function.Bijective H := by
        rw [Nat.bijective_iff_injective_and_card]
        exact ⟨inj, by
          rw [Nat.card_prod, SemidirectProduct.card, card_C, card_C, c]⟩
      exact ⟨(MulEquiv.ofBijective H bij).symm⟩

theorem aut7 : Nat.card (MulAut (C 7)) = 6 ∧
    ∀ α : MulAut (C 7), α ^ 3 = 1 ↔
      (∀ x, α x = x) ∨ (∀ x, α x = x ^ 2) ∨ (∀ x, α x = x ^ 4) := by
  have key : ∀ α : MulAut (C 7), ∀ x, α x = x ^ (α (Multiplicative.ofAdd 1)).toAdd.val := by
    intro α x
    have gen : ∀ y : C 7, y = Multiplicative.ofAdd (1 : ZMod 7) ^ y.toAdd.val := by decide
    have swap : ∀ (z : C 7) (m n : ℕ), (z ^ m) ^ n = (z ^ n) ^ m := fun z m n => by
      rw [← pow_mul, mul_comm, pow_mul]
    conv_lhs => rw [gen x]
    rw [map_pow]
    conv_rhs => rw [gen x]
    rw [swap, ← gen (α (Multiplicative.ofAdd 1))]
  refine ⟨?_, fun α => ?_⟩
  · have : Fact (Nat.Prime 7) := ⟨by decide⟩
    rw [Nat.card_congr (IsCyclic.mulAutMulEquiv (C 7)).toEquiv, card_C, Nat.card_eq_fintype_card,
      ZMod.card_units]
  · have three : ∀ x, (α ^ 3) x = α (α (α x)) := fun x => rfl
    constructor
    · intro h
      have h1 := three (Multiplicative.ofAdd 1)
      rw [h, MulAut.one_apply] at h1
      have k := key α
      obtain ⟨n, hn⟩ : ∃ n, n = (α (Multiplicative.ofAdd 1)).toAdd.val := ⟨_, rfl⟩
      rw [← hn] at k
      rw [k (Multiplicative.ofAdd 1), map_pow, map_pow, k (Multiplicative.ofAdd 1), map_pow,
        k (Multiplicative.ofAdd 1), ← pow_mul, ← pow_mul] at h1
      have lt : n < 7 := hn ▸ ZMod.val_lt _
      have o : orderOf (Multiplicative.ofAdd (1 : ZMod 7)) = 7 := by
        rw [orderOf_ofAdd_eq_addOrderOf, ZMod.addOrderOf_one]
      have h2 : 1 ≡ n * (n * n) [MOD 7] := by
        rw [← o, ← pow_eq_pow_iff_modEq, pow_one]
        exact h1
      have dec : ∀ m < 7, 1 % 7 = (m * (m * m)) % 7 → m = 1 ∨ m = 2 ∨ m = 4 := by decide
      rcases dec n lt h2 with c | c | c
      · exact Or.inl fun x => by rw [k, c, pow_one]
      · exact Or.inr (Or.inl fun x => by rw [k, c])
      · exact Or.inr (Or.inr fun x => by rw [k, c])
    · intro h
      apply MulEquiv.ext
      intro x
      rw [three, MulAut.one_apply]
      rcases h with h | h | h
      · simp only [h]
      · simp only [h]; revert x; decide
      · simp only [h]; revert x; decide

/-- `x.tech.recognise-a-product-from-inside.07.solution` -/
theorem order63 :
    (Nat.card (MulAut (C 7)) = 6 ∧
      ∀ α : MulAut (C 7), α ^ 3 = 1 ↔
        (∀ x, α x = x) ∨ (∀ x, α x = x ^ 2) ∨ (∀ x, α x = x ^ 4)) ∧
    (∀ x : C 7, φ9 (Multiplicative.ofAdd 1) x = x ^ 2) ∧
    (∀ x : C 7, φ3 (Multiplicative.ofAdd 1) x = x ^ 2) ∧
    (∀ (G : Type*) [Group G], Nat.card G = 63 →
      (∃ N : Subgroup G, N.Normal ∧ Nat.card N = 7 ∧ IsCyclic N ∧
        ∀ P : Sylow 3 G, Nat.card P = 9 ∧ Disjoint N (P : Subgroup G) ∧
          N.IsComplement' (P : Subgroup G)) ∧ Nat.card (Sylow 7 G) = 1 ∧
      (Nonempty (G ≃* C 63) ∨ Nonempty (G ≃* C 3 × C 21) ∨ Nonempty (G ≃* M9) ∨
        Nonempty (G ≃* C 3 × M3))) ∧
    Nat.card (C 63) = 63 ∧ Nat.card (C 3 × C 21) = 63 ∧ Nat.card M9 = 63 ∧
      Nat.card (C 3 × M3) = 63 ∧
    IsEmpty (C 63 ≃* C 3 × C 21) ∧ IsEmpty (C 63 ≃* M9) ∧ IsEmpty (C 63 ≃* C 3 × M3) ∧
    IsEmpty (C 3 × C 21 ≃* M9) ∧ IsEmpty (C 3 × C 21 ≃* C 3 × M3) ∧ IsEmpty (M9 ≃* C 3 × M3) ∧
    IsCyclic (C 63) ∧ ¬ IsCyclic (C 3 × C 21) ∧
    (¬ ∀ x y : M9, x * y = y * x) ∧ (¬ ∀ x y : C 3 × M3, x * y = y * x) ∧
    (∃ x : M9, orderOf x = 9) ∧ (∀ x : C 3 × M3, x ^ 21 = 1) := by
  have : Fact (1 < 9) := ⟨by decide⟩
  have : Fact (1 < 3) := ⟨by decide⟩
  have a9 : ∀ x : C 7, φ9 (Multiplicative.ofAdd 1) x = x ^ 2 := by
    intro x
    rw [φ9, zh_one]
    revert x; decide
  have a3 : ∀ x : C 7, φ3 (Multiplicative.ofAdd 1) x = x ^ 2 := by
    intro x
    rw [φ3, zh_one]
    revert x; decide
  have c63 : Nat.card (C 63) = 63 := card_C 63
  have c321 : Nat.card (C 3 × C 21) = 63 := by rw [Nat.card_prod, card_C, card_C]
  have c9 : Nat.card M9 = 63 := by rw [SemidirectProduct.card, card_C, card_C]
  have cm3 : Nat.card M3 = 21 := by rw [SemidirectProduct.card, card_C, card_C]
  have c3m : Nat.card (C 3 × M3) = 63 := by rw [Nat.card_prod, card_C, cm3]
  have e321 : ∀ x : C 3 × C 21, x ^ 21 = 1 := by
    have h3 : ∀ a : C 3, a ^ 21 = 1 := by decide
    have h21 : ∀ a : C 21, a ^ 21 = 1 := fun a => by
      have := pow_card_eq_one' (G := C 21) (x := a)
      rwa [card_C] at this
    rintro ⟨a, b⟩
    simp only [Prod.pow_mk, h3, h21, Prod.mk_eq_one, and_self]
  have e3m : ∀ x : C 3 × M3, x ^ 21 = 1 := by
    have h3 : ∀ a : C 3, a ^ 21 = 1 := by decide
    have hm : ∀ a : M3, a ^ 21 = 1 := fun a => by
      have := pow_card_eq_one' (G := M3) (x := a)
      rwa [cm3] at this
    rintro ⟨a, b⟩
    simp only [Prod.pow_mk, h3, hm, Prod.mk_eq_one, and_self]
  have g63 : orderOf (Multiplicative.ofAdd (1 : ZMod 63)) = 63 := by
    rw [orderOf_ofAdd_eq_addOrderOf, ZMod.addOrderOf_one]
  have o9 : orderOf (SemidirectProduct.inr (Multiplicative.ofAdd (1 : ZMod 9)) : M9) = 9 := by
    rw [orderOf_injective _ SemidirectProduct.inr_injective, orderOf_ofAdd_eq_addOrderOf,
      ZMod.addOrderOf_one]
  have no21 : ∀ (H : Type) [Group H], (∀ x : H, x ^ 21 = 1) → IsEmpty (C 63 ≃* H) := by
    intro H _ h
    refine ⟨fun e => ?_⟩
    have := orderOf_dvd_of_pow_eq_one (h (e (Multiplicative.ofAdd 1)))
    rw [MulEquiv.orderOf_eq, g63] at this
    exact absurd this (by decide)
  have nc9 : ¬ ∀ x y : M9, x * y = y * x := by
    intro h
    have := congrArg SemidirectProduct.left
      (h (SemidirectProduct.inr (Multiplicative.ofAdd 1))
        (SemidirectProduct.inl (Multiplicative.ofAdd 1)))
    simp only [SemidirectProduct.mul_left, SemidirectProduct.left_inr, SemidirectProduct.right_inr,
      SemidirectProduct.left_inl, SemidirectProduct.right_inl, map_one, one_mul, mul_one] at this
    rw [a9] at this
    exact absurd this (by decide)
  have nc3 : ¬ ∀ x y : C 3 × M3, x * y = y * x := by
    intro h
    have := congrArg (fun z : C 3 × M3 => z.2.left)
      (h (1, SemidirectProduct.inr (Multiplicative.ofAdd 1))
        (1, SemidirectProduct.inl (Multiplicative.ofAdd 1)))
    simp only [Prod.mk_mul_mk, SemidirectProduct.mul_left, SemidirectProduct.left_inr,
      SemidirectProduct.right_inr, SemidirectProduct.left_inl, SemidirectProduct.right_inl,
      map_one, one_mul, mul_one] at this
    rw [a3] at this
    exact absurd this (by decide)
  have noab : ∀ (A H : Type) [CommGroup A] [Group H], (¬ ∀ x y : H, x * y = y * x) →
      IsEmpty (A ≃* H) := by
    intro A H _ _ n
    refine ⟨fun e => n fun x y => ?_⟩
    have := congrArg e (mul_comm (e.symm x) (e.symm y))
    simpa using this
  have n93 : IsEmpty (M9 ≃* C 3 × M3) := by
    refine ⟨fun e => ?_⟩
    have := orderOf_dvd_of_pow_eq_one (e3m (e (SemidirectProduct.inr (Multiplicative.ofAdd 1))))
    rw [MulEquiv.orderOf_eq, o9] at this
    exact absurd this (by decide)
  refine ⟨aut7, a9, a3, fun G _ c => classify63 G c, c63, c321, c9, c3m, no21 _ e321,
    noab _ _ nc9, noab _ _ nc3, noab _ _ nc9, noab _ _ nc3, n93, inferInstance, fun h => ?_,
    nc9, nc3, ⟨_, o9⟩, e3m⟩
  obtain ⟨g, hg⟩ := h.exists_ofOrder_eq_natCard
  have := orderOf_dvd_of_pow_eq_one (e321 g)
  rw [hg, c321] at this
  exact absurd this (by decide)

end Arche.Lessons.Sol.L8.B79
